-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Types
import RjIsa.Operand.Slice

/-!
# Scalar selector resolution

The shared AMDGPU scalar-selector resolvers rocjitsu's cdna4 operand backend calls with the M0
encoding value 124: `resolve_src_scalar` (32-bit sources), `resolve_src_scalar16` (16-bit lane
reads, where floating inline selectors take the operand's lane format), `resolve_src_scalar64`
(64-bit sources) and the destination writers `resolve_dst_write`/`resolve_dst_write64`, as read
programs that return their value together with the writes they perform (the scalar result, or an
`InvalidInstructionEncoding` report for a reserved selector).

The inline-constant tables and the wavefront-free resolvers (`resolve_src_scalar_statically`,
the F16/BF16 inline tables, `can_resolve_src_scalar`) come first.

The register-access observer (`observe_scalar_selector_alias`) and `report_undefined_behavior`
(the 64-bit region-crossing diagnostic) only notify plugins or log; they change no state.
-/

namespace RjIsa.Operand

open WaveState

/-! ## Inline constants -/

/-- `is_inline_float_src`: the nine floating inline selectors.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_static_resolve.h:15 @ e74d2436 -/
def isInlineFloatSrc (ev : Nat) : Bool := 240 ≤ ev && ev ≤ 248

/-- The F32 bit patterns of selectors 240-248 (0.5, -0.5, 1, -1, 2, -2, 4, -4, 1/(2π)).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:100-126 @ e74d2436 -/
def inlineF32 : Vector (BitVec 32) 9 :=
  #v[0x3F000000, 0xBF000000, 0x3F800000, 0xBF800000, 0x40000000, 0xC0000000, 0x40800000,
     0xC0800000, 0x3E22F983]

/-- The F16 bit patterns of selectors 240-248.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_static_resolve.h:19-26 @ e74d2436 -/
def inlineF16 : Vector (BitVec 32) 9 :=
  #v[0x3800, 0xB800, 0x3C00, 0xBC00, 0x4000, 0xC000, 0x4400, 0xC400, 0x3118]

/-- The BF16 bit patterns of selectors 240-248.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_static_resolve.h:30-37 @ e74d2436 -/
def inlineBF16 : Vector (BitVec 32) 9 :=
  #v[0x3F00, 0xBF00, 0x3F80, 0xBF80, 0x4000, 0xC000, 0x4080, 0xC080, 0x3E22]

/-- The F64 bit patterns of selectors 240-248 in 64-bit reads (1/(2π) is LLVM's value).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:265-293 @ e74d2436 -/
def inlineF64 : Vector (BitVec 64) 9 :=
  #v[0x3FE0000000000000, 0xBFE0000000000000, 0x3FF0000000000000, 0xBFF0000000000000,
     0x4000000000000000, 0xC000000000000000, 0x4010000000000000, 0xC010000000000000,
     0x3FC45F306DC9C882]

/-- Inline integers: 128-192 are 0..64, 193-208 are -1..-16 (as 32-bit patterns).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:88-93 @ e74d2436 -/
def inlineInt32 (ev : Nat) : BitVec 32 :=
  if ev ≤ 192 then BitVec.ofNat 32 (ev - 128) else -BitVec.ofNat 32 (ev - 192)

/-- `resolve_src_scalar_statically`: the inline constant of a selector, negative integers
sign-extended to 64 bits, F32 patterns zero-extended.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_static_resolve.h:48-83 @ e74d2436 -/
def resolveSrcScalarStatically (ev : Nat) : Option (BitVec 64) :=
  if 128 ≤ ev && ev ≤ 208 then some ((inlineInt32 ev).signExtend 64)
  else if isInlineFloatSrc ev then some ((vget inlineF32 (ev - 240) 0).setWidth 64)
  else none

/-- `resolve_lane_inline_float_statically`: the lane-format value of a floating inline selector.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:174-188 @ e74d2436 -/
def resolveLaneInlineFloat (ev : Nat) (fmt : LaneFloatFormat) : Option (BitVec 32) :=
  if isInlineFloatSrc ev then
    some <| match fmt with
      | .f16 => vget inlineF16 (ev - 240) 0
      | .bf16 => vget inlineBF16 (ev - 240) 0
      | .f32 => vget inlineF32 (ev - 240) 0
  else none

/-- `can_resolve_src_scalar`: the selectors `resolve_src_scalar` resolves without an error report
(the SIMD fast-path gate; not used by the value paths).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:204-219 @ e74d2436 -/
def canResolveSrcScalar (f : IsaFamily) (ev : Nat) : Bool :=
  let ok := ev ≤ Sel.vccHi || (Sel.ttmpFirst ≤ ev && ev ≤ Sel.ttmpLast) || ev == Sel.legacyM0 ||
    (Sel.execLo ≤ ev && ev ≤ Sel.execHi) || (128 ≤ ev && ev ≤ 208) || (235 ≤ ev && ev ≤ 248) ||
    (250 ≤ ev && ev ≤ 253) || scalarSelectorIsNull f ev
  ok || (scalarM0Selector f == Sel.modernM0 &&
    (ev == Sel.modernM0 || ev == Sel.flatScratchBaseLo || ev == Sel.flatScratchBaseHi))

/-! ## Allocation checks -/

/-- `exceeds_rounded_sgpr_allocation`: CDNA1-4 SGPR tuples beyond the 16-rounded allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:150-156 @ e74d2436 -/
def exceedsRoundedSgprAllocation (c : WaveConfig) (index width : Nat) : Bool :=
  c.family.isCdna4OrLower && !(RegAllocation.mk 0 c.roundedSgprCount).contains index width

/-- `scalar_gpr_out_of_range`: an SGPR source tuple outside the allocation reads from s0, and
such a destination is discarded (below FLAT_SCRATCH on every CDNA, any SGPR on cdna4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:21-24 @ e74d2436 -/
def scalarGprOutOfRange (c : WaveConfig) (sel width : Nat) : Bool :=
  (sel < Sel.flatScratchLo || c.family == .cdna4) && exceedsRoundedSgprAllocation c sel width

/-- `scalar_pair_crosses_register_region`: a 64-bit selector whose high word leaves its region.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:26-34 @ e74d2436 -/
def scalarPairCrossesRegion (c : WaveConfig) (ev : Nat) : Bool :=
  ev == Sel.sgprLast || ev == Sel.vccHi || ev == Sel.ttmpLast || ev == Sel.execHi ||
    (if c.family.usesLegacyFlatScratchSgprs then ev == 101 || ev == Sel.flatScratchHi
     else ev == Sel.flatScratchBaseHi)

/-- `owns_sgpr_range` for the wave's own block: a non-empty range inside the physical block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1257-1262 @ e74d2436 -/
def ownsSgpr (c : WaveConfig) (reg words : Nat) : Bool :=
  c.numSgprs != 0 && (RegAllocation.mk 0 c.sgprBlock).contains reg words

/-! ## Register readers -/

/-- `RegisterAccess::read_sgpr` of a wave-relative register: 0 outside the block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1884-1891,1893-1895 @ e74d2436 -/
def readSgprP (c : WaveConfig) (reg : Nat) : Rd (BitVec 32) :=
  if ownsSgpr c reg 1 then getCell (.sgpr reg) else pure 0

/-- `RegisterAccess::read_sgpr64`: both words, or 0 when the pair leaves the block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1884-1891,1897-1899 @ e74d2436 -/
def readSgpr64P (c : WaveConfig) (reg : Nat) : Rd (BitVec 64) :=
  if ownsSgpr c reg 2 then do
    let lo ← getCell (.sgpr reg)
    let hi ← getCell (.sgpr (reg + 1))
    pure (pack hi lo)
  else pure 0

/-- `RegisterAccess::read_ttmp`: 0 without TTMP access or past TTMP15.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1733-1741 @ e74d2436 -/
def readTtmpP (c : WaveConfig) (idx : Nat) : Rd (BitVec 32) := do
  let ok ← shaderCanAccessTtmpP c
  if ok && idx < Sel.ttmpCount then getCell (.ttmp idx) else pure 0

/-- `RegisterAccess::read_ttmp64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1743-1753 @ e74d2436 -/
def readTtmp64P (c : WaveConfig) (idx : Nat) : Rd (BitVec 64) := do
  let ok ← shaderCanAccessTtmpP c
  if ok && idx < Sel.ttmpCount && 2 ≤ Sel.ttmpCount - idx then do
    let lo ← getCell (.ttmp idx)
    let hi ← getCell (.ttmp (idx + 1))
    pure (pack hi lo)
  else pure 0

/-- The aperture locations of selectors 235-238. -/
def apertureLoc (ev : Nat) : Loc :=
  if ev == 235 then .sharedApertureBase
  else if ev == 236 then .sharedApertureLimit
  else if ev == 237 then .privateApertureBase
  else .privateApertureLimit

/-- A read with no effect. -/
def noW {α : Type} (p : Rd α) : Rd (α × List Write) := (fun a => (a, [])) <$> p

/-- The reserved-selector result: 0 and an `InvalidInstructionEncoding` report. -/
def invalidEncoding {α : Type} (zero : α) : Rd (α × List Write) :=
  pure (zero, [.error .invalidInstructionEncoding])

/-! ## Sources -/

/-- `resolve_src_scalar_value` with the cdna4 readers (`resolve_src_scalar`): the 32-bit value of
a scalar selector. On gfx950: 102/103 are FLAT_SCRATCH, SGPRs outside the rounded allocation read
s0, TTMPs read 0 outside the trap handler or privileged code, reserved selectors report
`InvalidInstructionEncoding` and read 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:47-172 @ e74d2436 -/
def resolveSrcScalarP (c : WaveConfig) (ev : Nat) (m0Ev : Nat := Sel.cdna4M0) :
    Rd (BitVec 32 × List Write) :=
  let f := c.family
  let legacy := f.usesLegacyFlatScratchSgprs
  if legacy && ev == Sel.flatScratchLo then noW (lo32 <$> flatScratchP c)
  else if legacy && ev == Sel.flatScratchHi then noW (hi32 <$> flatScratchP c)
  else if ev ≤ Sel.sgprLast then
    noW (readSgprP c (if scalarGprOutOfRange c ev 1 then 0 else ev))
  else if ev == Sel.vccLo then noW (lo32 <$> vccRawP c)
  else if ev == Sel.vccHi then noW (hi32 <$> vccRawP c)
  else if Sel.ttmpFirst ≤ ev && ev ≤ Sel.ttmpLast then noW do
    let ok ← shaderCanAccessTtmpP c
    if ok then readTtmpP c (ev - Sel.ttmpFirst) else pure 0
  else if scalarSelectorIsNull f ev then pure (0, [])
  else if ev == m0Ev then noW (getCell .m0)
  else if ev == Sel.execLo then noW (lo32 <$> execRawP)
  else if ev == Sel.execHi then noW (hi32 <$> execRawP)
  else if 128 ≤ ev && ev ≤ 208 then pure (inlineInt32 ev, [])
  else if ev == Sel.flatScratchBaseLo then noW (lo32 <$> flatScratchP c)
  else if ev == Sel.flatScratchBaseHi then noW (hi32 <$> flatScratchP c)
  else if isInlineFloatSrc ev then pure (vget inlineF32 (ev - 240) 0, [])
  else if 235 ≤ ev && ev ≤ 238 then noW do
    let a ← get64 (apertureLoc ev)
    pure (if f == .rdna2 then lo32 a else hi32 a)
  else if ev == 239 || ev == 250 then pure (0, [])
  else if ev == 251 then noW do
    let m ← vccMaskP c
    pure (if m == 0 then 1 else 0)
  else if ev == 252 then noW do
    let m ← execMaskP c
    pure (if m == 0 then 1 else 0)
  else if ev == 253 then noW do
    let b ← sccP
    pure (if b then 1 else 0)
  else invalidEncoding 0

/-- `resolve_src_scalar16`: floating inline selectors take the lane format; everything else is
`resolve_src_scalar`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:190-198 @ e74d2436 -/
def resolveSrcScalar16P (c : WaveConfig) (ev : Nat) (fmt : LaneFloatFormat)
    (m0Ev : Nat := Sel.cdna4M0) : Rd (BitVec 32 × List Write) :=
  match resolveLaneInlineFloat ev fmt with
  | some v => pure (v, [])
  | none => resolveSrcScalarP c ev m0Ev

/-- `resolve_src_scalar64`: register pairs read both words (a pair crossing its region reads 0),
other selectors widen (M0 zero-extended, inline integers sign-extended, F64 inline constants,
full 64-bit apertures); 239 and 251-253 take the 32-bit value; anything else, including 250 and
the M0 pair, reports `InvalidInstructionEncoding`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-311 @ e74d2436 -/
def resolveSrcScalar64P (c : WaveConfig) (ev : Nat) (m0Ev : Nat := Sel.cdna4M0) :
    Rd (BitVec 64 × List Write) :=
  let f := c.family
  if scalarPairCrossesRegion c ev then pure (0, [])
  else if isSrcScalarRegisterPair ev then
    if f.usesLegacyFlatScratchSgprs && ev == Sel.flatScratchLo then noW (flatScratchP c)
    else if ev ≤ Sel.sgprLast then
      noW (readSgpr64P c (if scalarGprOutOfRange c ev 2 then 0 else ev))
    else if ev == Sel.vccLo then noW (vccRawP c)
    else if Sel.ttmpFirst ≤ ev && ev < Sel.ttmpLast then noW (readTtmp64P c (ev - Sel.ttmpFirst))
    else if ev == Sel.execLo then noW execRawP
    else if ev == Sel.flatScratchBaseLo then noW (flatScratchP c)
    else invalidEncoding 0
  else if scalarSelectorIsNull f ev then pure (0, [])
  else if ev == m0Ev then noW ((·.setWidth 64) <$> getCell .m0)
  else if 128 ≤ ev && ev ≤ 208 then pure ((inlineInt32 ev).signExtend 64, [])
  else if isInlineFloatSrc ev then pure (vget inlineF64 (ev - 240) 0, [])
  else if 235 ≤ ev && ev ≤ 238 then noW (get64 (apertureLoc ev))
  else if ev == 239 || (251 ≤ ev && ev ≤ 253) then
    (fun r => (r.1.setWidth 64, r.2)) <$> resolveSrcScalarP c ev m0Ev
  else invalidEncoding 0

/-! ## Destinations -/

/-- `RegisterAccess::write_ttmp`: needs `shader_can_write_ttmp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1755-1763 @ e74d2436 -/
def writeTtmpP (idx : Nat) (v : BitVec 32) : Rd (List Write) := do
  let ok ← shaderCanWriteTtmpP
  pure (if ok && idx < Sel.ttmpCount then [.word (.ttmp idx) v] else [])

/-- `RegisterAccess::write_ttmp64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1765-1775 @ e74d2436 -/
def writeTtmp64P (idx : Nat) (v : BitVec 64) : Rd (List Write) := do
  let ok ← shaderCanWriteTtmpP
  pure (if ok && idx < Sel.ttmpCount && 2 ≤ Sel.ttmpCount - idx
    then [.word (.ttmp idx) (lo32 v), .word (.ttmp (idx + 1)) (hi32 v)] else [])

/-- Wave-bound `write_sgpr`: a no-op outside the block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1339-1346 @ e74d2436 -/
def writeSgprW (c : WaveConfig) (reg : Nat) (v : BitVec 32) : List Write :=
  if ownsSgpr c reg 1 then [.word (.sgpr reg) v] else []

/-- Wave-bound `write_sgpr64`: both words, or nothing when the pair leaves the block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1348-1356 @ e74d2436 -/
def writeSgpr64W (c : WaveConfig) (reg : Nat) (v : BitVec 64) : List Write :=
  if ownsSgpr c reg 2 then [.word (.sgpr reg) (lo32 v), .word (.sgpr (reg + 1)) (hi32 v)] else []

/-- `resolve_dst_write`: the 32-bit scalar destination of a selector. FLAT_SCRATCH and VCC words
rewrite their pair; SGPRs outside the rounded allocation, TTMPs without write access and NULL
drop the write; other selectors report `InvalidInstructionEncoding`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:313-367 @ e74d2436 -/
def resolveDstWriteP (c : WaveConfig) (ev : Nat) (v : BitVec 32) (m0Ev : Nat := Sel.cdna4M0) :
    Rd (List Write) :=
  let f := c.family
  let legacy := f.usesLegacyFlatScratchSgprs
  if legacy && ev == Sel.flatScratchLo then do
    let sb ← flatScratchP c
    pure (setFlatScratchW c (setLo sb v))
  else if legacy && ev == Sel.flatScratchHi then do
    let sb ← flatScratchP c
    pure (setFlatScratchW c (setHi sb v))
  else if ev ≤ Sel.sgprLast then
    pure (if scalarGprOutOfRange c ev 1 then [] else writeSgprW c ev v)
  else if ev == Sel.vccLo then do
    let vcc ← vccRawP c
    pure (setVccRawW c (setLo vcc v))
  else if ev == Sel.vccHi then do
    let vcc ← vccRawP c
    pure (setVccRawW c (setHi vcc v))
  else if Sel.ttmpFirst ≤ ev && ev ≤ Sel.ttmpLast then writeTtmpP (ev - Sel.ttmpFirst) v
  else if scalarSelectorIsNull f ev then pure []
  else if ev == m0Ev then pure (setM0W v)
  else if ev == Sel.execLo then pure [.word .execLo v]
  else if ev == Sel.execHi then pure [.word .execHi v]
  else pure [.error .invalidInstructionEncoding]

/-- `resolve_dst_write64`: the 64-bit scalar destination of a selector. A pair crossing its region
is dropped; there is no M0 pair, so 124 reports `InvalidInstructionEncoding`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-408 @ e74d2436 -/
def resolveDstWrite64P (c : WaveConfig) (ev : Nat) (v : BitVec 64) : Rd (List Write) :=
  let f := c.family
  if scalarPairCrossesRegion c ev then pure []
  else if f.usesLegacyFlatScratchSgprs && ev == Sel.flatScratchLo then pure (setFlatScratchW c v)
  else if ev ≤ Sel.sgprLast then
    pure (if scalarGprOutOfRange c ev 2 then [] else writeSgpr64W c ev v)
  else if ev == Sel.vccLo then pure (setVccRawW c v)
  else if Sel.ttmpFirst ≤ ev && ev < Sel.ttmpLast then writeTtmp64P (ev - Sel.ttmpFirst) v
  else if scalarSelectorIsNull f ev then pure []
  else if ev == Sel.execLo then pure (writeExecW v)
  else pure [.error .invalidInstructionEncoding]

end RjIsa.Operand
