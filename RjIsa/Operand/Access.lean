-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Scalar
import RjIsa.Perf.Rd

/-!
# Operand reads and writes

The operand accessors an instruction body calls, as rocjitsu composes them for a cdna4 operand:
`RegisterAccess::read_scalar` / `read_scalar64` / `read_lane` / `read_lane64` and the matching
writes check the operand's VGPR base (after M0 GPR indexing) against the wave's storage and the
VALU allocation, then call the cdna4 operand backend (`operand_exec.cpp`), which resolves VGPR
selectors, immediates and literals, and hands scalar selectors to `RjIsa.Operand.Scalar`.

Each accessor is a read program (`…P`) returning the value with the writes it performs; the
full-state functions (`readScalar32`, `readLane32`, `writeLane32`, …) run it on a `WaveState` and
apply the writes. VGPR indices are wave-relative (`vgpr_alloc().base` is 0).

Generated cdna4 bodies pass concrete `cdna4::Operand`s, so the statically typed overloads of
`read_scalar`, `read_lane`, `write_scalar` and `write_lane` apply (`kStaticRegisterAccess`); the
64-bit accessors have only the generic overload. A delegated operand (`Opnd.delegate`, bound by a
DPP/SDWA modifier path) has no VGPR base for reads, and the backend's 32-bit, lane and 64-bit lane
reads return its staged values (`StagedOperand::read_scalar`, `read_lane`, `read_lane64`); writes
ignore delegates.
-/

namespace RjIsa.Operand

open WaveState

/-! ## VGPR selectors -/

/-- `vgpr_index`: the unified VGPR (AccVGPR `n` is 256 + n) of a VGPR-only operand type. Other
types subtract 256 in `uint32_t` (decode rejects their selectors below 256).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:34-67 @ e74d2436 -/
def vgprIndex (t : OprType) (ev : Nat) : Nat :=
  match t with
  | .vgpr | .vgprOrAccvgpr => if 512 ≤ ev then 256 + (ev - 512) else ev
  | .accvgpr => if 512 ≤ ev then 256 + (ev - 512) else 256 + ev
  | .srcAccvgpr => if 768 ≤ ev then 256 + (ev - 768) else if 256 ≤ ev then ev else 256 + ev
  | .srcVgprOrAccvgpr => if 768 ≤ ev then 256 + (ev - 768) else if 256 ≤ ev then ev - 256 else ev
  | _ => (BitVec.ofNat 32 ev - 256#32).toNat

/-- `Isa::resolved_vgpr_offset` (cdna4): the unified VGPR an encoding value names before GPR
indexing, or none for immediates and scalar selectors.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:80-97 @ e74d2436 -/
def resolvedVgprOffset (t : OprType) (ev : Nat) : Option Nat :=
  if t.isVgprOnly then some (vgprIndex t ev)
  else if t.isImmediate then none
  else if 256 ≤ ev && ev ≤ 511 then some (ev - 256)
  else if t == .srcVgprOrAccvgprOrConst && 768 ≤ ev && ev ≤ 1023 then some (256 + (ev - 768))
  else none

/-- The construction-time `is_vgpr()` flag: the type admits VGPRs, and the operand has a field
(fieldless operands get `is_vgpr = false` from their capability triple).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:252 @ e74d2436 -/
def Opnd.isVgpr (o : Opnd) : Bool := !o.fieldless && o.type.isVgprType

/-- `read_immediate64`: `OPR_SIMM32` zero-extends, other immediates sign-extend.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:69-74 @ e74d2436 -/
def readImmediate64 (t : OprType) (ev : Nat) : BitVec 64 :=
  if t == .simm32 then (BitVec.ofNat 32 ev).setWidth 64 else (BitVec.ofNat 32 ev).signExtend 64

/-- `simd_vgpr_base` (reads, role as decoded) and `simd_vgpr_base_mut` (writes, role `None` taken
as `Dst`): the operand's indexed VGPR, none for non-reading or non-VGPR operands. A read of a
delegated operand asks the delegate, a `StagedOperand`, which has no VGPR base.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_operand_simd_inl.h:26-45 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:570-579 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:323-337 @ e74d2436 -/
def simdVgprBaseP (c : WaveConfig) (o : Opnd) (write : Bool) : Rd (Option Nat) :=
  if !write && o.delegate.isSome then pure none
  else if !o.readsValue then pure none
  else match resolvedVgprOffset o.type o.ev with
    | none => pure none
    | some off => some <$> applyGprIdxP c off (if write then o.writeRole else o.role)

/-! ## Storage checks -/

/-- `owns_vgpr_range` for the wave's own block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1268-1273 @ e74d2436 -/
def ownsVgpr (c : WaveConfig) (reg words : Nat) : Bool :=
  c.numVgprs != 0 && (RegAllocation.mk 0 c.vgprBlock).contains reg words

/-- `ownsVgpr` without building the `RegAllocation` record (one allocation per lane access). The
compiled code runs it (`ownsVgpr_csimp`). -/
def ownsVgprF (c : WaveConfig) (reg words : Nat) : Bool :=
  c.numVgprs != 0 &&
    (words != 0 && decide (reg < c.vgprBlock) && decide (words ≤ c.vgprBlock - reg))

@[csimp] theorem ownsVgpr_csimp : @ownsVgpr = @ownsVgprF := by
  funext c reg words
  simp [ownsVgpr, ownsVgprF, RegAllocation.contains]

/-- `valid_operand_vgpr_range`: the allocation on RDNA1/2, the storage block elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1277-1283 @ e74d2436 -/
def validOperandVgprRange (c : WaveConfig) (reg words : Nat) : Bool :=
  if c.family == .rdna1 || c.family == .rdna2 then (RegAllocation.mk 0 c.numVgprs).contains reg words
  else ownsVgpr c reg words

/-- `read_unowned_word`: 0, or on RDNA1/2 the wave's v0 for a register outside the allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2130-2145 @ e74d2436 -/
def readUnownedWordP (c : WaveConfig) (reg lane : Nat) : Rd (BitVec 32) :=
  if (c.family == .rdna1 || c.family == .rdna2) && c.numVgprs != 0 then
    let src := if (RegAllocation.mk 0 c.numVgprs).contains reg 1 then reg else 0
    if ownsVgpr c src 1 then getCell (.vgpr src lane) else pure 0
  else pure 0

/-- `remapped_valu_source`: on CDNA1/3/4 (and RDNA3.5) a VALU operand (role set) whose tuple is
outside both its ordinary bank and its class's bank reads the bank base for every word outside the
bank. Depends only on the configuration and the operand.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2173-2204 @ e74d2436 -/
def remappedValuSource (c : WaveConfig) (o : Opnd) (reg words : Nat) : Option (Nat × Nat) :=
  let f := c.family
  if !(f == .cdna1 || f == .cdna3 || f == .cdna4 || f == .rdna3_5) || o.role == .none ||
      c.numVgprs == 0 then none
  else if (c.vgprBank false).contains reg words then none
  else match o.toRegisterRef with
    | some r =>
      if r.cls == .vgpr || r.cls == .accVgpr then
        let bank := c.vgprBank (r.cls == .accVgpr)
        if bank.contains reg words then none
        else if f == .rdna3_5 then
          let first := bank.base +
            (if o.vopdSource then (BitVec.ofNat 32 reg - BitVec.ofNat 32 bank.base).toNat % 4 else 0)
          some (first, first + 1)
        else
          some (if bank.contains reg 1 then reg else bank.base,
                if bank.contains (reg + 1) 1 then reg + 1 else bank.base)
      else none
    | none => none

/-- `RegisterAccess::read_vgpr`: one lane, 0 outside the wave's block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1940-1943 @ e74d2436 -/
def readVgprP (c : WaveConfig) (reg lane : Nat) : Rd (BitVec 32) :=
  if ownsVgpr c reg 1 then getCell (.vgpr reg lane) else pure 0

/-- `RegisterAccess::read_vgpr64`: two registers, 0 unless both are in the block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1945-1948 @ e74d2436 -/
def readVgpr64P (c : WaveConfig) (reg lane : Nat) : Rd (BitVec 64) :=
  if ownsVgpr c reg 2 then do
    let lo ← getCell (.vgpr reg lane)
    let hi ← getCell (.vgpr (reg + 1) lane)
    pure (pack hi lo)
  else pure 0

/-- `RegisterAccess::write_vgpr`: the lane is narrowed by `vgpr_write_mask()`; nothing outside the
block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1950-1953 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2011-2033 @ e74d2436 -/
def writeVgprP (c : WaveConfig) (reg lane : Nat) (v : BitVec 32) : Rd (List Write) := do
  let wm ← vgprWriteMaskP c
  pure (if wm.getLsbD lane && ownsVgpr c reg 1 then [.word (.vgpr reg lane) v] else [])

/-- `RegisterAccess::write_vgpr64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1955-1957 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:899-903 @ e74d2436 -/
def writeVgpr64P (c : WaveConfig) (reg lane : Nat) (v : BitVec 64) : Rd (List Write) := do
  let wm ← vgprWriteMaskP c
  pure (if wm.getLsbD lane && ownsVgpr c reg 2
    then [.word (.vgpr reg lane) (lo32 v), .word (.vgpr (reg + 1) lane) (hi32 v)] else [])

/-! ## Operand backend (`operand_exec.cpp`) -/

/-- Lane `lane` of a delegate's staged values (0 past the staged lanes).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:78-92 @ e74d2436 -/
def stagedLane (d : Array (BitVec 64)) (lane : Nat) : BitVec 64 := d.getD lane 0

/-- `Operand::read_scalar_exec`: a delegated operand reads its staged lane 0
(`StagedOperand::read_scalar`); inert operands read 0, immediates their value, everything else
(VGPR-typed operands included) resolves its encoding value as a scalar selector.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:170-188 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:89 @ e74d2436 -/
def readScalarExecP (c : WaveConfig) (o : Opnd) : Rd (BitVec 32 × List Write) :=
  if let some d := o.delegate then pure (lo32 (stagedLane d 0), [])
  else if !o.readsValue then pure (0, [])
  else if o.type.isImmediate then pure (BitVec.ofNat 32 o.ev, [])
  else resolveSrcScalarP c o.ev

/-- `Operand::read_lane_exec` (a delegated operand reads its staged lane,
`StagedOperand::read_lane`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:190-213 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:78-80 @ e74d2436 -/
def readLaneExecP (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 32 × List Write) :=
  if let some d := o.delegate then pure (lo32 (stagedLane d lane), [])
  else if !o.readsValue then pure (0, [])
  else match resolvedVgprOffset o.type o.ev with
    | some off => noW do
      let voff ← applyGprIdxP c off o.role
      readVgprP c voff lane
    | none =>
      if o.type.isImmediate then pure (BitVec.ofNat 32 o.ev, [])
      else if o.size == 16 then resolveSrcScalar16P c o.ev o.laneFloat
      else resolveSrcScalarP c o.ev

/-- `Operand::read_lane64_exec` (a delegated operand reads its staged lane,
`StagedOperand::read_lane64`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:244-271 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:82-87 @ e74d2436 -/
def readLane64ExecP (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 64 × List Write) :=
  if let some d := o.delegate then pure (stagedLane d lane, [])
  else if !o.readsValue then pure (0, [])
  else match resolvedVgprOffset o.type o.ev with
    | some off => noW do
      let voff ← applyGprIdxP c off o.role
      readVgpr64P c voff lane
    | none =>
      match o.widening with
      | some w => pure (w.widen (BitVec.ofNat 32 o.ev), [])
      | none =>
        if o.type.isImmediate then pure (readImmediate64 o.type o.ev, [])
        else resolveSrcScalar64P c o.ev

/-- `Operand::read_scalar64_exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:292-310 @ e74d2436 -/
def readScalar64ExecP (c : WaveConfig) (o : Opnd) : Rd (BitVec 64 × List Write) :=
  if !o.readsValue then pure (0, [])
  else match o.widening with
    | some w => pure (w.widen (BitVec.ofNat 32 o.ev), [])
    | none =>
      if o.type.isImmediate then pure (readImmediate64 o.type o.ev, [])
      else resolveSrcScalar64P c o.ev

/-- `Operand::write_scalar_exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:215-224 @ e74d2436 -/
def writeScalarExecP (c : WaveConfig) (o : Opnd) (v : BitVec 32) : Rd (List Write) :=
  if !o.writable then pure [] else resolveDstWriteP c o.ev v

/-- `Operand::write_scalar64_exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:312-321 @ e74d2436 -/
def writeScalar64ExecP (c : WaveConfig) (o : Opnd) (v : BitVec 64) : Rd (List Write) :=
  if !o.writable then pure [] else resolveDstWrite64P c o.ev v

/-- `Operand::write_lane_exec`: VGPR destinations only; anything else reports
`UnsupportedOperandValue`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:226-242 @ e74d2436 -/
def writeLaneExecP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) : Rd (List Write) :=
  if !o.writable then pure []
  else match resolvedVgprOffset o.type o.ev with
    | some off => do
      let voff ← applyGprIdxP c off o.writeRole
      writeVgprP c voff lane v
    | none => pure [.error .unsupportedOperandValue]

/-- `Operand::write_lane64_exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:273-290 @ e74d2436 -/
def writeLane64ExecP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 64) : Rd (List Write) :=
  if !o.writable then pure []
  else match resolvedVgprOffset o.type o.ev with
    | some off => do
      let voff ← applyGprIdxP c off o.writeRole
      writeVgpr64P c voff lane v
    | none => pure [.error .unsupportedOperandValue]

/-! ## `RegisterAccess` operand accessors -/

/-- `RegisterAccess::read_scalar` (typed overload): a VGPR-capable operand whose indexed register
is remapped reads lane 0 of the remapped register, and one outside the wave's storage reads 0;
otherwise the backend reads it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1235-1254 @ e74d2436 -/
def readScalar32P (c : WaveConfig) (o : Opnd) : Rd (BitVec 32 × List Write) :=
  if o.isVgpr then do
    let base ← simdVgprBaseP c o false
    match base with
    | some b =>
      match remappedValuSource c o b 1 with
      | some (lo, _) => noW (readVgprP c lo 0)
      | none =>
        if !validOperandVgprRange c b 1 then noW (readUnownedWordP c b 0)
        else readScalarExecP c o
    | none => readScalarExecP c o
  else readScalarExecP c o

/-- `RegisterAccess::read_scalar64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1255-1266 @ e74d2436 -/
def readScalar64P (c : WaveConfig) (o : Opnd) : Rd (BitVec 64 × List Write) := do
  let base ← simdVgprBaseP c o false
  match base with
  | some b =>
    match remappedValuSource c o b 2 with
    | some (lo, hi) => noW do
      let l ← readVgprP c lo 0
      let h ← readVgprP c hi 0
      pure (pack h l)
    | none =>
      if !validOperandVgprRange c b 2 then noW do
        let l ← readUnownedWordP c b 0
        let h ← readUnownedWordP c (b + 1) 0
        pure (pack h l)
      else readScalar64ExecP c o
  | none => readScalar64ExecP c o

/-- `RegisterAccess::read_lane` (both overloads agree).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1267-1293 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2159-2167 @ e74d2436 -/
def readLane32P (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 32 × List Write) := do
  let base ← simdVgprBaseP c o false
  match base with
  | some b =>
    match remappedValuSource c o b 1 with
    | some (lo, _) => noW (readVgprP c lo lane)
    | none =>
      if !validOperandVgprRange c b 1 then noW (readUnownedWordP c b lane)
      else readLaneExecP c o lane
  | none => readLaneExecP c o lane

/-- `RegisterAccess::read_lane64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1329-1341 @ e74d2436 -/
def readLane64P (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 64 × List Write) := do
  let base ← simdVgprBaseP c o false
  match base with
  | some b =>
    match remappedValuSource c o b 2 with
    | some (lo, hi) => noW do
      let l ← readVgprP c lo lane
      let h ← readVgprP c hi lane
      pure (pack h l)
    | none =>
      if !validOperandVgprRange c b 2 then noW do
        let l ← readUnownedWordP c b lane
        let h ← readUnownedWordP c (b + 1) lane
        pure (pack h l)
      else readLane64ExecP c o lane
  | none => readLane64ExecP c o lane

/-- `RegisterAccess::write_scalar` (typed overload): a VGPR-capable operand outside the wave's
storage is dropped; otherwise the backend writes it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1385-1399 @ e74d2436 -/
def writeScalar32P (c : WaveConfig) (o : Opnd) (v : BitVec 32) : Rd (List Write) :=
  if o.isVgpr then do
    let base ← simdVgprBaseP c o true
    match base with
    | some b => if !validOperandVgprRange c b 1 then pure [] else writeScalarExecP c o v
    | none => writeScalarExecP c o v
  else writeScalarExecP c o v

/-- `RegisterAccess::write_scalar64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1400-1407 @ e74d2436 -/
def writeScalar64P (c : WaveConfig) (o : Opnd) (v : BitVec 64) : Rd (List Write) := do
  let base ← simdVgprBaseP c o true
  match base with
  | some b => if !validOperandVgprRange c b 2 then pure [] else writeScalar64ExecP c o v
  | none => writeScalar64ExecP c o v

/-- `byte_bit_mask`: the bits of the selected bytes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:140-148 @ e74d2436 -/
def byteBitMask (bm : BitVec 4) : BitVec 32 :=
  (List.range 4).foldl (fun acc i => if bm.getLsbD i then acc ||| (0xFF#32 <<< (8 * i)) else acc) 0

/-- `RegisterAccess::write_lane_masked`: an SDWA destination keeping its unselected bytes. No
writable check; a non-VGPR operand (which SDWA admission excludes) writes nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1469-1485 @ e74d2436 -/
def writeLaneMaskedP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) (bm : BitVec 4) :
    Rd (List Write) := do
  let base ← simdVgprBaseP c o true
  match base with
  | none => pure []
  | some b =>
    if !validOperandVgprRange c b 1 then pure []
    else do
      let wm ← vgprWriteMaskP c
      pure (if wm.getLsbD lane then [.bits (.vgpr b lane) (byteBitMask bm) v] else [])

/-- `RegisterAccess::write_lane` (typed overload): byte-window destinations go to
`write_lane_masked`; a VGPR destination outside the storage or outside `vgpr_write_mask()` is
dropped; otherwise the backend writes it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1425-1442 @ e74d2436 -/
def writeLane32P (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) : Rd (List Write) :=
  let bm := o.writeByteMask
  if bm != 0xF then writeLaneMaskedP c o lane v bm
  else do
    let base ← simdVgprBaseP c o true
    match base with
    | some b =>
      if !validOperandVgprRange c b 1 then pure []
      else do
        let wm ← vgprWriteMaskP c
        if !wm.getLsbD lane then pure [] else writeLaneExecP c o lane v
    | none => writeLaneExecP c o lane v

/-- `RegisterAccess::write_lane64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1487-1497 @ e74d2436 -/
def writeLane64P (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 64) : Rd (List Write) := do
  let base ← simdVgprBaseP c o true
  match base with
  | some b =>
    if !validOperandVgprRange c b 2 then pure []
    else do
      let wm ← vgprWriteMaskP c
      if !wm.getLsbD lane then pure [] else writeLane64ExecP c o lane v
  | none => writeLane64ExecP c o lane v

/-- The per-lane loop a VALU body runs over its lane mask (normally EXEC): `write_lane` for each
lane whose bit is set, in lane order. -/
def writeLanesAux (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    List Nat → Rd (List Write)
  | [] => pure []
  | l :: ls => do
    let w ← if lanes.getLsbD l then writeLane32P c o l (vals l) else pure []
    let ws ← writeLanesAux c o lanes vals ls
    pure (w ++ ws)

/-- `writeLanesAux` with right-nested reads (plan Phase 6, `RjIsa.Perf`); the compiled code runs it
(`writeLanesAux_csimp`). -/
def _root_.RjIsa.Perf.writeLanesAuxFast (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (ls : List Nat) :
    Rd (List Write) :=
  Perf.listLoopWith
    (fun l => if lanes.getLsbD l then writeLane32P c o l (vals l) else pure [])
    (Perf.combineAcc (fun _ w ws => w ++ ws) []) ls

theorem _root_.RjIsa.Perf.writeLanesAux_eq (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) :
    ∀ ls, writeLanesAux c o lanes vals ls =
      Perf.listLoop
        (fun l => if lanes.getLsbD l then writeLane32P c o l (vals l) else pure [])
        (fun _ w ws => w ++ ws) [] ls
  | [] => rfl
  | l :: ls => by
    rw [writeLanesAux, Perf.writeLanesAux_eq c o lanes vals ls, Perf.listLoop_cons,
      Perf.Rd.bind_ite]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.writeLanesAux_csimp :
    @writeLanesAux = @Perf.writeLanesAuxFast := by
  funext c o lanes vals ls
  rw [Perf.writeLanesAux_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (fun _ => rfl) ls

/-- Write lane `l` of `o` with `vals l` for every lane `l < 64` in `lanes`. -/
def writeLanes32P (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    Rd (List Write) :=
  writeLanesAux c o lanes vals (List.range 64)

/-- An explicit lane-mask destination (`write_explicit_lane_mask`): wave32 writes one SGPR,
wave64 a pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:90-97,112-115 @ e74d2436 -/
def writeWaveMaskScalarP (c : WaveConfig) (o : Opnd) (mask : BitVec 64) : Rd (List Write) :=
  match c.waveSize with
  | .w32 => writeScalar32P c o (lo32 mask)
  | .w64 => writeScalar64P c o mask

/-- `read_wave_mask_scalar`: wave32 reads one SGPR, wave64 a pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:117-122 @ e74d2436 -/
def readWaveMaskScalarP (c : WaveConfig) (o : Opnd) : Rd (BitVec 64 × List Write) :=
  match c.waveSize with
  | .w32 => (fun r => (r.1.setWidth 64, r.2)) <$> readScalar32P c o
  | .w64 => readScalar64P c o

/-! ## Full-state accessors -/

section Full

variable {c : WaveConfig}

/-- Run a read on a full state: its value and the state after its writes. -/
def runRead {α : Type} (s : WaveState c) (p : Rd (α × List Write)) : α × WaveState c :=
  let r := p.run (readLoc s)
  (r.1, applyWrites s r.2)

/-- `RegisterAccess(wf).read_scalar(op)`. -/
def readScalar32 (s : WaveState c) (o : Opnd) : BitVec 32 × WaveState c :=
  runRead s (readScalar32P c o)

/-- `RegisterAccess(wf).read_scalar64(op)`. -/
def readScalar64 (s : WaveState c) (o : Opnd) : BitVec 64 × WaveState c :=
  runRead s (readScalar64P c o)

/-- `RegisterAccess(wf).read_lane(op, lane)`. -/
def readLane32 (s : WaveState c) (o : Opnd) (lane : Nat) : BitVec 32 × WaveState c :=
  runRead s (readLane32P c o lane)

/-- `RegisterAccess(wf).read_lane64(op, lane)`. -/
def readLane64 (s : WaveState c) (o : Opnd) (lane : Nat) : BitVec 64 × WaveState c :=
  runRead s (readLane64P c o lane)

/-- `RegisterAccess(wf).write_scalar(op, v)`. -/
def writeScalar32 (s : WaveState c) (o : Opnd) (v : BitVec 32) : WaveState c :=
  exec (writeScalar32P c o v) s

/-- `RegisterAccess(wf).write_scalar64(op, v)`. -/
def writeScalar64 (s : WaveState c) (o : Opnd) (v : BitVec 64) : WaveState c :=
  exec (writeScalar64P c o v) s

/-- `RegisterAccess(wf).write_lane(op, lane, v)`. -/
def writeLane32 (s : WaveState c) (o : Opnd) (lane : Nat) (v : BitVec 32) : WaveState c :=
  exec (writeLane32P c o lane v) s

/-- `RegisterAccess(wf).write_lane64(op, lane, v)`. -/
def writeLane64 (s : WaveState c) (o : Opnd) (lane : Nat) (v : BitVec 64) : WaveState c :=
  exec (writeLane64P c o lane v) s

/-- `write_lane` over the lanes of `lanes`. -/
def writeLanes32 (s : WaveState c) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    WaveState c :=
  exec (writeLanes32P c o lanes vals) s

end Full

end RjIsa.Operand
