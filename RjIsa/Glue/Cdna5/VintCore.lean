-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Valu
import RjIsa.Glue.VintCore
import RjIsa.Glue.Diag

/-!
# Integer VALU glue on cdna5: shared pieces (unit p8-vint)

The destination side of the shared rj-arith glue (`rj_arith_vector_exec.h`) on a Wave32 gfx1250
wave, over the cdna5 operand layer (`RjIsa.Operand.Cdna5`) and the sources with their DPP read
delegates (`RjIsa.Exec.Cdna5.Src`):

* `bulkWritableP` (`try_bulk_write_operand` admission: a SIMD-capable VGPR destination of the
  right width inside the wave's storage, with VGPR-MSB banking), which decides whether a kernel
  runs on the destination storage with `lanes & vgpr_write_mask` or on a staged copy with the
  caller's lanes;
* `writeLanesBytesP` / `writeLanes64P` (the publication of `write_vector32_result` /
  `write_vector64_result`);
* `vector32ResultP` / `vector64ResultP` (`write_vector32_result` / `write_vector64_result`);
* `lane64Ub` / `vin64Ub` / `withSourceUb`, the diagnostics of the 64-bit sources (VINT and VFP).

Unobserved execution: the O1 recorder installs no register observer, so the bulk read paths of
`VectorInput32/64` read the same lane values as `read_lane` on the lanes of the mask, which are
the only lanes the entry points consume.
-/

namespace RjIsa.Glue.Cdna5

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP ownsVgpr byteBitMask)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5 RjArith

/-- `try_bulk_write_operand<regs>` admission on cdna5: a SIMD-capable `32 * regs`-bit
destination whose banked VGPR range lies in the wave's storage (`bulk_write_pointers`; no shared
VGPRs, no observer). When it holds, the entry runs on the destination storage with `lanes &
vgpr_write_mask`; otherwise on a staged copy.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2076-2104 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2206-2220 @ e74d2436 -/
def bulkWritableP (c : WaveConfig) (o : Opnd) (regs : Nat) : Rd Bool :=
  if !(srcSimdCapable c ⟨o, none⟩ && o.size == 32 * regs) then pure false
  else do
    let base ← simdVgprBaseP c o true
    pure (match base with
      | some b => ownsVgpr c b regs
      | none => false)

/-- The masked lane loop of a partial-byte publication (`write_operand` with `byte_mask`,
`store_native`): the selected bytes of each lane of `lanes`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:251-263 @ e74d2436 -/
def writeLanesMaskedAux (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32)
    (bm : BitVec 4) : List Nat → Rd (List Write)
  | [] => pure []
  | l :: ls => do
    let w ← if lanes.getLsbD l then writeLaneMaskedP c o l (vals l) bm else pure []
    let ws ← writeLanesMaskedAux c o lanes vals bm ls
    pure (w ++ ws)

/-- The publication of `write_vector32_result` with destination bytes `bm`: `write_lane` on every
lane of `lanes` for whole words; otherwise the bytes `bm & operand_write_byte_mask` of a
SIMD-capable destination (`write_operand`), or `write_lane` of a packed 16-bit half.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:391-409 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1633-1646 @ e74d2436 -/
def writeLanesBytesP (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32)
    (bm : BitVec 4) : Rd (List Write) :=
  if bm == 0xF || !srcSimdCapable c ⟨o, none⟩ then writeLanes32P c o lanes vals
  else writeLanesMaskedAux c o lanes vals (bm &&& o.writeByteMask) (List.range c.lanes)

/-- The lane loop of a 64-bit publication: `write_lane64` for each lane of `ls` in `lanes`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:548-555 @ e74d2436 -/
def writeLanes64Aux (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 64) :
    List Nat → Rd (List Write)
  | [] => pure []
  | l :: ls => do
    let w ← if lanes.getLsbD l then writeLane64P c o l (vals l) else pure []
    let ws ← writeLanes64Aux c o lanes vals ls
    pure (w ++ ws)

/-- The publication of `write_vector64_result`: `write_lane64` on every lane of `lanes` (the
pair view and the direct store write the same words).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:517-558 @ e74d2436 -/
def writeLanes64P (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 64) :
    Rd (List Write) :=
  writeLanes64Aux c o lanes vals (List.range c.lanes)

/-- `write_vector32_result` on a Wave32 entry: nothing after a failed source read (`rs`); the entry
runs on the destination storage with `lanes & vgpr_write_mask` when the direct path admits the
destination (`allowDirect`, whole words or `preserve`, `bulkWritableP`), otherwise on zeros (on
the old selected bytes with `preserve`) with `lanes`; only a `preserve` entry reads `d`, so the
direct path passes it the old words; helpers whose callback ignores its mask
pass their own (`fixed`); an error code reports `UnsupportedOperandValue`; otherwise the entry's
`d` is written on `lanes`, narrowed by the VGPR write mask. The result carries the entry's
outputs when the publication did not fail.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:364-410 @ e74d2436 -/
def vector32ResultP (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (lanes : BitVec 64) (rs : List Write) (ops : List (String × RjArith.Operand))
    (allowDirect : Bool) (bm : BitVec 4) (fixed : Option (BitVec 64))
    (preserve : Bool := false) : BodyM (List Write × Option MirrorOut) := do
  if failed rs then return (rs, none)
  let direct ← liftRd (if allowDirect && (bm == 0xF || preserve) then bulkWritableP c dst 1
    else pure false)
  let wm ← liftRd (vgprWriteMaskP c)
  let exec := fixed.getD (if direct then lanes &&& wm else lanes)
  let (old, _) ← liftRd (if !preserve then pure (zeroLanes, [])
    else srcInput32BytesP c { o := dst } lanes (if direct then 0xF else bm))
  let out? ← callMirror name m (frame32 flags mods exec (("d", lanes32 old) :: ops))
  match out? with
  | none => return (rs ++ [.error .unsupportedOperandValue], none)
  | some out =>
    let ws ← liftRd (if direct then writeLanes32P c dst lanes (outLane out "d")
      else writeLanesBytesP c dst lanes (outLane out "d") bm)
    return (rs ++ ws, if failed ws then none else some out)

/-- `write_vector64_result` on a Wave32 entry: as `vector32ResultP` for a VGPR-pair destination
(`d` two registers), published with `write_lane64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:517-558 @ e74d2436 -/
def vector64ResultP (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (lanes : BitVec 64) (rs : List Write) (ops : List (String × RjArith.Operand))
    (allowDirect : Bool) (fixed : Option (BitVec 64)) :
    BodyM (List Write × Option MirrorOut) := do
  if failed rs then return (rs, none)
  let direct ← liftRd (if allowDirect then bulkWritableP c dst 2 else pure false)
  let wm ← liftRd (vgprWriteMaskP c)
  let exec := fixed.getD (if direct then lanes &&& wm else lanes)
  let out? ← callMirror name m (frame32 flags mods exec (("d", zeros32 2) :: ops))
  match out? with
  | none => return (rs ++ [.error .unsupportedOperandValue], none)
  | some out =>
    let ws ← liftRd (writeLanes64P c dst lanes
      (fun l => pack (outLaneR out "d" 1 l) (outLaneR out "d" 0 l)))
    return (rs ++ ws, if failed ws then none else some out)

/-! ## 64-bit source diagnostics

`VectorInput64` and the 64-bit compare inputs read a source with `read_lane64`. A source whose
64-bit scalar selector crosses a register region (`scalarPairCrossesRegion`: s105, VCC_HI,
TTMP15, EXEC_HI, SRC_FLAT_SCRATCH_BASE_HI) reports "64-bit scalar source crosses a register
region" and reads 0. A crossing selector resolves, so the source is SIMD-capable and
`read_operand64` reads it once: one report per source and instruction. The bodies add these
reports in front of their events (`Glue.Diag.withEvents`, `Glue.Diag.addEvents`). -/

/-- The diagnostics of one `read_lane64` of a source: an unstaged operand that reads a value and
resolves its selector as a scalar pair (no VGPR offset, widening, 64-bit literal or immediate)
reports a crossing pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:302-329 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def lane64Ub (c : WaveConfig) (s : Src) : List Event :=
  if s.staged.isNone && s.o.readsValue && (staticVgprOffset s.o.type s.o.ev).isNone &&
      s.o.widening.isNone && s.o.lit64.isNone && !s.o.type.isImmediate &&
      RjIsa.Operand.scalarPairCrossesRegion c s.o.ev
  then Glue.Diag.ub Glue.Diag.srcCross else []

/-- The diagnostics of `VectorInput64` on the sources `srcs` and the lanes of `mask`, in source
order: none for an empty mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:230-319 @ e74d2436 -/
def vin64Ub (c : WaveConfig) (srcs : List Src) (mask : BitVec 64) : List Event :=
  if mask == 0 then [] else srcs.flatMap (lane64Ub c)

/-- `Glue.Diag.withEvents pre` when a source of `ss` has a crossing 64-bit scalar selector, else
`b` itself: `pre` reports only for such a source, so an instruction without one runs `b`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def withSourceUb (c : WaveConfig) (ss : List Src) (pre : Rd (List Event)) (b : Body) : Body :=
  bif ss.any (fun s => RjIsa.Operand.scalarPairCrossesRegion c s.o.ev) then
    Glue.Diag.withEvents pre (fun _ => pure []) b
  else b

end RjIsa.Glue.Cdna5
