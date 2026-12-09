-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Vector
import RjIsa.Perf.Rd

/-!
# Integer VALU glue: shared pieces (unit U-VINT)

The operand-side helpers of the shared rj-arith glue (`rj_arith_vector_exec.h`) that the integer,
compare and lane bodies of `RjIsa.Glue.VintCompare`, `RjIsa.Glue.VintVector` and
`RjIsa.Glue.VintLane` share:

* `simdCapable` (`Operand::simd_capable`);
* `vectorInput32BytesP` (`VectorInput32` with a source byte mask: a SIMD-capable operand reads
  through `read_operand(op, exec, bytes)`, which keeps only the selected bytes of each lane);
* `vectorInput64P` (`VectorInput64`): one 64-bit value per lane of the mask, 0 elsewhere;
* `bulkWritableP` (`try_bulk_write_operand` admission: a plain VGPR destination of the right
  width inside the wave's storage), which decides whether a kernel runs on the destination
  storage with `lanes & vgpr_write_mask` or on a staged copy with the caller's lanes;
* `writeLanesBytesP` / `writeLanes64P` (the staged publication of `write_vector32_result` /
  `write_vector64_result`);
* frames and output readers for the mirrors (`kernelFrame`, `outMask`, `outLaneR`, `outElem`).

Unobserved execution: the O1 recorder and the FFI host install no register observer, so the
bulk read paths of `VectorInput32/64` read the same lane values as `read_lane` on the lanes of the
mask, which are the only lanes the entry points consume.
-/

namespace RjIsa.Exec

open RjIsa.Operand RjArith

/-- A 64-bit lane value as the low/high VGPR pair of an rj-arith operand. -/
def vgprPairOf (f : Nat → BitVec 64) : Vector (Vgpr 64) 2 :=
  #v[vgprOf fun l => lo32 (f l), vgprOf fun l => hi32 (f l)]

/-- `k` all-zero VGPRs (staged destination inputs). -/
def zeroVgprs (k : Nat) : Vector (Vgpr 64) k := Vector.replicate k (vgprOf fun _ => 0)

/-- The call frame of a Wave64 entry: `flags`, the modifier word as `instruction_flags` and as
the `mode` word (entries name their control word either way), EXEC, and the operands. -/
def kernelFrame (flags mods exec : BitVec 64) (ops : List (String × Operand)) : Frame :=
  .complete flags (some mods) (some exec.toNat) (("mode", .ofWord mods) :: ops)

/-- The value of mask or word output `name`, zero-extended to 64 bits (0 if absent). -/
def outMask (m : MirrorOut) (name : String) : BitVec 64 :=
  (m.outs.findSome? fun o => match o with
    | .word w => if w.name == name then some (BitVec.ofNat 64 w.rep.toNat) else none
    | _ => none).getD 0

/-- Lane `l` of register `r` of VGPR output `name` (0 if absent). -/
def outLaneR (m : MirrorOut) (name : String) (r l : Nat) : BitVec 32 :=
  match outVgpr? m name with
  | some v => if h : r < v.layout.regs then (v.rep[r]'h).lane l else 0
  | none => 0

/-- Word `l` of element-array output `name` (0 if absent). -/
def outElem (m : MirrorOut) (name : String) (l : Nat) : BitVec 32 :=
  (m.outs.findSome? fun o => match o with
    | .elems e => if e.name == name then some (e.rep.getD l 0) else none
    | _ => none).getD 0

end RjIsa.Exec

namespace RjIsa.Glue

open RjIsa.Operand RjIsa.Exec RjArith

/-- `Operand::simd_capable`: a delegated operand asks its `StagedOperand`, which is SIMD-capable;
otherwise it reads a value and names a VGPR, an immediate, or a scalar selector
`resolve_src_scalar` resolves without an error report.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_operand_simd_inl.h:49-60 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:99-112 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:57 @ e74d2436 -/
def simdCapable (c : WaveConfig) (o : Opnd) : Bool :=
  o.delegate.isSome || (o.readsValue && ((resolvedVgprOffset o.type o.ev).isSome ||
    o.type.isImmediate || canResolveSrcScalar c.family o.ev))

/-- `VectorInput32` with a source byte mask: `vectorInput32P`, then, for a SIMD-capable operand
and a mask other than `0xF`, only the selected bytes of each lane (`read_operand` with
`byte_mask`). Other operands read whole words (`read_active_lanes`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:133-191 @ e74d2436 -/
def vectorInput32BytesP (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (bm : BitVec 4) :
    Rd ((Nat → BitVec 32) × List Write) := do
  let r ← vectorInput32P c o exec
  pure (if simdCapable c o && bm != 0xF then (fun l => r.1 l &&& byteBitMask bm, r.2) else r)

/-- The lane loop of `VectorInput64`: `read_lane64` for each lane of `ls` in `lanes`; every other
lane holds 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:304-315 @ e74d2436 -/
def readLanes64P (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) :
    List Nat → Rd ((Nat → BitVec 64) × List Write)
  | [] => pure (fun _ => 0, [])
  | l :: ls => do
    let r ← if lanes.getLsbD l then readLane64P c o l else pure (0, [])
    let rs ← readLanes64P c o lanes ls
    pure (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)

/-- `readLanes64P` with right-nested reads and an array-backed lane function (plan Phase 6,
`RjIsa.Perf`); the compiled code runs it (`readLanes64P_csimp`). -/
def _root_.RjIsa.Perf.readLanes64PFast (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (ls : List Nat) :
    Rd ((Nat → BitVec 64) × List Write) :=
  Perf.listLoopWith
    (fun l => if lanes.getLsbD l then readLane64P c o l else pure (0, []))
    (Perf.readFinish 0) ls

theorem _root_.RjIsa.Perf.readLanes64P_eq (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) :
    ∀ ls, readLanes64P c o lanes ls =
      Perf.listLoop
        (fun l => if lanes.getLsbD l then readLane64P c o l else pure (0, []))
        Perf.readComb (fun _ => 0, []) ls
  | [] => rfl
  | l :: ls => by
    rw [readLanes64P, Perf.readLanes64P_eq c o lanes ls, Perf.listLoop_cons, Perf.Rd.bind_ite]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.readLanes64P_csimp : @readLanes64P = @Perf.readLanes64PFast := by
  funext c o lanes ls
  rw [Perf.readLanes64P_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (Perf.readFinish_eq 0) ls

/-- `VectorInput64`: an empty mask reads nothing; otherwise every lane of the mask reads the
operand with `read_lane64` (the region, constant and view paths read the same values).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:230-319 @ e74d2436 -/
def vectorInput64P (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    Rd ((Nat → BitVec 64) × List Write) :=
  if exec == 0 then pure (fun _ => 0, []) else readLanes64P c o exec (List.range 64)

/-- `try_bulk_write_operand<regs>` admission: a SIMD-capable `32 * regs`-bit destination whose
indexed VGPR range lies in the wave's storage (`bulk_write_pointers`; CDNA4 has no shared
VGPRs). When it holds, the entry runs on the destination storage with `lanes &
vgpr_write_mask`; otherwise on a staged copy.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2076-2104 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2206-2220 @ e74d2436 -/
def bulkWritableP (c : WaveConfig) (o : Opnd) (regs : Nat) : Rd Bool :=
  if !(simdCapable c o && o.size == 32 * regs) then pure false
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

/-- `writeLanesMaskedAux` with right-nested reads (plan Phase 6, `RjIsa.Perf`); the compiled code
runs it (`writeLanesMaskedAux_csimp`). -/
def _root_.RjIsa.Perf.writeLanesMaskedAuxFast (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (bm : BitVec 4) (ls : List Nat) :
    Rd (List Write) :=
  Perf.listLoopWith
    (fun l => if lanes.getLsbD l then writeLaneMaskedP c o l (vals l) bm else pure [])
    (Perf.combineAcc (fun _ w ws => w ++ ws) []) ls

theorem _root_.RjIsa.Perf.writeLanesMaskedAux_eq (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (bm : BitVec 4) :
    ∀ ls, writeLanesMaskedAux c o lanes vals bm ls =
      Perf.listLoop
        (fun l => if lanes.getLsbD l then writeLaneMaskedP c o l (vals l) bm else pure [])
        (fun _ w ws => w ++ ws) [] ls
  | [] => rfl
  | l :: ls => by
    rw [writeLanesMaskedAux, Perf.writeLanesMaskedAux_eq c o lanes vals bm ls, Perf.listLoop_cons,
      Perf.Rd.bind_ite]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.writeLanesMaskedAux_csimp :
    @writeLanesMaskedAux = @Perf.writeLanesMaskedAuxFast := by
  funext c o lanes vals bm ls
  rw [Perf.writeLanesMaskedAux_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (fun _ => rfl) ls

/-- The staged publication of `write_vector32_result` with destination bytes `bm`: the bytes
`bm & operand_write_byte_mask` of every lane of `lanes` (`write_lane` for whole words).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:391-409 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1633-1646 @ e74d2436 -/
def writeLanesBytesP (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32)
    (bm : BitVec 4) : Rd (List Write) :=
  if bm == 0xF then writeLanes32P c o lanes vals
  else writeLanesMaskedAux c o lanes vals (bm &&& o.writeByteMask) (List.range 64)

/-- The lane loop of a 64-bit publication: `write_lane64` for each lane of `ls` in `lanes`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:548-555 @ e74d2436 -/
def writeLanes64Aux (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 64) :
    List Nat → Rd (List Write)
  | [] => pure []
  | l :: ls => do
    let w ← if lanes.getLsbD l then writeLane64P c o l (vals l) else pure []
    let ws ← writeLanes64Aux c o lanes vals ls
    pure (w ++ ws)

/-- `writeLanes64Aux` with right-nested reads (plan Phase 6, `RjIsa.Perf`); the compiled code runs
it (`writeLanes64Aux_csimp`). -/
def _root_.RjIsa.Perf.writeLanes64AuxFast (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 64) (ls : List Nat) :
    Rd (List Write) :=
  Perf.listLoopWith
    (fun l => if lanes.getLsbD l then writeLane64P c o l (vals l) else pure [])
    (Perf.combineAcc (fun _ w ws => w ++ ws) []) ls

theorem _root_.RjIsa.Perf.writeLanes64Aux_eq (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 64) :
    ∀ ls, writeLanes64Aux c o lanes vals ls =
      Perf.listLoop
        (fun l => if lanes.getLsbD l then writeLane64P c o l (vals l) else pure [])
        (fun _ w ws => w ++ ws) [] ls
  | [] => rfl
  | l :: ls => by
    rw [writeLanes64Aux, Perf.writeLanes64Aux_eq c o lanes vals ls, Perf.listLoop_cons,
      Perf.Rd.bind_ite]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.writeLanes64Aux_csimp :
    @writeLanes64Aux = @Perf.writeLanes64AuxFast := by
  funext c o lanes vals ls
  rw [Perf.writeLanes64Aux_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (fun _ => rfl) ls

/-- The publication of `write_vector64_result`: `write_lane64` on every lane of `lanes` (the
pair view and the direct store write the same words).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:517-558 @ e74d2436 -/
def writeLanes64P (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 64) :
    Rd (List Write) :=
  writeLanes64Aux c o lanes vals (List.range 64)

end RjIsa.Glue
