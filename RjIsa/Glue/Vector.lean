-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Mirror
import RjArith.Core.Flags
import RjIsa.Perf.Rd
import RjIsa.Perf.Fp32Mirror

/-!
# VALU arithmetic glue

Ports of the shared rj-arith glue the pilot VALU bodies call (`rj_arith_vector_exec.h`,
`rj_arith_float_exec.h`), at the granularity of the operand layer:

* `vectorInput32P` (`VectorInput32`): one source for the lanes of a mask, read lane by lane with
  `read_lane`; lanes outside the mask hold 0, and an empty mask reads nothing. The C++ class also
  has bulk and uniform fast paths; they read the same values (the lane-wise accessors are the
  specification, `docs/operands.md`).
* `executeUnary32` / `executeMove32` (`execute_unary32`, `execute_move32` without SDWA).
* `executeFloatBinary32` (`execute_float_binary32_with_writer` with the
  `execute_float_binary32` writer).

Both write their result through `write_vector32_result`: nothing after a failed source read, an
error report when the arithmetic call fails, otherwise `write_lane` for every lane of the
publication mask. The direct bulk store and the observed region store of the C++ helper write the
same lanes (`write_lane` narrows by the VGPR write mask itself).

The arithmetic destination input is all zeros: the bulk path passes the destination storage, but
the entries these bodies call compute written lanes from the sources only, and only written lanes
are published.
-/

namespace RjIsa.Glue

open RjIsa.Operand RjIsa.Exec RjArith

/-- `float32_flags`: the guest FP32 rounding mode, the RDNA3 DX10 clamp switch, the FP32 denormal
controls and IEEE mode from MODE, ORed into the arithmetic flags.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:139-155 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:658-659,669,683-684,711-713 @ e74d2436 -/
def float32Flags (mode : BitVec 32) (flags : BitVec 64) (rdna3 : Bool) : BitVec 64 :=
  let flags := flags ||| ((mode &&& 3).setWidth 64 <<< 24)
  let flags := if rdna3 && !mode.getLsbD 8 then flags ||| fpDx10ClampOff else flags
  let flags := if !mode.getLsbD 4 then flags ||| fpFlushInputDenormals else flags
  let flags := if !mode.getLsbD 5 then flags ||| fpFlushOutputDenormals else flags
  if mode.getLsbD 9 then flags ||| fpIeeeMode else flags

/-- The lane loop of `VectorInput32`: `read_lane` for each lane of `ls` in `lanes`; the value
function maps every other lane to 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:178-189 @ e74d2436 -/
def readLanesP (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) :
    List Nat → Rd ((Nat → BitVec 32) × List Write)
  | [] => pure (fun _ => 0, [])
  | l :: ls => do
    let r ← if lanes.getLsbD l then readLane32P c o l else pure (0, [])
    let rs ← readLanesP c o lanes ls
    pure (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)

/-- `readLanesP` with right-nested reads and an array-backed lane function (plan Phase 6,
`RjIsa.Perf`); the compiled code runs it (`readLanesP_csimp`). -/
def _root_.RjIsa.Perf.readLanesPFast (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (ls : List Nat) :
    Rd ((Nat → BitVec 32) × List Write) :=
  Perf.listLoopWith
    (fun l => if lanes.getLsbD l then readLane32P c o l else pure (0, []))
    (Perf.readFinish 0) ls

theorem _root_.RjIsa.Perf.readLanesP_eq (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) :
    ∀ ls, readLanesP c o lanes ls =
      Perf.listLoop
        (fun l => if lanes.getLsbD l then readLane32P c o l else pure (0, []))
        Perf.readComb (fun _ => 0, []) ls
  | [] => rfl
  | l :: ls => by
    rw [readLanesP, Perf.readLanesP_eq c o lanes ls, Perf.listLoop_cons, Perf.Rd.bind_ite]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.readLanesP_csimp : @readLanesP = @Perf.readLanesPFast := by
  funext c o lanes ls
  rw [Perf.readLanesP_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (Perf.readFinish_eq 0) ls

/-- `VectorInput32`: an empty mask reads nothing (all lanes 0); otherwise every lane of the mask
reads the operand with `read_lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:131-191 @ e74d2436 -/
def vectorInput32P (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    Rd ((Nat → BitVec 32) × List Write) :=
  if exec == 0 then pure (fun _ => 0, []) else readLanesP c o exec (List.range 64)

/-- `execute_unary32` with a Wave64 entry: an empty EXEC does nothing; the source is read on the
EXEC lanes; `write_vector32_result` publishes the entry's `d` on the EXEC lanes after a
successful call.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1032-1050 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:364-410 @ e74d2436 -/
def executeUnary32 (c : WaveConfig) (name : String) (mirror : Mirror) (flags modifiers : BitVec 64)
    (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, wa) ← liftRd (vectorInput32P c src exec)
  if failed wa then return { writes := wa }
  let out? ← callMirror name mirror
    (.complete flags (some modifiers) (some exec.toNat)
      [("d", .ofVgpr (vgprOf fun _ => 0)), ("a", .ofVgpr (vgprOf a))])
  match out? with
  | none => return { writes := wa ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeLanes32P c dst exec (outLane out "d"))
    return { writes := wa ++ ws, allow := allowOf out "d" ws }

/-- `execute_move32`: the SDWA branch (`src0 == SRC_SDWA`, byte placement) is a model gap; any
other source runs `execute_unary32` with `rj_arith_v_mov_b32_w64`, the CU flags and no
modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1084-1121 @ e74d2436 -/
def executeMove32 (c : WaveConfig) (sdwa : Bool) (dst src : Opnd) : Body :=
  if sdwa then gap "execute_move32: SDWA destination placement is not modeled"
  else executeUnary32 c "rj_arith_v_mov_b32_w64" RjArith.Api.rj_arith_v_mov_b32_w64
    c.arithmeticFlags 0 dst src

/-- `execute_float_binary32` with a Wave64 FP32 binary entry (`trapsts` status form) and without
the Compatibility MUL staging (`compatibility_mul = false` for every pilot form): an empty EXEC
does nothing; the guest FP controls are added to the flags; both sources are read on the EXEC
lanes; the entry runs with the publication mask `EXEC & vgpr_write_mask` (an empty mask only
validates); its `d` is written on the publication mask; on success TRAPSTS gains the reported
causes, which are also raised as pending ALU causes.

`lanes` maps the publication mask to the lanes written. Production bodies pass `id`; the O1
replay's seeded wrong-mask test passes another map (`RjIsaTest.O1`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:630-704 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:364-410 @ e74d2436 -/
def executeFloatBinary32 (c : WaveConfig) (name : String) (mirror : Mirror)
    (flags modifiers : BitVec 64) (dst lhs rhs : Opnd) (rdna3 : Bool)
    (lanes : BitVec 64 → BitVec 64 := id) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags rdna3
  let (a, wa) ← liftRd (vectorInput32P c lhs exec)
  let (b, wb) ← liftRd (vectorInput32P c rhs exec)
  if failed (wa ++ wb) then return { writes := wa ++ wb }
  let out? ← callMirror name mirror
    (.complete flags (some modifiers) (some mask.toNat)
      [("d", .ofVgpr (vgprOf fun _ => 0)), ("a", .ofVgpr (vgprOf a)), ("b", .ofVgpr (vgprOf b)),
       ("trapsts", .ofWord (0 : BitVec 32))])
  match out? with
  | none => return { writes := wa ++ wb ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeLanes32P c dst (lanes mask) (outLane out "d"))
    if failed ws then return { writes := wa ++ wb ++ ws }
    let causes := outStatus out "trapsts"
    return { writes := wa ++ wb ++ ws ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
             causes, allow := allowOf out "d" ws }

end RjIsa.Glue
