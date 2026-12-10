-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Glue.Cdna5.ScalarBarrier

/-!
# cdna5 family BARRIER (Phase 8)

Owned by the p8-scalar unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to BARRIER in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: the eight SOP1/SOPP split-barrier classes, at instruction level
(`RjIsa.Glue.Cdna5.ScalarBarrier`): exact without a workgroup barrier group or cluster barrier and
for the wave-local parts on a multi-wave workgroup; the rest needs the CU barrier state of the
wave C machine and is a model gap. Not covered: the DS barrier-arrive atomics (1333
`ds_atomic_async_barrier_arrive_b64`, 1354 `ds_atomic_barrier_arrive_rtn_b64`), memory requests
recorded only in the O1 memory corpus.
-/

namespace RjIsa.Exec.Families.Cdna5.Barrier

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Glue.Cdna5.ScalarBarrier

/-- A barrier form (SOP1/SOPP: SALU) with a full-state kernel. -/
def barrierForm (name : String)
    (k : (c : WaveConfig) → Inst → WaveState c → Except Gap (WaveState c × Result)) : Form :=
  { name, isValu := false, isSalu := true, kernel := .full k }

/-- The forms of this family, by cdna5 class id (the position of the class's callback in the
cdna5 dispatch table). Operands: SOP1 `srcs = [ssrc0]` (`s_barrier_init` also M0),
`dsts = [sdst]` for `s_get_barrier_state`; SOPP `srcs = [simm16]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436 -/
def table : Nat → Option Form
  | 68 => some (barrierForm "s_barrier_signal" fun c i s => sBarrierSignalSop1 c (opnd i.srcs 0) s)
  | 69 => some (barrierForm "s_barrier_signal_isfirst" fun c i s =>
      sBarrierSignalIsfirstSop1 c (opnd i.srcs 0) s)
  | 70 => some (barrierForm "s_get_barrier_state" fun c i s =>
      sGetBarrierStateSop1 c (opnd i.dsts 0) (opnd i.srcs 0) s)
  | 71 => some (barrierForm "s_barrier_init" fun c i s => sBarrierInitSop1 c (opnd i.srcs 0) s)
  | 72 => some (barrierForm "s_barrier_join" fun c i s => sBarrierJoinSop1 c (opnd i.srcs 0) s)
  | 74 => some (barrierForm "s_wakeup_barrier" fun c i s =>
      sWakeupBarrierSop1 c (opnd i.srcs 0) s)
  | 149 => some (barrierForm "s_barrier_wait" fun _ i s => sBarrierWaitSopp (opnd i.srcs 0).ev s)
  | 150 => some (barrierForm "s_barrier_leave" fun _ _ s => sBarrierLeaveSopp s)
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := [68, 69, 70, 71, 72, 74, 149, 150]

end RjIsa.Exec.Families.Cdna5.Barrier
