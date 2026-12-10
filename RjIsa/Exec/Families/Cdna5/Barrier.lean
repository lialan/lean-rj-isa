-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Glue.Cdna5.ScalarBarrier
import RjIsa.Mem.Cdna5.Vds

/-!
# cdna5 family BARRIER (Phase 8)

Owned by the p8-scalar unit (the DS section by p8-mem1). `table` maps a cdna5 class id to its
form (`RjIsa.Exec.Cdna5.Form`); `classes` lists exactly the ids `table` covers, all assigned to
BARRIER in `inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`).
`RjIsa.Exec.Table` joins the family tables (`families5`) and checks that the lists are disjoint
and match the tables.

Two sections:

* `sopTable` (p8-scalar): the eight SOP1/SOPP split-barrier classes, at instruction level
  (`RjIsa.Glue.Cdna5.ScalarBarrier`): exact without a workgroup barrier group or cluster barrier
  and for the wave-local parts on a multi-wave workgroup; the rest needs the CU barrier state of
  the wave C machine and is a model gap.
* `dsTable` (p8-mem1): the DS barrier-arrive atomics, 1333 `ds_atomic_async_barrier_arrive_b64`
  and 1354 `ds_atomic_barrier_arrive_rtn_b64`, memory requests on the cdna5 DS helpers (recorded
  in the O1 memory corpus).
-/

namespace RjIsa.Exec.Families.Cdna5.Barrier

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Glue.Cdna5.ScalarBarrier

/-! ## SOP1/SOPP split barriers (p8-scalar) -/

/-- A barrier form (SOP1/SOPP: SALU) with a full-state kernel. -/
def barrierForm (name : String)
    (k : (c : WaveConfig) → Inst → WaveState c → Except Gap (WaveState c × Result)) : Form :=
  { name, isValu := false, isSalu := true, kernel := .full k }

/-- The SOP1/SOPP forms, by cdna5 class id (the position of the class's callback in the cdna5
dispatch table). Operands: SOP1 `srcs = [ssrc0]` (`s_barrier_init` also M0), `dsts = [sdst]` for
`s_get_barrier_state`; SOPP `srcs = [simm16]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436 -/
def sopTable : Nat → Option Form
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

/-- The class ids `sopTable` covers. -/
def sopClasses : List Nat := [68, 69, 70, 71, 72, 74, 149, 150]

/-! ## DS barrier-arrive atomics (p8-mem1)

1333 `ds_atomic_async_barrier_arrive_b64` and 1354 `ds_atomic_barrier_arrive_rtn_b64`: the
`ds_add_rtn_u64` request with `atomic_op = BARRIER_ARRIVE` (1333 without a destination or store
data, on `ASYNCCNT`), as memory forms (`RjIsa.Mem.Cdna5.memForm`) on the cdna5 DS helpers
(`RjIsa.Mem.Cdna5.Vds`). -/

/-- The DS barrier-arrive forms, by cdna5 class id: 1354 is `Vds.data` on a 64-bit `ds_add_rtn`
with `BARRIER_ARRIVE`, 1333 `Vds.asyncArrive`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2131-2141 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vds_exec.cpp:2808-2836 @ e74d2436 -/
def dsTable : Nat → Option Form
  | 1333 => some (RjIsa.Mem.Cdna5.memForm "ds_atomic_async_barrier_arrive_b64"
      RjIsa.Mem.Cdna5.Vds.asyncArrive)
  | 1354 => some (RjIsa.Mem.Cdna5.memForm "ds_atomic_barrier_arrive_rtn_b64"
      (RjIsa.Mem.Cdna5.Vds.data true 8 1 .barrierArrive .none false))
  | _ => none

/-- The class ids `dsTable` covers. -/
def dsClasses : List Nat := [1333, 1354]

/-! ## The family table -/

/-- The forms of this family, by cdna5 class id: the SOP1/SOPP forms, then the DS ones. -/
def table (k : Nat) : Option Form :=
  match sopTable k with
  | some f => some f
  | none => dsTable k

/-- The class ids `table` covers. -/
def classes : List Nat := sopClasses ++ dsClasses

end RjIsa.Exec.Families.Cdna5.Barrier
