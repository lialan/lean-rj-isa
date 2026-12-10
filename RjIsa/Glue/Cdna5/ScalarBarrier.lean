-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.Scalar

/-!
# cdna5 split-barrier bodies (instruction level)

The gfx1250 SOP1/SOPP barrier instructions: `s_barrier_signal`, `s_barrier_signal_isfirst`,
`s_get_barrier_state`, `s_barrier_init`, `s_barrier_join`, `s_wakeup_barrier`, `s_barrier_wait`,
`s_barrier_leave`. Barrier ids (`barrier_operand_id`): from M0 its bits 4:0, from any other source
the value as a signed 32-bit id; `s_barrier_wait` takes `int16(simm16)`. Ids -1 and -2 are the
workgroup and workgroup-trap barriers, -3 and -4 the cluster and cluster-trap barriers (the trap
ids need STATUS.PRIV), positive ids the named barriers; the completion bit of id `-k` is `k`, of
a named barrier 0.

What each instruction does depends on CU state outside the wave: the workgroup's barrier group
(counters, allocated named barriers), which exists only for a multi-wave workgroup
(`CuView.multiwaveWorkgroup`; `begin_workgroup` allocates none for one wave), and the cluster
barrier, which exists only for a cluster dispatch (`WaveIdent.clusterSize > 1`). The bodies are
exact where the instruction needs neither: no group and no cluster (every id is then a no-op:
signals return false, the state is 0, waits pass, a leave reports 0), and on a multi-wave
workgroup the wave-local parts (`s_barrier_wait` on -1 or -2: consume the completion bit or wait in
`BARRIER` on it; `s_barrier_join 0`; `s_barrier_leave` with no named barrier joined). Everything
else (the group's counters, round completion and its fan-out to the members, the cluster barrier,
wake recipients) is the machine's: `RjIsa.Machine.Cdna5.Barrier` performs the operation on the CU
(`commit`) and the issuing wave runs `kernel` with the CU's answer in place of these bodies
(`withOut`), whenever its workgroup has a group or its dispatch a cluster; these bodies return
`machineGap` for it only when they run without that machine.
-/

namespace RjIsa.Glue.Cdna5.ScalarBarrier

open RjIsa.Operand (Write writeSccW runRead)
open RjIsa.Operand.Cdna5 (Opnd readScalar32P writeScalar32P m0Ev)
open RjIsa.Exec

variable {c : WaveConfig}

/-- `barrier_operand_id(source, source_is_m0)`: M0 gives its bits 4:0, any other source its
value as a signed 32-bit id.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:71-73 @ e74d2436 -/
def operandId (source : BitVec 32) (isM0 : Bool) : Int :=
  if isM0 then ((source &&& 0x1F).toNat : Int) else source.toInt

/-- `source_is_m0`: the operand's encoding value is the M0 selector of the family (125).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1238-1239 @ e74d2436 -/
def sourceIsM0 (o : Opnd) : Bool := o.ev == m0Ev

/-- `is_privileged`: STATUS.PRIV.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:285 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:298 @ e74d2436 -/
def privileged (s : WaveState c) : Bool := s.status.getLsbD WaveState.statusPrivBit

/-- The workgroup has a barrier group: it has more than one wave.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1145-1150 @ e74d2436 -/
def hasGroup (s : WaveState c) : Bool := s.cu.multiwaveWorkgroup

/-- The wave's dispatch has a cluster barrier: its cluster has more than one workgroup.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2455 @ e74d2436 -/
def hasCluster (s : WaveState c) : Bool := s.ident.clusterSize.toNat > 1

/-- A cluster barrier id (-3, -4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:91-94 @ e74d2436 -/
def isClusterId (id : Int) : Bool := id == -3 || id == -4

/-- Whether `barrier_signal` / `barrier_state` on `id` reach the group's or the cluster's
counters: a cluster id (the trap one only when privileged) with a cluster, or a workgroup id
(-1, -2 when privileged) or named id with a group.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1230-1259 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1359-1389 @ e74d2436 -/
def countersNeeded (s : WaveState c) (id : Int) : Bool :=
  if isClusterId id then (id != -4 || privileged s) && hasCluster s
  else hasGroup s && id != 0 && id ≥ -2 && (id != -2 || privileged s)

/-- The gap of an instruction that needs CU barrier state, outside the machine (on the machine
`RjIsa.Machine.Cdna5.Barrier.withOut` replaces the body).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1191-1453 @ e74d2436 -/
def machineGap {α : Type} (what : String) : Except Gap α :=
  .error { reason := s!"{what} needs the CU barrier group or cluster barrier (wave C machine)" }

/-- Read the barrier-id operand: the id, the raw source and the state after the read.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:266-270 @ e74d2436 -/
def readId (c : WaveConfig) (o : Opnd) (s : WaveState c) : Int × WaveState c :=
  let (v, t) := runRead s (readScalar32P c o)
  (operandId v (sourceIsM0 o), t)

/-- A body that leaves the state as it is: a barrier operation that touches no counter
(`barrier_signal` without a group or cluster returns at once).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:264-272 @ e74d2436 -/
def unchanged (s : WaveState c) : Except Gap (WaveState c × Result) := .ok (s, { writes := [] })

/-- `execute_s_barrier_signal_sop1`: signal `id` with the M0 member count.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:264-272 @ e74d2436 -/
def sBarrierSignalSop1 (c : WaveConfig) (ssrc0 : Opnd) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (id, t) := readId c ssrc0 s
  if countersNeeded t id then machineGap "s_barrier_signal" else unchanged t

/-- `SBarrierSignalIsfirstSop1::execute_impl`: signal `id`; SCC is written (is-first) only when
the barrier's state has its valid bit. Without counters the state is 0: SCC stays.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1236-1247 @ e74d2436 -/
def sBarrierSignalIsfirstSop1 (c : WaveConfig) (ssrc0 : Opnd) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (id, t) := readId c ssrc0 s
  if countersNeeded t id then machineGap "s_barrier_signal_isfirst" else unchanged t

/-- `execute_s_get_barrier_state_sop1`: `barrier_state(id)` into `sdst` (0 without counters).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:321-328 @ e74d2436 -/
def sGetBarrierStateSop1 (c : WaveConfig) (sdst ssrc0 : Opnd) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (id, t) := readId c ssrc0 s
  if countersNeeded t id then machineGap "s_get_barrier_state"
  else runBody (do done (← liftRd (writeScalar32P c sdst 0))) t

/-- `SBarrierInitSop1::execute_impl`: `named_barrier_init(id, M0[22:16])`, which only touches a
positive id of a group.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1253-1261 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1191-1205 @ e74d2436 -/
def sBarrierInitSop1 (c : WaveConfig) (ssrc0 : Opnd) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (id, t) := readId c ssrc0 s
  if hasGroup t && id > 0 then machineGap "s_barrier_init" else unchanged t

/-- `named_barrier_join(0)` on a group: leave the named barrier on the wave (id 0, named
completion bit clear, a wait on it dropped).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1212-1219 @ e74d2436 -/
def joinZero (b : BarrierState) : BarrierState :=
  { b with namedBarrierId := 0,
           complete := Vector.ofFn fun j => if j.val = 0 then false else b.complete[j],
           waitingBit := if b.waitingBit == some 0 then none else b.waitingBit }

/-- `SBarrierJoinSop1::execute_impl`: `named_barrier_join(id)`; without a group, or for a
negative id, nothing; id 0 resets the wave's named barrier; a positive id needs the group's
allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1263-1269 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1207-1228 @ e74d2436 -/
def sBarrierJoinSop1 (c : WaveConfig) (ssrc0 : Opnd) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (id, t) := readId c ssrc0 s
  if !hasGroup t || id < 0 then unchanged t
  else if id == 0 then .ok ({ t with barrier := joinZero t.barrier }, { writes := [] })
  else machineGap "s_barrier_join"

/-- `SWakeupBarrierSop1::execute_impl`: `wake_sleeping_workgroup(wf, id)`. Without a group the
wave's workgroup has no other wave, so nothing wakes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1275-1281 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1089-1135 @ e74d2436 -/
def sWakeupBarrierSop1 (c : WaveConfig) (ssrc0 : Opnd) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let (_, t) := readId c ssrc0 s
  if hasGroup t then machineGap "s_wakeup_barrier" else unchanged t

/-- Wait on completion bit `bit` (wave-local): a set bit is consumed and the wave continues,
otherwise the wave waits in `BARRIER` on it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1415-1425 @ e74d2436 -/
def waitOnBit (s : WaveState c) (bit : Fin 5) : WaveState c × Result :=
  if s.barrier.complete[bit] then
    ({ s with barrier := { s.barrier with
        complete := Vector.ofFn fun j => if j = bit then false else s.barrier.complete[j] } },
     { writes := [] })
  else
    ({ s with barrier := { s.barrier with waitingBit := some (BitVec.ofNat 8 bit.val) } },
     { writes := [], events := [.setState .barrier] })

/-- `execute_s_barrier_wait_sopp` (`barrier_wait(int16(simm16))`): a named id waits on the
joined named barrier (none joined, or no group: nothing); -1 and -2 (-2 privileged) wait on
their completion bit when there is a group; -3 and -4 (-4 privileged) need a cluster; other ids
do nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:275-280 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1391-1426 @ e74d2436 -/
def sBarrierWaitSopp (simm16 : Nat) (s : WaveState c) : Except Gap (WaveState c × Result) :=
  let id := (BitVec.ofNat 16 simm16).toInt
  if id ≥ 0 then
    if !hasGroup s || s.barrier.namedBarrierId == 0 then unchanged s
    else machineGap "s_barrier_wait on a named barrier"
  else if id < -4 || ((id == -2 || id == -4) && !privileged s) then unchanged s
  else if id == -1 then (if hasGroup s then .ok (waitOnBit s 1) else unchanged s)
  else if id == -2 then (if hasGroup s then .ok (waitOnBit s 2) else unchanged s)
  else if hasCluster s then machineGap "s_barrier_wait on a cluster barrier"
  else unchanged s

/-- `SBarrierLeaveSopp::execute_impl`: `write_scc(named_barrier_leave())`: 0 without a group, 1
with no named barrier joined; leaving a joined barrier needs the group's counters.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:93 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1428-1453 @ e74d2436 -/
def sBarrierLeaveSopp (s : WaveState c) : Except Gap (WaveState c × Result) :=
  if !hasGroup s then runBody (done (writeSccW false)) s
  else if s.barrier.namedBarrierId == 0 then runBody (done (writeSccW true)) s
  else machineGap "s_barrier_leave"

end RjIsa.Glue.Cdna5.ScalarBarrier
