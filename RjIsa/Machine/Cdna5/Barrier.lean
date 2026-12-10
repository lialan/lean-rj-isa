-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.Cluster
import RjIsa.Machine.IsaWorkgroup

/-!
# Split barriers of gfx1250 on the machine: the CU's barrier groups and the barrier operations

The instruction-level bodies of the split-barrier instructions (`RjIsa.Glue.Cdna5.ScalarBarrier`)
are exact when the wave's workgroup has no barrier group and its dispatch no cluster barrier, and
for the wave-local parts on a group. The rest is CU state, kept here:

* `Group`: a multi-wave workgroup's barriers (`WorkgroupBarriers`, created by `begin_workgroup`
  for a workgroup of more than one wave): `allocated = min(num_named_barriers, 16)` named
  barriers, the counters of the named barriers 1..16 and of the workgroup barriers -1 and -2
  (`workgroup[0]`, `workgroup[1]`, both with the workgroup's wave count as members), each with its
  member count, signal count and round generation (`BarrierCounter`);
* `CuBarriers`: the groups of a CU by workgroup (`barrier_wgs_`), the live wave count of every
  workgroup that began on the CU (`active_wgs_`), and the workgroups that completed during the
  current step, which the CU hands the command processor when the step ends;
* the cluster barrier is the command processor's (`Clusters`, `RjIsa.Machine.Cdna5.Cluster`).

`Op` is what one barrier instruction asks of the CU (`opOf` reads it from the instruction and the
wave, as the body reads its operand); `commit` performs it on the CU and the cluster state and
returns what the issuing wave sees (`Out`: is-first, the state value, the bit a wait waits on,
...), the rounds it completed (`Completion`, applied to the members by `completeSlots`) and the
wake-ups it sends (`Wake`, `wakeSlots`). `kernel` is the issuing wave's body given `Out`: the
same operand read as the instruction-level body, then the wave-local result.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1089-1453 @ e74d2436
-/

namespace RjIsa.Machine.Cdna5.Barrier

open RjIsa.Exec RjIsa.Mem
open RjIsa.Operand (writeSccW runRead)
open RjIsa.Operand.Cdna5 (Opnd readScalar32P writeScalar32P)
open RjIsa.Glue.Cdna5.ScalarBarrier (operandId sourceIsM0 privileged waitOnBit)

variable {c : WaveConfig}

/-- `kMaxNamedBarriers`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:149 @ e74d2436 -/
def maxNamed : Nat := 16

/-- A barrier's counter (`BarrierCounter`): members, signals in the current round (at most
0x7f), the round's generation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2139-2145 @ e74d2436 -/
structure Counter where
  members : Nat := 0
  signals : Nat := 0
  generation : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- A multi-wave workgroup's barriers (`WorkgroupBarriers`): `named[k]` for the named barrier
`k` (1..16; index 0 unused), `workgroup[0]` for -1, `workgroup[1]` for -2.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2146-2150 @ e74d2436 -/
structure Group where
  allocated : Nat := 0
  named : Array Counter := Array.replicate (maxNamed + 1) {}
  workgroup : Array Counter := Array.replicate 2 {}
  deriving DecidableEq, Repr, Inhabited

/-- A CU's barrier state: the groups (`barrier_wgs_`), the live waves of each workgroup that began
on the CU (`active_wgs_`), and the workgroups that completed in the current step
(`pending_wg_completions_`, handed to the command processor when the step ends).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2136-2155 @ e74d2436 -/
structure CuBarriers where
  groups : List (WgKey × Group) := []
  active : List (WgKey × Nat) := []
  completedWgs : List WgKey := []
  deriving DecidableEq, Repr, Inhabited

/-- The workgroup key of a wave. -/
def keyOf (s : WaveState c) : WgKey := (s.ident.dispatchId, s.ident.wgId)

/-- `begin_workgroup(dispatch, workgroup, wf_count, num_named_barriers)`: the workgroup has
`wfCount` live waves; a multi-wave workgroup gets a fresh group with `min(numNamed, 16)` named
barriers and both workgroup barriers at `wfCount` members; a one-wave workgroup none.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1137-1164 @ e74d2436 -/
def CuBarriers.begin (b : CuBarriers) (did wg : BitVec 32) (wfCount numNamed : Nat) :
    CuBarriers :=
  let key : WgKey := (did, wg)
  let b := { b with active := aset b.active key wfCount }
  if wfCount ≤ 1 then { b with groups := aerase b.groups key }
  else
    let g : Group := { allocated := min numNamed maxNamed,
                       workgroup := Array.replicate 2 { members := wfCount } }
    { b with groups := aset b.groups key g }

/-- `abort_dispatch` on the barrier state: the groups, live counts and pending completions of
dispatch `did` are dropped.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1572-1590 @ e74d2436 -/
def CuBarriers.abort (b : CuBarriers) (did : BitVec 32) : CuBarriers :=
  { groups := b.groups.filter (·.1.1 != did), active := b.active.filter (·.1.1 != did),
    completedWgs := b.completedWgs.filter (·.1 != did) }

/-! ## Rounds on the waves -/

/-- `complete_barrier(dispatch, workgroup, bit, generation, named)` on a CU's slots: every live
wave of the workgroup (for a named round, joined to that named barrier) gets the completion bit
(its generation recorded when the bit was clear: a wave that has not waited on an earlier round
keeps it); a member waiting in `BARRIER` on that bit consumes it and runs.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1309-1338 @ e74d2436 -/
def completeSlots {P : Type} (k : Completion) (slots : Array (Option (SlotOf P c))) :
    Array (Option (SlotOf P c)) :=
  let j : Fin 5 := ⟨k.bit % 5, Nat.mod_lt _ (by decide)⟩
  slots.map fun o => o.map fun sl =>
    let w := sl.wave
    if w.isHalted || w.ident.dispatchId != k.did || w.ident.wgId != k.wg then sl
    else if k.bit == 0 && w.barrier.namedBarrierId != BitVec.ofNat 32 k.named then sl
    else
      let b := w.barrier
      let b := if b.complete[j] then b
        else { b with completeGeneration := b.completeGeneration.set j.val (BitVec.ofNat 64 k.generation) j.isLt }
      let b := { b with complete := b.complete.set j.val true j.isLt }
      if w.run == .barrier && b.waitingBit == some (BitVec.ofNat 8 k.bit) then
        let b' : BarrierState := { b with complete := b.complete.set j.val false j.isLt, waitingBit := none }
        { sl with wave := ({ w with barrier := b' } : WaveState c).setRunState .running }
      else { sl with wave := { w with barrier := b } }

/-- A wake-up `wake_sleeping_workgroup` sends: the issuer's slot and identity, and the named
barrier it selects (`none`: every peer). -/
structure Wake where
  issuer : Nat
  did : BitVec 32
  wg : BitVec 32
  processId : BitVec 32
  queueId : BitVec 32
  named : Option Nat
  deriving DecidableEq, Repr

/-- A workgroup peer of the issuer in slot `i` (`is_group_peer`; CDNA5 does not wake the issuer):
another live wave of the same process, queue, dispatch and workgroup. -/
def isPeer (i : Nat) (pid qid did wg : BitVec 32) (j : Nat) (w : WaveState c) : Bool :=
  j != i && !w.isHalted && w.ident.processId == pid && w.ident.queueId == qid &&
    w.ident.dispatchId == did && w.ident.wgId == wg

/-- The wake-up on a CU's slots: every peer (joined to the selected named barrier, when one is
selected) receives a wake-up with credit (`receive_wakeup_with_credit`: the credit is kept when
it was not sleeping, the sleep ends).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1101-1135 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:990-993 @ e74d2436 -/
def wakeSlots {P : Type} (k : Wake) (slots : Array (Option (SlotOf P c))) :
    Array (Option (SlotOf P c)) :=
  slots.mapIdx fun j o => o.map fun sl =>
    let w := sl.wave
    if !isPeer k.issuer k.processId k.queueId k.did k.wg j w then sl
    else if k.named.any (fun n => w.barrier.namedBarrierId != BitVec.ofNat 32 n) then sl
    else { sl with wave := { w with sleep := { wakeup := w.sleep.cycles == 0, cycles := 0 } } }

/-! ## The group's counters -/

/-- One signal on a counter (`barrier_signal` after the id checks): is-first when no signal was
counted in the round; the round completes when the signals reach the members (signals cleared,
generation advanced), reporting the completed round's generation. -/
def Counter.signal (k : Counter) : Counter × Option Nat × Bool :=
  let first := k.signals == 0
  let k := { k with signals := min (k.signals + 1) 0x7f }
  if k.signals < k.members then (k, none, first)
  else ({ k with signals := 0, generation := k.generation + 1 }, some k.generation, first)

/-- `barrier_signal` on a group id (not a cluster id): the new group, the completed round (bit,
generation, named barrier) and is-first; `none` when the signal is ignored (no change, false).
A named barrier takes a nonzero M0 member count (`mc`) first, even when the signal is then
ignored for want of members.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1237-1275 @ e74d2436 -/
def Group.signal (g : Group) (id : Int) (mc : Nat) (priv : Bool) :
    Option (Group × Option (Nat × Nat × Nat) × Bool) :=
  if id == 0 || id < -2 then none
  else if id > 0 then
    let n := id.toNat
    if n > g.allocated then none
    else
      let k := g.named.getD n {}
      let k := if mc != 0 then { k with members := mc % 128 } else k
      if k.members == 0 then some ({ g with named := g.named.set! n k }, none, false)
      else
        let (k, r, first) := k.signal
        some ({ g with named := g.named.set! n k }, r.map fun gen => (0, gen, n), first)
  else if id == -2 && !priv then none
  else
    let j := (-id).toNat - 1
    let k := g.workgroup.getD j {}
    if k.members == 0 then none
    else
      let (k, r, first) := k.signal
      some ({ g with workgroup := g.workgroup.set! j k }, r.map fun gen => (j + 1, gen, 0), first)

/-- The allocation blocks `barrier_state` reports: `(allocated + 3) / 4`, 0 without a group. -/
def blocksOf (g : Option Group) : Nat := (g.map fun g => (g.allocated + 3) / 4).getD 0

/-- `barrier_state(id)` of a wave with group `g` (if any) and the cluster state.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1359-1389 @ e74d2436 -/
def stateOf (g : Option Group) (cl : Clusters) (s : WaveState c) (id : Int) : BitVec 32 :=
  let blocks := blocksOf g
  if id == -3 || id == -4 then
    if id == -4 && !privileged s then 0 else cl.state s.ident.dispatchId s.ident.wgId id blocks
  else
    match g with
    | none => 0
    | some g =>
      if id == 0 || id < -2 then 0
      else if id < 0 then
        if id == -2 && !privileged s then 0
        else
          let k := g.workgroup.getD ((-id).toNat - 1) {}
          pack k.members k.signals blocks
      else if id.toNat > g.allocated then 0
      else
        let k := g.named.getD id.toNat {}
        pack k.members k.signals blocks

/-- `barrier_wait(id)`: the completion bit the wave waits on, `none` when the wait returns at
once: a nonnegative id waits on the joined named barrier (bit 0) when it is allocated in the
group; -1 and -2 (privileged) on bits 1 and 2 with a group; -3 and -4 (privileged) on bits 3 and
4 when the cluster barrier is valid; other ids return.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1391-1413 @ e74d2436 -/
def waitBit (g : Option Group) (cl : Clusters) (s : WaveState c) (id : Int) : Option (Fin 5) :=
  if id ≥ 0 then
    match g with
    | none => none
    | some g =>
      let n := s.barrier.namedBarrierId.toNat
      if n == 0 || n > g.allocated then none else some 0
  else if id < -4 || ((id == -2 || id == -4) && !privileged s) then none
  else
    let bit := (-id).toNat
    if bit ≤ 2 then (if g.isSome then some ⟨bit % 5, Nat.mod_lt _ (by decide)⟩ else none)
    else if cl.valid s.ident.dispatchId s.ident.wgId id then some ⟨bit % 5, Nat.mod_lt _ (by decide)⟩
    else none

/-- `named_barrier_join(id)`: the named barrier the wave joins (`some 0`: it leaves its named
barrier), `none` when nothing changes (no group, a negative id, an id beyond the allocation).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1207-1228 @ e74d2436 -/
def joinOf (g : Option Group) (id : Int) : Option Nat :=
  match g with
  | none => none
  | some g => if id == 0 then some 0 else if id < 0 || id.toNat > g.allocated then none else some id.toNat

/-- The wave's barrier state after joining named barrier `n` (0: leaving it): the id, the named
completion bit cleared, a wait on it dropped.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1212-1227 @ e74d2436 -/
def joinTo (n : Nat) (b : BarrierState) : BarrierState :=
  { b with namedBarrierId := BitVec.ofNat 32 n,
           complete := b.complete.set 0 false,
           waitingBit := if b.waitingBit == some 0 then none else b.waitingBit }

/-! ## One barrier instruction on the CU -/

/-- What a barrier instruction asks of the CU, with the operand values it read: a signal (and
whether its is-first result is written), a state read, a named-barrier init with the M0 member
count, a join, a wake-up of the workgroup (`s_wakeup_barrier` selects a named barrier,
`s_wakeup` none), a wait, a leave. -/
inductive Op where
  | signal (isfirst : Bool) (id : Int) (mc : Nat)
  | state (id : Int)
  | init (id : Int) (mc : Nat)
  | join (id : Int)
  | wakeup (named : Option Int)
  | wait (id : Int)
  | leave
  deriving DecidableEq, Repr

/-- What the issuing wave sees of its barrier operation. -/
structure Out where
  /-- `s_barrier_signal_isfirst`: the state's valid bit before the signal. -/
  valid : Bool := false
  isFirst : Bool := false
  state : BitVec 32 := 0
  join : Option Nat := none
  waitBit : Option (Fin 5) := none
  leave : Bool := false
  /-- `s_barrier_leave` left a named barrier. -/
  left : Bool := false
  /-- `s_wakeup_barrier` could not determine its recipients. -/
  wakeError : Bool := false
  deriving DecidableEq, Repr

/-- An operation performed: the CU's and the cluster's barrier state after it, the rounds it
completed (in order), the wake-up it sent, and what the issuer sees. -/
structure Commit where
  bars : CuBarriers
  cl : Clusters
  completions : List Completion := []
  wake : Option Wake := none
  out : Out := {}

/-- `named_barrier_leave` on the group: no group, false; no named barrier joined, true; one
beyond the allocation, false; otherwise the wave leaves it (one member fewer) and a round whose
signals reach the remaining members completes; the result is whether no member is left.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1428-1453 @ e74d2436 -/
def Group.leave (g : Group) (n : Nat) : Group × Option Nat × Bool :=
  let k := g.named.getD n {}
  let k := { k with members := if k.members != 0 then k.members - 1 else 0 }
  let (k, r) := if k.signals ≥ k.members then
      ({ k with signals := 0, generation := k.generation + 1 }, some k.generation)
    else (k, none)
  ({ g with named := g.named.set! n k }, r, k.members == 0)

/-- The recipients check of `wake_sleeping_workgroup` for a positive named barrier: a peer with
no named barrier that sleeps or holds no credit makes the recipients undeterminable.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1110-1121 @ e74d2436 -/
def wakeBlocked {P : Type} (slots : Array (Option (SlotOf P c))) (i : Nat) (s : WaveState c) :
    Bool :=
  (List.range slots.size).any fun j =>
    match slots[j]?.bind id with
    | some sl =>
      isPeer i s.ident.processId s.ident.queueId s.ident.dispatchId s.ident.wgId j sl.wave &&
        sl.wave.barrier.namedBarrierId == 0 && (sl.wave.sleep.cycles != 0 || !sl.wave.sleep.wakeup)
    | none => false

/-- `IN_TG`: STATUS bit 11. -/
def inTg (s : WaveState c) : Bool := s.status.getLsbD 11

/-- Perform `op` for the wave `s` in slot `i` of CU `k` (`slots`: the CU's slots before the
issue): `barrier_signal` (`Group.signal`, `Clusters.signal`), `barrier_state`,
`named_barrier_init`, `named_barrier_join`, `wake_sleeping_workgroup`, `barrier_wait`,
`named_barrier_leave`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1089-1135 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1191-1259 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1359-1453 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1236-1281 @ e74d2436 -/
def commit {P : Type} (k i : Nat) (slots : Array (Option (SlotOf P c))) (bars : CuBarriers)
    (cl : Clusters) (s : WaveState c) (op : Op) : Commit :=
  let key := keyOf s
  let (did, wg) := key
  let g := alookup bars.groups key
  let none' : Commit := { bars, cl }
  match op with
  | .signal _ id mc =>
    let valid := (stateOf g cl s id).getLsbD 0
    if id == -3 || id == -4 then
      if id == -4 && !privileged s then { none' with out := { valid } }
      else
        let (cl, comps, first) := cl.signal did wg id
        { bars, cl, completions := comps, out := { valid, isFirst := first } }
    else
      match g with
      | none => { none' with out := { valid } }
      | some gr =>
        match gr.signal id mc (privileged s) with
        | none => { none' with out := { valid } }
        | some (gr, r, first) =>
          { bars := { bars with groups := aset bars.groups key gr }, cl,
            completions := (r.map fun (bit, gen, n) =>
              ({ cu := k, did, wg, bit, generation := gen, named := n } : Completion)).toList,
            out := { valid, isFirst := first } }
  | .state id => { none' with out := { state := stateOf g cl s id } }
  | .init id mc =>
    match g with
    | some gr =>
      if id > 0 && id.toNat ≤ gr.allocated then
        let n := id.toNat
        let c0 := gr.named.getD n {}
        let c0 := if mc != 0 then { c0 with members := mc % 128 } else c0
        let c0 := { c0 with signals := 0, generation := c0.generation + 1 }
        let gr := { gr with named := gr.named.set! n c0 }
        { none' with bars := { bars with groups := aset bars.groups key gr } }
      else none'
    | none => none'
  | .join id => { none' with out := { join := joinOf g id } }
  | .wakeup named =>
    if !inTg s && g.isNone then none'
    else
      let alloc := (g.map (·.allocated)).getD 0
      match named with
      | some n =>
        if n < 0 || n.toNat > alloc then none'
        else if n > 0 && wakeBlocked slots i s then { none' with out := { wakeError := true } }
        else { none' with wake := some { issuer := i, did, wg, processId := s.ident.processId,
                                         queueId := s.ident.queueId, named := some n.toNat } }
      | none => { none' with wake := some { issuer := i, did, wg, processId := s.ident.processId,
                                            queueId := s.ident.queueId, named := none } }
  | .wait id => { none' with out := { waitBit := waitBit g cl s id } }
  | .leave =>
    match g with
    | none => { none' with out := { leave := false } }
    | some gr =>
      let n := s.barrier.namedBarrierId.toNat
      if n == 0 then { none' with out := { leave := true } }
      else if n > gr.allocated then { none' with out := { leave := false } }
      else
        let (gr, r, empty) := gr.leave n
        { bars := { bars with groups := aset bars.groups key gr }, cl,
          completions := (r.map fun gen =>
            ({ cu := k, did, wg, bit := 0, generation := gen, named := n } : Completion)).toList,
          out := { leave := empty, left := true } }

/-! ## The issuing wave's body -/

/-- Read the barrier source operand: its value and the state after the read. -/
def readSrc (c : WaveConfig) (o : Opnd) (s : WaveState c) : BitVec 32 × WaveState c :=
  runRead s (readScalar32P c o)

/-- The barrier operation of a decoded instruction for the wave `s` (the state its body runs
on): the id (`barrier_operand_id`: M0 gives bits 4:0, other sources a signed 32-bit id; SOPP the
sign-extended `simm16`), the member count of a signal (M0 bits 22:16 when the source is M0) and
of an init (always M0 bits 22:16). `s_wakeup` (class 161) is a wake-up of the whole workgroup.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:264-280 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:321-328 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:758-760 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1236-1281 @ e74d2436 -/
def opOf (c : WaveConfig) (i : Exec.Cdna5.Inst) (s : WaveState c) : Option Op :=
  let src : Unit → Int × Nat := fun _ =>
    let o := Exec.Cdna5.opnd i.srcs 0
    let (v, _) := readSrc c o s
    let m0 := sourceIsM0 o
    (operandId v m0, if m0 then ((v >>> 16) &&& 0x7f).toNat else 0)
  match i.cls with
  | 68 => let (id, mc) := src (); some (.signal false id mc)
  | 69 => let (id, mc) := src (); some (.signal true id mc)
  | 70 => some (.state (src ()).1)
  | 71 => some (.init (src ()).1 ((s.readM0 >>> 16) &&& 0x7f).toNat)
  | 72 => some (.join (src ()).1)
  | 74 => some (.wakeup (some (src ()).1))
  | 161 => some (.wakeup none)
  | 149 => some (.wait (BitVec.ofNat 16 (Exec.Cdna5.opnd i.srcs 0).ev).toInt)
  | 150 => some .leave
  | _ => none

/-- No write. -/
def noWrite (s : WaveState c) : Except Gap (WaveState c × Result) := .ok (s, { writes := [] })

/-- The body of barrier class `cls` given what the CU returned (`out`): the instruction-level
body's operand read, then the wave-local result: the is-first SCC (when the state was valid),
the state into SDST, the join, the wake-up's execution error, the wait (consume the bit or wait
in `BARRIER` on it), the leave (named barrier left, SCC the result).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop1_exec.cpp:1236-1281 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:89-93 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1102-1108 @ e74d2436 -/
def kernel (cls : Nat) (out : Out) (c : WaveConfig) (i : Exec.Cdna5.Inst) (s : WaveState c) :
    Except Gap (WaveState c × Result) :=
  let rd : Unit → WaveState c := fun _ => (readSrc c (Exec.Cdna5.opnd i.srcs 0) s).2
  match cls with
  | 69 => let t := rd (); if out.valid then runBody (done (writeSccW out.isFirst)) t else noWrite t
  | 70 => runBody (do done (← liftRd (writeScalar32P c (Exec.Cdna5.opnd i.dsts 0) out.state))) (rd ())
  | 72 =>
    let t := rd ()
    match out.join with
    | some n => noWrite ({ t with barrier := joinTo n t.barrier } : WaveState c)
    | none => noWrite t
  | 74 => let t := rd (); noWrite (if out.wakeError then t.reportExecError .unimplementedInstruction else t)
  | 149 =>
    match out.waitBit with
    | some b => .ok (waitOnBit s b)
    | none => noWrite s
  | 150 =>
    let t : WaveState c := if out.left then { s with barrier := joinTo 0 s.barrier } else s
    runBody (done (writeSccW out.leave)) t
  | _ => noWrite (rd ())

/-- The classes whose body takes the CU's answer (`kernel`): the eight SOP1/SOPP split-barrier
classes. -/
def bodyClasses : List Nat := [68, 69, 70, 71, 72, 74, 149, 150]

/-- The table with class `cls`'s kernel taking `out`. -/
def withOut (cls : Nat) (out : Out) (t : Nat → Option Exec.Cdna5.Form) :
    Nat → Option Exec.Cdna5.Form := fun k =>
  if k == cls && bodyClasses.contains cls then
    (t k).map fun f => { f with kernel := .full (kernel cls out) }
  else t k

/-! ## Finding the instruction a wave issues -/

/-- The wave and instruction the issue of slot `sl` on the CU `cu` will execute: the step before
the fetch (`Isa.cdna5.preIssue`) continues, the window fetches and decodes. `none` when the
issue ends before an instruction (a pending memory trap, a fetch fault, a decode failure). -/
def peek (cu : Cu) (sl : SlotOf Pending c) : Option (WaveState c × Decode.Cdna5.DecodedInst) :=
  match Isa.cdna5.preIssue sl with
  | .ok (.inl sl) =>
    match fetch cu.icache cu.mem.vm sl.wave.pc.toNat with
    | .ok (w, _, _) =>
      match Isa.cdna5.decode w with
      | .ok (d, _) => some (sl.wave, d)
      | .error _ => none
    | .error _ => none
  | _ => none

end RjIsa.Machine.Cdna5.Barrier
