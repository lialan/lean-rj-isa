-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.Barrier
import RjIsa.Machine.Cdna5.ClusterMem

/-!
# A gfx1250 CU with its barrier groups

`BCu c` is `Isa.cdna5.CuState c` (the slots, the shared `Cu`, the pipelines' queues) with the
CU's barrier state (`CuBarriers`). `stepCuB` is `Isa.cdna5.stepCu` (one `step()` with every
resident wave) with the CU's barrier work in native order:

0. the inputs' wait-counter completions (a wave that halts releases its workgroup membership,
   `release_wf`: below);
1. `tick_pipelines` (`Isa.cdna5.tickCu`); a wave that halts or is cancelled there is handled after
   the pass;
2. `update_wf_states`: per slot a satisfied `WAITCNT` runs, a drained `ENDING` halts (and
   releases), then the barrier pass of the single-instruction barrier (no gfx1250 class waits that
   way: `Isa.barrierPass` leaves every gfx1250 wave alone);
3. the slot loop: before a wave issues, the instruction it will execute is found (`peek`); a
   barrier instruction (`opOf`) is performed on the CU (`commit`) and the wave issues with the
   barrier class's body taking the CU's answer (`withOut`); a cluster multicast load issues on
   the cluster state (`cdna5B`, `RjIsa.Machine.Cdna5.ClusterMem`); after the issue the rounds it
   completed reach their members (`completeSlots`) and its wake-up the peers (`wakeSlots`); a
   wave that halted releases its membership, a cancel aborts its dispatch (and drops the
   dispatch's groups);
4. the end of the step (the wave-state lock's flush): every workgroup whose last wave halted in
   the step completes for the command processor (`Clusters.wgComplete`).

`release_wf` (a wave halts normally): both workgroup barriers lose a member, and a round whose
signals now reach the members completes; the named barriers keep their members; the workgroup's
live count drops and at 0 its group is dropped and the workgroup completes.

Rounds on another CU (a cluster barrier) are returned to the caller (`out`): they are applied to
that CU before it next steps (`RjIsa.Machine.Cdna5.ClusterDispatch`), which is what the native
serial mode does (the round reaches the other CU's waves at once; that CU does not step
meanwhile).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4204-4356 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1487-1526 @ e74d2436
-/

namespace RjIsa.Machine.Cdna5.Barrier

open RjIsa.Exec RjIsa.Mem

variable {c : WaveConfig}

/-- A gfx1250 CU with its barrier state. -/
structure BCu (c : WaveConfig) where
  cs : Isa.cdna5.CuState c
  bars : CuBarriers := {}

instance : Inhabited (BCu c) := ⟨{ cs := default }⟩

/-- Rounds completed by CU `k`: those on `k` reach its waves now, the others go to `out`. -/
def applyComps (k : Nat) (comps : List Completion) (st : BCu c) (out : Array Completion) :
    BCu c × Array Completion :=
  comps.foldl (fun (acc : BCu c × Array Completion) r =>
    if r.cu == k then
      ({ acc.1 with cs := { acc.1.cs with slots := completeSlots r acc.1.cs.slots } }, acc.2)
    else (acc.1, acc.2.push r)) (st, out)

/-- `release_wf` for the wave `s` of CU `k` that halted: its workgroup barriers lose a member
(a round that is then complete completes, -1 before -2); the workgroup's live count drops, and at
0 its group is dropped and the workgroup is queued for the command processor.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1487-1526 @ e74d2436 -/
def retire (k : Nat) (s : WaveState c) (st : BCu c) (out : Array Completion) :
    BCu c × Array Completion :=
  let key := keyOf s
  let (st, out) :=
    match alookup st.bars.groups key with
    | none => (st, out)
    | some g =>
      let (g, comps) := [0, 1].foldl (fun (acc : Group × List Completion) j =>
        let (g, comps) := acc
        let ctr := g.workgroup.getD j {}
        if ctr.members == 0 then acc
        else
          let ctr := { ctr with members := ctr.members - 1 }
          if ctr.members == 0 || ctr.signals < ctr.members then
            ({ g with workgroup := g.workgroup.set! j ctr }, comps)
          else
            let done : Counter := { ctr with signals := 0, generation := ctr.generation + 1 }
            let r : Completion := { cu := k, did := key.1, wg := key.2, bit := j + 1,
                                    generation := ctr.generation }
            ({ g with workgroup := g.workgroup.set! j done }, comps ++ [r])) (g, [])
      applyComps k comps { st with bars := { st.bars with groups := aset st.bars.groups key g } } out
  match alookup st.bars.active key with
  | none => (st, out)
  | some n =>
    if n - 1 == 0 then
      ({ st with bars := { st.bars with active := aerase st.bars.active key,
                                        groups := aerase st.bars.groups key,
                                        completedWgs := st.bars.completedWgs ++ [key] } }, out)
    else ({ st with bars := { st.bars with active := aset st.bars.active key (n - 1) } }, out)

/-- A slot's status after an issue or a retry: a halt releases the wave's membership
(`retire`), a cancel aborts its dispatch on the CU (`Isa.abortDispatch`) and drops the
dispatch's barrier state.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1571-1590 @ e74d2436 -/
def settleB (k i : Nat) (did : BitVec 32) (s : Status) (st : BCu c) (out : Array Completion)
    (ev : Array (Nat × Status)) : BCu c × Array Completion × Array (Nat × Status) :=
  match s with
  | .live => (st, out, ev)
  | .cancelled _ =>
    let (cs, ev) := Isa.abortDispatch did s st.cs (ev.push (i, s))
    ({ cs, bars := st.bars.abort did }, out, ev)
  | .halted =>
    match st.cs.slot? i with
    | some sl => let (st, out) := retire k sl.wave st out; (st, out, ev.push (i, s))
    | none => (st, out, ev.push (i, s))
  | s => (st, out, ev.push (i, s))

/-- Step 0 with `release_wf` on a halt. -/
def applyReleasesB (k : Nat) (inp : WgInputs) (n : Nat) (st : BCu c) (out : Array Completion) :
    BCu c × Array Completion × Array (Nat × Status) :=
  st.cs.ids.foldl (fun (acc : BCu c × Array Completion × Array (Nat × Status)) i =>
    let (st, out, ev) := acc
    match st.cs.slot? i with
    | some sl =>
      if sl.wave.isHalted then acc
      else
        let w := (inp.releases n i).foldl releaseCounter sl.wave
        let st := { st with cs := st.cs.setSlot i { sl with wave := w } }
        if w.isHalted then let (st, out) := retire k w st out; (st, out, ev.push (i, .halted))
        else (st, out, ev)
    | none => acc) (st, out, #[])

/-- Step 2 (`update_wf_states`) with `release_wf` on a halt. -/
def updateCuB (k : Nat) (st : BCu c) (out : Array Completion) (ev : Array (Nat × Status)) :
    BCu c × Array Completion × Array (Nat × Status) :=
  let st := { st with cs := { st.cs with cu := { st.cs.cu with cycle := st.cs.cu.cycle + 1 } } }
  let (st, out, ev) := st.cs.ids.foldl
    (fun (acc : BCu c × Array Completion × Array (Nat × Status)) i =>
      let (st, out, ev) := acc
      match st.cs.slot? i with
      | some sl =>
        if sl.wave.isHalted then acc
        else
          let w := updateFirst sl.wave
          let st := { st with cs := st.cs.setSlot i { sl with wave := w } }
          if w.isHalted then let (st, out) := retire k w st out; (st, out, ev.push (i, .halted))
          else (st, out, ev)
      | none => acc) (st, out, ev)
  ({ st with cs := { st.cs with slots := Isa.barrierPass st.cs.slots } }, out, ev)

/-- The barrier work of slot `i`'s next issue: `none` when its workgroup has no group, its
dispatch no cluster placement and its cluster size is 1 (the instruction-level bodies are exact
then), or the issue executes no barrier instruction. -/
def plan (k i : Nat) (st : BCu c) (cl : Clusters) (sl : Isa.cdna5.Slot c) :
    Option (Nat × Commit) :=
  let key := keyOf sl.wave
  if (alookup st.bars.groups key).isNone && (alookup cl.placements key).isNone &&
      sl.wave.ident.clusterSize.toNat ≤ 1 then none
  else
    match peek st.cs.cu sl with
    | none => none
    | some (w, d) =>
      (opOf c (RjIsa.Step.Cdna5.instOfDecoded d) w).map fun op =>
        (d.cls, commit k i st.cs.slots st.bars cl w op)

/-- Step 3: the slot loop of `step_impl` with the barrier work of each issue (module docstring).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4218-4321 @ e74d2436 -/
def issueSlotsB (table : Nat → Option Exec.Cdna5.Form) (inp : Inputs) (n k : Nat) :
    List Nat → BCu c → Clusters → Array Completion → Array (Nat × Status) →
    Except (Nat × Gap) (BCu c × Clusters × Array Completion × Array (Nat × Status))
  | [], st, cl, out, ev => .ok (st, cl, out, ev)
  | i :: is, st, cl, out, ev =>
    match st.cs.slot? i with
    | none => issueSlotsB table inp n k is st cl out ev
    | some sl =>
      if sl.wave.run == .running && !sl.wave.debugPaused then
        if sl.wave.sleep.cycles != 0 then
          issueSlotsB table inp n k is
            { st with cs := st.cs.setSlot i { sl with wave := tickSleep sl.wave } } cl out ev
        else
          let did := sl.wave.ident.dispatchId
          let held := sl.retained.isSome
          let pl := plan k i st cl sl
          let table := match pl with
            | some (cls, cm) => withOut cls cm.out table
            | none => table
          let cu := st.cs.cu
          let cs := { st.cs with slots := st.cs.slots.set! i none, cu := default }
          match (cdna5B cl k).issue table inp n sl cu with
          | .error g => .error (i, g)
          | .ok (sl', cu, s) =>
            let cs := { cs.setSlot i sl' with cu }
            let cs := match held, sl'.retained with
              | false, some r => Isa.cdna5.enqueue cs i r
              | _, _ => cs
            let st := { st with cs }
            let (st, cl, out) := match pl with
              | some (_, cm) =>
                let st := { st with bars := cm.bars }
                let (st, out) := applyComps k cm.completions st out
                let st := match cm.wake with
                  | some w => { st with cs := { st.cs with slots := wakeSlots w st.cs.slots } }
                  | none => st
                (st, cm.cl, out)
              | none => (st, cl, out)
            let (st, out, ev) := settleB k i did s st out ev
            issueSlotsB table inp n k is st cl out ev
      else issueSlotsB table inp n k is st cl out ev

/-- Step 4: the workgroups that completed in the step complete for the command processor, in
order (`notify_wg_complete` -> `mark_cluster_workgroup_complete` in serial mode).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:3078-3091 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2398-2425 @ e74d2436 -/
def flushB (k : Nat) (st : BCu c) (cl : Clusters) (out : Array Completion) :
    BCu c × Clusters × Array Completion :=
  let done := st.bars.completedWgs
  let st := { st with bars := { st.bars with completedWgs := [] } }
  done.foldl (fun (acc : BCu c × Clusters × Array Completion) key =>
    let (st, cl, out) := acc
    let (cl, comps) := cl.wgComplete key.1 key.2
    let (st, out) := applyComps k comps st out
    (st, cl, out)) (st, cl, out)

/-- One `step()` of CU `k` with its barrier work (module docstring): the CU, the cluster state,
the rounds for other CUs, the step's record. -/
def stepCuB (table : Nat → Option Exec.Cdna5.Form) (inp : WgInputs) (k : Nat) (st : BCu c)
    (cl : Clusters) : Except (Nat × Gap) (BCu c × Clusters × Array Completion × CuStep) := do
  let n := st.cs.cu.steps
  let st := { st with cs := { st.cs with cu := { st.cs.cu with steps := n + 1 } } }
  let (st, out, ev) := applyReleasesB k inp n st #[]
  let ev0 := ev.size
  let (cs, ev) ← Isa.cdna5.tickCu st.cs ev
  let st := { st with cs }
  -- Waves that ended in the pipelines' pass.
  let (st, out) := (ev.extract ev0 ev.size).foldl
    (fun (acc : BCu c × Array Completion) (i, s) =>
      match s with
      | .halted =>
        match acc.1.cs.slot? i with
        | some sl => retire k sl.wave acc.1 acc.2
        | none => acc
      | .cancelled _ =>
        match acc.1.cs.slot? i with
        | some sl => ({ acc.1 with bars := acc.1.bars.abort sl.wave.ident.dispatchId }, acc.2)
        | none => acc
      | _ => acc) (st, out)
  let (st, out, ev) := updateCuB k st out ev
  let (st, cl, out, ev) ← issueSlotsB table inp.issueInputs n k st.cs.ids st cl out ev
  let (st, cl, out) := flushB k st cl out
  return (st, cl, out, { ret := st.cs.runnable, ended := ev })

/-- At most `fuel` steps of CU `k` (`Isa.runCu` with the barrier work): stops when every wave
halted, `stop` holds, no wave is runnable, or at a gap (with the state before the step); the
ended slots with their step, and the rounds for other CUs. -/
def runCuB (table : Nat → Option Exec.Cdna5.Form) (inp : WgInputs) (k : Nat)
    (stop : BCu c → Bool) : Nat → BCu c → Clusters → Array Completion →
    Array (Nat × Nat × Status) → BCu c × Clusters × Array Completion × CuEnd ×
      Array (Nat × Nat × Status)
  | 0, st, cl, out, acc => (st, cl, out, .fuel, acc)
  | fuel + 1, st, cl, out, acc =>
    let n := st.cs.cu.steps
    match stepCuB table inp k st cl with
    | .error (i, g) => (st, cl, out, .gap i g, acc)
    | .ok (st', cl, o, r) =>
      let acc := r.ended.foldl (fun acc (i, s) => acc.push (n, i, s)) acc
      let out := out ++ o
      if st'.cs.allHalted then (st', cl, out, .done, acc)
      else if stop st' then (st', cl, out, .stopped, acc)
      else if !r.ret then (st', cl, out, .idle, acc)
      else runCuB table inp k stop fuel st' cl out acc

end RjIsa.Machine.Cdna5.Barrier
