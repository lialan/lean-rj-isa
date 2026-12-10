-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Step

/-!
# A compute unit with several resident waves

`CuState c` is one CU with the waves of its resident workgroups (`docs/machine.md`,
"Workgroups"): the wave slots (`wfs_`, slot `i` is `slots[i]`, `none` for a slot never dispatched)
over the shared CU state `Cu` (memory system, LDS, instruction cache, cycle counter, clock cursor),
and the queues of the memory pipelines that hold retained requests. One `stepCu` is one
`ComputeUnitCore::step()` (`step_impl`) with every resident wave, in native order:

0. the inputs' wait-counter completions for this step, per slot (`release_wait_counter`);
1. `tick_pipelines`: the scalar, then the global pipeline re-initiate their retained requests in
   queue order (`MemoryPipeline::retry_entries`): an entry still `unavailable` goes to the back of
   its queue, a completion resumes its wave, a failure cancels the dispatch and ends the pipeline's
   pass (the pass `return`s after the fault handler);
2. `update_wf_states`: the cycle counter advances; the first pass of `update_waiting_wfs` per slot
   (a satisfied `WAITCNT` runs, a drained `ENDING` halts), then the barrier pass: a wave waiting at
   `s_barrier` whose workgroup's live waves (same dispatch and workgroup id, not halted) all wait at
   it releases them all;
3. the slot loop in slot order: a RUNNING, unpaused wave burns one sleep cycle or issues
   (`RjIsa.Machine.issue`, the single-wave machine's issue, threading the shared `Cu`); an issue
   that cancels the dispatch (`abort_dispatch`) cancels every live wave of the same dispatch on the
   CU (`onAmdgpuWavefrontCancelled`), which then issue nothing.

The step returns `has_runnable_wfs` and the slots whose wave ended in it (halted or cancelled),
in the order they ended. Every wave of one `CuState` has the configuration `c` (one kernel).

The single-wave machine (`RjIsa.Machine.step`) is the one-slot case with the workgroup barrier
always complete (`RjIsa.Verify.Workgroup`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4204-4356 @ e74d2436
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Exec.Cdna4 RjIsa.Mem

variable {c : WaveConfig}

/-- Inputs from outside a CU with several waves: the clock streams and the wait-counter
completions of operations outside the machine, before step `n`, for slot `i`. The workgroup
barrier is not an input: the CU computes it. -/
structure WgInputs where
  env : Env := Env.default
  releases : Nat → Nat → List WaitCounterType := fun _ _ => []
  /-- The gfx1250 CU values outside `CuView` (`Inputs.cuValues`). -/
  cuValues : Nat → WaveIdent → Option Exec.Cdna5.CuInputs := fun _ _ => none

/-- The inputs of a single-wave machine in slot `k`. -/
def WgInputs.ofInputs (k : Nat) (inp : Inputs) : WgInputs :=
  { env := inp.env, releases := fun n i => if i = k then inp.releases n else [],
    cuValues := inp.cuValues }

/-- The issue's view of the inputs: the clock streams and the gfx1250 CU values. -/
def WgInputs.issueInputs (inp : WgInputs) : Inputs := { env := inp.env, cuValues := inp.cuValues }

/-- A CU with its resident waves and the retained-request queues of its scalar and global memory
pipelines (slot ids in queue order; an entry whose slot no longer retains a request is dropped
when it is reached, as an entry of a freed wave generation is), and of its tensor DMA pipeline
(gfx1250; empty on gfx950). `P` is the ISA's retained request (`Machine.Isa.Pend`); `CuState` is
the cdna4 one. -/
structure CuStateOf (P : Type) (c : WaveConfig) where
  slots : Array (Option (SlotOf P c))
  cu : Cu
  scalarQ : List Nat := []
  globalQ : List Nat := []
  tensorQ : List Nat := []

/-- The cdna4 CU state. -/
abbrev CuState (c : WaveConfig) := CuStateOf Pending c

/-- What one `step()` did: its return value (`has_runnable_wfs`) and the slots whose wave halted
or was cancelled in it, in order, with the status. -/
structure CuStep where
  ret : Bool
  ended : Array (Nat × Status)
  deriving Repr

instance : Inhabited Cu := ⟨{ mem := default }⟩

/-! The CU state over any retained request (`RjIsa.Machine.Isa`): the slot accessors of
`CuState` below, for `CuStateOf P c`. -/

section
variable {P : Type}

namespace CuStateOf

/-- The wave in slot `i` (`CuState.slot?`). -/
def slot? (st : CuStateOf P c) (i : Nat) : Option (SlotOf P c) := st.slots[i]?.bind id

/-- Replace slot `i` (`CuState.setSlot`). -/
def setSlot (st : CuStateOf P c) (i : Nat) (sl : SlotOf P c) : CuStateOf P c :=
  { st with slots := st.slots.set! i (some sl) }

/-- Slot ids in slot order (`CuState.ids`). -/
def ids (st : CuStateOf P c) : List Nat := List.range st.slots.size

/-- `has_runnable_wfs` (`CuState.runnable`). -/
def runnable (st : CuStateOf P c) : Bool :=
  st.slots.any fun o => match o with
    | some sl => Step.runnable sl.wave
    | none => false

/-- Every dispatched wave has halted (`CuState.allHalted`). -/
def allHalted (st : CuStateOf P c) : Bool :=
  st.slots.all fun o => match o with
    | some sl => sl.wave.isHalted
    | none => true

/-- The CU state and slot `i` out of `st` for an issue (`CuState.takeForIssue`). -/
@[noinline] def takeForIssue (st : CuStateOf P c) (i : Nat) : Cu × CuStateOf P c :=
  (st.cu, { st with slots := st.slots.set! i none, cu := default })

/-- The step count of a CU state, with the state (`CuState.stepsOf`). -/
@[noinline] def stepsOf (st : CuStateOf P c) : Nat × CuStateOf P c := (st.cu.steps, st)

end CuStateOf

instance (priority := low) : Inhabited (CuStateOf P c) :=
  ⟨{ slots := #[], cu := { mem := default } }⟩

/-- The slot's dispatch id and whether it retains a request, with the slot (`Slot.keys`). -/
@[noinline] def SlotOf.keys (sl : SlotOf P c) : BitVec 32 × Bool × SlotOf P c :=
  (sl.wave.ident.dispatchId, sl.retained.isSome, sl)

end

namespace CuState

/-- The wave in slot `i`, if one was dispatched there. -/
def slot? (st : CuState c) (i : Nat) : Option (Slot c) := st.slots[i]?.bind id

/-- Replace slot `i`. -/
def setSlot (st : CuState c) (i : Nat) (sl : Slot c) : CuState c :=
  { st with slots := st.slots.set! i (some sl) }

/-- Slot ids in slot order. -/
def ids (st : CuState c) : List Nat := List.range st.slots.size

/-- `has_runnable_wfs`: a resident wave is neither halted nor paused. -/
def runnable (st : CuState c) : Bool :=
  st.slots.any fun o => match o with
    | some sl => Step.runnable sl.wave
    | none => false

/-- Every dispatched wave has halted (retired or cancelled). -/
def allHalted (st : CuState c) : Bool :=
  st.slots.all fun o => match o with
    | some sl => sl.wave.isHalted
    | none => true

/-- Queue slot `i`'s newly retained request at the back of its pipeline's queue: a scalar request
in the scalar pipeline, a vector one in the global pipeline (an LDS access is never
`unavailable`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:199-252 @ e74d2436 -/
def enqueue (st : CuState c) (i : Nat) (r : Retained) : CuState c :=
  match r.pending with
  | .scalar _ => { st with scalarQ := st.scalarQ ++ [i] }
  | .vector _ => { st with globalQ := st.globalQ ++ [i] }

end CuState

/-- `abort_dispatch` on this CU: every wave of dispatch `did` that has not halted is cancelled
where it stands (`onAmdgpuWavefrontCancelled`, `free_wavefront_resources` drops its retained
request); each is reported with `st` (the status of the cancel that caused it).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1571-1590 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1006-1041 @ e74d2436 -/
def abortDispatch (did : BitVec 32) (s : Status) (st : CuState c) (ev : Array (Nat × Status)) :
    CuState c × Array (Nat × Status) :=
  st.ids.foldl (fun (acc : CuState c × Array (Nat × Status)) i =>
    match acc.1.slot? i with
    | some sl =>
      if !sl.wave.isHalted && sl.wave.ident.dispatchId == did then
        (acc.1.setSlot i { cancel sl with retained := none }, acc.2.push (i, s))
      else acc
    | none => acc) (st, ev)

/-- Record a slot's non-live status; a cancel aborts the wave's dispatch on the CU. -/
def settle (i : Nat) (did : BitVec 32) (s : Status) (st : CuState c) (ev : Array (Nat × Status)) :
    CuState c × Array (Nat × Status) :=
  match s with
  | .live => (st, ev)
  | .cancelled _ => abortDispatch did s st (ev.push (i, s))
  | s => (st, ev.push (i, s))

/-- Step 0: the inputs' completions for step `n`, per live slot. -/
def applyReleases (inp : WgInputs) (n : Nat) (st : CuState c) :
    CuState c × Array (Nat × Status) :=
  st.ids.foldl (fun (acc : CuState c × Array (Nat × Status)) i =>
    match acc.1.slot? i with
    | some sl =>
      if sl.wave.isHalted then acc
      else
        let w := (inp.releases n i).foldl releaseCounter sl.wave
        (acc.1.setSlot i { sl with wave := w }, if w.isHalted then acc.2.push (i, .halted) else acc.2)
    | none => acc) (st, #[])

/-- One pass of `MemoryPipeline::retry_entries` over a queue: each entry present when the pass
starts is re-initiated once (`Machine.tick`); one still `unavailable` goes to the back (`back`),
a completed one leaves the queue, a failure cancels its dispatch and ends the pass with the rest
of the queue in front of the entries already pushed back. Fuel: the queue length.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:419-479 @ e74d2436 -/
def retryPass : Nat → List Nat → List Nat → CuState c → Array (Nat × Status) →
    Except (Nat × Gap) (List Nat × CuState c × Array (Nat × Status))
  | 0, q, back, st, ev => .ok (q ++ back, st, ev)
  | _ + 1, [], back, st, ev => .ok (back, st, ev)
  | k + 1, i :: q, back, st, ev =>
    match st.slot? i with
    | none => retryPass k q back st ev
    | some sl =>
      match sl.retained with
      | none => retryPass k q back st ev
      | some _ =>
        -- The slot and the memory system leave `st` for the retry, so that it updates them in
        -- place.
        let did := sl.wave.ident.dispatchId
        let mem := st.cu.mem
        let st : CuState c :=
          { st with slots := st.slots.set! i none, cu := { st.cu with mem := default } }
        match tick sl mem with
        | .error g => .error (i, g)
        | .ok (sl', mem, s) =>
          let st := { st.setSlot i sl' with cu := { st.cu with mem } }
          if !s.isLive then
            let (st, ev) := settle i did s st ev
            .ok (q ++ back, st, ev)
          else if sl'.retained.isSome then retryPass k q (back ++ [i]) st ev
          else retryPass k q back st ev

/-- Step 1: `tick_pipelines`, the scalar pipeline, then the global one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1682-1697 @ e74d2436 -/
def tickCu (st : CuState c) (ev : Array (Nat × Status)) :
    Except (Nat × Gap) (CuState c × Array (Nat × Status)) := do
  let (sq, st, ev) ← retryPass st.scalarQ.length st.scalarQ [] st ev
  let st := { st with scalarQ := sq }
  let (gq, st, ev) ← retryPass st.globalQ.length st.globalQ [] st ev
  return ({ st with globalQ := gq }, ev)

/-- The first pass of `update_waiting_wfs` for one wave: a satisfied `WAITCNT` runs, a drained
`ENDING` halts (`updateWave` without its barrier part).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2908-2929 @ e74d2436 -/
def updateFirst (s : WaveState c) : WaveState c :=
  if s.run == .waitcnt && s.waitTarget.satisfied s.wait then s.setRunState .running
  else if s.run == .ending && s.wait.empty then s.setRunState .halted
  else s

/-- The wave waits at a workgroup barrier (`BARRIER` with no split-barrier bit awaited). -/
def atBarrier (s : WaveState c) : Bool := s.run == .barrier && s.barrier.waitingBit.isNone

/-- Two waves of the same workgroup: same dispatch id and workgroup id. -/
def sameWorkgroup (a b : WaveState c) : Bool :=
  a.ident.dispatchId == b.ident.dispatchId && a.ident.wgId == b.ident.wgId

/-- Every wave of `s`'s workgroup on the CU has halted or waits at the barrier. -/
def barrierComplete (slots : Array (Option (Slot c))) (s : WaveState c) : Bool :=
  slots.all fun o => match o with
    | some t => !sameWorkgroup s t.wave || t.wave.isHalted || atBarrier t.wave
    | none => true

/-- Release every wave of `s`'s workgroup waiting at the barrier. -/
def releaseBarrier (slots : Array (Option (Slot c))) (s : WaveState c) :
    Array (Option (Slot c)) :=
  slots.map fun o => o.map fun t =>
    if sameWorkgroup s t.wave && atBarrier t.wave then { t with wave := t.wave.setRunState .running }
    else t

/-- The barrier pass of `update_waiting_wfs`, slot by slot.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2931-2981 @ e74d2436 -/
def barrierPass (slots : Array (Option (Slot c))) : Array (Option (Slot c)) :=
  (List.range slots.size).foldl (fun slots i =>
    match slots[i]?.bind id with
    | some sl =>
      if atBarrier sl.wave && barrierComplete slots sl.wave then releaseBarrier slots sl.wave
      else slots
    | none => slots) slots

/-- Step 2: `update_wf_states`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2883-2906 @ e74d2436 -/
def updateCu (st : CuState c) (ev : Array (Nat × Status)) : CuState c × Array (Nat × Status) :=
  let (st, ev) := st.ids.foldl (fun (acc : CuState c × Array (Nat × Status)) i =>
    match acc.1.slot? i with
    | some sl =>
      if sl.wave.isHalted then acc
      else
        let w := updateFirst sl.wave
        (acc.1.setSlot i { sl with wave := w }, if w.isHalted then acc.2.push (i, .halted) else acc.2)
    | none => acc) ({ st with cu := { st.cu with cycle := st.cu.cycle + 1 } }, ev)
  ({ st with slots := barrierPass st.slots }, ev)

/-- Step 3: the slot loop of `step_impl` over `is` (slot ids in order).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4218-4321 @ e74d2436 -/
def issueSlots (table : Nat → Option Form) (inp : Inputs) (n : Nat) :
    List Nat → CuState c → Array (Nat × Status) →
    Except (Nat × Gap) (CuState c × Array (Nat × Status))
  | [], st, ev => .ok (st, ev)
  | i :: is, st, ev =>
    match st.slot? i with
    | none => issueSlots table inp n is st ev
    | some sl =>
      if sl.wave.run == .running && !sl.wave.debugPaused then
        if sl.wave.sleep.cycles != 0 then
          issueSlots table inp n is (st.setSlot i { sl with wave := tickSleep sl.wave }) ev
        else
          -- The slot and the CU state leave `st` for the issue, so that it updates them in place.
          let did := sl.wave.ident.dispatchId
          let held := sl.retained.isSome
          let cu := st.cu
          let st : CuState c := { st with slots := st.slots.set! i none, cu := default }
          match issue table inp n sl cu with
          | .error g => .error (i, g)
          | .ok (sl', cu, s) =>
            let st := { st.setSlot i sl' with cu }
            let st := match held, sl'.retained with
              | false, some r => st.enqueue i r
              | _, _ => st
            let (st, ev) := settle i did s st ev
            issueSlots table inp n is st ev
      else issueSlots table inp n is st ev

/-- The CU state and slot `i` out of `st` for an issue: the CU (`st.cu`) and the state with slot
`i` empty and a placeholder CU. A call the compiler does not inline: the reference's
`{ st with slots := st.slots.set! i none, cu := default }` is only used once the issue succeeds,
so it is compiled after the issue, and the issue ran with the slot (its wave and observations),
the memory system and the LDS shared: every instruction copied the wave's `executed` log and its
register file, every memory instruction the address space's access log, every LDS store the
LDS. -/
@[noinline] def CuState.takeForIssue (st : CuState c) (i : Nat) : Cu × CuState c :=
  (st.cu, { st with slots := st.slots.set! i none, cu := default })

/-- The slot's dispatch id and whether it retains a request, with the slot. A call the compiler
does not inline: in the reference both are read from `sl` but only used once the issue succeeded,
so they are compiled after the issue and keep `sl` (with its wave and observations) shared
during it. -/
@[noinline] def Slot.keys (sl : Slot c) : BitVec 32 × Bool × Slot c :=
  (sl.wave.ident.dispatchId, sl.retained.isSome, sl)

/-- `issueSlots` with the slot's keys read through `Slot.keys` and the slot and the CU state taken
out through `CuState.takeForIssue`. -/
def issueSlotsF (table : Nat → Option Form) (inp : Inputs) (n : Nat) :
    List Nat → CuState c → Array (Nat × Status) →
    Except (Nat × Gap) (CuState c × Array (Nat × Status))
  | [], st, ev => .ok (st, ev)
  | i :: is, st, ev =>
    match st.slot? i with
    | none => issueSlotsF table inp n is st ev
    | some sl =>
      if sl.wave.run == .running && !sl.wave.debugPaused then
        if sl.wave.sleep.cycles != 0 then
          issueSlotsF table inp n is (st.setSlot i { sl with wave := tickSleep sl.wave }) ev
        else
          let (did, held, sl) := sl.keys
          let (cu, st) := st.takeForIssue i
          match issue table inp n sl cu with
          | .error g => .error (i, g)
          | .ok (sl', cu, s) =>
            let st := { st.setSlot i sl' with cu }
            let st := match held, sl'.retained with
              | false, some r => st.enqueue i r
              | _, _ => st
            let (st, ev) := settle i did s st ev
            issueSlotsF table inp n is st ev
      else issueSlotsF table inp n is st ev

theorem issueSlotsF_eq (table : Nat → Option Form) (inp : Inputs) (n : Nat) :
    ∀ (is : List Nat) (st : CuState c) (ev : Array (Nat × Status)),
      issueSlotsF table inp n is st ev = issueSlots table inp n is st ev
  | [], _, _ => rfl
  | i :: is, st, ev => by
    simp only [issueSlotsF, issueSlots, issueSlotsF_eq table inp n is]
    rfl

@[csimp] theorem issueSlots_csimp : @issueSlots = @issueSlotsF := by
  funext c table inp n is st ev
  exact (issueSlotsF_eq table inp n is st ev).symm

/-- One `step()` of the CU (module docstring). A gap reports the slot and the gap, without a state
(the step updates the memory system in place, so the state before the step is not kept). -/
def stepCu (table : Nat → Option Form) (inp : WgInputs) (st : CuState c) :
    Except (Nat × Gap) (CuState c × CuStep) := do
  let n := st.cu.steps
  let st := { st with cu := { st.cu with steps := n + 1 } }
  let (st, ev) := applyReleases inp n st
  let (st, ev) ← tickCu st ev
  let (st, ev) := updateCu st ev
  let (st, ev) ← issueSlots table inp.issueInputs n st.ids st ev
  return (st, { ret := st.runnable, ended := ev })

/-- How a CU run ended: every dispatched wave halted (`done`), the caller's stop condition held
(`stopped`), a gap at a slot, no runnable wave left with some not halted (`idle`), or the fuel ran
out. -/
inductive CuEnd where
  | done
  | stopped
  | gap (slot : Nat) (g : Gap)
  | idle
  | fuel
  deriving Repr

instance : Inhabited (CuState c) := ⟨{ slots := #[], cu := { mem := default } }⟩

/-- At most `fuel` steps of the CU, stopping once `stop` holds after a step (or every wave
halted, or no wave is runnable); the ended slots of every step, with the step index. A gap ends
the run with an empty CU in place of the state that could not be stepped: the run does not keep
the state before each step, so that the step updates the memory system in place. -/
def runCu (table : Nat → Option Form) (inp : WgInputs) (stop : CuState c → Bool) :
    Nat → CuState c → Array (Nat × Nat × Status) → CuState c × CuEnd × Array (Nat × Nat × Status)
  | 0, st, acc => (st, .fuel, acc)
  | fuel + 1, st, acc =>
    let n := st.cu.steps
    match stepCu table inp st with
    | .error (i, g) => (default, .gap i g, acc)
    | .ok (st', r) =>
      let acc := r.ended.foldl (fun acc (i, s) => acc.push (n, i, s)) acc
      if st'.allHalted then (st', .done, acc)
      else if stop st' then (st', .stopped, acc)
      else if !r.ret then (st', .idle, acc)
      else runCu table inp stop fuel st' acc

/-- The step count of a CU state, with the state. A call the compiler does not inline: in `runCu`
the count is read from `st` but only used once the step succeeded, so it is compiled after the
step and keeps `st` shared during it (every update of the step then copied what it changed: the
wave's register file and observations, the address space's log, the LDS). -/
@[noinline] def CuState.stepsOf (st : CuState c) : Nat × CuState c := (st.cu.steps, st)

/-- `runCu` with the step count read through `CuState.stepsOf`. -/
def runCuF (table : Nat → Option Form) (inp : WgInputs) (stop : CuState c → Bool) :
    Nat → CuState c → Array (Nat × Nat × Status) → CuState c × CuEnd × Array (Nat × Nat × Status)
  | 0, st, acc => (st, .fuel, acc)
  | fuel + 1, st, acc =>
    let (n, st) := st.stepsOf
    match stepCu table inp st with
    | .error (i, g) => (default, .gap i g, acc)
    | .ok (st', r) =>
      let acc := r.ended.foldl (fun acc (i, s) => acc.push (n, i, s)) acc
      if st'.allHalted then (st', .done, acc)
      else if stop st' then (st', .stopped, acc)
      else if !r.ret then (st', .idle, acc)
      else runCuF table inp stop fuel st' acc

theorem runCuF_eq (table : Nat → Option Form) (inp : WgInputs) (stop : CuState c → Bool) :
    ∀ (fuel : Nat) (st : CuState c) (acc : Array (Nat × Nat × Status)),
      runCuF table inp stop fuel st acc = runCu table inp stop fuel st acc
  | 0, _, _ => rfl
  | fuel + 1, st, acc => by
    simp only [runCuF, runCu, runCuF_eq table inp stop fuel]
    rfl

@[csimp] theorem runCu_csimp : @runCu = @runCuF := by
  funext c table inp stop fuel st acc
  exact (runCuF_eq table inp stop fuel st acc).symm

end RjIsa.Machine
