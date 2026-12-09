-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Issue

/-!
# One `step()` of the machine

`step table inp st` is one `ComputeUnitCore::step()` (`step_impl`) with the machine's wave
resident, in native order (`docs/machine.md`, "One step"):

0. the inputs' wait-counter completions for this step (`Wavefront::release_wait_counter`: a
   satisfied `WAITCNT` runs again, a drained `ENDING` halts);
1. `tick_pipelines`: a retained memory request is re-initiated first (`retryStep`); a completion
   releases its counters and resumes the wave, a failure cancels the dispatch;
2. `update_wf_states`: the cycle counter advances; a satisfied `WAITCNT` runs, a drained `ENDING`
   halts, a `BARRIER` is released when the inputs complete the workgroup barrier;
3. the slot loop: a RUNNING, unpaused wave burns one sleep cycle (`tick_sleep`), or issues:
   fetch (`RjIsa.Machine.Fetch`; a fault is offered to the memory-violation handler, which
   declines, and cancels the dispatch), decode (a failure reports `DecodeFailure`, is offered to
   the execution-failure handler and cancels the dispatch), then `aluIssue` with the clocks read
   from the inputs' streams (`Step.issueEnv`'s clocks and cursor,
   `RjIsa.Verify.Machine.aluIssue_of_issueEnv`), or `memIssue` for a memory class.

Every handler the CU offers something to declines (`docs/machine.md`, "Handlers"), as in the O2
recorder; what was offered is recorded in the slot's `Obs`.

`run table inp n st` takes at most `n` steps and stops when a step leaves the wave not live or
the step returns `false` (`has_runnable_wfs`), keeping the step records.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4204-4356 @ e74d2436
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Exec.Cdna4 RjIsa.Mem

variable {c : WaveConfig}

/-- `Wavefront::release_wait_counter`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:397-405 @ e74d2436 -/
def releaseCounter (s : WaveState c) (t : WaitCounterType) : WaveState c :=
  let s := { s with wait := s.wait.decrement t }
  let s := if s.run == .waitcnt && s.waitTarget.satisfied s.wait then s.setRunState .running else s
  if s.run == .ending && s.wait.empty then s.setRunState .halted else s

/-- The first pass of `update_waiting_wfs` for one wave, then the barrier pass (`barrier`: the
workgroup barrier completes this step).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2883-2994 @ e74d2436 -/
def updateWave (barrier : Bool) (s : WaveState c) : WaveState c :=
  let s := if s.run == .waitcnt && s.waitTarget.satisfied s.wait then s.setRunState .running
    else if s.run == .ending && s.wait.empty then s.setRunState .halted
    else s
  if s.run == .barrier && barrier then s.setRunState .running else s

/-- `Wavefront::tick_sleep`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1003-1007 @ e74d2436 -/
def tickSleep (s : WaveState c) : WaveState c :=
  if s.sleep.cycles == BitVec.allOnes 32 then s
  else { s with sleep := { s.sleep with cycles := s.sleep.cycles - 1 } }

/-- Cancel the dispatch (`abort_dispatch`, `handle_terminal_vm_fault`): the wave halts where it
stands. -/
def cancel (sl : Slot c) : Slot c :=
  { sl with wave := sl.wave.setRunState .halted, cancelled := true }

/-- The status of a finished memory issue. -/
def doneStatus (d : Issue.Done c) : Status :=
  if d.fx.cancelled then .cancelled d.post.execError.isNone else .live

/-- Record what the CU offered for a finished memory issue. -/
def obsOfTrace (o : Obs) (t : Issue.Trace) : Obs :=
  { o with memviol := o.memviol ++ t.memviol,
           executionFailures := o.executionFailures + t.executionFailures }

/-- `tick_pipelines` for the slot's retained request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1682-1697 @ e74d2436 -/
def tick (sl : Slot c) (m : MemSys) : Except Gap (Slot c × MemSys × Status) :=
  match sl.retained with
  | none => .ok (sl, m, .live)
  | some r =>
    match retryStep r.tokens r.issuePc sl.wave r.pending m {} {} with
    | .error g => .error g
    | .ok (.waiting p m) => .ok ({ sl with retained := some { r with pending := p } }, m, .live)
    | .ok (.completed s m) => .ok ({ sl with wave := s, retained := none }, m, .live)
    | .ok (.failed d) =>
      .ok ({ sl with wave := d.post, retained := none, cancelled := true,
                     obs := obsOfTrace sl.obs d.trace }, d.mem, doneStatus d)

/-- The clocks an instruction issued now reads, from the inputs' streams. -/
def withClocks (inp : Inputs) (k : EnvCursor) (s : WaveState c) : WaveState c :=
  { s with cu := { s.cu with shaderCycles := inp.env.shaderCycles k.shaderCycles,
                             realtime := inp.env.realtime k.realtime } }

/-- `issue_instruction` for the slot's wave at step `n` (step 3 of the module docstring): the fetch
and its fault, the decode and its failure, then the issue by class.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3254-3366 @ e74d2436 -/
def issue (table : Nat → Option Form) (inp : Inputs) (n : Nat) (sl : Slot c) (cu : Cu) :
    Except Gap (Slot c × Cu × Status) :=
  let s := sl.wave
  match fetch cu.icache cu.mem.vm s.pc.toNat with
  | .error vm =>
    let o := { sl.obs with memviol := sl.obs.memviol.push (s.pc.toNat, false, s.pc.toNat) }
    .ok (cancel { sl with obs := o }, { cu with mem := { cu.mem with vm } }, .cancelled true)
  | .ok (w, ic, vm) =>
    let cu := { cu with icache := ic, mem := { cu.mem with vm } }
    match Decode.decodeWindow w with
    | .error _ =>
      let o := { sl.obs with executionFailures := sl.obs.executionFailures + 1 }
      .ok (cancel { sl with wave := s.reportExecError .decodeFailure, obs := o }, cu,
        .cancelled false)
    | .ok (i, _) =>
      let o := match reachesExecute w s table with
        | some i => { sl.obs with executed := sl.obs.executed.push (n, s.pc, i.mnemonic) }
        | none => sl.obs
      let sl := { sl with obs := o }
      if isMemClass i.cls then
        -- The memory system leaves `cu` for the issue, so that the issue updates it in place.
        let mem := cu.mem
        let cu := { cu with mem := default }
        match memIssue c table w s mem with
        | .error g => .error g
        | .ok (.done d) =>
          .ok ({ sl with wave := d.post, cancelled := d.fx.cancelled,
                         obs := obsOfTrace sl.obs d.trace },
            { cu with mem := d.mem }, doneStatus d)
        | .ok (.retained s r m _ _) =>
          .ok ({ sl with wave := s, retained := some r }, { cu with mem := m }, .live)
      else
        let k := cu.cursor
        match aluIssue c w (withClocks inp k s) table with
        | .gap g => .error g
        | .done t fx _ =>
          let (nc, nr) := Step.clockReads fx.events
          let o := { sl.obs with
            trapEntries := sl.obs.trapEntries + fx.trapEntries,
            sendmsg := sl.obs.sendmsg ++ fx.sendmsg.toArray,
            aluExceptions := sl.obs.aluExceptions ++ fx.aluExceptions.toArray,
            executionFailures := sl.obs.executionFailures + (if fx.cancelled then 1 else 0),
            cycleReads := sl.obs.cycleReads ++ (Array.replicate nc cu.cycle) }
          let cu := { cu with
            cursor := { k with shaderCycles := k.shaderCycles + nc, realtime := k.realtime + nr },
            icache := if fx.events.any invalidatesICache then {} else cu.icache }
          let st : Status := if fx.cancelled then .cancelled false
            else if fx.halted then .halted else .live
          .ok ({ sl with wave := t, cancelled := fx.cancelled, obs := o }, cu, st)

/-- The memory system out of the CU, a placeholder in its place. A call the compiler does not
inline: the reference's `let mem := cu.mem; let cu := { cu with mem := default }` is compiled
after the memory issue (the updated `cu` is only used once the issue succeeds), so the issue ran
with the memory system shared and every access copied the address space's log and the LDS. -/
@[noinline] def Cu.takeMem (cu : Cu) : MemSys × Cu := (cu.mem, { cu with mem := default })

/-- `issue` with the slot taken apart first: the reference reads `sl.wave` and `sl.obs` while
`sl` stays live, so the issue's first write to the wave copies its register file and every
instruction copies the slot's whole `executed` log (quadratic in a wave's instructions). The
memory system leaves the CU through `Cu.takeMem`. -/
def issueF (table : Nat → Option Form) (inp : Inputs) (n : Nat) (sl : Slot c) (cu : Cu) :
    Except Gap (Slot c × Cu × Status) :=
  match sl with
  | ⟨s, ret, can, obs⟩ =>
  match fetch cu.icache cu.mem.vm s.pc.toNat with
  | .error vm =>
    let o := { obs with memviol := obs.memviol.push (s.pc.toNat, false, s.pc.toNat) }
    .ok (cancel ⟨s, ret, can, o⟩, { cu with mem := { cu.mem with vm } }, .cancelled true)
  | .ok (w, ic, vm) =>
    let cu := { cu with icache := ic, mem := { cu.mem with vm } }
    match Decode.decodeWindow w with
    | .error _ =>
      let o := { obs with executionFailures := obs.executionFailures + 1 }
      .ok (cancel ⟨s.reportExecError .decodeFailure, ret, can, o⟩, cu, .cancelled false)
    | .ok (i, _) =>
      let obs := match reachesExecute w s table with
        | some i => { obs with executed := obs.executed.push (n, s.pc, i.mnemonic) }
        | none => obs
      if isMemClass i.cls then
        let (mem, cu) := cu.takeMem
        match memIssue c table w s mem with
        | .error g => .error g
        | .ok (.done d) =>
          .ok (⟨d.post, ret, d.fx.cancelled, obsOfTrace obs d.trace⟩, { cu with mem := d.mem },
            doneStatus d)
        | .ok (.retained s r m _ _) => .ok (⟨s, some r, can, obs⟩, { cu with mem := m }, .live)
      else
        let k := cu.cursor
        match aluIssue c w (withClocks inp k s) table with
        | .gap g => .error g
        | .done t fx _ =>
          let (nc, nr) := Step.clockReads fx.events
          let o := { obs with
            trapEntries := obs.trapEntries + fx.trapEntries,
            sendmsg := obs.sendmsg ++ fx.sendmsg.toArray,
            aluExceptions := obs.aluExceptions ++ fx.aluExceptions.toArray,
            executionFailures := obs.executionFailures + (if fx.cancelled then 1 else 0),
            cycleReads := obs.cycleReads ++ (Array.replicate nc cu.cycle) }
          let cu := { cu with
            cursor := { k with shaderCycles := k.shaderCycles + nc, realtime := k.realtime + nr },
            icache := if fx.events.any invalidatesICache then {} else cu.icache }
          let st : Status := if fx.cancelled then .cancelled false
            else if fx.halted then .halted else .live
          .ok (⟨t, ret, fx.cancelled, o⟩, cu, st)

@[csimp] theorem issue_csimp : @issue = @issueF := by
  funext c table inp n sl cu
  cases sl
  rfl

/-- One `step()` (module docstring). On a gap the state is the one that could not be stepped. -/
def step (table : Nat → Option Form) (inp : Inputs) (st : State c) : State c × Status :=
  let n := st.cu.steps
  let cu := { st.cu with steps := n + 1 }
  let sl := st.slot
  if sl.wave.isHalted then ({ slot := sl, cu := { cu with cycle := cu.cycle + 1 } }, .halted)
  else
  let sl := { sl with wave := (inp.releases n).foldl releaseCounter sl.wave }
  if sl.wave.isHalted then ({ slot := sl, cu := { cu with cycle := cu.cycle + 1 } }, .halted)
  else
  match tick sl cu.mem with
  | .error g => (st, .gap g)
  | .ok (sl, mem, ts) =>
    let cu := { cu with mem, cycle := cu.cycle + 1 }
    if !ts.isLive then ({ slot := sl, cu }, ts)
    else
    let sl := { sl with wave := updateWave (inp.barrier n) sl.wave }
    if sl.wave.isHalted then ({ slot := sl, cu }, .halted)
    else if sl.wave.run == .running && !sl.wave.debugPaused then
      if sl.wave.sleep.cycles != 0 then
        ({ slot := { sl with wave := tickSleep sl.wave }, cu }, .live)
      else
        match issue table inp n sl cu with
        | .error g => (st, .gap g)
        | .ok (sl, cu, s) => ({ slot := sl, cu }, s)
    else ({ slot := sl, cu }, .live)

/-- The record of a step that left `st` with status `s` (`StepRec`). -/
def stepRec (st : State c) : Status → StepRec
  | .halted => { ret := false, run := .state .halted }
  | .cancelled _ => { ret := false, run := .cancelled }
  | _ =>
    let w := st.slot.wave
    { ret := Step.runnable w, run := .state w.run, pc := w.pc, wait := w.wait,
      sleep := w.sleep.cycles }

/-- How a run ended: the last step's status, or `budget` (`n` steps, the wave still live), or
`idle` (a live step returned `false`). -/
inductive RunEnd where
  | status (s : Status)
  | budget
  | idle
  deriving Repr

/-- At most `n` steps from `st`, with the step records (module docstring). -/
def run (table : Nat → Option Form) (inp : Inputs) : Nat → State c → Array StepRec →
    State c × RunEnd × Array StepRec
  | 0, st, recs => (st, .budget, recs)
  | n + 1, st, recs =>
    let (st', s) := step table inp st
    match s with
    | .gap g => (st', .status (.gap g), recs)
    | .live =>
      let r := stepRec st' .live
      if r.ret then run table inp n st' (recs.push r) else (st', .idle, recs.push r)
    | s => (st', .status s, recs.push (stepRec st' s))

end RjIsa.Machine
