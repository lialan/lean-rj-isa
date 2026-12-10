-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Step

/-!
# The ISA bundle and the one-wave machine over it

The machine of `RjIsa.Machine.{Fetch,Issue,Step}` was written for gfx950. Most of it is the
compute unit (`ComputeUnitCore`), which rocjitsu shares between the ISA families: the slot, the
instruction cache and the fetch, the pipelines' retry, `update_wf_states`, the sleep, the step
records. What depends on the ISA is collected in `Isa`:

* the decoder (`decode`, the instruction's class `cls` and `mnemonic`), the class table type
  `Form` and its default table (`table`), and the locked step (`locked`, `execute_instruction_locked`
  on a decoded instruction);
* the issue paths the machine composes: `aluIssue` (an ALU or control class at the issue boundary,
  with the declining ALU exception handler), `memIssue` (the first `step()` of a memory class),
  `retryStep` (one re-initiation of a retained request), `reachesExecute` (the before-execute hook),
  `isMemClass`;
* the in-flight memory request a pipeline retains (`Pend`) and its pipeline (`pendScalar`,
  `pendTensor`), and whether the CU has a tensor DMA pipeline (`tensorPipe`, gfx1250);
* what happens before the fetch (`preIssue`: gfx1250 delivers a pending memory trap there);
* the table an ALU or control class issues with (`issueTable`: gfx1250 puts the CU values of
  `Inputs.cuValues` into the bodies that read them; gfx950 the table as it is);
* the wave size and the lane mask width the ISA runs (informational: the machine reads them from the
  wave's `WaveConfig`).

`Isa.tick`, `Isa.issue`, `Isa.step` and `Isa.run` are `RjIsa.Machine.tick`, `issue`, `step` and
`run` with the ISA's paths in place of gfx950's. `Isa.cdna4` is gfx950: its machine is the gfx950
machine (`cdna4_tick`, `cdna4_issue`, `cdna4_step`, `cdna4_run`), whose definitions and lemmas are
unchanged; the cdna4 state types (`Slot`, `State`, `Retained`, `MemStep`, `RetryStep`) are the
generic ones at `Pend := Mem.Pending`. The gfx1250 instance is `Isa.cdna5` (`RjIsa.Machine.Cdna5.Isa`).

A program of an ISA `I` runs as on cdna4:
`I.run I.table inp n { slot := { wave := s }, cu := { mem := m } } #[]` for a wave `s` whose
configuration is of `I.family`.
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Mem

/-- What the machine needs of an ISA (module docstring). -/
structure Isa where
  /-- A short name (`cdna4`, `cdna5`). -/
  name : String
  /-- The ISA family of the waves this bundle runs. -/
  family : IsaFamily
  /-- Lanes per wave. -/
  waveSize : Nat
  /-- Bits of the lane masks (EXEC, VCC) the ISA's instructions read. -/
  laneMaskBits : Nat
  /-- A covered class. -/
  Form : Type
  /-- A decoded instruction. -/
  Inst : Type
  /-- A memory request in flight on a pipeline (what a retained request holds). -/
  Pend : Type
  /-- The class table the ISA's oracles use. -/
  table : Nat → Option Form
  /-- `Decoder::decode_window`: the instruction and its length in words. -/
  decode : Array (BitVec 32) → Except String (Inst × Nat)
  /-- The class id of a decoded instruction. -/
  cls : Inst → Nat
  /-- The mnemonic the before-execute hook reports. -/
  mnemonic : Inst → String
  /-- The class issues through the memory pipelines (`memIssue`). -/
  isMemClass : Nat → Bool
  /-- `execute_instruction_locked` of a form on a decoded instruction. -/
  locked : (c : WaveConfig) → Form → Inst → WaveState c → Except Gap (WaveState c × Result)
  /-- The instruction of the fetched window reaches execution (the before-execute hook). -/
  reachesExecute : {c : WaveConfig} → Array (BitVec 32) → WaveState c → (Nat → Option Form) →
    Option Inst
  /-- The issue of an ALU or control class on the fetched window. -/
  aluIssue : (c : WaveConfig) → Array (BitVec 32) → WaveState c → (Nat → Option Form) → Outcome c
  /-- The first `step()` of a memory class on the fetched window. -/
  memIssue : (c : WaveConfig) → (Nat → Option Form) → Array (BitVec 32) → WaveState c → MemSys →
    Except Gap (MemStepOf Pend c)
  /-- One re-initiation of a retained request (tokens, issue PC, wave, request, memory, trace,
  effects so far). -/
  retryStep : {c : WaveConfig} → List WaitCounterType → BitVec 64 → WaveState c → Pend → MemSys →
    Issue.Trace → Effects → Except Gap (RetryStepOf Pend c)
  /-- The request waits in the scalar pipeline (else the global one). -/
  pendScalar : Pend → Bool
  /-- The request waits in the tensor DMA pipeline (a request `pendScalar` does not place). -/
  pendTensor : Pend → Bool := fun _ => false
  /-- The CU ticks a tensor DMA pipeline after the global one (`tick_pipelines`). -/
  tensorPipe : Bool := false
  /-- What `issue_instruction_impl` does before the fetch: continue the issue with the slot
  (`.inl`), or end it there with the slot and its status (`.inr`; a pending memory trap). -/
  preIssue : {c : WaveConfig} → SlotOf Pend c →
    Except Gap (SlotOf Pend c ⊕ SlotOf Pend c × Status) := fun sl => .ok (.inl sl)
  /-- The table `aluIssue` runs for the wave issuing at step `n` with the inputs (the CU values
  the ISA's bodies read outside `CuView`). -/
  issueTable : {c : WaveConfig} → Inputs → Nat → WaveState c → (Nat → Option Form) →
    Nat → Option Form := fun _ _ _ t => t

namespace Isa

variable (I : Isa) {c : WaveConfig}

/-- A wave slot of the ISA. -/
abbrev Slot (c : WaveConfig) := SlotOf I.Pend c

/-- A one-wave machine state of the ISA. -/
abbrev State (c : WaveConfig) := StateOf I.Pend c

/-- A retained request of the ISA. -/
abbrev Retained := RetainedOf I.Pend

variable {I}

/-- `Machine.cancel` on any slot. -/
def cancelSlot {P : Type} (sl : SlotOf P c) : SlotOf P c :=
  { sl with wave := sl.wave.setRunState .halted, cancelled := true }

variable (I)

/-- `tick_pipelines` for the slot's retained request (`Machine.tick`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1682-1697 @ e74d2436 -/
def tick (sl : I.Slot c) (m : MemSys) : Except Gap (I.Slot c × MemSys × Status) :=
  match sl.retained with
  | none => .ok (sl, m, .live)
  | some r =>
    match I.retryStep r.tokens r.issuePc sl.wave r.pending m {} {} with
    | .error g => .error g
    | .ok (.waiting p m) => .ok ({ sl with retained := some { r with pending := p } }, m, .live)
    | .ok (.completed s m) => .ok ({ sl with wave := s, retained := none }, m, .live)
    | .ok (.failed d) =>
      .ok ({ sl with wave := d.post, retained := none, cancelled := true,
                     obs := obsOfTrace sl.obs d.trace }, d.mem, doneStatus d)

/-- `issue_instruction` for the slot's wave at step `n` (`Machine.issue`): the ISA's step before
the fetch (`preIssue`), the fetch and its fault, the decode and its failure, then the issue by
class.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3254-3366 @ e74d2436 -/
def issue (table : Nat → Option I.Form) (inp : Inputs) (n : Nat) (sl : I.Slot c) (cu : Cu) :
    Except Gap (I.Slot c × Cu × Status) :=
  match I.preIssue sl with
  | .error g => .error g
  | .ok (.inr (sl, st)) => .ok (sl, cu, st)
  | .ok (.inl sl) =>
  let s := sl.wave
  match fetch cu.icache cu.mem.vm s.pc.toNat with
  | .error vm =>
    let o := { sl.obs with memviol := sl.obs.memviol.push (s.pc.toNat, false, s.pc.toNat) }
    .ok (cancelSlot { sl with obs := o }, { cu with mem := { cu.mem with vm } }, .cancelled true)
  | .ok (w, ic, vm) =>
    let cu := { cu with icache := ic, mem := { cu.mem with vm } }
    match I.decode w with
    | .error _ =>
      let o := { sl.obs with executionFailures := sl.obs.executionFailures + 1 }
      .ok (cancelSlot { sl with wave := s.reportExecError .decodeFailure, obs := o }, cu,
        .cancelled false)
    | .ok (i, _) =>
      let o := match I.reachesExecute w s table with
        | some i => { sl.obs with executed := sl.obs.executed.push (n, s.pc, I.mnemonic i) }
        | none => sl.obs
      let sl := { sl with obs := o }
      if I.isMemClass (I.cls i) then
        let mem := cu.mem
        let cu := { cu with mem := default }
        match I.memIssue c table w s mem with
        | .error g => .error g
        | .ok (.done d) =>
          .ok ({ sl with wave := d.post, cancelled := d.fx.cancelled,
                         obs := obsOfTrace sl.obs d.trace },
            { cu with mem := d.mem }, doneStatus d)
        | .ok (.retained s r m _ _) =>
          .ok ({ sl with wave := s, retained := some r }, { cu with mem := m }, .live)
      else
        let k := cu.cursor
        match I.aluIssue c w (withClocks inp k s) (I.issueTable inp n s table) with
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

/-- `issue` with the slot taken apart first and the memory system taken out of the CU
(`Machine.issueF`): the compiled code updates the wave, its observations and the memory in place. -/
def issueF (table : Nat → Option I.Form) (inp : Inputs) (n : Nat) (sl : I.Slot c) (cu : Cu) :
    Except Gap (I.Slot c × Cu × Status) :=
  match I.preIssue sl with
  | .error g => .error g
  | .ok (.inr (sl, st)) => .ok (sl, cu, st)
  | .ok (.inl sl) =>
  match sl with
  | ⟨s, ret, can, obs⟩ =>
  match fetch cu.icache cu.mem.vm s.pc.toNat with
  | .error vm =>
    let o := { obs with memviol := obs.memviol.push (s.pc.toNat, false, s.pc.toNat) }
    .ok (cancelSlot ⟨s, ret, can, o⟩, { cu with mem := { cu.mem with vm } }, .cancelled true)
  | .ok (w, ic, vm) =>
    let cu := { cu with icache := ic, mem := { cu.mem with vm } }
    match I.decode w with
    | .error _ =>
      let o := { obs with executionFailures := obs.executionFailures + 1 }
      .ok (cancelSlot ⟨s.reportExecError .decodeFailure, ret, can, o⟩, cu, .cancelled false)
    | .ok (i, _) =>
      let obs := match I.reachesExecute w s table with
        | some i => { obs with executed := obs.executed.push (n, s.pc, I.mnemonic i) }
        | none => obs
      if I.isMemClass (I.cls i) then
        let (mem, cu) := cu.takeMem
        match I.memIssue c table w s mem with
        | .error g => .error g
        | .ok (.done d) =>
          .ok (⟨d.post, ret, d.fx.cancelled, obsOfTrace obs d.trace⟩, { cu with mem := d.mem },
            doneStatus d)
        | .ok (.retained s r m _ _) => .ok (⟨s, some r, can, obs⟩, { cu with mem := m }, .live)
      else
        let k := cu.cursor
        match I.aluIssue c w (withClocks inp k s) (I.issueTable inp n s table) with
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
  funext I c table inp n sl cu
  simp only [issue, issueF]
  cases I.preIssue sl with
  | error g => rfl
  | ok r =>
    cases r with
    | inl sl => cases sl; rfl
    | inr p => rfl

/-- One `step()` (`Machine.step`). On a gap the state is the one that could not be stepped. -/
def step (table : Nat → Option I.Form) (inp : Inputs) (st : I.State c) : I.State c × Status :=
  let n := st.cu.steps
  let cu := { st.cu with steps := n + 1 }
  let sl := st.slot
  if sl.wave.isHalted then ({ slot := sl, cu := { cu with cycle := cu.cycle + 1 } }, .halted)
  else
  let sl := { sl with wave := (inp.releases n).foldl releaseCounter sl.wave }
  if sl.wave.isHalted then ({ slot := sl, cu := { cu with cycle := cu.cycle + 1 } }, .halted)
  else
  match I.tick sl cu.mem with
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
        match I.issue table inp n sl cu with
        | .error g => (st, .gap g)
        | .ok (sl, cu, s) => ({ slot := sl, cu }, s)
    else ({ slot := sl, cu }, .live)

/-- The record of a step that left `st` with status `s` (`Machine.stepRec`). -/
def stepRec {P : Type} (st : StateOf P c) : Status → StepRec
  | .halted => { ret := false, run := .state .halted }
  | .cancelled _ => { ret := false, run := .cancelled }
  | _ =>
    let w := st.slot.wave
    { ret := Step.runnable w, run := .state w.run, pc := w.pc, wait := w.wait,
      sleep := w.sleep.cycles }

/-- At most `n` steps from `st`, with the step records (`Machine.run`). -/
def run (table : Nat → Option I.Form) (inp : Inputs) : Nat → I.State c → Array StepRec →
    I.State c × RunEnd × Array StepRec
  | 0, st, recs => (st, .budget, recs)
  | n + 1, st, recs =>
    let (st', s) := I.step table inp st
    match s with
    | .gap g => (st', .status (.gap g), recs)
    | .live =>
      let r := stepRec st' .live
      if r.ret then run table inp n st' (recs.push r) else (st', .idle, recs.push r)
    | s => (st', .status s, recs.push (stepRec st' s))

/-! ## gfx950 -/

/-- gfx950 (`RjIsa.Exec.Cdna4`): the decoder `Decode.decodeWindow`, the class table
`Exec.Table.forms`, the issue paths of `RjIsa.Machine.Issue`, the memory requests of
`RjIsa.Mem.Issue`. -/
@[reducible] def cdna4 : Isa where
  name := "cdna4"
  family := .cdna4
  waveSize := 64
  laneMaskBits := 64
  Form := Exec.Cdna4.Form
  Inst := Decode.DecodedInst
  Pend := Pending
  table := Exec.Table.forms
  decode := Decode.decodeWindow
  cls := fun i => i.cls
  mnemonic := fun i => i.mnemonic
  isMemClass := Machine.isMemClass
  locked := fun c f i s => runBody (RjIsa.Step.lockedBody c f i) s
  reachesExecute := fun w s table => Machine.reachesExecute w s table
  aluIssue := Machine.aluIssue
  memIssue := Machine.memIssue
  retryStep := fun tokens issuePc s p m t fx => Machine.retryStep tokens issuePc s p m t fx
  pendScalar := fun p => match p with
    | .scalar _ => true
    | .vector _ => false
  preIssue := fun sl => .ok (.inl sl)

/-! The gfx950 instance's machine is the gfx950 machine: `tick`, `issue`, `step`, `stepRec` and
`run` at `cdna4` are `RjIsa.Machine`'s. The two definitions have the same bodies but different
match auxiliaries, so each equation splits the matches in step. -/

theorem cdna4_tick_apply (sl : Machine.Slot c) (m : MemSys) : cdna4.tick sl m = Machine.tick sl m := by
  simp only [tick, Machine.tick]
  repeat (first | rfl | (split <;> (try (rename_i h; simp only [h]))))

theorem cdna4_tick : @tick cdna4 = @Machine.tick := by
  funext c sl m
  exact cdna4_tick_apply sl m

theorem cdna4_issue_apply (table : Nat → Option Exec.Cdna4.Form) (inp : Inputs) (n : Nat)
    (sl : Machine.Slot c) (cu : Cu) : cdna4.issue table inp n sl cu = Machine.issue table inp n sl cu := by
  simp only [issue, Machine.issue]
  repeat (first | rfl | (split <;> (try (rename_i h; simp only [h]))))

theorem cdna4_issue : @issue cdna4 = @Machine.issue := by
  funext c table inp n sl cu
  exact cdna4_issue_apply table inp n sl cu

theorem cdna4_step_apply (table : Nat → Option Exec.Cdna4.Form) (inp : Inputs) (st : Machine.State c) :
    cdna4.step table inp st = Machine.step table inp st := by
  simp only [step, Machine.step, cdna4_tick_apply, cdna4_issue_apply]
  repeat (first | rfl | (split <;> (try (rename_i h; simp only [h]))))

theorem cdna4_step : @step cdna4 = @Machine.step := by
  funext c table inp st
  exact cdna4_step_apply table inp st

theorem cdna4_stepRec : @stepRec c Pending = @Machine.stepRec c := rfl

theorem cdna4_run_apply (table : Nat → Option Exec.Cdna4.Form) (inp : Inputs) :
    ∀ (n : Nat) (st : Machine.State c) (recs : Array StepRec),
      cdna4.run table inp n st recs = Machine.run table inp n st recs
  | 0, _, _ => rfl
  | n + 1, st, recs => by
    simp only [run, Machine.run, cdna4_step_apply, cdna4_run_apply table inp n, cdna4_stepRec]
    repeat (first | rfl | (split <;> (try (rename_i h; simp only [h]))))

theorem cdna4_run : @run cdna4 = @Machine.run := by
  funext c table inp n st recs
  exact cdna4_run_apply table inp n st recs

end Isa

end RjIsa.Machine
