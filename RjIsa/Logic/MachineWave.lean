-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Machine
import RjIsa.Logic.WaveSctrl

/-!
# The single-wave machine as a program-logic machine

`RjIsa.Logic.Machine` over the machine of `RjIsa.Machine` (`docs/machine.md`, "Logic link"): the
state is the whole `Machine.State` (the wave, its retained request and observations, and the CU:
memory, instruction cache, cycle counter), the PC is the wave's, and the code is not a separate
argument (`Unit`): it is the memory image, fetched through the instruction cache. One logic step
is one `step()` (`Machine.step`) under fixed `Inputs`, classified by `toLogic`:

* a model gap: `gap`, with the state that could not be stepped;
* the wave halted (`s_endpgm`, or an `ENDING` wave whose counters drained): `halt`;
* the dispatch cancelled: `fault` for a memory or fetch fault (the VM reported it), `error` for an
  execution error or a decode failure;
* a live step that entered the trap handler: `fault`, as `RjIsa.Logic.WavePilot.issueStep` does;
* any other live step: `next` while the CU still has a runnable wave (a wave waiting for a counter,
  a retained request or sleeping is still stepped: its step is a CU cycle), else `stall` (the wave
  is paused for the debugger or by STATUS.HALT: `step()` returns false).

Step lemmas, lifted from the issue steps the logic already has:

* `machine_step_issue`: every `WavePilot.issueStep … = .next t` of an ALU or control instruction
  (`WavePilot.issue_alu`, `issue_body`, `issue_vskip`) is a machine `next` with wave `t`, for a wave
  that can issue (no pending completions, no retained request, not sleeping) at a fetched window;
  the issue sees the clocks the inputs stream (`Machine.withClocks`).
* `machine_step_branch`, `machine_step_scc0`, `machine_step_scc1`: the relative branches of
  `RjIsa.Logic.WaveSctrl` on the production table, taken and not taken.
* `machine_step_mem`: a memory instruction whose issue finishes in the step (`memIssue … = .done`)
  without cancelling is a `next` with the issue's post-state and memory; `machine_step_retained`:
  an `unavailable` access is a `next` with the request retained.
* `machine_step_halted`: a halted wave stays halted.
-/

namespace RjIsa.Logic.MachineWave

open RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Logic.WavePilot RjIsa.Logic.WaveSctrl

variable {c : WaveConfig}

/-- The logic step of a `step()` from `st` that returned `r` (module docstring). -/
def toLogic (st : State c) : State c × Status → Logic.Step (State c)
  | (_, .gap _) => .gap st
  | (u, .halted) => .halt u
  | (u, .cancelled true) => .fault u
  | (u, .cancelled false) => .error u
  | (u, .live) =>
    if u.slot.obs.trapEntries != st.slot.obs.trapEntries then .fault u
    else if RjIsa.Step.runnable u.slot.wave then .next u
    else .stall u

/-- The single-wave machine over `table` (the production table by default) and `inp`. -/
def machine (c : WaveConfig) (table : Nat → Option Cdna4.Form := Table.forms) (inp : Inputs := {}) :
    Logic.Machine Unit (State c) (BitVec 64) where
  pc st := st.slot.wave.pc
  setPc st p := { st with slot := { st.slot with wave := { st.slot.wave with pc := p } } }
  step _ _ st := toLogic st (RjIsa.Machine.step table inp st)
  pc_setPc _ _ := rfl
  setPc_setPc _ _ _ := rfl

variable {table : Nat → Option Cdna4.Form} {inp : Inputs} {st : State c} {b : BitVec 64}

theorem machine_step :
    (machine c table inp).step b () st = toLogic st (RjIsa.Machine.step table inp st) :=
  rfl

/-- Only the status of a step result decides its classification's shape. -/
theorem toLogic_of_snd {r : State c × Status} {s : Status} (h : r.2 = s) :
    toLogic st r = toLogic st (r.1, s) := by
  obtain ⟨u, s'⟩ := r
  cases h
  rfl

/-- A halted wave stays halted. -/
theorem machine_step_halted (h : st.slot.wave.isHalted = true) :
    ∃ u, (machine c table inp).step b () st = .halt u := by
  rw [machine_step, toLogic_of_snd (step_halted h)]
  exact ⟨_, rfl⟩

/-- A live step that leaves a runnable wave and enters no trap handler is `next`. -/
theorem toLogic_live {u : State c} (ht : u.slot.obs.trapEntries = st.slot.obs.trapEntries)
    (hr : RjIsa.Step.runnable u.slot.wave = true) : toLogic st (u, .live) = .next u := by
  simp [toLogic, ht, hr]

/-- The issue step's `next`, unfolded. -/
theorem issueStep_done {w : Array (BitVec 32)} {s t : WaveState c}
    (h : issueStep c table w s = .next t) :
    ∃ fx al, RjIsa.Step.issue c w s table = .done t fx al ∧ fx.cancelled = false ∧
      fx.halted = false ∧ fx.trapEntries = 0 ∧ RjIsa.Step.issuable t = true := by
  unfold issueStep at h
  split at h
  · rename_i t' fx al he
    by_cases h1 : fx.cancelled = true
    · simp [h1] at h
    · by_cases h2 : fx.halted = true
      · simp [h1, h2] at h
      · by_cases h3 : (fx.trapEntries != 0) = true
        · simp [h1, h2, h3] at h
        · by_cases h4 : RjIsa.Step.issuable t' = true
          · simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Logic.Step.next.injEq] at h
            subst h
            exact ⟨fx, al, he, by simpa using h1, by simpa using h2, by simpa using h3, h4⟩
          · simp [h1, h2, h3, h4] at h
  · cases h

theorem runnable_of_issuable {t : WaveState c} (h : RjIsa.Step.issuable t = true) :
    RjIsa.Step.runnable t = true := by
  simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  simp [RjIsa.Step.runnable, WaveState.isHalted, h.1, h.2]

/-- An ALU or control instruction the issue step continues past (`WavePilot.issueStep … = .next t`)
is a machine `next` whose wave is `t`, for a wave that can issue at a fetched window. -/
theorem machine_step_issue {w : Array (BitVec 32)} {ic : ICache} {vm : Mem.Vm}
    {i : Decode.DecodedInst} {n : Nat} {t : WaveState c}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = false)
    (hs : issueStep c table w (withClocks inp st.cu.cursor st.slot.wave) = .next t) :
    ∃ u, (machine c table inp).step b () st = .next u ∧ u.slot.wave = t ∧
      u.slot.retained = none := by
  obtain ⟨fx, al, hi, hc, hhalt, htr, hiss⟩ := issueStep_done hs
  obtain ⟨h1, h2, h3, h4⟩ :=
    step_alu hh hrel hret hrun hp hsl hf hd hm (aluIssue_of_done hi) hc hhalt
  refine ⟨(RjIsa.Machine.step table inp st).1, ?_, h1, h3⟩
  rw [machine_step, toLogic_of_snd h2]
  rw [htr, Nat.add_zero] at h4
  exact toLogic_live h4 (by rw [h1]; exact runnable_of_issuable hiss)

/-- The wave the issue sees: the inputs' clocks change neither its run state nor its pause. -/
theorem issuable_withClocks {k : EnvCursor} {s : WaveState c} (hrun : s.run = .running)
    (hp : s.debugPaused = false) : RjIsa.Step.issuable (withClocks inp k s) = true := by
  have hp' : (withClocks inp k s).debugPaused = false := hp
  have hrun' : (withClocks inp k s).run = .running := hrun
  simp [RjIsa.Step.issuable, hp', hrun']

/-- `s_branch` (class 76): always taken. -/
theorem machine_step_branch {w : Array (BitVec 32)} {ic : ICache} {vm : Mem.Vm}
    {i : Decode.DecodedInst} {n : Nat}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hc : i.cls = 76)
    (hpre : (preserveSccP true (dstOperandsMeta i)).run
      (readLoc (withClocks inp st.cu.cursor st.slot.wave)) = false) :
    ∃ u, (machine c Table.forms inp).step b () st = .next u ∧
      u.slot.wave = branchPost (withClocks inp st.cu.cursor st.slot.wave) true
        (Cdna4.fieldOf i "simm16") n := by
  have hm : isMemClass i.cls = false := by rw [hc]; rfl
  obtain ⟨u, h1, h2, -⟩ := machine_step_issue hh hrel hret hrun hp hsl hf hd hm
    (issue_branch hd hc hpre (issuable_withClocks hrun hp))
  exact ⟨u, h1, h2⟩

/-- `s_cbranch_scc0` (class 78): taken iff SCC is 0. -/
theorem machine_step_scc0 {w : Array (BitVec 32)} {ic : ICache} {vm : Mem.Vm}
    {i : Decode.DecodedInst} {n : Nat}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hc : i.cls = 78)
    (hpre : (preserveSccP true (dstOperandsMeta i)).run
      (readLoc (withClocks inp st.cu.cursor st.slot.wave)) = false) :
    ∃ u, (machine c Table.forms inp).step b () st = .next u ∧
      u.slot.wave = branchPost (withClocks inp st.cu.cursor st.slot.wave)
        (!st.slot.wave.readScc) (Cdna4.fieldOf i "simm16") n := by
  have hm : isMemClass i.cls = false := by rw [hc]; rfl
  obtain ⟨u, h1, h2, -⟩ := machine_step_issue hh hrel hret hrun hp hsl hf hd hm
    (issue_scc0 hd hc hpre (issuable_withClocks hrun hp))
  exact ⟨u, h1, h2⟩

/-- `s_cbranch_scc1` (class 79): taken iff SCC is 1. -/
theorem machine_step_scc1 {w : Array (BitVec 32)} {ic : ICache} {vm : Mem.Vm}
    {i : Decode.DecodedInst} {n : Nat}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hc : i.cls = 79)
    (hpre : (preserveSccP true (dstOperandsMeta i)).run
      (readLoc (withClocks inp st.cu.cursor st.slot.wave)) = false) :
    ∃ u, (machine c Table.forms inp).step b () st = .next u ∧
      u.slot.wave = branchPost (withClocks inp st.cu.cursor st.slot.wave)
        st.slot.wave.readScc (Cdna4.fieldOf i "simm16") n := by
  have hm : isMemClass i.cls = false := by rw [hc]; rfl
  obtain ⟨u, h1, h2, -⟩ := machine_step_issue hh hrel hret hrun hp hsl hf hd hm
    (issue_scc1 hd hc hpre (issuable_withClocks hrun hp))
  exact ⟨u, h1, h2⟩

/-- A memory instruction whose issue finishes in the step without cancelling is a machine `next`
with the issue's post-state and memory, while the wave stays runnable. -/
theorem machine_step_mem {w : Array (BitVec 32)} {ic : ICache} {vm : Mem.Vm}
    {i : Decode.DecodedInst} {n : Nat} {d : Mem.Issue.Done c}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = true)
    (hi : memIssue c table w st.slot.wave { st.cu.mem with vm } = .ok (.done d))
    (hc : d.fx.cancelled = false) (hr : RjIsa.Step.runnable d.post = true) :
    ∃ u, (machine c table inp).step b () st = .next u ∧ u.slot.wave = d.post ∧
      u.cu.mem = d.mem := by
  obtain ⟨h1, h2, -, h4, h5⟩ := step_mem_done hh hrel hret hrun hp hsl hf hd hm hi hc
  refine ⟨(RjIsa.Machine.step table inp st).1, ?_, h1, h4⟩
  rw [machine_step, toLogic_of_snd h2]
  exact toLogic_live h5 (by rw [h1]; exact hr)

/-- A memory instruction whose access is `unavailable` is a machine `next` with the request
retained, while the wave stays runnable. -/
theorem machine_step_retained {w : Array (BitVec 32)} {ic : ICache} {vm : Mem.Vm}
    {i : Decode.DecodedInst} {n : Nat} {s : WaveState c} {r : Retained} {m : Mem.MemSys}
    {t : Mem.Issue.Trace} {al : List Allow}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = true)
    (hi : memIssue c table w st.slot.wave { st.cu.mem with vm } = .ok (.retained s r m t al))
    (hr : RjIsa.Step.runnable s = true) :
    ∃ u, (machine c table inp).step b () st = .next u ∧ u.slot.wave = s ∧
      u.slot.retained = some r ∧ u.cu.mem = m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := step_mem_retained hh hrel hret hrun hp hsl hf hd hm hi
  refine ⟨(RjIsa.Machine.step table inp st).1, ?_, h1, h3, h4⟩
  rw [machine_step, toLogic_of_snd h2]
  exact toLogic_live h5 (by rw [h1]; exact hr)

end RjIsa.Logic.MachineWave
