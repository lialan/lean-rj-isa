-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MachineLift
import RjIsa.Logic.MachineLift

/-!
# Lifting gfx1250 regions with wait-counter completions (memory in flight at the entry)

`RjIsa.Logic.Cdna5.MachineLift.Equiv.lift` takes inputs that complete no wait counter
(`inp.releases k = []`). This module drops that condition, as `RjIsa.Logic.MachineLift` does for
gfx950 ("Wait-counter releases", issue log P112): the inputs may complete wait counters at any
step (`Equiv.liftRel`).

The completions stand for memory operations that are in flight at the region's entry and that
the machine does not own: operations issued before the region whose counters the wave still
holds. In the machine a wave's own request can be in flight only while the wave waits for it
(`retained` together with `run := .vmRetry`, `RjIsa.Machine.Cdna5.issueRouted1`,
`tensorIssue`), so a RUNNING wave at a region's entry has none (`Idle`). An operation that is
in flight at the entry and has no register destination changes the wave only when it
completes, and then only by releasing its counters: `releaseCounter`, which on a RUNNING wave
decrements one counter and changes nothing else (`MachineLift.releaseCounter_running`). So the
lift needs:

* a completion commutes with an issue of the region: the region's issue-level steps do not
  depend on the wait counters and do not change them (`WaitBlind`: the step from the state with
  other counters is the step with those counters);
* a completion commutes with the region's exit: the exit test reads only the PC, and the
  observation must not read the counters (`hobsw`);
* every lifted step is one machine step: `step()` folds the step's completions into the wave
  first and the wave issues in the same step (`isa_step_issue_rel`, `machine_step_rel`).

The relation of a lifted run is the issue-level state up to the wait counters
(`lift_run_rel`).
-/

namespace RjIsa.Logic.Cdna5

open RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem
open RjIsa.Logic.MachineLift (quiet releaseCounter_running foldl_releaseCounter applyWrites_wait
  fetch_extract)

variable {c : WaveConfig}

/-! ## Completions on the machine -/

/-- The wave after the inputs' completions of `st`'s step. -/
def relWave {P : Type} (inp : Inputs) (st : StateOf P c) : WaveState c :=
  (inp.releases st.cu.steps).foldl releaseCounter st.slot.wave

/-- `st` with the wave after the completions of its step. -/
def relState {P : Type} (inp : Inputs) (st : StateOf P c) : StateOf P c :=
  { st with slot := { st.slot with wave := relWave inp st } }

theorem relWave_eq {P : Type} {inp : Inputs} {st : StateOf P c}
    (h : st.slot.wave.run = .running) :
    relWave inp st = { st.slot.wave with
      wait := (inp.releases st.cu.steps).foldl WaitCounters.decrement st.slot.wave.wait } :=
  foldl_releaseCounter h _

/-- The step of a wave that can issue, whatever the inputs complete, on any ISA: the issue on
the wave after the completions (`Isa.step_issue` with completions). -/
theorem isa_step_issue_rel {I : Isa} {table : Nat → Option I.Form} {inp : Inputs}
    {st : I.State c} (hh : st.slot.wave.isHalted = false) (hret : st.slot.retained = none)
    (hrun : st.slot.wave.run = .running) (hp : st.slot.wave.debugPaused = false)
    (hsl : st.slot.wave.sleep.cycles = 0) :
    I.step table inp st =
      match I.issue table inp st.cu.steps (relState inp st).slot
          { st.cu with steps := st.cu.steps + 1, cycle := st.cu.cycle + 1 } with
      | .error g => (st, .gap g)
      | .ok (sl, cu, s) => ({ slot := sl, cu }, s) := by
  have e := relWave_eq (inp := inp) hrun
  obtain ⟨⟨w, r, can, obs⟩, cu⟩ := st
  dsimp only at hh hret hrun hp hsl e
  subst hret
  generalize (inp.releases cu.steps).foldl WaitCounters.decrement w.wait = x at e
  have hh' : ({ w with wait := x } : WaveState c).isHalted = false := hh
  have hp' : ({ w with wait := x } : WaveState c).debugPaused = false := hp
  have hsl' : ({ w with wait := x } : WaveState c).sleep.cycles = 0 := hsl
  have hrun' : ({ w with wait := x } : WaveState c).run = .running := hrun
  have hu : updateWave (inp.barrier cu.steps) { w with wait := x } = { w with wait := x } := by
    simp [updateWave, hrun]
  have hf : (inp.releases cu.steps).foldl releaseCounter w = { w with wait := x } := e
  generalize ({ w with wait := x } : WaveState c) = W at hh' hp' hsl' hrun' hu hf
  simp only [Isa.step, relState, relWave, hh, hf, hh', Bool.false_eq_true, ↓reduceIte, Isa.tick,
    Status.isLive, Bool.not_true, hu, hrun', hp', hsl', beq_self_eq_true,
    Bool.not_false, Bool.and_self, bne_self_eq_false]
  rcases I.issue table inp cu.steps _ _ with g | ⟨sl, cu', s⟩ <;> rfl

variable {table : Nat → Option Cdna5.Form} {inp : Inputs}

/-- The issue reads the inputs' clock streams and CU values only. -/
theorem issue_quiet (n : Nat) (sl : Isa.cdna5.Slot c) (cu : Cu) :
    Isa.cdna5.issue table (quiet inp) n sl cu = Isa.cdna5.issue table inp n sl cu := rfl

/-- `toLogic` reads the state a step started from only for a gap and the trap-entry count. -/
theorem toLogic_next_congr {P : Type} {st st' u : StateOf P c}
    (ho : st'.slot.obs = st.slot.obs) {r : StateOf P c × Status} (h : toLogic st' r = .next u) :
    toLogic st r = .next u := by
  obtain ⟨v, s⟩ := r
  rcases s with _ | _ | f | g
  · simp only [toLogic, ho] at h ⊢
    exact h
  · cases h
  · cases f <;> cases h
  · cases h

/-- A machine step of a wave that can issue, with completions: the step without completions
from the wave with the decremented counters. -/
theorem machine_step_rel {st u : Isa.cdna5.State c} {b : BitVec 64}
    (hh : st.slot.wave.isHalted = false) (hret : st.slot.retained = none)
    (hrun : st.slot.wave.run = .running) (hp : st.slot.wave.debugPaused = false)
    (hsl : st.slot.wave.sleep.cycles = 0)
    (h : (mmachine c table (quiet inp)).step b () (relState inp st) = .next u) :
    (mmachine c table inp).step b () st = .next u := by
  have e := relWave_eq (inp := inp) hrun
  have hh' : (relState inp st).slot.wave.isHalted = false := by
    show (relWave inp st).isHalted = false; rw [e]; exact hh
  have hrun' : (relState inp st).slot.wave.run = .running := by
    show (relWave inp st).run = .running; rw [e]; exact hrun
  have hp' : (relState inp st).slot.wave.debugPaused = false := by
    show (relWave inp st).debugPaused = false; rw [e]; exact hp
  have hsl' : (relState inp st).slot.wave.sleep.cycles = 0 := by
    show (relWave inp st).sleep.cycles = 0; rw [e]; exact hsl
  rw [mmachine_step] at h ⊢
  rw [isa_step_issue_rel hh hret hrun hp hsl]
  rw [Isa.step_issue (inp := quiet inp) (st := relState inp st) hh' rfl hret hrun' hp' hsl',
    issue_quiet] at h
  split at h
  · cases h
  · rename_i sl cu s heq
    have heq' : Isa.cdna5.issue table inp st.cu.steps (relState inp st).slot
        { st.cu with steps := st.cu.steps + 1, cycle := st.cu.cycle + 1 } = .ok (sl, cu, s) := heq
    rw [heq']
    show toLogic st ({ slot := sl, cu := cu }, s) = _
    exact toLogic_next_congr (st := st) (st' := relState inp st) rfl h

/-! ## Regions whose steps do not read the wait counters -/

/-- The issue-level steps of the region `code` at `b` do not depend on the wait counters on the
states of `I`: `I` is closed under a change of the counters and under the steps, and a step from
a state of `I` with other counters is the step with those counters. -/
structure WaitBlind (table : Nat → Option Cdna5.Form) (b : BitVec 64) (code : Array (BitVec 32))
    (I : WaveState c → Prop) : Prop where
  wait : ∀ s x, I s → I { s with wait := x }
  step : ∀ s t, I s → (aluMachine c table).step b code s = .next t → I t
  comm : ∀ s t x, I s → (aluMachine c table).step b code s = .next t →
    (aluMachine c table).step b code { s with wait := x } = .next { t with wait := x }

/-- A plain ALU issue's post-state does not read the wait counters. -/
theorem issuePost_wait (s : WaveState c) (x : WaitCounters) (ws : List Write) (n : Nat) :
    issuePost { s with wait := x } ws n = { issuePost s ws n with wait := x } := by
  have h : issuePre { s with wait := x } = { issuePre s with wait := x } := rfl
  unfold issuePost
  rw [h, applyWrites_wait]
  rfl

/-- One issue-level step of a loaded region is one machine step whatever the inputs complete, up
to the wait counters. -/
theorem machine_step_region_rel {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c}
    {st : Isa.cdna5.State c} (hst : ∀ x, (aluMachine c table).step b code { s with wait := x } =
      .next { t with wait := x })
    (hs : withClocks inp st.cu.cursor st.slot.wave = { s with wait := st.slot.wave.wait })
    (hiss : RjIsa.Step.issuable s = true) (hidle : Idle st) (hl : Loaded b code st) :
    ∃ u, (mmachine c table inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = { t with wait := u.slot.wave.wait } ∧ Idle u ∧
      Loaded b code u ∧ RjIsa.Step.issuable t = true := by
  have hiss0 : RjIsa.Step.issuable st.slot.wave = true := by
    rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hs]; exact hiss
  have hrun : st.slot.wave.run = .running := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq] at hiss0; exact hiss0.1
  have hp : st.slot.wave.debugPaused = false := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hiss0
    exact hiss0.2
  have hh : st.slot.wave.isHalted = false := WavePilot.isHalted_of_issuable hiss0
  have e := relWave_eq (inp := inp) hrun
  generalize hx : (inp.releases st.cu.steps).foldl WaitCounters.decrement st.slot.wave.wait = x
    at e
  have hs' : withClocks (quiet inp) (relState inp st).cu.cursor (relState inp st).slot.wave =
      { s with wait := x } := by
    show withClocks inp st.cu.cursor (relWave inp st) = _
    rw [e]
    exact congrArg (fun w : WaveState c => { w with wait := x }) hs
  have hidle' : Idle (relState inp st) :=
    ⟨hidle.1, by show (relWave inp st).sleep.cycles = 0; rw [e]; exact hidle.2,
      by show (relWave inp st).trap.pendingMemoryTrap = .none; rw [e]; exact hidle.3⟩
  obtain ⟨u, h1, h2, h3, h4, h5, -, -⟩ :=
    machine_step_region (inp := quiet inp) (fun _ => rfl) (hst x) hs' hiss hidle'
      ⟨hl.fit, hl.words, hl.lines⟩
  refine ⟨u, machine_step_rel hh hidle.1 hrun hp hidle.2 h1, ?_, h3, h4, h5⟩
  have hw : u.slot.wave.wait = x := congrArg WaveState.wait h2
  rw [hw]
  exact h2

/-- **Lifting a region run, with completions.** `lift_run` for any inputs: an issue-level run of
a loaded `WaitBlind` region to its exit is a machine run of the region to an exit whose wave,
with the inputs' clocks, is the issue-level exit state up to the wait counters. -/
theorem lift_run_rel {pre : WaveState c → Prop} {P : Isa.cdna5.State c → Prop} {b : BitVec 64}
    {code : Array (BitVec 32)} {I : WaveState c → Prop} (hI : WaitBlind table b code I) :
    ∀ (fuel : Nat) {s t : WaveState c} {st : Isa.cdna5.State c},
      run ((Wave.Region.ofRange b code pre).sys (aluMachine c table))
        ((Wave.Region.ofRange b code pre).exitTest (aluMachine c table)) fuel s = .exit t →
      I s → withClocks inp st.cu.cursor st.slot.wave = { s with wait := st.slot.wave.wait } →
      RjIsa.Step.issuable s = true → Idle st → Loaded b code st →
      ∃ u, Reach ((mregion b code.size P).sys (mmachine c table inp))
          ((mregion b code.size P).exitTest (mmachine c table inp)) st (.exit u) ∧
        withClocks inp u.cu.cursor u.slot.wave = { t with wait := u.slot.wave.wait } := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t st h _ hs _ _ _
    have hex : (mregion b code.size P).exitTest (mmachine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      have h0 : (mregion b code.size P).exitTest (mmachine c table inp) st =
          (Wave.Region.ofRange b code pre).exitTest (aluMachine c table)
            (withClocks inp st.cu.cursor st.slot.wave) := rfl
      rw [h0, hs]
      rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · simp [run, he] at h
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩
  | succ fuel ih =>
    intro s t st h hIs hs hiss hidle hl
    have hex : (mregion b code.size P).exitTest (mmachine c table inp) st =
        (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s := by
      have h0 : (mregion b code.size P).exitTest (mmachine c table inp) st =
          (Wave.Region.ofRange b code pre).exitTest (aluMachine c table)
            (withClocks inp st.cu.cursor st.slot.wave) := rfl
      rw [h0, hs]
      rfl
    cases he : (Wave.Region.ofRange b code pre).exitTest (aluMachine c table) s
    · rw [run_of_not_ex he, runPlus_succ] at h
      obtain ⟨s', hst, hr⟩ := Logic.Step.then_exit h
      obtain ⟨u, h1, h2, h3, h4, h5⟩ :=
        machine_step_region_rel (fun x => hI.comm s s' x hIs hst) hs hiss hidle hl
      obtain ⟨v, hv, hvt⟩ := ih hr (hI.step s s' hIs hst) h2 h5 h3 h4
      exact ⟨v, Reach.next (by rw [hex, he]) h1 hv, hvt⟩
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩

/-- **Lifting an equivalence, with completions** (memory operations in flight at the entry may
complete at any step). `Equiv.lift` for any inputs: the two regions must be `WaitBlind` on
invariants that hold at their entries, and the issue-level precondition and observation must
read neither the CU clock view the inputs set nor the wait counters. -/
theorem Equiv.liftRel {Ω : Type} {pre : WaveState c → Prop} {obs : WaveState c → Ω → Prop}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {I₁ I₂ : WaveState c → Prop}
    (hw₁ : WaitBlind table b₁ c₁ I₁) (hw₂ : WaitBlind table b₂ c₂ I₂)
    (hI₁ : ∀ w, pre w → I₁ { w with pc := b₁ }) (hI₂ : ∀ w, pre w → I₂ { w with pc := b₂ })
    (hpre : ∀ k w, pre w → pre (withClocks inp k w))
    (hiss : ∀ w, pre w → RjIsa.Step.issuable w = true)
    (hobs : ∀ k w ω, obs (withClocks inp k w) ω ↔ obs w ω)
    (hobsw : ∀ w x ω, obs { w with wait := x } ω ↔ obs w ω)
    (hsat : ∃ st, MPre pre b₁ c₁ b₂ c₂ st)
    (h : Logic.Equiv (aluMachine c table) pre obs (Wave.Region.ofRange b₁ c₁ pre)
      (Wave.Region.ofRange b₂ c₂ pre)) :
    Logic.Equiv (mmachine c table inp) (MPre pre b₁ c₁ b₂ c₂) (mobs obs)
      (mregion b₁ c₁.size (MPre pre b₁ c₁ b₂ c₂)) (mregion b₂ c₂.size (MPre pre b₁ c₁ b₂ c₂)) := by
  refine ⟨hsat, fun st hst => ?_⟩
  obtain ⟨hp, hidle, hl₁, hl₂⟩ := hst
  have hw := hpre st.cu.cursor _ hp
  obtain ⟨t₁, t₂, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ho⟩ := h.2 _ hw
  obtain ⟨u₁, r₁, e₁⟩ := lift_run_rel (P := MPre pre b₁ c₁ b₂ c₂) hw₁ n₁ h₁ (hI₁ _ hw)
    (init_withClocks b₁ c₁.size _ st) (by have h := hiss _ hw; exact h)
    ⟨hidle.1, hidle.2, hidle.3⟩ (hl₁.of_vm rfl rfl)
  obtain ⟨u₂, r₂, e₂⟩ := lift_run_rel (P := MPre pre b₁ c₁ b₂ c₂) hw₂ n₂ h₂ (hI₂ _ hw)
    (init_withClocks b₂ c₂.size _ st) (by have h := hiss _ hw; exact h)
    ⟨hidle.1, hidle.2, hidle.3⟩ (hl₂.of_vm rfl rfl)
  refine ⟨u₁, u₂, r₁, r₂, fun ω => ?_⟩
  have k₁ : obs u₁.slot.wave ω ↔ obs t₁ ω := by
    rw [← hobs u₁.cu.cursor u₁.slot.wave ω, e₁]; exact hobsw t₁ _ ω
  have k₂ : obs u₂.slot.wave ω ↔ obs t₂ ω := by
    rw [← hobs u₂.cu.cursor u₂.slot.wave ω, e₂]; exact hobsw t₂ _ ω
  exact k₁.trans ((ho ω).trans k₂.symm)

end RjIsa.Logic.Cdna5
