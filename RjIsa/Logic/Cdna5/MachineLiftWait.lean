-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MachineLiftRel

/-!
# Lifting gfx1250 regions that wait, with wait-counter completions

`RjIsa.Logic.Cdna5.MachineLiftRel` (`Equiv.liftRel`) lifts a region whose issue-level steps do
not read the wait counters (`WaitBlind`). A region with a wait (`s_wait_*`) reads them: the wait
continues when the counters satisfy its target and stalls the wave otherwise. The inputs'
completions (`Inputs.releases`) change the counters between the steps, so the lift needs the
counters to stay in a set `Q` on which the region's issue-level steps do not depend (`WaitSafe`:
from a state with counters `x ∈ Q` the step is the step with those counters).

What a completion does to the counters: `releaseCounter` on a running wave applies
`WaitCounters.decrement` (`MachineLift.releaseCounter_running`), which in the pinned (release)
rocjitsu build wraps a counter at zero to 255 (`RjIsa/State/Types.lean`,
`WaitCounters.decrement`). So completions do not only lower the counters: the completion of a
counter the wave does not hold raises it to 255, after which every wait on it stalls, and a
statement for any inputs fails for a region that waits. The lift takes as part of its precondition
that the completions from the entry step on keep the counters in `Q` (`RelIn`). For the sets of
counters that satisfy given targets that follows from `RelDec`, no completion raising a counter
above its entry value (no completion of a counter at zero), because `WaitTarget.satisfied` is
monotone (`satisfied_mono`, `relIn_of_relDec`).

* `relFold inp n j w`: the counters `w` after the completions of the `j` steps from step `n`;
  `RelIn inp Q n w`, `RelDec inp n w`;
* `mstep_steps`: a machine step of a wave that can issue counts one step (`Cu.steps`), so the
  completions of a state's step are those of its `cu.steps`;
* `WaitSafe`, `lift_run_relW`, `Equiv.liftRelW`: `WaitBlind`, `lift_run_rel` and
  `Equiv.liftRel` with the counters kept in `Q`; the machine precondition is any `P` that gives
  `MPre` and `RelIn` of the state, and the lift needs `P` satisfiable.
-/

namespace RjIsa.Logic.Cdna5

open RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem
open RjIsa.Logic.MachineLift (quiet)

variable {c : WaveConfig}

/-! ## Completions on the counters -/

/-- The counters `w` after the completions of the `j` steps from step `n`. -/
def relFold (inp : Inputs) (n : Nat) : Nat → WaitCounters → WaitCounters
  | 0, w => w
  | j + 1, w => relFold inp (n + 1) j ((inp.releases n).foldl WaitCounters.decrement w)

/-- The completions from step `n` on keep the counters `w` in `Q`. -/
def RelIn (inp : Inputs) (Q : WaitCounters → Prop) (n : Nat) (w : WaitCounters) : Prop :=
  ∀ j, Q (relFold inp n j w)

theorem RelIn.now {inp : Inputs} {Q : WaitCounters → Prop} {n : Nat} {w : WaitCounters}
    (h : RelIn inp Q n w) : Q w :=
  h 0

theorem RelIn.next {inp : Inputs} {Q : WaitCounters → Prop} {n : Nat} {w : WaitCounters}
    (h : RelIn inp Q n w) :
    RelIn inp Q (n + 1) ((inp.releases n).foldl WaitCounters.decrement w) :=
  fun j => h (j + 1)

/-- Every counter of `x` is at most the one of `y`. -/
def CntLe (x y : WaitCounters) : Prop :=
  x.vmcnt.toNat ≤ y.vmcnt.toNat ∧ x.lgkmcnt.toNat ≤ y.lgkmcnt.toNat ∧
    x.expcnt.toNat ≤ y.expcnt.toNat ∧ x.vscnt.toNat ≤ y.vscnt.toNat ∧
    x.dscnt.toNat ≤ y.dscnt.toNat ∧ x.kmcnt.toNat ≤ y.kmcnt.toNat ∧
    x.tensorcnt.toNat ≤ y.tensorcnt.toNat ∧ x.asynccnt.toNat ≤ y.asynccnt.toNat ∧
    x.samplecnt.toNat ≤ y.samplecnt.toNat ∧ x.bvhcnt.toNat ≤ y.bvhcnt.toNat

/-- `WaitTarget.satisfied` is monotone: lower counters satisfy every target higher ones do. -/
theorem satisfied_mono {t : WaitTarget} {x y : WaitCounters} (h : CntLe x y)
    (hy : t.satisfied y = true) : t.satisfied x = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [WaitTarget.satisfied, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at hy ⊢
  omega

/-- No completion from step `n` on raises a counter above its value in `w`: every completion
releases a counter the wave holds (none decrements a counter at zero, which wraps it). -/
def RelDec (inp : Inputs) (n : Nat) (w : WaitCounters) : Prop :=
  ∀ j, CntLe (relFold inp n j w) w

/-- `RelDec` keeps the counters in any set `Q` closed under lowering the counters. -/
theorem relIn_of_relDec {inp : Inputs} {n : Nat} {w : WaitCounters} {Q : WaitCounters → Prop}
    (hQ : ∀ x, CntLe x w → Q w → Q x) (hd : RelDec inp n w) (hw : Q w) : RelIn inp Q n w :=
  fun j => hQ _ (hd j) hw

/-! ## A machine step counts one step -/

/-- An issue keeps the CU's step count. -/
theorem issue_steps {I : Isa} {table : Nat → Option I.Form} {inp : Inputs} {n : Nat}
    {sl sl' : I.Slot c} {cu cu' : Cu} {s : Status}
    (h : I.issue table inp n sl cu = .ok (sl', cu', s)) : cu'.steps = cu.steps := by
  unfold Isa.issue at h
  repeat' (first | split at h | (dsimp only at h))
  all_goals (cases h <;> rfl)

/-- A machine step of a wave that can issue counts one step. -/
theorem mstep_steps {table : Nat → Option Cdna5.Form} {inp : Inputs} {b : BitVec 64}
    {st u : Isa.cdna5.State c} (hh : st.slot.wave.isHalted = false)
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (h : (mmachine c table inp).step b () st = .next u) : u.cu.steps = st.cu.steps + 1 := by
  rw [mmachine_step, isa_step_issue_rel hh hret hrun hp hsl] at h
  split at h
  · simp [toLogic] at h
  · rename_i sl cu s heq
    have hu := toLogic_next h
    subst hu
    exact issue_steps heq

/-! ## Regions whose steps read the wait counters -/

variable {table : Nat → Option Cdna5.Form} {inp : Inputs}

/-- The issue-level steps of the region `code` at `b` depend on the wait counters only through
`Q`: `I` is closed under the steps, and from a state of `I` with counters `x ∈ Q` the step is the
step with those counters. -/
structure WaitSafe (table : Nat → Option Cdna5.Form) (b : BitVec 64) (code : Array (BitVec 32))
    (I : WaveState c → Prop) (Q : WaitCounters → Prop) : Prop where
  step : ∀ s t, I s → (aluMachine c table).step b code s = .next t → I t
  comm : ∀ s t x, I s → Q x → (aluMachine c table).step b code s = .next t →
    (aluMachine c table).step b code { s with wait := x } = .next { t with wait := x }

/-- `machine_step_region_rel` for a step that agrees at the counters after this step's
completions only; the machine step counts one step and leaves those counters. -/
theorem machine_step_region_relW {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c}
    {st : Isa.cdna5.State c}
    (hst : (aluMachine c table).step b code
      { s with wait := (inp.releases st.cu.steps).foldl WaitCounters.decrement st.slot.wave.wait } =
      .next { t with wait :=
        (inp.releases st.cu.steps).foldl WaitCounters.decrement st.slot.wave.wait })
    (hs : withClocks inp st.cu.cursor st.slot.wave = { s with wait := st.slot.wave.wait })
    (hiss : RjIsa.Step.issuable s = true) (hidle : Idle st) (hl : Loaded b code st) :
    ∃ u, (mmachine c table inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = { t with wait := u.slot.wave.wait } ∧ Idle u ∧
      Loaded b code u ∧ RjIsa.Step.issuable t = true ∧
      u.slot.wave.wait =
        (inp.releases st.cu.steps).foldl WaitCounters.decrement st.slot.wave.wait ∧
      u.cu.steps = st.cu.steps + 1 := by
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
    at e hst
  have hs' : withClocks (quiet inp) (relState inp st).cu.cursor (relState inp st).slot.wave =
      { s with wait := x } := by
    show withClocks inp st.cu.cursor (relWave inp st) = _
    rw [e]
    exact congrArg (fun w : WaveState c => { w with wait := x }) hs
  have hidle' : Idle (relState inp st) :=
    ⟨hidle.1, by show (relWave inp st).sleep.cycles = 0; rw [e]; exact hidle.2,
      by show (relWave inp st).trap.pendingMemoryTrap = .none; rw [e]; exact hidle.3⟩
  obtain ⟨u, h1, h2, h3, h4, h5, -, -⟩ :=
    machine_step_region (inp := quiet inp) (fun _ => rfl) hst hs' hiss hidle'
      ⟨hl.fit, hl.words, hl.lines⟩
  have h1' := machine_step_rel hh hidle.1 hrun hp hidle.2 h1
  have hw : u.slot.wave.wait = x := congrArg WaveState.wait h2
  refine ⟨u, h1', ?_, h3, h4, h5, hw, mstep_steps hh hidle.1 hrun hp hidle.2 h1'⟩
  rw [hw]
  exact h2

/-- **Lifting a region run that waits, with completions.** `lift_run_rel` for a `WaitSafe`
region: the completions from the state's step on keep the counters in `Q` (`RelIn`). -/
theorem lift_run_relW {pre : WaveState c → Prop} {P : Isa.cdna5.State c → Prop} {b : BitVec 64}
    {code : Array (BitVec 32)} {I : WaveState c → Prop} {Q : WaitCounters → Prop}
    (hI : WaitSafe table b code I Q) :
    ∀ (fuel : Nat) {s t : WaveState c} {st : Isa.cdna5.State c},
      run ((Wave.Region.ofRange b code pre).sys (aluMachine c table))
        ((Wave.Region.ofRange b code pre).exitTest (aluMachine c table)) fuel s = .exit t →
      I s → withClocks inp st.cu.cursor st.slot.wave = { s with wait := st.slot.wave.wait } →
      RelIn inp Q st.cu.steps st.slot.wave.wait →
      RjIsa.Step.issuable s = true → Idle st → Loaded b code st →
      ∃ u, Reach ((mregion b code.size P).sys (mmachine c table inp))
          ((mregion b code.size P).exitTest (mmachine c table inp)) st (.exit u) ∧
        withClocks inp u.cu.cursor u.slot.wave = { t with wait := u.slot.wave.wait } := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t st h _ hs _ _ _ _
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
    intro s t st h hIs hs hq hiss hidle hl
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
      obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ :=
        machine_step_region_relW (hI.comm s s' _ hIs hq.next.now hst) hs hiss hidle hl
      have hq' : RelIn inp Q u.cu.steps u.slot.wave.wait := by
        rw [h6, h7]; exact hq.next
      obtain ⟨v, hv, hvt⟩ := ih hr (hI.step s s' hIs hst) h2 hq' h5 h3 h4
      exact ⟨v, Reach.next (by rw [hex, he]) h1 hv, hvt⟩
    · rw [run_of_ex he] at h
      cases h
      exact ⟨st, Reach.of_ex (by rw [hex, he]), hs⟩

/-- **Lifting an equivalence of regions that wait, with completions.** `Equiv.liftRel` for
`WaitSafe` regions: the machine precondition `P` gives `MPre` and that the inputs' completions
keep the counters in `Q` from the state's step on (`RelIn`); `P` must be satisfiable. -/
theorem Equiv.liftRelW {Ω : Type} {pre : WaveState c → Prop} {obs : WaveState c → Ω → Prop}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {I₁ I₂ : WaveState c → Prop}
    {Q : WaitCounters → Prop} {P : Isa.cdna5.State c → Prop}
    (hw₁ : WaitSafe table b₁ c₁ I₁ Q) (hw₂ : WaitSafe table b₂ c₂ I₂ Q)
    (hI₁ : ∀ w, pre w → I₁ { w with pc := b₁ }) (hI₂ : ∀ w, pre w → I₂ { w with pc := b₂ })
    (hpre : ∀ k w, pre w → pre (withClocks inp k w))
    (hiss : ∀ w, pre w → RjIsa.Step.issuable w = true)
    (hobs : ∀ k w ω, obs (withClocks inp k w) ω ↔ obs w ω)
    (hobsw : ∀ w x ω, obs { w with wait := x } ω ↔ obs w ω)
    (hP : ∀ st, P st → MPre pre b₁ c₁ b₂ c₂ st ∧ RelIn inp Q st.cu.steps st.slot.wave.wait)
    (hsat : ∃ st, P st)
    (h : Logic.Equiv (aluMachine c table) pre obs (Wave.Region.ofRange b₁ c₁ pre)
      (Wave.Region.ofRange b₂ c₂ pre)) :
    Logic.Equiv (mmachine c table inp) P (mobs obs) (mregion b₁ c₁.size P)
      (mregion b₂ c₂.size P) := by
  refine ⟨hsat, fun st hst => ?_⟩
  obtain ⟨⟨hp, hidle, hl₁, hl₂⟩, hq⟩ := hP st hst
  have hw := hpre st.cu.cursor _ hp
  obtain ⟨t₁, t₂, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ho⟩ := h.2 _ hw
  obtain ⟨u₁, r₁, e₁⟩ := lift_run_relW (P := P) hw₁ n₁ h₁ (hI₁ _ hw)
    (init_withClocks b₁ c₁.size _ st) hq (by have h := hiss _ hw; exact h)
    ⟨hidle.1, hidle.2, hidle.3⟩ (hl₁.of_vm rfl rfl)
  obtain ⟨u₂, r₂, e₂⟩ := lift_run_relW (P := P) hw₂ n₂ h₂ (hI₂ _ hw)
    (init_withClocks b₂ c₂.size _ st) hq (by have h := hiss _ hw; exact h)
    ⟨hidle.1, hidle.2, hidle.3⟩ (hl₂.of_vm rfl rfl)
  refine ⟨u₁, u₂, r₁, r₂, fun ω => ?_⟩
  have k₁ : obs u₁.slot.wave ω ↔ obs t₁ ω := by
    rw [← hobs u₁.cu.cursor u₁.slot.wave ω, e₁]; exact hobsw t₁ _ ω
  have k₂ : obs u₂.slot.wave ω ↔ obs t₂ ω := by
    rw [← hobs u₂.cu.cursor u₂.slot.wave ω, e₂]; exact hobsw t₂ _ ω
  exact k₁.trans ((ho ω).trans k₂.symm)

end RjIsa.Logic.Cdna5
