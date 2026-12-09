-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Machine

/-!
# Unary program logic (plan §2.9 V3)

Triples are defined semantically through `run`; every rule below is a theorem, so each rule is
sound by construction (no rule is assumed).

* `Total step ex P Q`: from every `P` state some fuel reaches an exit, in a `Q` state. By
  `run_mono` the same exit is the outcome for every larger fuel, and by `Reach.det` no other
  finished outcome (halt, stall, fault, error, gap) is possible.
* `Partial step ex P Q`: every exit a `P` state reaches is a `Q` state.
* `TotalPlus`/`PartialPlus`: the same with the first step taken before the first exit test (a
  loop body from its head back to its head).
* `Spec step ex P Φ`: from every `P` state the run finishes in an outcome `Φ` accepts; a contract
  states the expected non-normal outcome this way (`spec_stop`, `spec_outcome`).
* `Safe step ex P`: no fuel makes a `P` state's run stall, fault, error or hit a gap.

Rules: exit and step (`total_exit`, `total_step`, `totalPlus_step`), sequencing (`total_seq`,
`total_seq_mid`), consequence (`total_conseq`), disjunction and existentials (`total_disj`,
`total_exists`, `total_pure`), conditionals (`total_cases`, `total_branch`), the frame rule over
a location footprint (`total_frame`), the loop rules (`total_loop`, `total_loop_path`,
`partial_loop`), the partial-correctness counterparts, and the outcome rules (`safe_of_total`,
`safe_inv`, `spec_of_total`, `spec_seq`, `spec_step`, `spec_stop`, `spec_outcome`).
-/

namespace RjIsa.Logic

section Defs

variable {σ : Type} (step : σ → Step σ) (ex : σ → Bool)

/-- Total correctness: from every `P` state the run reaches an exit, in a `Q` state. -/
def Total (P Q : σ → Prop) : Prop := ∀ s, P s → ∃ t, Reach step ex s (.exit t) ∧ Q t

/-- Partial correctness: every exit a `P` state reaches is a `Q` state. -/
def Partial (P Q : σ → Prop) : Prop := ∀ s, P s → ∀ t, Reach step ex s (.exit t) → Q t

/-- `Total` with the first step taken before the first exit test. -/
def TotalPlus (P Q : σ → Prop) : Prop := ∀ s, P s → ∃ t, ReachPlus step ex s (.exit t) ∧ Q t

/-- `Partial` with the first step taken before the first exit test. -/
def PartialPlus (P Q : σ → Prop) : Prop :=
  ∀ s, P s → ∀ t, ReachPlus step ex s (.exit t) → Q t

/-- Outcome contract: from every `P` state the run finishes, in an outcome `Φ` accepts. -/
def Spec (P : σ → Prop) (Φ : Outcome σ → Prop) : Prop :=
  ∀ s, P s → ∃ o, o.Done ∧ Reach step ex s o ∧ Φ o

/-- Safety: at no fuel does a `P` state's run stall, fault, error or hit a model gap. -/
def Safe (P : σ → Prop) : Prop := ∀ s, P s → ∀ n, ¬(run step ex n s).Bad

end Defs

variable {σ : Type} {step : σ → Step σ} {ex ex' : σ → Bool} {P P' P₁ P₂ Q Q' R R₁ R₂ : σ → Prop}

private theorem not_ex_of_sub (hsub : ∀ s, ex s = true → ex' s = true) {s : σ}
    (h : ex' s = false) : ex s = false := by
  cases he : ex s
  · rfl
  · exact absurd (hsub s he) (by simp [h])

theorem sub_or_left (mid : σ → Bool) : ∀ s, ex s = true → (ex s || mid s) = true := by
  intro s h; simp [h]

/-! ## Total correctness -/

/-- Exit: a `P` state that passes the exit test is its own exit. -/
theorem total_exit (h : ∀ s, P s → ex s = true ∧ Q s) : Total step ex P Q :=
  fun s hs => ⟨s, Reach.of_ex (h s hs).1, (h s hs).2⟩

/-- Step: one `next` step from a non-exit state into `R`, then `R` to `Q`. -/
theorem total_step (h : ∀ s, P s → ex s = false ∧ ∃ t, step s = .next t ∧ R t)
    (hR : Total step ex R Q) : Total step ex P Q := by
  intro s hs
  obtain ⟨hex, t, hst, ht⟩ := h s hs
  obtain ⟨u, hu, hq⟩ := hR t ht
  exact ⟨u, Reach.next hex hst hu, hq⟩

/-- Step for a run that steps first. -/
theorem totalPlus_step (h : ∀ s, P s → ∃ t, step s = .next t ∧ R t) (hR : Total step ex R Q) :
    TotalPlus step ex P Q := by
  intro s hs
  obtain ⟨t, hst, ht⟩ := h s hs
  obtain ⟨u, hu, hq⟩ := hR t ht
  exact ⟨u, ReachPlus.next hst hu, hq⟩

theorem total_of_totalPlus (hne : ∀ s, P s → ex s = false) (h : TotalPlus step ex P Q) :
    Total step ex P Q := by
  intro s hs
  obtain ⟨t, ht, hq⟩ := h s hs
  exact ⟨t, (Reach.of_not_ex (hne s hs)).mpr ht, hq⟩

/-- Sequencing: run to an exit of a larger exit set `ex'` (the end of a prefix), then on. -/
theorem total_seq (hsub : ∀ s, ex s = true → ex' s = true) (h₁ : Total step ex' P R)
    (h₂ : Total step ex R Q) : Total step ex P Q := by
  intro s hs
  obtain ⟨t, ht, hr⟩ := h₁ s hs
  obtain ⟨u, hu, hq⟩ := h₂ t hr
  exact ⟨u, Reach.seq hsub ht hu, hq⟩

/-- Sequencing through the intermediate exits `mid` (the PC that ends the first part). -/
theorem total_seq_mid (mid : σ → Bool) (h₁ : Total step (fun s => ex s || mid s) P R)
    (h₂ : Total step ex R Q) : Total step ex P Q :=
  total_seq (sub_or_left mid) h₁ h₂

theorem totalPlus_seq (hsub : ∀ s, ex s = true → ex' s = true) (h₁ : TotalPlus step ex' P R)
    (h₂ : Total step ex R Q) : TotalPlus step ex P Q := by
  intro s hs
  obtain ⟨t, ht, hr⟩ := h₁ s hs
  obtain ⟨u, hu, hq⟩ := h₂ t hr
  exact ⟨u, ReachPlus.seq hsub ht hu, hq⟩

/-- Consequence. -/
theorem total_conseq (hP : ∀ s, P' s → P s) (h : Total step ex P Q) (hQ : ∀ t, Q t → Q' t) :
    Total step ex P' Q' := by
  intro s hs
  obtain ⟨t, ht, hq⟩ := h s (hP s hs)
  exact ⟨t, ht, hQ t hq⟩

theorem totalPlus_conseq (hP : ∀ s, P' s → P s) (h : TotalPlus step ex P Q)
    (hQ : ∀ t, Q t → Q' t) : TotalPlus step ex P' Q' := by
  intro s hs
  obtain ⟨t, ht, hq⟩ := h s (hP s hs)
  exact ⟨t, ht, hQ t hq⟩

/-- Disjunction. -/
theorem total_disj (h₁ : Total step ex P₁ Q) (h₂ : Total step ex P₂ Q) :
    Total step ex (fun s => P₁ s ∨ P₂ s) Q := by
  rintro s (hs | hs)
  · exact h₁ s hs
  · exact h₂ s hs

/-- Existential precondition. -/
theorem total_exists {α : Type} {P : α → σ → Prop} (h : ∀ x, Total step ex (P x) Q) :
    Total step ex (fun s => ∃ x, P x s) Q := by
  rintro s ⟨x, hs⟩
  exact h x s hs

/-- A pure fact in the precondition. -/
theorem total_pure {φ : Prop} (h : φ → Total step ex P Q) :
    Total step ex (fun s => φ ∧ P s) Q := by
  rintro s ⟨hφ, hs⟩
  exact h hφ s hs

/-- Conditional: split the precondition on a test. -/
theorem total_cases (b : σ → Bool) (h₁ : Total step ex (fun s => P s ∧ b s = true) Q)
    (h₂ : Total step ex (fun s => P s ∧ b s = false) Q) : Total step ex P Q := by
  intro s hs
  cases hb : b s
  · exact h₂ s ⟨hs, hb⟩
  · exact h₁ s ⟨hs, hb⟩

/-- Branch: a conditional branch steps into `R₁` when `b` holds and into `R₂` otherwise. -/
theorem total_branch (b : σ → Bool)
    (h : ∀ s, P s → ex s = false ∧ ∃ t, step s = .next t ∧ (b s = true → R₁ t) ∧
      (b s = false → R₂ t))
    (h₁ : Total step ex R₁ Q) (h₂ : Total step ex R₂ Q) : Total step ex P Q := by
  intro s hs
  obtain ⟨hex, t, hst, ht₁, ht₂⟩ := h s hs
  cases hb : b s
  · obtain ⟨u, hu, hq⟩ := h₂ t (ht₂ hb)
    exact ⟨u, Reach.next hex hst hu, hq⟩
  · obtain ⟨u, hu, hq⟩ := h₁ t (ht₁ hb)
    exact ⟨u, Reach.next hex hst hu, hq⟩

/-! ## Frame rule -/

section Frame

variable {ι ν : Type}

/-- `s` and `t` agree at every location outside the footprint `W`. -/
def Agree (rd : σ → ι → ν) (W : ι → Prop) (s t : σ) : Prop := ∀ l, ¬W l → rd s l = rd t l

/-- Every `next` step from a non-exit `J` state stays in `J` and changes no location outside
`W`: the code's write footprint is `W` under the invariant `J`. -/
def Modifies (step : σ → Step σ) (ex : σ → Bool) (J : σ → Prop) (rd : σ → ι → ν) (W : ι → Prop) :
    Prop :=
  ∀ s t, J s → ex s = false → step s = .next t → J t ∧ Agree rd W s t

/-- `F` depends only on the locations outside `W`. -/
def Indep (rd : σ → ι → ν) (W : ι → Prop) (F : σ → Prop) : Prop :=
  ∀ s t, Agree rd W s t → F s → F t

theorem Agree.refl (rd : σ → ι → ν) (W : ι → Prop) (s : σ) : Agree rd W s s := fun _ _ => rfl

theorem Agree.trans {rd : σ → ι → ν} {W : ι → Prop} {s t u : σ} (h₁ : Agree rd W s t)
    (h₂ : Agree rd W t u) : Agree rd W s u := fun l hl => (h₁ l hl).trans (h₂ l hl)

theorem Agree.mono {rd : σ → ι → ν} {W W' : ι → Prop} {s t : σ} (h : Agree rd W s t)
    (hW : ∀ l, W l → W' l) : Agree rd W' s t := fun l hl => h l fun hw => hl (hW l hw)

/-- A predicate on a set of locations outside `W` is independent of `W`. -/
theorem Indep.of_reads {rd : σ → ι → ν} {W : ι → Prop} {F : σ → Prop} (D : ι → Prop)
    (hD : ∀ l, D l → ¬W l) (hF : ∀ s t, (∀ l, D l → rd s l = rd t l) → F s → F t) :
    Indep rd W F :=
  fun s t h => hF s t fun l hl => h l (hD l hl)

/-- Runs from `J` states keep `J` and agree with their start outside `W`. -/
theorem run_agree {J : σ → Prop} {rd : σ → ι → ν} {W : ι → Prop}
    (hm : Modifies step ex J rd W) :
    ∀ {n : Nat} {s t : σ}, J s → run step ex n s = .exit t → J t ∧ Agree rd W s t
  | 0, s, t, hJ, h => by
    cases hs : ex s <;> simp [run, hs] at h
    exact h ▸ ⟨hJ, Agree.refl rd W s⟩
  | n + 1, s, t, hJ, h => by
    cases hs : ex s
    · simp only [run, hs, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, hst, hu⟩ := Step.then_exit h
      obtain ⟨hJu, hsu⟩ := hm s u hJ hs hst
      obtain ⟨hJt, hut⟩ := run_agree hm hJu hu
      exact ⟨hJt, hsu.trans hut⟩
    · rw [run_of_ex hs] at h
      cases h
      exact ⟨hJ, Agree.refl rd W s⟩

/-- Frame rule: a frame `F` over locations the code does not write survives the triple. -/
theorem total_frame {J F : σ → Prop} {rd : σ → ι → ν} {W : ι → Prop} (h : Total step ex P Q)
    (hm : Modifies step ex J rd W) (hJ : ∀ s, P s → J s) (hF : Indep rd W F) :
    Total step ex (fun s => P s ∧ F s) (fun t => Q t ∧ F t) := by
  rintro s ⟨hs, hf⟩
  obtain ⟨t, ⟨n, hn⟩, hq⟩ := h s hs
  exact ⟨t, ⟨n, hn⟩, hq, hF s t (run_agree hm (hJ s hs) hn).2 hf⟩

/-- Frame rule, partial correctness. -/
theorem partial_frame {J F : σ → Prop} {rd : σ → ι → ν} {W : ι → Prop}
    (h : Partial step ex P Q) (hm : Modifies step ex J rd W) (hJ : ∀ s, P s → J s)
    (hF : Indep rd W F) : Partial step ex (fun s => P s ∧ F s) (fun t => Q t ∧ F t) := by
  rintro s ⟨hs, hf⟩ t ⟨n, hn⟩
  exact ⟨h s hs t ⟨n, hn⟩, hF s t (run_agree hm (hJ s hs) hn).2 hf⟩

end Frame

/-! ## Loops -/

/-- Loop rule, total correctness, for every trip count. `h` tests the loop head; `I` is the
invariant at the head and `m` a measure. Each iteration runs from a non-exit head (one step at
least) to the head again with `I` and a smaller measure, or to an exit in `Q`. -/
theorem total_loop (h : σ → Bool) (I : σ → Prop) (m : σ → Nat)
    (hdone : ∀ s, I s → h s = true → ex s = true → Q s)
    (body : ∀ k, TotalPlus step (fun s => ex s || h s)
      (fun s => I s ∧ h s = true ∧ ex s = false ∧ m s = k)
      (fun t => (I t ∧ h t = true ∧ ex t = false ∧ m t < k) ∨ (ex t = true ∧ Q t))) :
    Total step ex (fun s => I s ∧ h s = true) Q := by
  suffices H : ∀ N s, m s < N → I s → h s = true → ∃ t, Reach step ex s (.exit t) ∧ Q t by
    rintro s ⟨hI, hh⟩
    exact H (m s + 1) s (Nat.lt_succ_self _) hI hh
  intro N
  induction N with
  | zero => intro s hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    intro s hm hI hh
    cases hs : ex s
    · obtain ⟨t, ht, hpost⟩ := body (m s) s ⟨hI, hh, hs, rfl⟩
      rcases hpost with ⟨hIt, hht, hext, hmt⟩ | ⟨hext, hq⟩
      · obtain ⟨u, hu, hq⟩ := ih t (by omega) hIt hht
        exact ⟨u, (Reach.of_not_ex hs).mpr (ReachPlus.seq (sub_or_left h) ht hu), hq⟩
      · exact ⟨t, (Reach.of_not_ex hs).mpr (ReachPlus.seq (sub_or_left h) ht
          (Reach.of_ex hext)), hq⟩
    · exact ⟨s, Reach.of_ex hs, hdone s hI hh hs⟩

/-- Loop rule over paths: each iteration is a path (any number of steps, no exit passed) from an
`I` state to an `I` state with a smaller measure, or to an exit in `Q`. The head is implicit in
`I`; this is the shape the relational loop rule uses. -/
theorem total_loop_path (I : σ → Prop) (m : σ → Nat) (hhead : ∀ s, I s → ex s = false)
    (body : ∀ s, I s → ∃ t, Path step ex s t ∧
      ((I t ∧ m t < m s) ∨ (ex t = true ∧ Q t))) :
    Total step ex I Q := by
  suffices H : ∀ N s, m s < N → I s → ∃ t, Reach step ex s (.exit t) ∧ Q t by
    intro s hI
    exact H (m s + 1) s (Nat.lt_succ_self _) hI
  intro N
  induction N with
  | zero => intro s hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    intro s hm hI
    obtain ⟨t, hp, hpost⟩ := body s hI
    obtain ⟨j, hj⟩ := hp.run (hhead s hI)
    rcases hpost with ⟨hIt, hmt⟩ | ⟨hext, hq⟩
    · obtain ⟨u, ⟨k, hk⟩, hq⟩ := ih t (by omega) hIt
      exact ⟨u, ⟨j + k, by rw [hj, hk]⟩, hq⟩
    · exact ⟨t, ⟨j + 0, by rw [hj, run_of_ex hext]⟩, hq⟩

/-! ## Partial correctness -/

/-- A run that reaches an exit passes the first exit of a larger exit set first. -/
theorem Reach.split (hsub : ∀ s, ex s = true → ex' s = true) {s t : σ}
    (h : Reach step ex s (.exit t)) : ∃ u, Reach step ex' s (.exit u) ∧ Reach step ex u (.exit t) := by
  cases hs' : ex' s
  · have hs := not_ex_of_sub hsub hs'
    obtain ⟨n, hn⟩ := h
    rw [run_of_not_ex hs] at hn
    obtain ⟨u, hu, n', -, hn'⟩ := runPlus_split hsub hn
    exact ⟨u, (Reach.of_not_ex hs').mpr hu, n', hn'⟩
  · exact ⟨s, Reach.of_ex hs', h⟩

theorem partial_of_total (h : Total step ex P Q) : Partial step ex P Q := by
  intro s hs t ht
  obtain ⟨u, hu, hq⟩ := h s hs
  have := Reach.det ht hu (Outcome.done_exit t) (Outcome.done_exit u)
  cases this
  exact hq

theorem partial_exit (h : ∀ s, P s → ex s = true → Q s)
    (hstep : ∀ s, P s → ex s = false → ∀ t, step s = .next t → R t)
    (hR : Partial step ex R Q) : Partial step ex P Q := by
  intro s hs t ⟨n, hn⟩
  cases hex : ex s
  · rw [run_of_not_ex hex] at hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [runPlus_succ] at hn
      obtain ⟨u, hst, hu⟩ := Step.then_exit hn
      exact hR u (hstep s hs hex u hst) t ⟨n, hu⟩
  · rw [run_of_ex hex] at hn
    cases hn
    exact h s hs hex

/-- Step, partial correctness: every `next` successor of a non-exit `P` state is an `R` state. -/
theorem partial_step (hstep : ∀ s, P s → ex s = false ∧ ∀ t, step s = .next t → R t)
    (hR : Partial step ex R Q) : Partial step ex P Q :=
  partial_exit (fun s hs h => by simp [(hstep s hs).1] at h)
    (fun s hs _ => (hstep s hs).2) hR

theorem partial_seq (hsub : ∀ s, ex s = true → ex' s = true) (h₁ : Partial step ex' P R)
    (h₂ : Partial step ex R Q) : Partial step ex P Q := by
  intro s hs t ht
  obtain ⟨u, hu, hut⟩ := Reach.split hsub ht
  exact h₂ u (h₁ s hs u hu) t hut

theorem partial_conseq (hP : ∀ s, P' s → P s) (h : Partial step ex P Q) (hQ : ∀ t, Q t → Q' t) :
    Partial step ex P' Q' :=
  fun s hs t ht => hQ t (h s (hP s hs) t ht)

theorem partial_disj (h₁ : Partial step ex P₁ Q) (h₂ : Partial step ex P₂ Q) :
    Partial step ex (fun s => P₁ s ∨ P₂ s) Q := by
  rintro s (hs | hs)
  · exact h₁ s hs
  · exact h₂ s hs

/-- Loop rule, partial correctness: an invariant at the head and no measure. -/
theorem partial_loop (h : σ → Bool) (I : σ → Prop)
    (hdone : ∀ s, I s → h s = true → ex s = true → Q s)
    (body : PartialPlus step (fun s => ex s || h s) (fun s => I s ∧ h s = true ∧ ex s = false)
      (fun t => (I t ∧ h t = true ∧ ex t = false) ∨ (ex t = true ∧ Q t))) :
    Partial step ex (fun s => I s ∧ h s = true) Q := by
  suffices H : ∀ N n s t, n < N → I s → h s = true → run step ex n s = .exit t → Q t by
    rintro s ⟨hI, hh⟩ t ⟨n, hn⟩
    exact H (n + 1) n s t (Nat.lt_succ_self _) hI hh hn
  intro N
  induction N with
  | zero => intro n s t hn; exact absurd hn (Nat.not_lt_zero _)
  | succ N ih =>
    intro n s t hn hI hh hrun
    cases hs : ex s
    · rw [run_of_not_ex hs] at hrun
      obtain ⟨u, hu, n', hn', hrun'⟩ := runPlus_split (sub_or_left h) hrun
      rcases body s ⟨hI, hh, hs⟩ u hu with ⟨hIu, hhu, -⟩ | ⟨hexu, hq⟩
      · exact ih n' u t (by omega) hIu hhu hrun'
      · rw [run_of_ex hexu] at hrun'
        cases hrun'
        exact hq
    · rw [run_of_ex hs] at hrun
      cases hrun
      exact hdone s hI hh hs

/-! ## Outcomes: safety and expected non-normal outcomes -/

/-- A total triple rules out stalls, faults, errors and gaps. -/
theorem safe_of_total (h : Total step ex P Q) : Safe step ex P := by
  intro s hs n hbad
  obtain ⟨t, ht, -⟩ := h s hs
  have := Reach.det ⟨n, rfl⟩ ht (Outcome.bad_done hbad) (Outcome.done_exit t)
  rw [this] at hbad
  exact hbad

/-- Safety by an invariant: every non-exit `J` state steps to a `J` state or halts. -/
theorem safe_inv (J : σ → Prop) (hP : ∀ s, P s → J s)
    (hJ : ∀ s, J s → ex s = false → (∃ t, step s = .next t ∧ J t) ∨ ∃ t, step s = .halt t) :
    Safe step ex P := by
  suffices H : ∀ n s, J s → ¬(run step ex n s).Bad from fun s hs n => H n s (hP s hs)
  intro n
  induction n with
  | zero => intro s _; cases hs : ex s <;> simp [run, hs, Outcome.Bad]
  | succ n ih =>
    intro s hJs
    cases hs : ex s
    · simp only [run, hs, Bool.false_eq_true, ↓reduceIte]
      rcases hJ s hJs hs with ⟨t, hst, hJt⟩ | ⟨t, hst⟩
      · rw [hst, Step.then_next]; exact ih t hJt
      · rw [hst, Step.then_halt]; exact id
    · simp [run_of_ex hs, Outcome.Bad]

theorem spec_of_total (h : Total step ex P Q) :
    Spec step ex P (fun o => ∃ t, o = .exit t ∧ Q t) := by
  intro s hs
  obtain ⟨t, ht, hq⟩ := h s hs
  exact ⟨.exit t, trivial, ht, t, rfl, hq⟩

theorem spec_conseq {Φ Ψ : Outcome σ → Prop} (hP : ∀ s, P' s → P s) (h : Spec step ex P Φ)
    (hΦ : ∀ o, Φ o → Ψ o) : Spec step ex P' Ψ := by
  intro s hs
  obtain ⟨o, hd, ho, hφ⟩ := h s (hP s hs)
  exact ⟨o, hd, ho, hΦ o hφ⟩

/-- Sequencing a contract after a total prefix. -/
theorem spec_seq {Φ : Outcome σ → Prop} (hsub : ∀ s, ex s = true → ex' s = true)
    (h₁ : Total step ex' P R) (h₂ : Spec step ex R Φ) : Spec step ex P Φ := by
  intro s hs
  obtain ⟨t, ht, hr⟩ := h₁ s hs
  obtain ⟨o, hd, ho, hφ⟩ := h₂ t hr
  exact ⟨o, hd, Reach.seq hsub ht ho, hφ⟩

theorem spec_step {Φ : Outcome σ → Prop} (h : ∀ s, P s → ex s = false ∧ ∃ t, step s = .next t ∧ R t)
    (hR : Spec step ex R Φ) : Spec step ex P Φ := by
  intro s hs
  obtain ⟨hex, t, hst, ht⟩ := h s hs
  obtain ⟨o, hd, ho, hφ⟩ := hR t ht
  exact ⟨o, hd, Reach.next hex hst ho, hφ⟩

/-- A final step: a non-exit `P` state whose step does not continue (halt, stall, fault, error or
gap) ends the run with that outcome. -/
theorem spec_stop {Φ : Outcome σ → Prop}
    (h : ∀ s, P s → ex s = false ∧ (∀ t, step s ≠ .next t) ∧ Φ ((step s).then .fuel)) :
    Spec step ex P Φ := by
  intro s hs
  obtain ⟨hex, hnn, hφ⟩ := h s hs
  refine ⟨(step s).then .fuel, ?_, ⟨1, ?_⟩, hφ⟩
  · cases hst : step s with
    | next t => exact absurd hst (hnn t)
    | _ => simp
  · cases hst : step s with
    | next t => exact absurd hst (hnn t)
    | _ => simp [run, hex, hst]

/-- The expected-fault contract: the step faults into an `R` state. -/
theorem spec_fault (h : ∀ s, P s → ex s = false ∧ ∃ t, step s = .fault t ∧ R t) :
    Spec step ex P (fun o => ∃ t, o = .fault t ∧ R t) :=
  spec_stop fun s hs => by
    obtain ⟨hex, t, hst, ht⟩ := h s hs
    exact ⟨hex, by simp [hst], t, by simp [hst], ht⟩

/-- The expected-error contract: the step reports a modeled error into an `R` state. -/
theorem spec_error (h : ∀ s, P s → ex s = false ∧ ∃ t, step s = .error t ∧ R t) :
    Spec step ex P (fun o => ∃ t, o = .error t ∧ R t) :=
  spec_stop fun s hs => by
    obtain ⟨hex, t, hst, ht⟩ := h s hs
    exact ⟨hex, by simp [hst], t, by simp [hst], ht⟩

/-- A contract fixes the outcome: every finished run from a `P` state ends in a `Φ` outcome, so
a contract that names a fault excludes every other outcome. -/
theorem spec_outcome {Φ : Outcome σ → Prop} (h : Spec step ex P Φ) {s : σ} (hs : P s) {n : Nat}
    (hd : (run step ex n s).Done) : Φ (run step ex n s) := by
  obtain ⟨o, hod, ho, hφ⟩ := h s hs
  rw [Reach.det ⟨n, rfl⟩ ho hd hod]
  exact hφ

/-! ## Regions -/

namespace Region

variable {κ π : Type} [DecidableEq π] (M : Machine κ σ π) (r : Region κ σ π)

/-- A region's total triple: from every state satisfying the region precondition, the region
run (PC at the entry) reaches an exit PC in a `Q` state. -/
def Total (Q : σ → Prop) : Prop := ∀ s, r.pre s → ∃ t, r.Reach M s (.exit t) ∧ Q t

/-- A region triple is a triple of its code over the entry states. -/
theorem total_iff (Q : σ → Prop) :
    r.Total M Q ↔
      RjIsa.Logic.Total (r.sys M) (r.exitTest M) (fun s => ∃ s₀, r.pre s₀ ∧ s = r.init M s₀) Q := by
  constructor
  · rintro h _ ⟨s₀, hs₀, rfl⟩
    exact h s₀ hs₀
  · intro h s hs
    exact h _ ⟨s, hs, rfl⟩

end Region

end RjIsa.Logic
