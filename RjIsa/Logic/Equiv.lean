-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Hoare

/-!
# Relational program logic (plan §2.9 V4)

* `RTotal step₁ ex₁ step₂ ex₂ Pre Post`: from every pair of states related by `Pre`, both runs
  reach an exit, and the exit states are related by `Post`. It is the relational counterpart of
  `Total`; the rules below are theorems about it.
* `Equiv M pre obs r₁ r₂` and `Refines M pre obs r₁ r₂` are region equivalence and refinement:
  `pre` is satisfiable, both regions terminate normally (reach an exit PC) from every `pre` state,
  and the sets of permitted observations of the two exit states are equal (`Equiv`) or the first
  is included in the second (`Refines`). Observations are sets (`obs : σ → Ω → Prop`), so a loose
  output such as a NaN payload is a set of permitted values.
* Fuel exhaustion never counts as agreement: an equivalence implies that both runs finish, so two
  exhausted runs refute it (`Equiv.not_exhausted`), and an equivalence of loops can only come from
  a proof over every trip count (`rtotal_loop`), not from fuel-bounded unrolling.

Rules: `rtotal_exit`, `rtotal_conseq`, `rtotal_seq`/`rtotal_seq_mid` (sequencing),
`rtotal_left`/`rtotal_right` (a unary triple on one side), `rtotal_prod` (two unary triples),
`rtotal_disj`/`rtotal_exists`, and the relational loop rules `rtotal_loop` (any stated alignment:
each round, each side follows a path of its own length) and `rtotal_loop_lockstep` (one body
iteration per side and round). `equiv_of_rtotal`/`refines_of_rtotal` turn a relational triple over
the two regions' entry states into an equivalence or refinement.
-/

namespace RjIsa.Logic

section Defs

variable {σ₁ σ₂ : Type} (step₁ : σ₁ → Step σ₁) (ex₁ : σ₁ → Bool) (step₂ : σ₂ → Step σ₂)
  (ex₂ : σ₂ → Bool)

/-- Relational total correctness. -/
def RTotal (Pre Post : σ₁ → σ₂ → Prop) : Prop :=
  ∀ s₁ s₂, Pre s₁ s₂ → ∃ t₁ t₂, Reach step₁ ex₁ s₁ (.exit t₁) ∧ Reach step₂ ex₂ s₂ (.exit t₂) ∧
    Post t₁ t₂

/-- `RTotal` with the first step of each side taken before its first exit test. -/
def RTotalPlus (Pre Post : σ₁ → σ₂ → Prop) : Prop :=
  ∀ s₁ s₂, Pre s₁ s₂ → ∃ t₁ t₂, ReachPlus step₁ ex₁ s₁ (.exit t₁) ∧
    ReachPlus step₂ ex₂ s₂ (.exit t₂) ∧ Post t₁ t₂

end Defs

variable {σ₁ σ₂ : Type} {step₁ : σ₁ → Step σ₁} {ex₁ ex₁' : σ₁ → Bool} {step₂ : σ₂ → Step σ₂}
  {ex₂ ex₂' : σ₂ → Bool} {Pre Pre' Mid Post Post' : σ₁ → σ₂ → Prop}

/-- Both sides already at an exit. -/
theorem rtotal_exit (h : ∀ s₁ s₂, Pre s₁ s₂ → ex₁ s₁ = true ∧ ex₂ s₂ = true ∧ Post s₁ s₂) :
    RTotal step₁ ex₁ step₂ ex₂ Pre Post := by
  intro s₁ s₂ hs
  obtain ⟨h₁, h₂, hp⟩ := h s₁ s₂ hs
  exact ⟨s₁, s₂, Reach.of_ex h₁, Reach.of_ex h₂, hp⟩

/-- Consequence. -/
theorem rtotal_conseq (hP : ∀ s₁ s₂, Pre' s₁ s₂ → Pre s₁ s₂)
    (h : RTotal step₁ ex₁ step₂ ex₂ Pre Post) (hQ : ∀ t₁ t₂, Post t₁ t₂ → Post' t₁ t₂) :
    RTotal step₁ ex₁ step₂ ex₂ Pre' Post' := by
  intro s₁ s₂ hs
  obtain ⟨t₁, t₂, h₁, h₂, hp⟩ := h s₁ s₂ (hP s₁ s₂ hs)
  exact ⟨t₁, t₂, h₁, h₂, hQ t₁ t₂ hp⟩

/-- Sequencing: both sides run to exits of larger exit sets (the ends of their prefixes), then
on. -/
theorem rtotal_seq (hsub₁ : ∀ s, ex₁ s = true → ex₁' s = true)
    (hsub₂ : ∀ s, ex₂ s = true → ex₂' s = true) (h₁ : RTotal step₁ ex₁' step₂ ex₂' Pre Mid)
    (h₂ : RTotal step₁ ex₁ step₂ ex₂ Mid Post) : RTotal step₁ ex₁ step₂ ex₂ Pre Post := by
  intro s₁ s₂ hs
  obtain ⟨u₁, u₂, hu₁, hu₂, hm⟩ := h₁ s₁ s₂ hs
  obtain ⟨t₁, t₂, ht₁, ht₂, hp⟩ := h₂ u₁ u₂ hm
  exact ⟨t₁, t₂, Reach.seq hsub₁ hu₁ ht₁, Reach.seq hsub₂ hu₂ ht₂, hp⟩

/-- Sequencing through intermediate exits `mid₁`, `mid₂`. -/
theorem rtotal_seq_mid (mid₁ : σ₁ → Bool) (mid₂ : σ₂ → Bool)
    (h₁ : RTotal step₁ (fun s => ex₁ s || mid₁ s) step₂ (fun s => ex₂ s || mid₂ s) Pre Mid)
    (h₂ : RTotal step₁ ex₁ step₂ ex₂ Mid Post) : RTotal step₁ ex₁ step₂ ex₂ Pre Post :=
  rtotal_seq (sub_or_left mid₁) (sub_or_left mid₂) h₁ h₂

/-- A unary triple on the left: the left side runs a prefix while the right side waits. -/
theorem rtotal_left (hsub₁ : ∀ s, ex₁ s = true → ex₁' s = true)
    (h₁ : ∀ s₂, Total step₁ ex₁' (fun s₁ => Pre s₁ s₂) (fun t₁ => Mid t₁ s₂))
    (h₂ : RTotal step₁ ex₁ step₂ ex₂ Mid Post) : RTotal step₁ ex₁ step₂ ex₂ Pre Post := by
  intro s₁ s₂ hs
  obtain ⟨u₁, hu₁, hm⟩ := h₁ s₂ s₁ hs
  obtain ⟨t₁, t₂, ht₁, ht₂, hp⟩ := h₂ u₁ s₂ hm
  exact ⟨t₁, t₂, Reach.seq hsub₁ hu₁ ht₁, ht₂, hp⟩

/-- A unary triple on the right: the right side runs a prefix while the left side waits. -/
theorem rtotal_right (hsub₂ : ∀ s, ex₂ s = true → ex₂' s = true)
    (h₁ : ∀ s₁, Total step₂ ex₂' (fun s₂ => Pre s₁ s₂) (fun t₂ => Mid s₁ t₂))
    (h₂ : RTotal step₁ ex₁ step₂ ex₂ Mid Post) : RTotal step₁ ex₁ step₂ ex₂ Pre Post := by
  intro s₁ s₂ hs
  obtain ⟨u₂, hu₂, hm⟩ := h₁ s₁ s₂ hs
  obtain ⟨t₁, t₂, ht₁, ht₂, hp⟩ := h₂ s₁ u₂ hm
  exact ⟨t₁, t₂, ht₁, Reach.seq hsub₂ hu₂ ht₂, hp⟩

/-- Two independent unary triples. -/
theorem rtotal_prod {P₁ Q₁ : σ₁ → Prop} {P₂ Q₂ : σ₂ → Prop} (h₁ : Total step₁ ex₁ P₁ Q₁)
    (h₂ : Total step₂ ex₂ P₂ Q₂) :
    RTotal step₁ ex₁ step₂ ex₂ (fun s₁ s₂ => P₁ s₁ ∧ P₂ s₂) (fun t₁ t₂ => Q₁ t₁ ∧ Q₂ t₂) := by
  rintro s₁ s₂ ⟨hs₁, hs₂⟩
  obtain ⟨t₁, ht₁, hq₁⟩ := h₁ s₁ hs₁
  obtain ⟨t₂, ht₂, hq₂⟩ := h₂ s₂ hs₂
  exact ⟨t₁, t₂, ht₁, ht₂, hq₁, hq₂⟩

theorem rtotal_disj {Pre₁ Pre₂ : σ₁ → σ₂ → Prop} (h₁ : RTotal step₁ ex₁ step₂ ex₂ Pre₁ Post)
    (h₂ : RTotal step₁ ex₁ step₂ ex₂ Pre₂ Post) :
    RTotal step₁ ex₁ step₂ ex₂ (fun s₁ s₂ => Pre₁ s₁ s₂ ∨ Pre₂ s₁ s₂) Post := by
  rintro s₁ s₂ (hs | hs)
  · exact h₁ s₁ s₂ hs
  · exact h₂ s₁ s₂ hs

theorem rtotal_exists {α : Type} {Pre : α → σ₁ → σ₂ → Prop}
    (h : ∀ x, RTotal step₁ ex₁ step₂ ex₂ (Pre x) Post) :
    RTotal step₁ ex₁ step₂ ex₂ (fun s₁ s₂ => ∃ x, Pre x s₁ s₂) Post := by
  rintro s₁ s₂ ⟨x, hs⟩
  exact h x s₁ s₂ hs

/-! ## Relational loops -/

/-- Relational loop rule, for every trip count. `R` is the relational invariant at the
synchronization points (the two loop heads); neither head is an exit. In each round, each side
follows a path of its own choosing (lockstep, or a stated alignment such as two iterations of
one loop against one of the other), and either both return to related heads with a smaller
measure, or both leave the loop together, in `Post`. -/
theorem rtotal_loop (R : σ₁ → σ₂ → Prop) (m : σ₁ → σ₂ → Nat)
    (hhead : ∀ s₁ s₂, R s₁ s₂ → ex₁ s₁ = false ∧ ex₂ s₂ = false)
    (body : ∀ s₁ s₂, R s₁ s₂ → ∃ t₁ t₂, Path step₁ ex₁ s₁ t₁ ∧ Path step₂ ex₂ s₂ t₂ ∧
      ((R t₁ t₂ ∧ m t₁ t₂ < m s₁ s₂) ∨ (ex₁ t₁ = true ∧ ex₂ t₂ = true ∧ Post t₁ t₂))) :
    RTotal step₁ ex₁ step₂ ex₂ R Post := by
  suffices H : ∀ N s₁ s₂, m s₁ s₂ < N → R s₁ s₂ → ∃ t₁ t₂, Reach step₁ ex₁ s₁ (.exit t₁) ∧
      Reach step₂ ex₂ s₂ (.exit t₂) ∧ Post t₁ t₂ by
    intro s₁ s₂ hR
    exact H (m s₁ s₂ + 1) s₁ s₂ (Nat.lt_succ_self _) hR
  intro N
  induction N with
  | zero => intro s₁ s₂ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    intro s₁ s₂ hm hR
    obtain ⟨hx₁, hx₂⟩ := hhead s₁ s₂ hR
    obtain ⟨t₁, t₂, hp₁, hp₂, hpost⟩ := body s₁ s₂ hR
    obtain ⟨j₁, hj₁⟩ := hp₁.run hx₁
    obtain ⟨j₂, hj₂⟩ := hp₂.run hx₂
    rcases hpost with ⟨hR', hm'⟩ | ⟨he₁, he₂, hp⟩
    · obtain ⟨u₁, u₂, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hp⟩ := ih t₁ t₂ (by omega) hR'
      exact ⟨u₁, u₂, ⟨j₁ + k₁, by rw [hj₁, hk₁]⟩, ⟨j₂ + k₂, by rw [hj₂, hk₂]⟩, hp⟩
    · exact ⟨t₁, t₂, ⟨j₁ + 0, by rw [hj₁, run_of_ex he₁]⟩, ⟨j₂ + 0, by rw [hj₂, run_of_ex he₂]⟩, hp⟩

/-- A run with a larger exit set that steps first and reaches an exit is a path. -/
theorem Path.of_reachPlus {σ : Type} {step : σ → Step σ} {ex ex' : σ → Bool}
    (hsub : ∀ s, ex s = true → ex' s = true) {s t : σ} (h : ReachPlus step ex' s (.exit t)) :
    Path step ex s t := by
  obtain ⟨n, hn⟩ := h
  exact Path.of_runPlus hsub hn

/-- Relational loop rule in lockstep: each round runs one body iteration on each side, from the
heads `h₁`, `h₂` back to the heads or out of both loops together. -/
theorem rtotal_loop_lockstep (h₁ : σ₁ → Bool) (h₂ : σ₂ → Bool) (R : σ₁ → σ₂ → Prop)
    (m : σ₁ → σ₂ → Nat) (hhead : ∀ s₁ s₂, R s₁ s₂ → ex₁ s₁ = false ∧ ex₂ s₂ = false)
    (body : ∀ k, RTotalPlus step₁ (fun s => ex₁ s || h₁ s) step₂ (fun s => ex₂ s || h₂ s)
      (fun s₁ s₂ => R s₁ s₂ ∧ m s₁ s₂ = k)
      (fun t₁ t₂ => (R t₁ t₂ ∧ m t₁ t₂ < k) ∨ (ex₁ t₁ = true ∧ ex₂ t₂ = true ∧ Post t₁ t₂))) :
    RTotal step₁ ex₁ step₂ ex₂ R Post := by
  refine rtotal_loop R m hhead fun s₁ s₂ hR => ?_
  obtain ⟨t₁, t₂, ht₁, ht₂, hpost⟩ := body (m s₁ s₂) s₁ s₂ ⟨hR, rfl⟩
  exact ⟨t₁, t₂, Path.of_reachPlus (sub_or_left h₁) ht₁, Path.of_reachPlus (sub_or_left h₂) ht₂,
    hpost⟩

/-! ## Region equivalence and refinement -/

section Regions

variable {κ σ π Ω : Type} [DecidableEq π]

/-- Region equivalence: `pre` is satisfiable, and from every `pre` state both regions reach an
exit PC, with equal sets of permitted observations. -/
def Equiv (M : Machine κ σ π) (pre : σ → Prop) (obs : σ → Ω → Prop) (r₁ r₂ : Region κ σ π) :
    Prop :=
  (∃ s, pre s) ∧ ∀ s, pre s → ∃ t₁ t₂, r₁.Reach M s (.exit t₁) ∧ r₂.Reach M s (.exit t₂) ∧
    ∀ ω, obs t₁ ω ↔ obs t₂ ω

/-- Region refinement: as `Equiv`, with every observation `r₁` permits also permitted by `r₂`. -/
def Refines (M : Machine κ σ π) (pre : σ → Prop) (obs : σ → Ω → Prop) (r₁ r₂ : Region κ σ π) :
    Prop :=
  (∃ s, pre s) ∧ ∀ s, pre s → ∃ t₁ t₂, r₁.Reach M s (.exit t₁) ∧ r₂.Reach M s (.exit t₂) ∧
    ∀ ω, obs t₁ ω → obs t₂ ω

variable {M : Machine κ σ π} {pre : σ → Prop} {obs : σ → Ω → Prop} {r₁ r₂ r₃ : Region κ σ π}

/-- The relational precondition of two regions run from one state. -/
def Region.entryRel (M : Machine κ σ π) (pre : σ → Prop) (r₁ r₂ : Region κ σ π) (s₁ s₂ : σ) :
    Prop :=
  ∃ s, pre s ∧ s₁ = r₁.init M s ∧ s₂ = r₂.init M s

/-- An equivalence from a relational triple over the regions' entry states. -/
theorem equiv_of_rtotal (hsat : ∃ s, pre s)
    (h : RTotal (r₁.sys M) (r₁.exitTest M) (r₂.sys M) (r₂.exitTest M) (Region.entryRel M pre r₁ r₂)
      (fun t₁ t₂ => ∀ ω, obs t₁ ω ↔ obs t₂ ω)) : Equiv M pre obs r₁ r₂ :=
  ⟨hsat, fun s hs => h _ _ ⟨s, hs, rfl, rfl⟩⟩

/-- A refinement from a relational triple over the regions' entry states. -/
theorem refines_of_rtotal (hsat : ∃ s, pre s)
    (h : RTotal (r₁.sys M) (r₁.exitTest M) (r₂.sys M) (r₂.exitTest M) (Region.entryRel M pre r₁ r₂)
      (fun t₁ t₂ => ∀ ω, obs t₁ ω → obs t₂ ω)) : Refines M pre obs r₁ r₂ :=
  ⟨hsat, fun s hs => h _ _ ⟨s, hs, rfl, rfl⟩⟩

theorem Equiv.refines (h : Equiv M pre obs r₁ r₂) : Refines M pre obs r₁ r₂ := by
  refine ⟨h.1, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h.2 s hs
  exact ⟨t₁, t₂, h₁, h₂, fun ω => (ho ω).mp⟩

theorem Equiv.symm (h : Equiv M pre obs r₁ r₂) : Equiv M pre obs r₂ r₁ := by
  refine ⟨h.1, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h.2 s hs
  exact ⟨t₂, t₁, h₂, h₁, fun ω => (ho ω).symm⟩

theorem Equiv.trans (h₁₂ : Equiv M pre obs r₁ r₂) (h₂₃ : Equiv M pre obs r₂ r₃) :
    Equiv M pre obs r₁ r₃ := by
  refine ⟨h₁₂.1, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h₁₂.2 s hs
  obtain ⟨u₂, t₃, h₂', h₃, ho'⟩ := h₂₃.2 s hs
  have := Reach.det h₂ h₂' (Outcome.done_exit _) (Outcome.done_exit _)
  cases this
  exact ⟨t₁, t₃, h₁, h₃, fun ω => (ho ω).trans (ho' ω)⟩

theorem Refines.trans (h₁₂ : Refines M pre obs r₁ r₂) (h₂₃ : Refines M pre obs r₂ r₃) :
    Refines M pre obs r₁ r₃ := by
  refine ⟨h₁₂.1, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h₁₂.2 s hs
  obtain ⟨u₂, t₃, h₂', h₃, ho'⟩ := h₂₃.2 s hs
  have := Reach.det h₂ h₂' (Outcome.done_exit _) (Outcome.done_exit _)
  cases this
  exact ⟨t₁, t₃, h₁, h₃, fun ω hω => ho' ω (ho ω hω)⟩

/-- An equivalence fixes both outcomes: every finished run of either region from a `pre` state
is its exit. -/
theorem Equiv.outcome_left (h : Equiv M pre obs r₁ r₂) {s : σ} (hs : pre s) {n : Nat}
    (hd : (runRegion M r₁ n s).Done) : ∃ t, runRegion M r₁ n s = .exit t := by
  obtain ⟨t₁, -, h₁, -, -⟩ := h.2 s hs
  exact ⟨t₁, Reach.det ⟨n, rfl⟩ h₁ hd (Outcome.done_exit _)⟩

/-- Fuel exhaustion never discharges an equivalence: if, from some `pre` state, the run of either
region is exhausted at every fuel, the regions are not equivalent. -/
theorem Equiv.not_exhausted_left (h : Equiv M pre obs r₁ r₂) {s : σ} (hs : pre s) :
    ¬∀ n, (runRegion M r₁ n s).isFuel = true := by
  intro hf
  obtain ⟨t₁, -, ⟨n, hn⟩, -, -⟩ := h.2 s hs
  have := hf n
  unfold runRegion at this
  rw [hn] at this
  exact Bool.false_ne_true this

theorem Equiv.not_exhausted_right (h : Equiv M pre obs r₁ r₂) {s : σ} (hs : pre s) :
    ¬∀ n, (runRegion M r₂ n s).isFuel = true :=
  h.symm.not_exhausted_left hs

/-- Two fuel-exhausted runs never discharge an equivalence. -/
theorem Equiv.not_exhausted (h : Equiv M pre obs r₁ r₂) {s : σ} (hs : pre s) :
    ¬((∀ n, (runRegion M r₁ n s).isFuel = true) ∧ ∀ n, (runRegion M r₂ n s).isFuel = true) :=
  fun hf => h.not_exhausted_left hs hf.1

end Regions

end RjIsa.Logic
