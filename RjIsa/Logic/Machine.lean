-- SPDX-License-Identifier: MIT

/-!
# Machines, runs and regions (plan §2.9 V3/V4)

The program logic is stated over an abstract small-step machine, so that one development serves
the toy instance of `RjIsa.Logic.Examples` and the wave machine (`issue`, plan §2.4).

* `Step` is what one step does: continue (`next`), end the program normally (`halt`), stall,
  fault, report a modeled native error, or hit a model gap. Every alternative carries the state
  it leaves (for a gap: the state that could not be stepped).
* `run step ex n s` runs with fuel `n`, testing the exit predicate `ex` before every step
  (including the first). Its `Outcome` reports reaching an exit, the step-level alternatives, and
  fuel exhaustion (`fuel`) as a separate outcome. `runPlus` takes the first step before the first
  exit test; it is what a loop body from its head back to its head runs.
* Fuel: a finished run (`Outcome.Done`, every outcome but `fuel`) gives the same outcome for every
  larger fuel (`run_mono`), so outcomes are unique (`run_det`, `Reach.det`); an exhausted run
  resumes where it stopped (`run_add`).
* `Path step ex s t`: `t` follows `s` after one or more `next` steps, every state strictly between
  failing `ex`. Paths are how runs with a larger exit set (a loop head, the end of a prefix)
  compose into runs with a smaller one (`Path.of_runPlus`, `Path.runPlus`, `Reach.seq`).
* `Machine` adds the program counter and the code to a step function, and `Region` is code placed
  at a base PC with an entry PC, exit PCs and a precondition. `runRegion` sets the PC to the
  entry and runs until an exit PC. A region relocated by `δ` (`Region.reloc`) runs like the
  original, shifted by `δ`, whenever the machine steps that code position-independently
  (`runRegion_reloc`).
-/

namespace RjIsa.Logic

/-- What one step does. -/
inductive Step (σ : Type) where
  /-- Execution continues in `s`. -/
  | next (s : σ)
  /-- The program ended normally (for a wave: `s_endpgm`); `s` is final. -/
  | halt (s : σ)
  /-- The machine cannot make progress (a wait counter, a barrier, a retained request). -/
  | stall (s : σ)
  /-- A fault (memory fault, trap). -/
  | fault (s : σ)
  /-- A modeled native error (an instruction execution error that cancels the dispatch). -/
  | error (s : σ)
  /-- The model does not cover this step; `s` is the state that could not be stepped. -/
  | gap (s : σ)
  deriving Repr

namespace Step

variable {σ τ : Type}

/-- Map the carried state. -/
def map (f : σ → τ) : Step σ → Step τ
  | next s => next (f s)
  | halt s => halt (f s)
  | stall s => stall (f s)
  | fault s => fault (f s)
  | error s => error (f s)
  | gap s => gap (f s)

end Step

/-- The outcome of a run. -/
inductive Outcome (σ : Type) where
  /-- The exit test held in `s`. -/
  | exit (s : σ)
  /-- A step ended the program normally. -/
  | halt (s : σ)
  | stall (s : σ)
  | fault (s : σ)
  | error (s : σ)
  | gap (s : σ)
  /-- The fuel ran out in `s`; the run has not finished. -/
  | fuel (s : σ)
  deriving Repr

namespace Outcome

variable {σ τ : Type}

/-- Map the carried state. -/
def map (f : σ → τ) : Outcome σ → Outcome τ
  | exit s => exit (f s)
  | halt s => halt (f s)
  | stall s => stall (f s)
  | fault s => fault (f s)
  | error s => error (f s)
  | gap s => gap (f s)
  | fuel s => fuel (f s)

/-- The carried state. -/
def state : Outcome σ → σ
  | exit s | halt s | stall s | fault s | error s | gap s | fuel s => s

/-- The run finished: every outcome but fuel exhaustion. -/
def Done : Outcome σ → Prop
  | fuel _ => False
  | _ => True

/-- A normal end: an exit or a halt. -/
def Normal : Outcome σ → Prop
  | exit _ | halt _ => True
  | _ => False

/-- A failure: a stall, fault, modeled error or model gap. -/
def Bad : Outcome σ → Prop
  | stall _ | fault _ | error _ | gap _ => True
  | _ => False

/-- Fuel exhaustion, as a test. -/
def isFuel : Outcome σ → Bool
  | fuel _ => true
  | _ => false

/-- Resume a fuel-exhausted run with `k`; a finished outcome stays. -/
def resume (o : Outcome σ) (k : σ → Outcome σ) : Outcome σ :=
  match o with
  | fuel s => k s
  | o => o

@[simp] theorem done_exit (s : σ) : (exit s).Done := trivial
@[simp] theorem done_halt (s : σ) : (halt s).Done := trivial
@[simp] theorem done_stall (s : σ) : (stall s).Done := trivial
@[simp] theorem done_fault (s : σ) : (fault s).Done := trivial
@[simp] theorem done_error (s : σ) : (error s).Done := trivial
@[simp] theorem done_gap (s : σ) : (gap s).Done := trivial
@[simp] theorem not_done_fuel (s : σ) : ¬(fuel s).Done := id

@[simp] theorem not_bad_exit (s : σ) : ¬(exit s).Bad := id
@[simp] theorem not_bad_halt (s : σ) : ¬(halt s).Bad := id
@[simp] theorem not_bad_fuel (s : σ) : ¬(fuel s).Bad := id

@[simp] theorem resume_fuel (s : σ) (k : σ → Outcome σ) : (fuel s).resume k = k s := rfl

theorem resume_of_done {o : Outcome σ} (h : o.Done) (k : σ → Outcome σ) : o.resume k = o := by
  cases o <;> first | rfl | exact absurd h id

theorem isFuel_iff {o : Outcome σ} : o.isFuel = true ↔ ¬o.Done := by
  cases o <;> simp [isFuel, Done]

theorem bad_done {o : Outcome σ} (h : o.Bad) : o.Done := by
  cases o <;> simp_all [Bad, Done]

end Outcome

/-- Continue after one step: `k` runs on from a `next` state; every other step ends the run with
the matching outcome. -/
def Step.then {σ : Type} (k : σ → Outcome σ) : Step σ → Outcome σ
  | .next s => k s
  | .halt s => .halt s
  | .stall s => .stall s
  | .fault s => .fault s
  | .error s => .error s
  | .gap s => .gap s

namespace Step

variable {σ : Type} {k : σ → Outcome σ}

@[simp] theorem then_next (s : σ) : (next s).then k = k s := rfl
@[simp] theorem then_halt (s : σ) : (halt s).then k = .halt s := rfl
@[simp] theorem then_stall (s : σ) : (stall s).then k = .stall s := rfl
@[simp] theorem then_fault (s : σ) : (fault s).then k = .fault s := rfl
@[simp] theorem then_error (s : σ) : (error s).then k = .error s := rfl
@[simp] theorem then_gap (s : σ) : (gap s).then k = .gap s := rfl

/-- Only a `next` step continues, so an exit or exhaustion after a step comes from `k`. -/
theorem then_eq_of_not_done {st : Step σ} {o : Outcome σ} (h : st.then k = o) (ho : ¬o.Done ∨
    ∃ t, o = .exit t) : ∃ s, st = next s ∧ k s = o := by
  cases st with
  | next s => exact ⟨s, rfl, h⟩
  | _ => subst h; rcases ho with ho | ⟨t, ho⟩ <;> simp_all [Outcome.Done]

theorem then_exit {st : Step σ} {t : σ} (h : st.then k = .exit t) :
    ∃ s, st = next s ∧ k s = .exit t :=
  then_eq_of_not_done h (Or.inr ⟨t, rfl⟩)

theorem then_fuel {st : Step σ} {t : σ} (h : st.then k = .fuel t) :
    ∃ s, st = next s ∧ k s = .fuel t :=
  then_eq_of_not_done h (Or.inl id)

end Step

/-! ## Runs -/

section Run

variable {σ : Type} (step : σ → Step σ) (ex : σ → Bool)

/-- Run with fuel `n`: test the exit predicate, then step; one unit of fuel per step. -/
def run : Nat → σ → Outcome σ
  | 0, s => if ex s then .exit s else .fuel s
  | n + 1, s => if ex s then .exit s else (step s).then (run n)

/-- Run that takes the first step before testing exits (a loop body from its head). -/
def runPlus : Nat → σ → Outcome σ
  | 0, s => .fuel s
  | n + 1, s => (step s).then (run step ex n)

/-- Some fuel produces the outcome. -/
def Reach (s : σ) (o : Outcome σ) : Prop := ∃ n, run step ex n s = o

/-- Some fuel produces the outcome when the first step precedes the first exit test. -/
def ReachPlus (s : σ) (o : Outcome σ) : Prop := ∃ n, runPlus step ex n s = o

/-- `t` follows `s` after one or more `next` steps; every state strictly between fails `ex`
(`t` itself is not tested). -/
inductive Path : σ → σ → Prop
  | one {s t : σ} : step s = .next t → Path s t
  | cons {s u t : σ} : step s = .next u → ex u = false → Path u t → Path s t

end Run

section RunLemmas

variable {σ : Type} {step : σ → Step σ} {ex ex' : σ → Bool}

@[simp] theorem runPlus_zero (s : σ) : runPlus step ex 0 s = .fuel s := rfl

@[simp] theorem runPlus_succ (n : Nat) (s : σ) :
    runPlus step ex (n + 1) s = (step s).then (run step ex n) := rfl

theorem run_of_ex {n : Nat} {s : σ} (h : ex s = true) : run step ex n s = .exit s := by
  cases n <;> simp [run, h]

theorem run_of_not_ex {n : Nat} {s : σ} (h : ex s = false) :
    run step ex n s = runPlus step ex n s := by
  cases n <;> simp [run, runPlus, h]

theorem run_eq (n : Nat) (s : σ) :
    run step ex n s = if ex s then .exit s else runPlus step ex n s := by
  cases h : ex s
  · simp [run_of_not_ex h]
  · simp [run_of_ex h]

/-- One `next` step from a non-exit state. -/
theorem run_succ_next {n : Nat} {s t : σ} (hs : ex s = false) (h : step s = .next t) :
    run step ex (n + 1) s = run step ex n t := by
  simp [run, hs, h]

theorem runPlus_succ_next {n : Nat} {s t : σ} (h : step s = .next t) :
    runPlus step ex (n + 1) s = run step ex n t := by
  simp [h]

/-- Fuel monotonicity: a finished run gives the same outcome with any larger fuel. -/
theorem run_mono {n m : Nat} {s : σ} (hd : (run step ex n s).Done) (hnm : n ≤ m) :
    run step ex m s = run step ex n s := by
  induction n generalizing s m with
  | zero =>
    cases hs : ex s
    · simp [run, hs] at hd
    · rw [run_of_ex hs, run_of_ex hs]
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases hs : ex s
    · simp only [run, hs, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      cases hst : step s with
      | next t =>
        simp only [hst, Step.then_next] at hd ⊢
        exact ih hd (by omega)
      | _ => rfl
    · rw [run_of_ex hs, run_of_ex hs]

theorem runPlus_mono {n m : Nat} {s : σ} (hd : (runPlus step ex n s).Done) (hnm : n ≤ m) :
    runPlus step ex m s = runPlus step ex n s := by
  cases n with
  | zero => exact absurd hd id
  | succ n =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [runPlus_succ] at hd ⊢
    cases hst : step s with
    | next t =>
      simp only [hst, Step.then_next] at hd ⊢
      exact run_mono hd (by omega)
    | _ => rfl

/-- Determinism across fuel: two finished runs from one state agree. -/
theorem run_det {n m : Nat} {s : σ} (h₁ : (run step ex n s).Done) (h₂ : (run step ex m s).Done) :
    run step ex n s = run step ex m s := by
  rcases Nat.le_total n m with h | h
  · exact (run_mono h₁ h).symm
  · exact run_mono h₂ h

theorem runPlus_det {n m : Nat} {s : σ} (h₁ : (runPlus step ex n s).Done)
    (h₂ : (runPlus step ex m s).Done) : runPlus step ex n s = runPlus step ex m s := by
  rcases Nat.le_total n m with h | h
  · exact (runPlus_mono h₁ h).symm
  · exact runPlus_mono h₂ h

/-- With less fuel, a finished run is either exhausted or already finished the same way. -/
theorem run_prefix {n m : Nat} {s : σ} (hmn : m ≤ n) :
    (run step ex m s).isFuel = true ∨ run step ex m s = run step ex n s := by
  by_cases h : (run step ex m s).Done
  · exact Or.inr (run_mono h hmn).symm
  · exact Or.inl (Outcome.isFuel_iff.mpr h)

/-- An exhausted run resumes in the state where it stopped. -/
theorem run_add (n m : Nat) (s : σ) :
    run step ex (n + m) s = (run step ex n s).resume (run step ex m) := by
  induction n generalizing s with
  | zero =>
    cases hs : ex s
    · simp [run, hs]
    · simp [run_of_ex hs, Outcome.resume]
  | succ n ih =>
    rw [Nat.succ_add]
    cases hs : ex s
    · simp only [run, hs, Bool.false_eq_true, ↓reduceIte]
      cases step s with
      | next t => exact ih t
      | _ => rfl
    · simp [run_of_ex hs, Outcome.resume]

theorem runPlus_add (n m : Nat) (s : σ) (hn : n ≠ 0) :
    runPlus step ex (n + m) s = (runPlus step ex n s).resume (run step ex m) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_right_comm, runPlus_succ, runPlus_succ]
  cases step s with
  | next t => exact run_add n m t
  | _ => rfl

/-! ## Reaching outcomes -/

/-- A state's finished outcome is unique. -/
theorem Reach.det {s : σ} {o₁ o₂ : Outcome σ} (h₁ : Reach step ex s o₁) (h₂ : Reach step ex s o₂)
    (d₁ : o₁.Done) (d₂ : o₂.Done) : o₁ = o₂ := by
  obtain ⟨n, rfl⟩ := h₁
  obtain ⟨m, rfl⟩ := h₂
  exact run_det d₁ d₂

theorem ReachPlus.det {s : σ} {o₁ o₂ : Outcome σ} (h₁ : ReachPlus step ex s o₁)
    (h₂ : ReachPlus step ex s o₂) (d₁ : o₁.Done) (d₂ : o₂.Done) : o₁ = o₂ := by
  obtain ⟨n, rfl⟩ := h₁
  obtain ⟨m, rfl⟩ := h₂
  exact runPlus_det d₁ d₂

theorem Reach.of_ex {s : σ} (h : ex s = true) : Reach step ex s (.exit s) := ⟨0, run_of_ex h⟩

theorem Reach.exit_ex {s t : σ} (h : Reach step ex s (.exit t)) : ex t = true := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing s with
  | zero =>
    cases hs : ex s <;> simp [run, hs] at hn
    exact hn ▸ hs
  | succ n ih =>
    cases hs : ex s
    · simp only [run, hs, Bool.false_eq_true, ↓reduceIte] at hn
      obtain ⟨u, -, hu⟩ := Step.then_exit hn
      exact ih hu
    · rw [run_of_ex hs] at hn
      cases hn
      exact hs

theorem Reach.of_not_ex {s : σ} {o : Outcome σ} (hs : ex s = false) :
    Reach step ex s o ↔ ReachPlus step ex s o := by
  simp only [Reach, ReachPlus, run_of_not_ex hs]

/-- A `next` step from a non-exit state. -/
theorem Reach.next {s t : σ} {o : Outcome σ} (hs : ex s = false) (h : step s = .next t)
    (ht : Reach step ex t o) : Reach step ex s o := by
  obtain ⟨n, hn⟩ := ht
  exact ⟨n + 1, by rw [run_succ_next hs h, hn]⟩

theorem ReachPlus.next {s t : σ} {o : Outcome σ} (h : step s = .next t)
    (ht : Reach step ex t o) : ReachPlus step ex s o := by
  obtain ⟨n, hn⟩ := ht
  exact ⟨n + 1, by rw [runPlus_succ_next h, hn]⟩

/-! ## Paths -/

namespace Path

/-- Paths compose through a non-exit state. -/
theorem trans {s u t : σ} (h₁ : Path step ex s u) (hu : ex u = false) (h₂ : Path step ex u t) :
    Path step ex s t := by
  induction h₁ with
  | one h => exact .cons h hu h₂
  | cons h hv _ ih => exact .cons h hv (ih hu h₂)

/-- A path is a run prefix: after it, the run continues from its end. -/
theorem runPlus {s t : σ} (hp : Path step ex s t) :
    ∃ j, ∀ m, RjIsa.Logic.runPlus step ex (j + m) s = run step ex m t := by
  induction hp with
  | one h => exact ⟨1, fun m => by rw [Nat.add_comm, runPlus_succ_next h]⟩
  | cons h hu _ ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j + 1, fun m => by
      rw [Nat.add_right_comm, runPlus_succ_next h, run_of_not_ex hu, hj]⟩

theorem run {s t : σ} (hp : Path step ex s t) (hs : ex s = false) :
    ∃ j, ∀ m, RjIsa.Logic.run step ex (j + m) s = RjIsa.Logic.run step ex m t := by
  obtain ⟨j, hj⟩ := hp.runPlus
  exact ⟨j, fun m => by rw [run_of_not_ex hs, hj]⟩

/-- A path to an exit state reaches it. -/
theorem reachPlus_exit {s t : σ} (hp : Path step ex s t) (ht : ex t = true) :
    ReachPlus step ex s (.exit t) := by
  obtain ⟨j, hj⟩ := hp.runPlus
  exact ⟨j + 0, by rw [hj, run_of_ex ht]⟩

theorem reach_exit {s t : σ} (hp : Path step ex s t) (hs : ex s = false) (ht : ex t = true) :
    Reach step ex s (.exit t) :=
  (Reach.of_not_ex hs).mpr (hp.reachPlus_exit ht)

/-- A run with a larger exit set that reaches an exit is a path for the smaller set. -/
theorem of_runPlus (hsub : ∀ s, ex s = true → ex' s = true) :
    ∀ {n : Nat} {s t : σ}, RjIsa.Logic.runPlus step ex' n s = .exit t → Path step ex s t
  | 0, _, _, h => by simp at h
  | n + 1, s, t, h => by
    rw [runPlus_succ] at h
    obtain ⟨u, hst, hu⟩ := Step.then_exit h
    cases hu' : ex' u
    · rw [run_of_not_ex hu'] at hu
      have hue : ex u = false := by
        cases he : ex u
        · rfl
        · exact absurd (hsub u he) (by simp [hu'])
      exact .cons hst hue (of_runPlus hsub hu)
    · rw [run_of_ex hu'] at hu
      cases hu
      exact .one hst

/-- An exhausted `runPlus` after at least one step is a path to a non-exit state. -/
theorem of_runPlus_fuel :
    ∀ {n : Nat} {s t : σ}, n ≠ 0 → RjIsa.Logic.runPlus step ex n s = .fuel t →
      Path step ex s t ∧ ex t = false
  | 0, _, _, h, _ => absurd rfl h
  | n + 1, s, t, _, h => by
    rw [runPlus_succ] at h
    obtain ⟨u, hst, hu⟩ := Step.then_fuel h
    cases hue : ex u
    · rw [run_of_not_ex hue] at hu
      cases n with
      | zero => cases hu; exact ⟨.one hst, hue⟩
      | succ n =>
        obtain ⟨hp, ht⟩ := of_runPlus_fuel (Nat.succ_ne_zero n) hu
        exact ⟨.cons hst hue hp, ht⟩
    · rw [run_of_ex hue] at hu
      cases hu

end Path

/-- Sequencing of runs: reach an exit of a larger exit set, then run on with the smaller one. -/
theorem ReachPlus.seq (hsub : ∀ s, ex s = true → ex' s = true) {s t : σ} {o : Outcome σ}
    (h₁ : ReachPlus step ex' s (.exit t)) (h₂ : Reach step ex t o) : ReachPlus step ex s o := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨j, hj⟩ := (Path.of_runPlus hsub hn).runPlus
  obtain ⟨m, hm⟩ := h₂
  exact ⟨j + m, by rw [hj, hm]⟩

theorem Reach.seq (hsub : ∀ s, ex s = true → ex' s = true) {s t : σ} {o : Outcome σ}
    (h₁ : Reach step ex' s (.exit t)) (h₂ : Reach step ex t o) : Reach step ex s o := by
  cases hs' : ex' s
  · have hs : ex s = false := by
      cases he : ex s
      · rfl
      · exact absurd (hsub s he) (by simp [hs'])
    rw [Reach.of_not_ex hs]
    rw [Reach.of_not_ex hs'] at h₁
    exact ReachPlus.seq hsub h₁ h₂
  · obtain ⟨n, hn⟩ := h₁
    rw [run_of_ex hs'] at hn
    cases hn
    exact h₂

/-- The first exit of a larger exit set splits a run that reaches an exit of the smaller one. -/
theorem runPlus_split (hsub : ∀ s, ex s = true → ex' s = true) :
    ∀ {n : Nat} {s t : σ}, runPlus step ex n s = .exit t →
      ∃ u, ReachPlus step ex' s (.exit u) ∧ ∃ n', n' < n ∧ run step ex n' u = .exit t
  | 0, _, _, h => by simp at h
  | n + 1, s, t, h => by
    rw [runPlus_succ] at h
    obtain ⟨s₁, hst, h₁⟩ := Step.then_exit h
    cases hs₁ : ex' s₁
    · have he : ex s₁ = false := by
        cases he : ex s₁
        · rfl
        · exact absurd (hsub s₁ he) (by simp [hs₁])
      rw [run_of_not_ex he] at h₁
      obtain ⟨u, ⟨j, hj⟩, n', hn', hu⟩ := runPlus_split hsub h₁
      exact ⟨u, ⟨j + 1, by rw [runPlus_succ_next hst, run_of_not_ex hs₁, hj]⟩, n', by omega, hu⟩
    · exact ⟨s₁, ⟨1, by rw [runPlus_succ_next hst, run_of_ex hs₁]⟩, n, by omega, h₁⟩

/-! ## Simulation -/

/-- A state map that commutes with the steps and the exit tests maps runs to runs. -/
theorem run_map {τ : Type} {step' : τ → Step τ} {ex' : τ → Bool} (f : σ → τ)
    (hstep : ∀ s, step' (f s) = (step s).map f) (hex : ∀ s, ex' (f s) = ex s) :
    ∀ (n : Nat) (s : σ), run step' ex' n (f s) = (run step ex n s).map f
  | 0, s => by
    cases hs : ex s <;> simp [run, hex, hs, Outcome.map]
  | n + 1, s => by
    cases hs : ex s
    · simp only [run, hex, hs, Bool.false_eq_true, ↓reduceIte, hstep]
      cases step s with
      | next t => exact run_map f hstep hex n t
      | _ => rfl
    · simp [run, hex, hs, Outcome.map]

end RunLemmas

/-! ## Machines and regions -/

/-- A small-step machine: states `σ`, program counters `π`, code `κ`. `step base code` steps a
state with `code` placed at PC `base`. -/
structure Machine (κ σ π : Type) where
  pc : σ → π
  setPc : σ → π → σ
  step : π → κ → σ → Step σ
  pc_setPc : ∀ s p, pc (setPc s p) = p
  setPc_setPc : ∀ s p q, setPc (setPc s p) q = setPc s q

/-- A region: `code` placed at `base` (the PC range is the code's extent from `base`), entered at
`entry`, left at the first PC in `exits`, under the precondition `pre`. -/
structure Region (κ σ π : Type) where
  code : κ
  base : π
  entry : π
  exits : List π
  pre : σ → Prop

namespace Region

variable {κ σ π : Type} [DecidableEq π] (M : Machine κ σ π) (r : Region κ σ π)

/-- The step function of the region's code. -/
def sys : σ → Step σ := M.step r.base r.code

/-- The exit test: the PC is an exit PC. -/
def exitTest (s : σ) : Bool := decide (M.pc s ∈ r.exits)

/-- The state a region run starts in: `s` with the PC at the entry. -/
def init (s : σ) : σ := M.setPc s r.entry

/-- The region relocated by `δ`: base, entry and exits move by `δ`. -/
def reloc [Add π] (δ : π) : Region κ σ π :=
  { r with base := r.base + δ, entry := r.entry + δ, exits := r.exits.map (· + δ) }

/-- The region's run from `s` reaches `o`. -/
def Reach (s : σ) (o : Outcome σ) : Prop := RjIsa.Logic.Reach (r.sys M) (r.exitTest M) (r.init M s) o

end Region

/-- Run a region from `s` with fuel `n`: PC at the entry, stop at the first exit PC. -/
def runRegion {κ σ π : Type} [DecidableEq π] (M : Machine κ σ π) (r : Region κ σ π) (n : Nat)
    (s : σ) : Outcome σ :=
  run (r.sys M) (r.exitTest M) n (r.init M s)

section Reloc

variable {κ σ π : Type} [DecidableEq π] [Add π] (M : Machine κ σ π)

/-- Move the PC by `δ`. -/
def Machine.shift (δ : π) (s : σ) : σ := M.setPc s (M.pc s + δ)

/-- The machine steps `code` position-independently: placing it `δ` further and moving the PC by
`δ` moves every successor by `δ` and changes nothing else. -/
def Machine.PosIndep (base : π) (code : κ) (δ : π) : Prop :=
  ∀ s, M.step (base + δ) code (M.shift δ s) = (M.step base code s).map (M.shift δ)

/-- Relocation: a region placed `δ` further runs like the original, every outcome moved by `δ`,
when its code is position-independent and adding `δ` is injective. -/
theorem runRegion_reloc (r : Region κ σ π) (δ : π) (hpi : M.PosIndep r.base r.code δ)
    (hcancel : ∀ a b : π, a + δ = b + δ → a = b) (n : Nat) (s : σ) :
    runRegion M (r.reloc δ) n s = (runRegion M r n s).map (M.shift δ) := by
  have hinit : (r.reloc δ).init M s = M.shift δ (r.init M s) := by
    simp only [Region.init, Region.reloc, Machine.shift, M.pc_setPc, M.setPc_setPc]
  have hex : ∀ t, (r.reloc δ).exitTest M (M.shift δ t) = r.exitTest M t := by
    intro t
    simp only [Region.exitTest, Region.reloc, Machine.shift, M.pc_setPc, List.mem_map]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, h⟩
      exact hcancel _ _ h ▸ ha
    · intro h
      exact ⟨_, h, rfl⟩
  unfold runRegion
  rw [hinit]
  exact run_map (M.shift δ) hpi hex n _

end Reloc

end RjIsa.Logic
