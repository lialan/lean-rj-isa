-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Toy

/-!
# Loop proofs on the toy machine, for every trip count

* `sumLoop_total`: the counting loop decrements `r0` to 0 and adds `n + (n-1) + ... + 1` to `r1`,
  for every `n` (the loop rule `total_loop`: invariant `r1 + tri r0 = a + tri n`, measure `r0`).
* `sumLoop_frame`: the loop leaves `r2` alone (the frame rule `total_frame` over the footprint
  `{r0, r1}`).
* `sumLoop_safe`: no fuel makes the loop fault, error, stall or hit a gap (`safe_of_total`).
* `sum_unroll_equiv`: the loop is equivalent to its 2× unrolled form for every trip count (the
  relational loop rule `rtotal_loop`; each round runs two iterations of the loop against one of
  the unrolled loop, and the last round handles odd trip counts).
* `sumLoop_reloc`: the loop runs the same at any base (`runRegion_reloc`).
* `guard_fault`: a contract that expects a fault (`spec_fault`) and excludes every other outcome
  (`spec_outcome`).
* `spin_not_equiv`: a loop that never exits is not equivalent to itself, although both runs are
  fuel-exhausted at every fuel: exhausted runs never discharge an equivalence.
-/

namespace RjIsa.Logic.Toy

/-! ## The counting loop -/

/-- `n + (n-1) + ... + 1`. -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

/-- `head: if r0 = 0 goto exit; r1 := r1 + r0; r0 := r0 - 1; goto head; exit:` -/
def sumCode : List Instr := [.jz .r0 4, .add .r1 .r1 .r0, .subi .r0 1, .jmp 0]

/-- The counting loop at base `b`, under the precondition `pre`. -/
def sumLoop (b : Nat) (pre : TState → Prop := fun _ => True) : Region (List Instr) TState Nat :=
  { code := sumCode, base := b, entry := b, exits := [b + 4], pre }

/-- The loop head. -/
def atPc (p : Nat) (s : TState) : Bool := decide (s.pc = p)

/-- One iteration of the counting loop, from the head back to the head or out. -/
theorem sum_body (b n a k : Nat) :
    TotalPlus (step b sumCode) (fun s => exitTest [b + 4] s || atPc b s)
      (fun s => s.r1 + tri s.r0 = a + tri n ∧ atPc b s = true ∧ exitTest [b + 4] s = false ∧
        s.r0 = k)
      (fun t => (t.r1 + tri t.r0 = a + tri n ∧ atPc b t = true ∧ exitTest [b + 4] t = false ∧
          t.r0 < k) ∨
        (exitTest [b + 4] t = true ∧ t.pc = b + 4 ∧ t.r0 = 0 ∧ t.r1 = a + tri n)) := by
  rintro s ⟨hI, hh, -, hk⟩
  have hpc : s.pc = b := by simpa [atPc] using hh
  cases k with
  | zero =>
    refine ⟨{ s with pc := b + 4 }, ⟨1, ?_⟩, Or.inr ⟨?_, rfl, hk, ?_⟩⟩
    · simp [run, step, exec, exitTest, atPc, sumCode, TState.get, hpc, hk]
    · simp [exitTest]
    · simpa [hk, tri] using hI
  | succ k =>
    refine ⟨⟨b, k, s.r1 + (k + 1), s.r2⟩, ⟨4, ?_⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    · simp [run, step, exec, exitTest, atPc, sumCode, TState.get, TState.set, hpc, hk,
        Nat.add_assoc]
    · simp only [hk, tri] at hI
      show s.r1 + (k + 1) + tri k = a + tri n
      omega
    · simp [atPc]
    · simp [exitTest]
    · show k < k + 1
      omega

/-- The counting loop is totally correct for every trip count `n`. -/
theorem sumLoop_total (b n a : Nat) :
    (sumLoop b fun s => s.r0 = n ∧ s.r1 = a).Total machine
      (fun t => t.pc = b + 4 ∧ t.r0 = 0 ∧ t.r1 = a + tri n) := by
  rw [Region.total_iff]
  refine total_conseq ?_ (total_loop (atPc b) (fun s => s.r1 + tri s.r0 = a + tri n) TState.r0
    (fun s _ hh hex => ?_) (sum_body b n a)) (fun _ h => h)
  · rintro _ ⟨s₀, ⟨hn, ha⟩, rfl⟩
    simp [sumLoop, atPc, hn, ha]
  · have h₁ : s.pc = b := by simpa [atPc] using hh
    have h₂ : s.pc = b + 4 := by simpa [exitTest, sumLoop] using hex
    omega

/-- The counting loop writes only `r0` and `r1` (and the PC). -/
theorem sumLoop_modifies (b : Nat) (ex : TState → Bool) :
    Modifies (step b sumCode) ex (fun _ => True) TState.get (fun l => l = .r0 ∨ l = .r1) := by
  refine modifies_of_code fun i hi s t hst l hl => ?_
  simp only [sumCode, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [exec, TState.set] at hst <;> subst hst <;>
    cases l <;> simp_all [TState.get]

/-- The frame rule: `r2` survives the loop. -/
theorem sumLoop_frame (b n a c : Nat) :
    (sumLoop b fun s => (s.r0 = n ∧ s.r1 = a) ∧ s.r2 = c).Total machine
      (fun t => (t.pc = b + 4 ∧ t.r0 = 0 ∧ t.r1 = a + tri n) ∧ t.r2 = c) := by
  have h := (Region.total_iff _ _ _).mp (sumLoop_total b n a)
  have hf := total_frame (F := fun s => s.r2 = c) h (sumLoop_modifies b _) (fun _ _ => trivial)
    (fun s t hst hs => by
      have := hst .r2 (by simp)
      simpa [TState.get, hs] using this.symm)
  rw [Region.total_iff]
  refine total_conseq ?_ hf (fun _ h => h)
  rintro _ ⟨s₀, ⟨hpre, hc⟩, rfl⟩
  exact ⟨⟨s₀, hpre, rfl⟩, hc⟩

/-- The loop never stalls, faults, errors or hits a gap, at any fuel. -/
theorem sumLoop_safe (b n a : Nat) :
    Safe (step b sumCode) (exitTest [b + 4])
      (fun s => ∃ s₀ : TState, (s₀.r0 = n ∧ s₀.r1 = a) ∧ s = { s₀ with pc := b }) :=
  safe_of_total ((Region.total_iff _ _ _).mp (sumLoop_total b n a))

/-- Relocation: the loop placed `δ` further runs the same, shifted by `δ`. -/
theorem sumLoop_reloc (b δ : Nat) (pre : TState → Prop) (n : Nat) (s : TState) :
    runRegion machine ((sumLoop b pre).reloc δ) n s =
      (runRegion machine (sumLoop b pre) n s).map (machine.shift δ) :=
  runRegion_reloc machine _ δ (posIndep _ _ δ) (fun _ _ h => Nat.add_right_cancel h) n s

/-! ## The 2× unrolled loop -/

/-- `head: if r0 = 0 goto exit; r1 += r0; r0 -= 1; if r0 = 0 goto exit; r1 += r0; r0 -= 1;
goto head; exit:` -/
def sumCode2 : List Instr :=
  [.jz .r0 7, .add .r1 .r1 .r0, .subi .r0 1, .jz .r0 7, .add .r1 .r1 .r0, .subi .r0 1, .jmp 0]

def sumLoop2 (b : Nat) (pre : TState → Prop := fun _ => True) : Region (List Instr) TState Nat :=
  { code := sumCode2, base := b, entry := b, exits := [b + 7], pre }

/-- The observation: every register (the PC differs: the exits are at different PCs). -/
def regsObs (t : TState) (ω : Nat × Nat × Nat) : Prop := ω = (t.r0, t.r1, t.r2)

/-- The relational invariant at the two loop heads. -/
def unrollRel (b₁ b₂ : Nat) (s₁ s₂ : TState) : Prop :=
  s₁.pc = b₁ ∧ s₂.pc = b₂ ∧ s₁.r0 = s₂.r0 ∧ s₁.r1 = s₂.r1 ∧ s₁.r2 = s₂.r2

/-- One round: two iterations of the loop against one of the unrolled loop, or the exit of both
(trip counts 0 and 1 are the last round). -/
theorem unroll_round (b₁ b₂ : Nat) (s₁ s₂ : TState) (hR : unrollRel b₁ b₂ s₁ s₂) :
    ∃ t₁ t₂, Path (step b₁ sumCode) (exitTest [b₁ + 4]) s₁ t₁ ∧
      Path (step b₂ sumCode2) (exitTest [b₂ + 7]) s₂ t₂ ∧
      ((unrollRel b₁ b₂ t₁ t₂ ∧ t₁.r0 < s₁.r0) ∨
        (exitTest [b₁ + 4] t₁ = true ∧ exitTest [b₂ + 7] t₂ = true ∧
          t₁.r0 = t₂.r0 ∧ t₁.r1 = t₂.r1 ∧ t₁.r2 = t₂.r2)) := by
  obtain ⟨h₁, h₂, h0, h1, h2⟩ := hR
  have run₁ := fun {n t} (h : runPlus (step b₁ sumCode) (exitTest [b₁ + 4]) n s₁ = .exit t) =>
    Path.of_runPlus (fun _ h => h) h
  have run₂ := fun {n t} (h : runPlus (step b₂ sumCode2) (exitTest [b₂ + 7]) n s₂ = .exit t) =>
    Path.of_runPlus (fun _ h => h) h
  match hk : s₁.r0 with
  | 0 =>
    have hk₂ : s₂.r0 = 0 := h0 ▸ hk
    refine ⟨⟨b₁ + 4, 0, s₁.r1, s₁.r2⟩, ⟨b₂ + 7, 0, s₂.r1, s₂.r2⟩, run₁ (n := 1) ?_,
      run₂ (n := 1) ?_, Or.inr ⟨?_, ?_, rfl, h1, h2⟩⟩
    · simp [run, step, exec, exitTest, sumCode, TState.get, h₁, hk]
    · simp [run, step, exec, exitTest, sumCode2, TState.get, h₂, hk₂]
    · simp [exitTest]
    · simp [exitTest]
  | 1 =>
    have hk₂ : s₂.r0 = 1 := h0 ▸ hk
    refine ⟨⟨b₁ + 4, 0, s₁.r1 + 1, s₁.r2⟩, ⟨b₂ + 7, 0, s₂.r1 + 1, s₂.r2⟩, run₁ (n := 5) ?_,
      run₂ (n := 4) ?_, Or.inr ⟨?_, ?_, rfl, by rw [h1], h2⟩⟩
    · simp [run, step, exec, exitTest, sumCode, TState.get, TState.set, h₁, hk, Nat.add_assoc]
    · simp [run, step, exec, exitTest, sumCode2, TState.get, TState.set, h₂, hk₂, Nat.add_assoc]
    · simp [exitTest]
    · simp [exitTest]
  | k + 2 =>
    have hk₂ : s₂.r0 = k + 2 := h0 ▸ hk
    have p₁ := Path.of_runPlus_fuel (step := step b₁ sumCode) (ex := exitTest [b₁ + 4]) (n := 8)
      (s := s₁) (t := ⟨b₁, k, s₁.r1 + (k + 2) + (k + 1), s₁.r2⟩) (by decide) (by
        simp [run, step, exec, exitTest, sumCode, TState.get, TState.set, h₁, hk, Nat.add_assoc])
    have p₂ := Path.of_runPlus_fuel (step := step b₂ sumCode2) (ex := exitTest [b₂ + 7]) (n := 7)
      (s := s₂) (t := ⟨b₂, k, s₂.r1 + (k + 2) + (k + 1), s₂.r2⟩) (by decide) (by
        simp [run, step, exec, exitTest, sumCode2, TState.get, TState.set, h₂, hk₂, Nat.add_assoc])
    refine ⟨_, _, p₁.1, p₂.1, Or.inl ⟨⟨rfl, rfl, rfl, by rw [h1], h2⟩, ?_⟩⟩
    show k < k + 2
    omega

/-- The loop and its 2× unrolled form are equivalent for every trip count, from every state. -/
theorem sum_unroll_equiv (b₁ b₂ : Nat) :
    Equiv machine (fun _ => True) regsObs (sumLoop b₁) (sumLoop2 b₂) := by
  refine equiv_of_rtotal ⟨⟨0, 0, 0, 0⟩, trivial⟩ ?_
  refine rtotal_conseq ?_ (rtotal_loop (unrollRel b₁ b₂) (fun s₁ _ => s₁.r0) ?_
    (unroll_round b₁ b₂)) ?_
  · rintro _ _ ⟨s, -, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro s₁ s₂ ⟨h₁, h₂, -⟩
    simp [sumLoop, sumLoop2, exitTest, h₁, h₂]
  · rintro t₁ t₂ ⟨h0, h1, h2⟩ ω
    simp [regsObs, h0, h1, h2]

/-! ## Expected outcomes and exhausted runs -/

/-- `if r0 = 0 goto exit; trap; exit:` -/
def guardCode : List Instr := [.jz .r0 2, .trap]

/-- With `r0 ≠ 0` the guard faults, and the contract excludes every other outcome. -/
theorem guard_fault (b : Nat) :
    Spec (step b guardCode) (exitTest [b + 2]) (fun s => s.pc = b ∧ s.r0 ≠ 0)
      (fun o => ∃ t, o = .fault t ∧ t.pc = b + 1) := by
  refine spec_step (R := fun s => s.pc = b + 1) (fun s ⟨hpc, hr⟩ => ?_)
    (spec_fault fun s hs => ?_)
  · refine ⟨by simp [exitTest, hpc], { s with pc := b + 1 }, ?_, rfl⟩
    simp [step, exec, guardCode, TState.get, hpc, hr]
  · refine ⟨by simp [exitTest, hs], s, ?_, hs⟩
    simp [step, exec, guardCode, hs]

/-- `head: goto head` -/
def spinCode : List Instr := [.jmp 0]

def spin (b : Nat) : Region (List Instr) TState Nat :=
  { code := spinCode, base := b, entry := b, exits := [b + 1], pre := fun _ => True }

theorem spin_exhausted (b n : Nat) (s : TState) : (runRegion machine (spin b) n s).isFuel = true := by
  suffices H : ∀ n r0 r1 r2, (run (step b spinCode) (exitTest [b + 1]) n ⟨b, r0, r1, r2⟩).isFuel = true
    from H n s.r0 s.r1 s.r2
  intro n
  induction n with
  | zero => intro _ _ _; simp [run, exitTest, Outcome.isFuel]
  | succ n ih =>
    intro r0 r1 r2
    simp only [run, exitTest]
    simpa [step, exec, spinCode] using ih r0 r1 r2

/-- Two exhausted runs: the spin loop is exhausted at every fuel on both sides, yet it is not
equivalent to itself. -/
theorem spin_not_equiv (b : Nat) : ¬Equiv machine (fun _ => True) regsObs (spin b) (spin b) :=
  fun h => h.not_exhausted (s := ⟨0, 0, 0, 0⟩) trivial
    ⟨fun n => spin_exhausted b n _, fun n => spin_exhausted b n _⟩

end RjIsa.Logic.Toy
