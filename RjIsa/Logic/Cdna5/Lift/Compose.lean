-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MachineLift

/-!
# Composing region runs into a run with no exit test

A kernel runs from its launch until it ends; that run has no exit test
(`Reach step (fun _ => false) st o`). Its proof is split into regions, each a run with the exit
test of its exit PC. Every region of the gfx1250 wave machine steps with the same function: the
machine fetches from memory and ignores the region's base and code (`mregion_sys`). So:

* `reach_noexit_seq`: a region run that reaches `.exit t`, followed by a no-exit run from `t`,
  is a no-exit run (`Reach.seq`). The region run stops at the first state that passes its exit
  test, and the no-exit run goes through that same state: a PC that matches the exit test again
  later (after a jump) does not matter, because the no-exit run never stops on a PC;
* `reach_noexit_of_not_exit`: a region run that finishes other than by an exit (a halt, a
  fault, ...) gives the same outcome without the exit test;
* `noexit_unique`: the finished outcome of a no-exit run is unique (`Reach.det`).
-/

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Machine

section Generic

variable {σ : Type} {step : σ → Logic.Step σ} {ex : σ → Bool}

/-- The exit test that never holds. -/
abbrev noExit : σ → Bool := fun _ => false

/-- **Sequencing into a no-exit run.** -/
theorem reach_noexit_seq {s t : σ} {o : Outcome σ} (h₁ : Reach step ex s (.exit t))
    (h₂ : Reach step noExit t o) : Reach step noExit s o :=
  Reach.seq (fun _ h => absurd h (by simp)) h₁ h₂

/-- A run that does not end by an exit ends the same way with no exit test. -/
theorem run_noexit_of_not_exit :
    ∀ {n : Nat} {s : σ} {o : Outcome σ}, run step ex n s = o → (∀ t, o ≠ .exit t) →
      run step noExit n s = o
  | 0, s, o, h, hne => by
    cases hs : ex s
    · simp only [Logic.run, hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
    · rw [run_of_ex hs] at h; exact absurd h.symm (hne s)
  | n + 1, s, o, h, hne => by
    cases hs : ex s
    · simp only [Logic.run, hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      generalize step s = x at h ⊢
      cases x with
      | next t =>
        rw [Logic.Step.then_next] at h ⊢
        exact run_noexit_of_not_exit h hne
      | _ => exact h
    · rw [run_of_ex hs] at h; exact absurd h.symm (hne s)

theorem reach_noexit_of_not_exit {s : σ} {o : Outcome σ} (h : Reach step ex s o)
    (hne : ∀ t, o ≠ .exit t) : Reach step noExit s o := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, run_noexit_of_not_exit hn hne⟩

/-- A no-exit run never ends by an exit. -/
theorem noexit_not_exit {s t : σ} (h : Reach step noExit s (.exit t)) : False := by
  have := Reach.exit_ex h
  simp at this

/-- The finished outcome of a no-exit run is unique. -/
theorem noexit_unique {s : σ} {o₁ o₂ : Outcome σ} (h₁ : Reach step noExit s o₁)
    (h₂ : Reach step noExit s o₂) (d₁ : o₁.Done) (d₂ : o₂.Done) : o₁ = o₂ :=
  Reach.det h₁ h₂ d₁ d₂

end Generic

/-! ## The gfx1250 wave machine -/

variable {c : WaveConfig} {table : Nat → Option Exec.Cdna5.Form} {inp : Inputs}

/-- The step of the gfx1250 single-wave machine (`mmachine`): one `step()`, classified. It does
not depend on a region's base or code. -/
def mstep (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (inp : Inputs)
    (st : Isa.cdna5.State c) : Logic.Step (Isa.cdna5.State c) :=
  toLogic st (Isa.cdna5.step table inp st)

theorem mregion_sys (b : BitVec 64) (n : Nat) (P : Isa.cdna5.State c → Prop) :
    (mregion b n P).sys (mmachine c table inp) = mstep c table inp := rfl

theorem mmachine_step_eq (b : BitVec 64) (st : Isa.cdna5.State c) :
    (mmachine c table inp).step b () st = mstep c table inp st := rfl

/-- The exit test of a machine region at `b` of `n` words: the PC is `b + 4n`. -/
theorem mregion_exitTest (b : BitVec 64) (n : Nat) (P : Isa.cdna5.State c → Prop)
    (st : Isa.cdna5.State c) :
    (mregion b n P).exitTest (mmachine c table inp) st =
      decide (st.slot.wave.pc = b + BitVec.ofNat 64 (4 * n)) := by
  simp [Region.exitTest, mregion, isaMachine]

/-- A machine region run that reaches its exit ends with the PC at the region's end. -/
theorem mregion_exit_pc {b : BitVec 64} {n : Nat} {P : Isa.cdna5.State c → Prop}
    {st u : Isa.cdna5.State c}
    (h : Reach ((mregion b n P).sys (mmachine c table inp))
      ((mregion b n P).exitTest (mmachine c table inp)) st (.exit u)) :
    u.slot.wave.pc = b + BitVec.ofNat 64 (4 * n) := by
  have := Reach.exit_ex h
  rw [mregion_exitTest] at this
  simpa using this

end RjIsa.Logic.Cdna5.Lift
