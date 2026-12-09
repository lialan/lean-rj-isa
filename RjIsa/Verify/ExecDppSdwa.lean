-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Exec.Table

/-!
# Lemmas about the DPP/SDWA modifier paths (U-DPPSDWA)

* Composition: a class's form with its modifier path joined (`Families.DppSdwa.compose`) runs the
  class's own body on every encoding whose `src0` does not select the modifier path
  (`compose_lockedBody`, `executeInstruction_compose`); the class's base lemmas therefore restate
  with the precondition `modifierPath i = false`.
-/

namespace RjIsa.Exec.DppSdwa

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Families.DppSdwa

/-- Joining a modifier path keeps a form's flags. -/
theorem compose_flags (cls : Nat) (f : Cdna4.Form) :
    (compose cls f).isValu = f.isValu ∧ (compose cls f).isSalu = f.isSalu ∧
      (compose cls f).vskip = f.vskip ∧ (compose cls f).name = f.name := by
  unfold compose
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Off the modifier path the joined form runs the class's own body. -/
theorem compose_callback {c : WaveConfig} {f : Cdna4.Form} {i : Decode.DecodedInst}
    (hm : modifierPath i = false) : (compose i.cls f).callback c i = f.callback c i := by
  unfold modifierPath at hm
  unfold compose Cdna4.Form.callback
  split
  · rfl
  · rename_i m h
    rw [h] at hm
    simp only [hm, Bool.false_eq_true, ↓reduceIte]

theorem compose_lockedBody {c : WaveConfig} {f : Cdna4.Form} {i : Decode.DecodedInst}
    (hm : modifierPath i = false) :
    Step.lockedBody c (compose i.cls f) i = Step.lockedBody c f i := by
  obtain ⟨h1, h2, -, -⟩ := compose_flags i.cls f
  simp only [Step.lockedBody, h1, h2, compose_callback hm]

/-- Off the modifier path a table with the modifier paths joined executes as the table. -/
theorem executeInstruction_compose {c : WaveConfig} {i : Decode.DecodedInst} {s : WaveState c}
    {t : Nat → Option Cdna4.Form} (hm : modifierPath i = false) :
    Step.executeInstruction c i s (fun k => (t k).map (compose k)) =
      Step.executeInstruction c i s t := by
  unfold Step.executeInstruction
  dsimp only
  cases t i.cls with
  | none => rfl
  | some f => simp only [Option.map_some, compose_lockedBody hm]

end RjIsa.Exec.DppSdwa
