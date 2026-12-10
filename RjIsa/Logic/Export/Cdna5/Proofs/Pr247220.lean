-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Adapt
import RjIsa.Logic.Examples.Cdna5.Pr247220

/-!
# Exported gfx1250 goals of PR #247220: the shared programs

The two exported region pairs of PR #247220 (`Gen.Pr247220_permlane16_uniform`,
`Gen.Pr247220_permlanex16_uniform`) are the windows of `RjIsa.Logic.Examples.Cdna5.Pr247220`
(`before false`, `before true`, `after`) at 0x1308. Both sides write only `v0` (`fp`); the
contracts observe the callee-saved SGPRs, EXEC and the active lanes of `v0`, keep the inactive
lanes of `v0`-`v7`, and run with MODE 0xf0 (VGPR-MSB bank 0, `msb_f0`).
-/

namespace RjIsa.Logic.Export.Cdna5.Proofs.Pr247220

open RjIsa RjIsa.Operand RjIsa.Logic RjIsa.Logic.Export.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Examples.Cdna5.Pr247220
open RjIsa.Logic.Examples.V5 (fetch_at)
open RjIsa.Logic.Export (Contract Footprint)

/-- The footprint of both sides: the PC and `v0`. -/
def fp : Footprint
  | .pcLo | .pcHi => true
  | .vgpr r _ => r == 0
  | _ => false

/-- MODE 0xf0 selects VGPR-MSB bank 0. -/
theorem msb_f0 {k : Contract} (h : k.mode = 0xF0#32) (s : WaveState cfg) (hs : s.mode = k.mode) :
    s.vgprMsbMode = 0 := by
  rw [WaveState.vgprMsbMode, hs, h]
  decide

/-- The before window (`cross`: PERMLANEX16) at `b`: the move, the delay, the permutation. -/
theorem progBefore (cross : Bool) (b : BitVec 64) :
    Prog b (before cross) fp [(0, 1), (1, 1), (2, 2)] where
  steps := by
    have hs : (before cross).size < 2 ^ 32 := by cases cross <;> decide
    have hsz : (before cross).size = 4 := by cases cross <;> rfl
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨movWrites s, vgprW_vWrites _ _ _ _, nw_vWrites 0 _ _ _ fun _ => rfl,
        step_mov hr (by rw [hpc]; exact fetch_at b _ 0 (by omega) hs) (dec_b0 cross)⟩
    · exact ⟨[], vgprW_nil, nw_nil,
        step_delay hr (by rw [hpc]; exact fetch_at b _ 1 (by omega) hs) (dec_b1 cross)⟩
    · obtain ⟨M, F, h3, -⟩ := step_perm cross hr
        (by rw [hpc]; exact fetch_at b _ 2 (by omega) hs) (dec_b2 cross)
      exact ⟨_, vgprW_vWrites _ _ _ _, nw_vWrites 0 _ _ _ fun _ => rfl, h3⟩
  next := by cases cross <;> decide
  start := by cases cross <;> decide
  size := by cases cross <;> decide
  pc := ⟨rfl, rfl⟩

/-- The after window at `b`: the move. -/
theorem progAfter (b : BitVec 64) : Prog b after fp [(0, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp
    intro s hr hpc
    exact ⟨movWrites s, vgprW_vWrites _ _ _ _, nw_vWrites 0 _ _ _ fun _ => rfl,
      step_mov hr (by rw [hpc]; exact fetch_at b after 0 (by decide) (by decide)) dec_a0⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

end RjIsa.Logic.Export.Cdna5.Proofs.Pr247220
