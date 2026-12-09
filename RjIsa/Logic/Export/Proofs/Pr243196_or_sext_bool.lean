-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Adapt
import RjIsa.Logic.Export.Gen.Pr243196_or_sext_bool
import RjIsa.Logic.Examples.V5.Pr243196Div

/-!
# Exported goal: PR #243196 `or_sext_bool`, from the V5 theorem

The exported region pair (`RjIsa.Logic.Export.Gen.Pr243196_or_sext_bool`) is the window of
`RjIsa.Logic.Examples.V5.Pr243196Div` at 0x1304. Both sides write VCC and `v0`; the contract
observes the callee-saved SGPRs, EXEC and the active lanes of `v0`.
-/

namespace RjIsa.Logic.Export.Proofs.Pr243196_or_sext_bool

open RjIsa RjIsa.Operand RjIsa.Logic RjIsa.Logic.Export RjIsa.Logic.Examples.V5
open RjIsa.Logic.Examples.V5.Pr243196Div
open RjIsa.Logic.Export.Gen.Pr243196_or_sext_bool

/-- The footprint of both sides: the PC, VCC and `v0`. -/
def fp : Footprint
  | .pcLo | .pcHi | .vccLo | .vccHi => true
  | .vgpr r _ => r == 0
  | _ => false

theorem progOld : Prog oldBase before fp [(0, 1), (1, 1), (2, 2), (4, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨_, dataW_vcc _, fun x hx => nw_vcc _ (ne_of_footprint hx rfl)
        (ne_of_footprint hx rfl),
        step_cmpEqV hr (by rw [hpc]; exact fetch_at _ before 0 (by decide) (by decide)) dec_b0⟩
    · exact ⟨[], dataW_nil, fun _ _ => by simp [writeSet],
        step_nop1 hr (by rw [hpc]; exact fetch_at _ before 1 (by decide) (by decide)) dec_b1⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_cnd3_M1 hr (by rw [hpc]; exact fetch_at _ before 2 (by decide) (by decide)) dec_b2⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_or01 hr (by rw [hpc]; exact fetch_at _ before 4 (by decide) (by decide)) dec_b4⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

theorem progNew : Prog newBase after fp [(0, 1), (1, 1), (2, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨_, dataW_vcc _, fun x hx => nw_vcc _ (ne_of_footprint hx rfl)
        (ne_of_footprint hx rfl),
        step_cmpNeV hr (by rw [hpc]; exact fetch_at _ after 0 (by decide) (by decide)) dec_a0⟩
    · exact ⟨[], dataW_nil, fun _ _ => by simp [writeSet],
        step_nop1 hr (by rw [hpc]; exact fetch_at _ after 1 (by decide) (by decide)) dec_a1⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_cndM1v1 hr (by rw [hpc]; exact fetch_at _ after 2 (by decide) (by decide)) dec_a2⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

/-- **The exported goal holds**, from `Pr243196Div.equivAt`. -/
theorem goal_holds : goal :=
  goal_of_v5 (equivAt oldBase newBase) rfl rfl (by decide) (by decide) (lanes_cover 0) progOld
    progNew (by decide)

end RjIsa.Logic.Export.Proofs.Pr243196_or_sext_bool
