-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Adapt
import RjIsa.Logic.Export.Gen.Pr230701_and_anyext_bool
import RjIsa.Logic.Examples.V5.Pr230701Div

/-!
# Exported goal: PR #230701 `and_anyext_bool`, from the V5 theorem

The exported region pair (`RjIsa.Logic.Export.Gen.Pr230701_and_anyext_bool`) is the window of
`RjIsa.Logic.Examples.V5.Pr230701Div` at 0x1304. Both sides write VCC, `v0` and `v1`; the
contract observes the callee-saved SGPRs, EXEC and the active lanes of `v0`.
-/

namespace RjIsa.Logic.Export.Proofs.Pr230701_and_anyext_bool

open RjIsa RjIsa.Operand RjIsa.Logic RjIsa.Logic.Export RjIsa.Logic.Examples.V5
open RjIsa.Logic.Examples.V5.Pr230701Div
open RjIsa.Logic.Export.Gen.Pr230701_and_anyext_bool

/-- The footprint of both sides: the PC, VCC, `v0` and `v1`. -/
def fp : Footprint
  | .pcLo | .pcHi | .vccLo | .vccHi => true
  | .vgpr r _ => r == 0 || r == 1
  | _ => false

theorem progOld : Prog oldBase before fp [(0, 1), (1, 1), (2, 1), (3, 2), (5, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨_, dataW_vcc _, fun x hx => nw_vcc _ (ne_of_footprint hx rfl)
        (ne_of_footprint hx rfl),
        step_cmpEqV hr (by rw [hpc]; exact fetch_at _ before 0 (by decide) (by decide)) dec_b0⟩
    · exact ⟨_, dataW_vWrites 1 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_lshr31v1 hr (by rw [hpc]; exact fetch_at _ before 1 (by decide) (by decide)) dec_b1⟩
    · exact ⟨[], dataW_nil, fun _ _ => by simp [writeSet],
        step_nop0 hr (by rw [hpc]; exact fetch_at _ before 2 (by decide) (by decide)) dec_b2⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_cnd3_1 hr (by rw [hpc]; exact fetch_at _ before 3 (by decide) (by decide)) dec_b3⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_and01 hr (by rw [hpc]; exact fetch_at _ before 5 (by decide) (by decide)) dec_b5⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

theorem progNew : Prog newBase after fp [(0, 1), (1, 1), (2, 1), (3, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨_, dataW_vWrites 1 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_lshr31v1 hr (by rw [hpc]; exact fetch_at _ after 0 (by decide) (by decide)) dec_a0⟩
    · exact ⟨_, dataW_vcc _, fun x hx => nw_vcc _ (ne_of_footprint hx rfl)
        (ne_of_footprint hx rfl),
        step_cmpEqV hr (by rw [hpc]; exact fetch_at _ after 1 (by decide) (by decide)) dec_a1⟩
    · exact ⟨[], dataW_nil, fun _ _ => by simp [writeSet],
        step_nop1 hr (by rw [hpc]; exact fetch_at _ after 2 (by decide) (by decide)) dec_a2⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_cnd0v1 hr (by rw [hpc]; exact fetch_at _ after 3 (by decide) (by decide)) dec_a3⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

/-- **The exported goal holds**, from `Pr230701Div.equivAt`. -/
theorem goal_holds : goal :=
  goal_of_v5 (equivAt oldBase newBase) rfl rfl (by decide) (by decide) (lanes_cover 0) progOld
    progNew (by decide)

end RjIsa.Logic.Export.Proofs.Pr230701_and_anyext_bool
