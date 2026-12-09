-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Adapt
import RjIsa.Logic.Export.Gen.Pr243196_or_sext_bool_uniform_cond
import RjIsa.Logic.Examples.V5.Pr243196

/-!
# Exported goal: PR #243196 `or_sext_bool_uniform_cond`, from the V5 theorem

The exported region pair (`RjIsa.Logic.Export.Gen.Pr243196_or_sext_bool_uniform_cond`) is the
window of `RjIsa.Logic.Examples.V5.Pr243196` at 0x1304. The old side writes SCC, `s0` and `v0`,
the new side SCC, VCC and `v0`; the contract observes the callee-saved SGPRs, EXEC and the active
lanes of `v0`.
-/

namespace RjIsa.Logic.Export.Proofs.Pr243196_or_sext_bool_uniform_cond

open RjIsa RjIsa.Operand RjIsa.Logic RjIsa.Logic.Export RjIsa.Logic.Examples.V5
open RjIsa.Logic.Examples.V5.Pr243196
open RjIsa.Logic.Export.Gen.Pr243196_or_sext_bool_uniform_cond

/-- The footprint of both sides: the PC, STATUS (SCC), VCC, `s0` and `v0`. -/
def fp : Footprint
  | .pcLo | .pcHi | .status | .vccLo | .vccHi => true
  | .sgpr i => i == 0
  | .vgpr r _ => r == 0
  | _ => false

theorem progOld : Prog oldBase before fp [(0, 1), (1, 1), (2, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨_, dataW_scc _, fun x hx => nw_scc _ (ne_of_footprint hx rfl),
        step_cmpEq hr (by rw [hpc]; exact fetch_at _ before 0 (by decide) (by decide)) dec_b0⟩
    · exact ⟨_, dataW_sgpr 0 _, fun x hx => nw_word _ (ne_of_footprint hx rfl),
        step_selM1 hr (by rw [hpc]; exact fetch_at _ before 1 (by decide) (by decide)) dec_b1⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_orS0 hr (by rw [hpc]; exact fetch_at _ before 2 (by decide) (by decide)) dec_b2⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

theorem progNew : Prog newBase after fp [(0, 1), (1, 1), (2, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨_, dataW_scc _, fun x hx => nw_scc _ (ne_of_footprint hx rfl),
        step_cmpLg hr (by rw [hpc]; exact fetch_at _ after 0 (by decide) (by decide)) dec_a0⟩
    · exact ⟨_, dataW_vcc _, fun x hx => nw_vcc _ (ne_of_footprint hx rfl)
        (ne_of_footprint hx rfl),
        step_selVcc hr (by rw [hpc]; exact fetch_at _ after 1 (by decide) (by decide)) dec_a1⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_cndM1 hr (by rw [hpc]; exact fetch_at _ after 2 (by decide) (by decide)) dec_a2⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

/-- **The exported goal holds**, from `Pr243196.equivAt`. -/
theorem goal_holds : goal :=
  goal_of_v5 (equivAt oldBase newBase) rfl rfl (by decide) (by decide) (lanes_cover 0) progOld
    progNew (by decide)

end RjIsa.Logic.Export.Proofs.Pr243196_or_sext_bool_uniform_cond
