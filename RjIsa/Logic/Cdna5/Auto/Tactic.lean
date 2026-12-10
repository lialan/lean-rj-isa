-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Family
import RjIsa.Verify.Cdna5Vint

/-!
# Automated region proofs on gfx1250: the lane comparison

The live-out cells of a generated V5 theorem are the lanes of the returned VGPRs (`lanesOf`).
`lane_equiv` closes the comparison of one lane at the two programs' exit states
(`RjIsa.Logic.Cdna5.Auto.runW`): it rewrites each read of the exit state through the issues
(`readCell_issuePost_eq`, `cellAfter`), the families' closed forms (`wUnary`, `wPerm`, `wNone`,
`permWr_getLsbD`) and the region entry (`readCell_init`, `execOf_init`), with EXEC kept across
plain issues (`execOf_post'`), and then decides the remaining case splits on EXEC bits by
contextual rewriting. When it cannot, it fails with the residual goal.
-/

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5

/-- Lanes 0-31 of each VGPR of `rs`. -/
def lanesOf (rs : List Nat) : List Cell := rs.flatMap lanes

theorem mem_lanesOf {rs : List Nat} {x : Cell} (h : x ∈ lanesOf rs) :
    ∃ r ∈ rs, ∃ l < 32, x = .vgpr r l := by
  simp only [lanesOf, List.mem_flatMap] at h
  obtain ⟨r, hr, hx⟩ := h
  obtain ⟨l, hl, rfl⟩ := mem_lanes hx
  exact ⟨r, hr, l, hl, rfl⟩

theorem lanesOf_cover (rs : List Nat) : ∀ r ∈ rs, ∀ l < 32, Cell.vgpr r l ∈ lanesOf rs := by
  intro r hr l hl
  simp only [lanesOf, List.mem_flatMap]
  exact ⟨r, hr, List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩⟩

/-- `V_ADD_NC_U32`'s lane function is the 32-bit sum. -/
theorem addNc_eq (x y : BitVec 32) : addNc x y = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [addNc, RjArith.Int.Add.value, BitVec.toNat_add]

theorem add_left_comm' {n : Nat} (x y z : BitVec n) : x + (y + z) = y + (x + z) := by
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]

theorem xor_left_comm' {n : Nat} (x y z : BitVec n) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc]

theorem and_left_comm' {n : Nat} (x y z : BitVec n) : x &&& (y &&& z) = y &&& (x &&& z) := by
  rw [← BitVec.and_assoc, BitVec.and_comm x y, BitVec.and_assoc]

theorem or_left_comm' {n : Nat} (x y z : BitVec n) : x ||| (y ||| z) = y ||| (x ||| z) := by
  rw [← BitVec.or_assoc, BitVec.or_comm x y, BitVec.or_assoc]

/-- Close the comparison of a live-out lane at two exit states, or fail with the residual goal.
The rewrite set: the programs (`runW`), the families' writes and closed forms, reads through
plain issues and at the region entry, and commutativity/associativity of the lane functions
(`addNc_eq` and the BitVec `+`, `&&&`, `|||`, `^^^` laws, `x ^^^ x = 0`). -/
macro "lane_equiv" : tactic => `(tactic| first
  | (simp +contextual [runW_cons, runW_nil, wUnary, wBinary, wPerm, wNone, srcV_vgpr, srcV_sgpr,
      srcV_const, id, readCell_issuePost_eq, execOf_post', plainW_vWrites_range, plainW_nil,
      readCell_init, execOf_init, permWr_getLsbD, permSrc, cellAfter_vWrites_other,
      permSource_lt, cellAfter_vWrites_range, cellAfter_nil, addNc_eq, BitVec.add_comm,
      BitVec.add_assoc, add_left_comm', BitVec.and_comm, BitVec.and_assoc, and_left_comm',
      BitVec.or_comm, BitVec.or_assoc, or_left_comm', BitVec.xor_comm, BitVec.xor_assoc,
      xor_left_comm', BitVec.xor_self, BitVec.xor_zero, *]; done)
  | (try simp +contextual [runW_cons, runW_nil, wUnary, wBinary, wPerm, wNone, srcV_vgpr,
      srcV_sgpr, srcV_const, id, readCell_issuePost_eq, execOf_post', plainW_vWrites_range,
      plainW_nil, readCell_init, execOf_init, permWr_getLsbD, permSrc, cellAfter_vWrites_other,
      permSource_lt, cellAfter_vWrites_range, cellAfter_nil, addNc_eq, BitVec.add_comm,
      BitVec.add_assoc, add_left_comm', BitVec.and_comm, BitVec.and_assoc, and_left_comm',
      BitVec.or_comm, BitVec.or_assoc, or_left_comm', BitVec.xor_comm, BitVec.xor_assoc,
      xor_left_comm', BitVec.xor_self, BitVec.xor_zero, *]
     fail "lane_equiv: the exit states may differ on this live-out lane; residual goal:"))

/-- A VINT body is its shape's helper on the decoded operands (no DPP/SDWA modifier path). -/
macro "body_rfl" : tactic => `(tactic| first
  | (rw [RjIsa.Verify.Cdna5Vint.specBody_off_modifier _ _ _ rfl]; rfl)
  | rfl)

end RjIsa.Logic.Cdna5.Auto
