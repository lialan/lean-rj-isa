-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Family
import RjIsa.Logic.Cdna5.Auto.Closer
import RjIsa.Logic.Cdna5.Auto.SaluLanes
import RjIsa.Logic.Cdna5.Auto.Cmp
import RjIsa.Logic.Cdna5.Auto.Carry
import RjIsa.Logic.Cdna5.Auto.Vfp
import RjIsa.Logic.Cdna5.Auto.Bfe
import RjIsa.Logic.Cdna5.Auto.PermK
import RjIsa.Logic.Cdna5.Auto.ReadFirstLane
import RjIsa.Logic.Cdna5.Auto.Vopd
import RjIsa.Logic.Cdna5.Auto.Bitop2
import RjIsa.Logic.Cdna5.Auto.PermFb
import RjIsa.Logic.Cdna5.Auto.PermFbK
import RjIsa.Verify.Cdna5Vint

/-!
# Automated region proofs on gfx1250: the lane comparison

The live-out cells of a generated V5 theorem are the lanes of the returned VGPRs (`lanesOf`).
`lane_equiv` closes the comparison of one lane at the two programs' exit states
(`RjIsa.Logic.Cdna5.Auto.runW`): it rewrites each read of the exit state through the issues
(`readCell_issuePost_eq`, `cellAfter`), the families' closed forms (`wUnary`, `wBinary`,
`wBinaryL`, `wTernary`, `wPerm`, `wNone`, `permWr_getLsbD`) and the region entry
(`readCell_init`, `execOf_init`), with EXEC kept across plain issues (`execOf_post'`), and then
decides the remaining case splits on EXEC bits by contextual rewriting. The lane functions go
through their closed forms and symmetries (`RjIsa.Logic.Cdna5.Auto.Closer`), BitVec sums and
products through commutativity and associativity, differences through `x - y = x + -y`. When it
cannot close the lane, it fails with the residual goal. The SALU, `V_CNDMASK_B32`, compare and
carry writes (`wSalu`, `wCnd`, `wCmp`, `wCarry`) go through the same set; `cell_equiv` compares a
written live-out SGPR, VCC or SCC (the STATUS cell) the same way. The FP32 binary VFP writes
(`wVfpB`) keep the entry's lane value (`vfpLane`) and rewrite its inputs (the MODE controls,
EXEC and the source lanes), so two calls of the same entry on the same inputs compare equal. A
VOPD pair (`wVopd`) is its two slots' `wBinary` writes, X then Y, with the move and BITOP2 lane
functions unfolded (`movL`, `bitop2L`); BITOP3 with a zero third source, and so BITOP2, under a
literal table is its two-input function in `&&&`, `|||`, `^^^`, `~~~` (`lane_bitop3_b32_c0(')`,
`bop2`, RjIsa.Logic.Cdna5.Auto.Bitop2). PERMLANE16/X16 with FI or BOUND_CTRL (`wPermFb`) writes
every EXEC lane with its source lane's value or zero (`permValFb`). PERMLANE16/X16 with constant
selectors, without (`wPermK`) or with FI or BOUND_CTRL (`wPermFbK`, `permValFbK`), `S_MOVK_I32`
(`wMovk`, the sign-extended literal) and `V_READFIRSTLANE_B32` (`wRfl`, the source at
`firstLane` of EXEC, below 32 by `firstLane_lt`) go through the same set.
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

/-- The lanes of `rs` among the compared cells `lanesOf rs ++ xs`. -/
theorem lanesOf_cover' (rs : List Nat) (xs : List Cell) :
    ∀ r ∈ rs, ∀ l < 32, Cell.vgpr r l ∈ lanesOf rs ++ xs :=
  fun r hr l hl => List.mem_append_left _ (lanesOf_cover rs r hr l hl)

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

theorem mul_left_comm' {n : Nat} (x y z : BitVec n) : x * (y * z) = y * (x * z) := by
  rw [← BitVec.mul_assoc, BitVec.mul_comm x y, BitVec.mul_assoc]

/-- The rewrite set of `lane_equiv`: the programs (`runW`), the families' writes and closed
forms, reads through plain issues and at the region entry, the lane functions' closed forms and
symmetries (`RjIsa.Logic.Cdna5.Auto.Closer`), the bits the bitfield extracts read
(`RjIsa.Logic.Cdna5.Auto.Bfe`), and the BitVec laws (`addNc_eq`, commutativity and
associativity of `+`, `*`, `&&&`, `|||`, `^^^`, `x ^^^ x = 0`, `x - y = x + -y`,
`x + -x = 0`, the all-ones literal with `&&&` and `|||`).

The definitional steps (the `rfl` closed forms, unfolded writes and literal arithmetic) get
explicit proofs (`-implicitDefEqProofs`): left implicit, the kernel re-derives them by
unfolding, and on a `V_BFE_U32` with a constant width (the mask a literal) that runs into
the kernel's deep-recursion limit. -/
syntax "lane_simp" : tactic

macro_rules
  | `(tactic| lane_simp) => `(tactic| simp +contextual -implicitDefEqProofs [runW_cons,
      runW_nil, wUnary, wBinary, wBinaryL, wTernary, wPerm, wNone, srcV_vgpr, srcV_sgpr,
      srcV_const, srcV_execLo, id,
      readCell_issuePost_eq, execOf_post', plainW_vWrites_range, plainW_nil, readCell_init,
      execOf_init, permWr_getLsbD, permSrc, cellAfter_vWrites_other, permSource_lt,
      cellAfter_vWrites_range, cellAfter_nil, addNc_eq, BitVec.add_comm, BitVec.add_assoc,
      add_left_comm', BitVec.and_comm, BitVec.and_assoc, and_left_comm', BitVec.or_comm,
      BitVec.or_assoc, or_left_comm', BitVec.xor_comm, BitVec.xor_assoc, xor_left_comm',
      BitVec.xor_self, BitVec.xor_zero, BitVec.mul_comm, BitVec.mul_assoc, mul_left_comm',
      BitVec.sub_self, BitVec.sub_eq_add_neg, add_neg_self', neg_add_self', ones32_and,
      and_ones32, ones32_or, or_ones32, lane_not_b32_eq,
      lane_xnor_b32_eq, lane_sub_nc_u32_eq, lane_subrev_nc_u32_eq, lane_sub_nc_i32_eq,
      lane_add_nc_i32_eq, lane_add3_u32_eq, lane_mul_lo_u32_eq, lane_lshlrev_b32_eq,
      lane_lshrrev_b32_eq, lane_bfm_b32_eq, lane_bfe_u32_eq, lane_bfi_b32_eq, lane_or3_b32_eq,
      lane_xor3_b32_eq, lane_and_or_b32_eq, lane_lshl_or_b32_eq, lane_lshl_add_u32_eq,
      lane_add_lshl_u32_eq, lane_xad_u32_eq, lane_mad_u32_eq, lane_min_i32_comm,
      lane_min_u32_comm, lane_max_i32_comm, lane_max_u32_comm, lane_mul_hi_u32_comm,
      lane_mul_hi_i32_comm, lane_mul_i32_i24_comm, lane_mul_hi_i32_i24_comm,
      lane_mul_u32_u24_comm, lane_mul_hi_u32_u24_comm, wCnd, wSalu, sWrites, sccOf,
      RjIsa.Operand.writeSccW, cellAfter_append, inBounds_status, inBounds_sgpr,
      RjArith.Scalar.mov, RjArith.Scalar.andB, RjArith.Scalar.orB, RjArith.Scalar.xorB,
      RjArith.Scalar.nandB, RjArith.Scalar.norB, RjArith.Scalar.xnorB, RjArith.Scalar.notB,
      RjArith.Scalar.withScc, RjArith.Scalar.subCoI32, RjArith.Scalar.subCoU32,
      RjArith.Scalar.mulI32, RjArith.Scalar.cselect, addCoI32_fst, addCoI32_comm, addCoU32_fst,
      addCoU32_comm, addCoCiU32_comm, minU32_fst_comm, maxU32_fst_comm, minI32_fst_comm,
      maxI32_fst_comm, mulHiU32_comm, mulHiI32_comm, integerScc_greater,
      integerScc_greaterEqual, integerScc_equal_comm, integerScc_notEqual_comm,
      RjArith.Scalar.scc, plainW_cons_iff, plainW_nil, okWrite_sgpr, okWrite_scc,
      BitVec.getElem_not, ite_eq_false_swap, wCmp, wMask, getLsbD_cmpMask, okWrite_vccLo,
      okWrite_vccHi0, icmp_greater_swap, icmp_greaterEqual_swap, icmp_equal_comm,
      icmp_notEqual_comm, wCarry, plainW_append_iff, cyLane_add_comm, cyLane_subrev, wVfpB,
      vfpFlags, lane_bfe_i32_eq, bfeU_eq_field, bfeI_eq_field, or_and_field, field_and_or,
      wPermK, wMovk, wRfl, firstLane_lt, wPermFbK, permValFbK,
      wVopd, movL, bitop2L, lane_bitop3_b32_c0, lane_bitop3_b32_c0', bop2, wPermFb, permValFb, *])

/-- Close the comparison of a live-out lane at two exit states (`lane_simp`), or fail with the
residual goal. -/
macro "lane_equiv" : tactic => `(tactic| first
  | (lane_simp; done)
  | (try lane_simp
     fail "lane_equiv: the exit states may differ on this live-out lane; residual goal:"))

/-- Close the comparison of a written live-out cell (an SGPR, or STATUS for SCC) at two exit
states (`lane_simp`), or fail with the residual goal. -/
macro "cell_equiv" : tactic => `(tactic| first
  | (lane_simp; done)
  | (try lane_simp
     fail "cell_equiv: the exit states may differ on this live-out cell; residual goal:"))

/-- A VINT body is its shape's helper on the decoded operands (no DPP/SDWA modifier path). -/
macro "body_rfl" : tactic => `(tactic| first
  | (rw [RjIsa.Verify.Cdna5Vint.specBody_off_modifier _ _ _ rfl]; rfl)
  | rfl)

end RjIsa.Logic.Cdna5.Auto
