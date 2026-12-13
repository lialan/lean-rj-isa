-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Cdna5.Bodies

/-!
# V5 case studies on gfx1250: the PERMLANE16 body

`v_permlane16_b32 v0, v0, s1, s2` / `v_permlanex16_b32 v0, v0, s1, s2` (VOP3, no FI, no
BOUND_CTRL) on a `Ready` wave writes `v0` only on EXEC lanes, each with the value of `v0` on an
EXEC lane (`body_perm`), and its issue step (`step_perm`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.Cdna5

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Exec.Cdna5.Vint (PermKind)
open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP readLoc writeSet)

/-! ## The lane routing -/

theorem foldl_inv {α β : Type} (f : β → α → β) (P : β → Prop) :
    ∀ (ls : List α) (b : β), P b → (∀ b a, a ∈ ls → P b → P (f b a)) → P (ls.foldl f b)
  | [], _, h0, _ => h0
  | a :: ls, b, h0, hs => foldl_inv f P ls (f b a) (hs b a (List.mem_cons_self ..) h0)
      fun b' a' ha' => hs b' a' (List.mem_cons_of_mem _ ha')

/-- What the routing guarantees of a written lane: it and its source are active lanes of a
wave32, and the source is staged. -/
def PInv (k : PermKind) (exec : BitVec 64) (sel : Nat → Nat) (p : BitVec 64 × BitVec 64) : Prop :=
  ∀ l, p.2.getLsbD l = true → l < 32 ∧ exec.getLsbD l = true ∧
    Glue.Cdna5.permSource k l (sel l) 16 32 < 32 ∧
    exec.getLsbD (Glue.Cdna5.permSource k l (sel l) 16 32) = true ∧
    p.1.getLsbD (Glue.Cdna5.permSource k l (sel l) 16 32) = true

/-- Row-16 routing without FI and BOUND_CTRL writes a lane only from an active, staged source. -/
theorem permLanes_spec (k : PermKind) (exec : BitVec 64) (sel : Nat → Nat) :
    PInv k exec sel (Glue.Cdna5.permLanes k exec 32 16 true false false sel) := by
  unfold Glue.Cdna5.permLanes
  apply foldl_inv
  · intro l h
    simp at h
  · rintro ⟨rd, wr⟩ lane hlane hP
    have hl32 : lane < 32 := List.mem_range.mp hlane
    dsimp only
    split
    · exact hP
    · rename_i hex
      split
      · exact hP
      · rename_i hs
        split
        · exact hP
        · rename_i hes
          intro l hl
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_twoPow] at hl ⊢
          by_cases hll : l = lane
          · subst hll
            refine ⟨hl32, by simpa using hex, by omega, by simpa using hes, by simp; omega⟩
          · have hl' : wr.getLsbD l = true := by simpa [Ne.symm hll] using hl
            obtain ⟨a, b, c, d, e⟩ := hP l hl'
            exact ⟨a, b, c, d, by simp [e]⟩

/-! ## The body -/

/-- The PERMLANE16 (`cross` false) or PERMLANEX16 descriptor. -/
abbrev spPerm (cross : Bool) : RjIsa.Exec.Cdna5.Vint.Spec :=
  if cross then Families.Cdna5.Gen.VintAlu.c843 else Families.Cdna5.Gen.VintAlu.c842

/-- Its form. -/
abbrev fPerm (cross : Bool) : Cdna5.Form := Vint.specForm (spPerm cross)

/-- Its entry name. -/
def plName (cross : Bool) : String :=
  if cross then "rj_arith_v_permlanex16_b32_w32" else "rj_arith_v_permlane16_b32_w32"

theorem forms_perm (cross : Bool) : Table.forms5 (dPerm cross).cls = some (fPerm cross) := by
  cases cross <;> rfl

set_option maxHeartbeats 4000000 in
theorem specBody_perm (cross : Bool) :
    Vint.specBody (spPerm cross) cfg (Step.Cdna5.instOfDecoded (dPerm cross)) =
      Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false 0 vD0
        { o := vS0 } { o := sS 1 } { o := sS 2 } := by
  rw [RjIsa.Verify.Cdna5Vint.specBody_off_modifier _ _ _ (by cases cross <;> rfl), srcs_perm,
    dsts_perm]
  cases cross <;> rfl

section
variable {s : WaveState cfg}

theorem scalar_ite (s : WaveState cfg) (c : Bool) (k : Nat) (hk : k ≤ 101) :
    ∃ v, (if c = true then srcScalar32P cfg { o := sS k } else pure (0, [])).run (readLoc s) =
      (v, []) := by
  cases c
  · exact ⟨0, rfl⟩
  · exact ⟨_, srcScalar_sS s hk⟩

theorem exec_perm (cross : Bool) (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s) :
    ∃ M F, (ExceptT.run (Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross
      false 0 vD0 { o := vS0 } { o := sS 1 } { o := sS 2 })).run (readLoc s) =
        .ok { writes := vWrites 0 M F (List.range 32) } ∧
      ∀ l, M.getLsbD l = true → (execOf s).getLsbD l = true ∧
        ∃ k < 32, (execOf s).getLsbD k = true ∧ F l = s.readCell (.vgpr 0 k) := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · refine ⟨0, fun _ => 0, ?_, fun l h => by simp at h⟩
    rw [vWrites_zero _ _ _ _ fun l => by simp]
    unfold Glue.Cdna5.executePermlane16
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨lo, hlo⟩ := scalar_ite s (!false && execOf s &&& 0x00ff00ff00ff00ff != 0) 1 (by decide)
    obtain ⟨hi, hhi⟩ := scalar_ite s (!false && execOf s &&& 0xff00ff00ff00ff00 != 0) 2 (by decide)
    have hfi : BitVec.getLsbD (0 : BitVec 64) 0 = false := rfl
    have hbc : BitVec.getLsbD (0 : BitVec 64) 1 = false := rfl
    have hln : (cfg).lanes = 32 := rfl
    have hk : (if cross = true then PermKind.x16 else PermKind.perm16) = permKind cross := rfl
    unfold Glue.Cdna5.executePermlane16
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, hlo, hhi,
      Rd.run_pure', List.append_nil, failed_nil, hfi, hbc, hln, hk]
    have hs : (fun l => ((if l &&& 8 != 0 then hi else lo) >>> (l % 8 * 4)).toNat) =
      selOf lo hi := rfl
    rw [hs]
    generalize hp : Glue.Cdna5.permLanes (permKind cross) (execOf s) 32 16 true false false
      (selOf lo hi) = p
    have hP := permLanes_spec (permKind cross) (execOf s) (selOf lo hi)
    rw [hp] at hP
    obtain ⟨rd, wr⟩ := p
    obtain ⟨hw1, hw2⟩ := srcInput_of vS0 (readLoc s) (fun l => s.readCell (.vgpr 0 l))
      (readLane_vS0 hb) rd
    generalize hva : (srcInput32P cfg { o := vS0 } rd).run (readLoc s) = va at hw1 hw2
    obtain ⟨va, wa⟩ := va
    simp only at hw1 hw2
    subst hw1
    simp only [List.append_nil, List.nil_append, failed_nil, Bool.false_eq_true, ↓reduceIte,
      run_bindX, run_liftRd, RjIsa.Operand.vgprWriteMaskP_run_state, hwm, beq_self_eq_true]
    generalize hD : (Glue.Cdna5.bulkWritableP cfg vD0 1).run (readLoc s) = D
    have hm := perm_mirror cross (execOf s) va lo hi (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    refine ⟨wr &&& s.vgprWriteMaskView &&& s.vgprWriteMaskView,
      outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec ((execOf s).setWidth 32)
        (vgprOf32 fun _ => 0) fun i =>
          if ((execOf s).setWidth 32).getLsbD (mSrc cross lo hi i.val) then
            (vgprOf32 va).lane (mSrc cross lo hi i.val) else 0)) "d", ?_, ?_⟩
    · by_cases he : (!D && wr &&& s.vgprWriteMaskView == 0) = true
      · have he' := he
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at he'
        rw [vWrites_zero _ _ _ _ fun l => by rw [he'.2]; simp]
        simp only [he, ↓reduceIte]
        rfl
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        simp only [run_bindX, callMirror_ok hm, run_liftRd, run_pureX, writeLanes32P_vD0 hb]
    · intro l hM
      simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hM
      obtain ⟨hl32, hel, hS32, heS, hrS⟩ := hP l hM.1.1
      refine ⟨hel, _, hS32, heS, ?_⟩
      rw [outLane_out1, lane_mapExec _ _ _ hl32, setWidth_getLsbD hl32, hel]
      simp only [↓reduceIte]
      rw [permSource_agree cross lo hi hl32, setWidth_getLsbD hS32, heS]
      simp only [↓reduceIte]
      rw [lane_vgprOf32 _ hS32, hw2 _ hS32 hrS]

/-- The locked body of the permutation on a `Ready` wave. -/
theorem body_perm (cross : Bool) (h : Ready s) :
    ∃ M F, (ExceptT.run (Step.Cdna5.lockedBody (fPerm cross)
      (Step.Cdna5.instOfDecoded (dPerm cross))
      (Vint.specBody (spPerm cross) cfg (Step.Cdna5.instOfDecoded (dPerm cross))))).run
        (readLoc s) = .ok { writes := vWrites 0 M F (List.range 32) } ∧
      ∀ l, M.getLsbD l = true → (execOf s).getLsbD l = true ∧
        ∃ k < 32, (execOf s).getLsbD k = true ∧ F l = s.readCell (.vgpr 0 k) := by
  obtain ⟨M, F, h1, h2⟩ := exec_perm cross h.bank h.wmEq
  refine ⟨M, F, lockedBody_run rfl _ _ ?_, h2⟩
  rw [specBody_perm]
  exact h1

theorem step_perm (cross : Bool) {b : BitVec 64} {code w : Array (BitVec 32)} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (dPerm cross, 2)) :
    ∃ M F, (aluMachine cfg).step b code s =
        .next (issuePost s (vWrites 0 M F (List.range 32)) 2) ∧
      ∀ l, M.getLsbD l = true → (execOf s).getLsbD l = true ∧
        ∃ k < 32, (execOf s).getLsbD k = true ∧ F l = s.readCell (.vgpr 0 k) := by
  obtain ⟨M, F, h1, h2⟩ := body_perm cross hr
  exact ⟨M, F, step_of (bd := Vint.specBody (spPerm cross)) hr hfetch hd
    (by cases cross <;> rfl) (by cases cross <;> rfl) (forms_perm cross) rfl rfl rfl rfl rfl
    (by cases cross <;> decide) (by cases cross <;> rfl) h1 (vgprW_vWrites _ _ _ _)
    (failed_vWrites _ _ _ _), h2⟩
end

end RjIsa.Logic.Examples.Cdna5
