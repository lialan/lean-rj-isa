-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Family

/-!
# Automated region proofs on gfx1250: PERMLANE16/X16 with FI or BOUND_CTRL

`v_permlane16_b32`/`v_permlanex16_b32 vD, vA, sLo, sHi` (VOP3) with FI (`op_sel[0]`) or
BOUND_CTRL (`op_sel[1]`) on a `Ready` wave writes every EXEC lane of `vD`
(`permLanesFb_wr`): `vA` of the source lane when that lane is in EXEC or FI is set, otherwise
zero (`exec_permlaneFb`, `wPermFb`). With FI an inactive source lane is read as it is.
`exec_permlaneFbV` takes the selector words as the values of the selector reads, so a selector
may also be a constant (`PermFbK`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Exec.Cdna5.Vint (PermKind)
open RjIsa.Operand (Rd Write failed execMaskP readLoc)

/-- The modifier word of FI `fi` and BOUND_CTRL `bc`. -/
def plMods (fi bc : Bool) : BitVec 64 :=
  BitVec.ofNat 64 ((if fi then 1 else 0) + (if bc then 2 else 0))

theorem plMods_fi (fi bc : Bool) : (plMods fi bc).getLsbD 0 = fi := by
  cases fi <;> cases bc <;> rfl

theorem plMods_bc (fi bc : Bool) : (plMods fi bc).getLsbD 1 = bc := by
  cases fi <;> cases bc <;> rfl

/-- The PERMLANE16/X16 entry under FI `fi` and BOUND_CTRL `bc`: each EXEC lane takes A at its
source lane when that lane is in EXEC or FI is set, otherwise zero (D is zero). -/
theorem perm_mirrorFb (cross fi bc : Bool) (e : BitVec 64) (a : Nat → BitVec 32)
    (lo hi : BitVec 32) (he : e.toNat < 2 ^ 32) (hne : e.setWidth 32 ≠ 0#32) :
    plMirror cross (frame32 cfg.arithmeticFlags (plMods fi bc) e
      [("d", zeros32 1), ("a", lanes32 a), ("lo", .ofWord lo), ("hi", .ofWord hi)]) =
      .ok (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 fun _ => 0)
        fun i => if ((e.setWidth 32).getLsbD (mSrc cross lo hi i.val) || fi) = true then
          (vgprOf32 a).lane (mSrc cross lo hi i.val) else 0)) := by
  have hv : RjArith.validate 131072#64 0#64
      (RjArith.fpFlushInputDenormals ||| RjArith.fpFlushOutputDenormals) = .ok () := rfl
  cases cross <;> cases fi <;> cases bc <;>
  · simp only [plMirror, frame32, zeros32, plMods, Bool.false_eq_true, ↓reduceIte]
    frame_simp [RjArith.Api.rj_arith_v_permlane16_b32_w32,
      RjArith.Api.rj_arith_v_permlanex16_b32_w32, flags5, readExec32 he]
    unfold RjArith.Lane.permlaneWave32 RjArith.Lane.permlane
    frame_simp [hv, vgprOf32, RjArith.Lane.permlaneFi, RjArith.Lane.permlaneBoundCtrl]
    simp only [hne, ↓reduceIte]
    rfl

/-- The routing's step on one lane under FI `fi` and BOUND_CTRL `bc`. -/
abbrev permStepFb (k : PermKind) (e : BitVec 64) (fi bc : Bool) (sel : Nat → Nat) :=
  fun (p : BitVec 64 × BitVec 64) (lane : Nat) =>
    if !e.getLsbD lane then p
    else
      let s := Glue.Cdna5.permSource k lane (sel lane) 16 32
      if 32 ≤ s then p
      else if (true && !fi && !e.getLsbD s) = true then
        (p.1, if bc = true then p.2 ||| BitVec.twoPow 64 lane else p.2)
      else (p.1 ||| BitVec.twoPow 64 s, p.2 ||| BitVec.twoPow 64 lane)

theorem permLanesFb_eq (k : PermKind) (e : BitVec 64) (fi bc : Bool) (sel : Nat → Nat) :
    Glue.Cdna5.permLanes k e 32 16 true fi bc sel =
      (List.range 32).foldl (permStepFb k e fi bc sel) (0, 0) := by
  unfold Glue.Cdna5.permLanes
  rfl

theorem permWrFb_prefix (cross fi bc : Bool) (hfb : (fi || bc) = true) (e : BitVec 64)
    (sel : Nat → Nat) :
    ∀ n ≤ 32, ∀ l,
      ((List.range n).foldl (permStepFb (permKind cross) e fi bc sel) (0, 0)).2.getLsbD l =
        (decide (l < n) && e.getLsbD l)
  | 0, _, l => by simp
  | n + 1, hn, l => by
    have ih := permWrFb_prefix cross fi bc hfb e sel n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hp : (List.range n).foldl (permStepFb (permKind cross) e fi bc sel) (0, 0) = p
      at ih
    obtain ⟨rd, wr⟩ := p
    have hlt := permSource_lt cross (show n < 32 by omega) (sel n)
    have hdec : decide (l < n + 1) = (decide (l < n) || decide (l = n)) := by
      by_cases h : l < n <;> by_cases h' : l = n <;> simp [h, h'] <;> omega
    by_cases hen : e.getLsbD n = true
    · have hw : (permStepFb (permKind cross) e fi bc sel (rd, wr) n).2 =
          wr ||| BitVec.twoPow 64 n := by
        simp only [permStepFb, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show ¬ 32 ≤ Glue.Cdna5.permSource (permKind cross) n (sel n) 16 32 by omega]
        split
        · rename_i h
          have hbc : bc = true := by
            revert h hfb; cases fi <;> cases bc <;> simp
          simp [hbc]
        · rfl
      rw [hw, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, ih l, hdec]
      by_cases hln : l = n
      · subst hln; simp [hen, show l < 64 by omega]
      · simp [hln, show n ≠ l from fun h => hln h.symm]
    · simp only [Bool.not_eq_true] at hen
      have hw : (permStepFb (permKind cross) e fi bc sel (rd, wr) n).2 = wr := by
        simp only [permStepFb, hen, Bool.not_false, ↓reduceIte]
      rw [hw, ih l, hdec]
      by_cases hln : l = n
      · subst hln; simp [hen]
      · simp [hln]

/-- With FI or BOUND_CTRL the routing writes every EXEC lane of a wave32. -/
theorem permLanesFb_wr (cross fi bc : Bool) (hfb : (fi || bc) = true) (e : BitVec 64)
    (he : e.toNat < 2 ^ 32) (sel : Nat → Nat) :
    (Glue.Cdna5.permLanes (permKind cross) e 32 16 true fi bc sel).2 = e := by
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [permLanesFb_eq, permWrFb_prefix cross fi bc hfb e sel 32 (Nat.le_refl _) l]
  by_cases h : l < 32
  · simp [h]
  · have : e.getLsbD l = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, this]

/-- What the routing under FI or BOUND_CTRL guarantees of a written lane: it is an active lane
of a wave32, its source is a lane of the wave32, and the source is staged when it is active or
FI is set. -/
def PInvFb (k : PermKind) (fi : Bool) (exec : BitVec 64) (sel : Nat → Nat)
    (p : BitVec 64 × BitVec 64) : Prop :=
  ∀ l, p.2.getLsbD l = true → l < 32 ∧ exec.getLsbD l = true ∧
    Glue.Cdna5.permSource k l (sel l) 16 32 < 32 ∧
    ((exec.getLsbD (Glue.Cdna5.permSource k l (sel l) 16 32) || fi) = true →
      p.1.getLsbD (Glue.Cdna5.permSource k l (sel l) 16 32) = true)

theorem permLanes_specFb (k : PermKind) (fi bc : Bool) (exec : BitVec 64) (sel : Nat → Nat) :
    PInvFb k fi exec sel (Glue.Cdna5.permLanes k exec 32 16 true fi bc sel) := by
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
        · rename_i hes
          have hes' : (exec.getLsbD (Glue.Cdna5.permSource k lane (sel lane) 16 32) || fi) =
              false := by
            simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hes
            simp [hes.1, hes.2]
          intro l hl
          have hl' : wr.getLsbD l = true ∨ l = lane := by
            by_cases h : l = lane
            · exact .inr h
            · left
              cases bc <;>
                simpa [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, Ne.symm h] using hl
          rcases hl' with hl' | rfl
          · exact hP l hl'
          · exact ⟨hl32, by simpa using hex, by omega, fun h => by rw [hes'] at h; cases h⟩
        · intro l hl
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_twoPow] at hl ⊢
          by_cases hll : l = lane
          · subst hll
            exact ⟨hl32, by simpa using hex, by omega, fun _ => by simp; omega⟩
          · have hl' : wr.getLsbD l = true := by simpa [Ne.symm hll] using hl
            obtain ⟨a, b, c, d⟩ := hP l hl'
            exact ⟨a, b, c, fun h => by simp [d h]⟩

/-- The value lane `l` takes: VGPR `a` at the source lane when that lane is in EXEC or FI is
set, otherwise zero. -/
def permValFb (cross fi : Bool) (a k1 k2 : Nat) (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if ((execOf s).getLsbD (permSrc (permKind cross)
      (selOf (s.readCell (.sgpr k1)) (s.readCell (.sgpr k2))) l) || fi) = true then
    s.readCell (.vgpr a (permSrc (permKind cross)
      (selOf (s.readCell (.sgpr k1)) (s.readCell (.sgpr k2))) l))
  else 0

/-- PERMLANE16 (`cross` false) or PERMLANEX16 of VGPR `a` into VGPR `r` with FI `fi` or
BOUND_CTRL, selectors `s[k1]`, `s[k2]`: every EXEC lane (`permValFb`). -/
def wPermFb (cross fi : Bool) (r a k1 k2 : Nat) (s : WaveState cfg) : List Write :=
  vWrites r (execOf s) (permValFb cross fi a k1 k2 s) (List.range 32)

theorem plain_wPermFb (cross fi : Bool) {r : Nat} (hr : r < 1024) (a k1 k2 : Nat)
    (s : WaveState cfg) : PlainW (wPermFb cross fi r a k1 k2 s) :=
  plainW_vWrites_range hr _ _

/-- `permValFb` on the selector words `L`, `H`. -/
def permValFbV (cross fi : Bool) (a : Nat) (L H : BitVec 32) (s : WaveState cfg) (l : Nat) :
    BitVec 32 :=
  if ((execOf s).getLsbD (permSrc (permKind cross) (selOf L H) l) || fi) = true then
    s.readCell (.vgpr a (permSrc (permKind cross) (selOf L H) l))
  else 0

section
variable {s : WaveState cfg}

/-- PERMLANE16/X16 with FI `fi` or BOUND_CTRL `bc` of `vA` into `vD` with selector words `L`,
`H` (the reads of `sel`, `hiSel`, without reports): every EXEC lane (`permValFbV`). -/
theorem exec_permlaneFbV (cross fi bc : Bool) (hfb : (fi || bc) = true)
    (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {dst src sel hiSel : Opnd} {r a : Nat} {L H : BitVec 32}
    (hd : vgprOf? dst = some r) (ha : vgprOf? src = some a)
    (h1 : (srcScalar32P cfg { o := sel }).run (readLoc s) = (L, []))
    (h2 : (srcScalar32P cfg { o := hiSel }).run (readLoc s) = (H, [])) :
    (ExceptT.run (Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false
      (plMods fi bc) dst { o := src } { o := sel } { o := hiSel })).run (readLoc s) =
      .ok { writes := vWrites r (execOf s) (permValFbV cross fi a L H s) (List.range 32) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · rw [vWrites_zero _ _ _ _ fun l => by rw [h0]; simp]
    unfold Glue.Cdna5.executePermlane16
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨lo, hlo, hloV⟩ := scalar_selV (s := s) h1 (execOf s &&& 0x00ff00ff00ff00ff != 0)
    obtain ⟨hi, hhi, hhiV⟩ := scalar_selV (s := s) h2 (execOf s &&& 0xff00ff00ff00ff00 != 0)
    have hfi := plMods_fi fi bc
    have hbc := plMods_bc fi bc
    have hln : cfg.lanes = 32 := rfl
    have hk : (if cross = true then PermKind.x16 else PermKind.perm16) = permKind cross := rfl
    -- the guarded reads agree with the selector words on the EXEC lanes
    have hagree : ∀ l < 32, (execOf s).getLsbD l = true → selOf lo hi l = selOf L H l := by
      intro l hl he
      unfold selOf
      cases h8 : (l &&& 8 != 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, hloV (and_ne_zero he (lowHalf l hl h8))]
      · simp only [↓reduceIte, hhiV (and_ne_zero he (highHalf l hl h8))]
    have hps : ∀ l < 32, (execOf s).getLsbD l = true →
        permSrc (permKind cross) (selOf L H) l =
          Glue.Cdna5.permSource (permKind cross) l (selOf lo hi l) 16 32 := by
      intro l hl he
      rw [permSrc, hagree l hl he]
    unfold Glue.Cdna5.executePermlane16
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, hlo, hhi,
      Rd.run_pure', List.append_nil, failed_nil, hfi, hbc, hln, hk]
    have hs : (fun l => ((if l &&& 8 != 0 then hi else lo) >>> (l % 8 * 4)).toNat) =
      selOf lo hi := rfl
    rw [hs]
    have hW := permLanesFb_wr cross fi bc hfb (execOf s) (execOf_lt s) (selOf lo hi)
    generalize hp : Glue.Cdna5.permLanes (permKind cross) (execOf s) 32 16 true fi bc
      (selOf lo hi) = p at hW
    have hP := permLanes_specFb (permKind cross) fi bc (execOf s) (selOf lo hi)
    rw [hp] at hP
    obtain ⟨rd, wr⟩ := p
    simp only at hW
    subst hW
    obtain ⟨hw1, hw2⟩ := srcInput_lane (laneSrc_vgpr hb ha) rd
    generalize hva : (srcInput32P cfg { o := src } rd).run (readLoc s) = va at hw1 hw2
    obtain ⟨va, wa⟩ := va
    simp only at hw1 hw2
    subst hw1
    simp only [List.append_nil, List.nil_append, failed_nil, Bool.false_eq_true, ↓reduceIte,
      run_bindX, run_liftRd, RjIsa.Operand.vgprWriteMaskP_run_state, hwm, beq_self_eq_true]
    have hne : (execOf s == 0) = false := h0'
    generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
    have hm := perm_mirrorFb cross fi bc (execOf s) va lo hi (execOf_lt s)
      (setWidth_ne (execOf_lt s) h0)
    simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    simp only [run_bindX, callMirror_ok hm, run_liftRd, run_pureX, writeLanes32P_vgpr hb hd,
      hwm]
    rw [vWrites_congr r (execOf s) _ (permValFbV cross fi a L H s) (List.range 32) ?_]
    intro l _ hM
    obtain ⟨hl32, hel, hS32, hrS⟩ := hP l hM
    rw [Examples.Cdna5.outLane_out1, lane_mapExec _ _ _ hl32, setWidth_getLsbD hl32, hel]
    simp only [↓reduceIte]
    rw [permSource_agree cross lo hi hl32, setWidth_getLsbD hS32, permValFbV, hps l hl32 hel]
    by_cases hc : ((execOf s).getLsbD
        (Glue.Cdna5.permSource (permKind cross) l (selOf lo hi l) 16 32) || fi) = true
    · simp only [hc, ↓reduceIte, lane_vgprOf32 _ hS32, hw2 _ hS32 (hrS hc)]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- PERMLANE16/X16 with FI `fi` or BOUND_CTRL `bc` of `vA` with the selector SGPRs `sLo`, `sHi`
into `vD` (`wPermFb`). -/
theorem exec_permlaneFb (cross fi bc : Bool) (hfb : (fi || bc) = true) (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {dst src sel hiSel : Opnd} {r a k1 k2 : Nat}
    (hd : vgprOf? dst = some r) (ha : vgprOf? src = some a)
    (h1 : ssrcOf? sel = some k1) (h2 : ssrcOf? hiSel = some k2) :
    (ExceptT.run (Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false
      (plMods fi bc) dst { o := src } { o := sel } { o := hiSel })).run (readLoc s) =
      .ok { writes := wPermFb cross fi r a k1 k2 s } :=
  exec_permlaneFbV cross fi bc hfb hb hwm hd ha (srcScalar_sgpr h1) (srcScalar_sgpr h2)
end

/-- A PERMLANE16/X16 instruction with FI `fi` or BOUND_CTRL `bc`. -/
theorem instOk_permFb (cross fi bc : Bool) (hfb : (fi || bc) = true) {b : BitVec 64}
    {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {dst src sel hiSel : Opnd} {r a k1 k2 : Nat}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false (plMods fi bc)
        dst { o := src } { o := sel } { o := hiSel })
    (hdst : vgprOf? dst = some r) (ha : vgprOf? src = some a) (h1 : ssrcOf? sel = some k1)
    (h2 : ssrcOf? hiSel = some k2) :
    InstOk b code k n (wPermFb cross fi r a k1 k2) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_permlaneFb cross fi bc hfb hr.bank hr.wmEq hdst ha h1 h2))
    (plain_wPermFb cross fi (vgprOf?_lt hdst) a k1 k2)

end RjIsa.Logic.Cdna5.Auto
