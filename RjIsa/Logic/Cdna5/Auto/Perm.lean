-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Vint
import RjIsa.Logic.Examples.Cdna5.BodyPerm

/-!
# Automated region proofs on gfx1250: PERMLANE16/X16 in closed form

`v_permlane16_b32`/`v_permlanex16_b32 vD, vA, sLo, sHi` (VOP3, no FI, no BOUND_CTRL) on a `Ready`
wave writes lane `l` of `vD` exactly when `l` and its source lane are in EXEC (`permWr_getLsbD`),
with `vA` of the source lane (`exec_permlane`). `RjIsa.Logic.Examples.Cdna5.exec_perm` states the
`v0, v0, s1, s2` instance as a property of some mask and values; here both are explicit, so the
lane comparisons of `RjIsa.Logic.Cdna5.Auto` can rewrite with them. `exec_permlaneV` takes the
selector words as the values of their scalar reads, so the selectors may also be constants
(`RjIsa.Logic.Cdna5.Auto.PermK`); `exec_permlane` is its SGPR instance.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Exec.Cdna5.Vint (PermKind)
open RjIsa.Operand (Rd Write failed execMaskP readLoc)

/-- The source lane of `l` for the selector function `sel`. -/
def permSrc (k : PermKind) (sel : Nat → Nat) (l : Nat) : Nat :=
  Glue.Cdna5.permSource k l (sel l) 16 32

/-- The lanes the row-16 permutation (no FI, no BOUND_CTRL) writes. -/
def permWr (k : PermKind) (e : BitVec 64) (sel : Nat → Nat) : BitVec 64 :=
  (Glue.Cdna5.permLanes k e 32 16 true false false sel).2

theorem xor16_le : ∀ l < 32, (l - l % 16) ^^^ 16 ≤ 16 := by decide

theorem permSource_lt (cross : Bool) {l : Nat} (hl : l < 32) (x : Nat) :
    Glue.Cdna5.permSource (permKind cross) l x 16 32 < 32 := by
  cases cross
  · simp only [permKind, Bool.false_eq_true, ↓reduceIte, Glue.Cdna5.permSource]
    have := Nat.mod_lt x (show 16 > 0 by decide)
    omega
  · simp only [permKind, ↓reduceIte, Glue.Cdna5.permSource]
    have := Nat.mod_lt x (show 16 > 0 by decide)
    have := xor16_le l hl
    omega

/-- The permutation's step on one lane. -/
abbrev permStep (k : PermKind) (e : BitVec 64) (sel : Nat → Nat) :=
  fun (p : BitVec 64 × BitVec 64) (lane : Nat) =>
    if !e.getLsbD lane then p
    else
      let s := Glue.Cdna5.permSource k lane (sel lane) 16 32
      if 32 ≤ s then p
      else if (true && !false && !e.getLsbD s) = true then
        (p.1, if false = true then p.2 ||| BitVec.twoPow 64 lane else p.2)
      else (p.1 ||| BitVec.twoPow 64 s, p.2 ||| BitVec.twoPow 64 lane)

theorem permLanes_eq (k : PermKind) (e : BitVec 64) (sel : Nat → Nat) :
    Glue.Cdna5.permLanes k e 32 16 true false false sel =
      (List.range 32).foldl (permStep k e sel) (0, 0) := by
  unfold Glue.Cdna5.permLanes
  rfl

theorem permWr_prefix (cross : Bool) (e : BitVec 64) (sel : Nat → Nat) :
    ∀ n ≤ 32, ∀ l, ((List.range n).foldl (permStep (permKind cross) e sel) (0, 0)).2.getLsbD l =
      (decide (l < n) && e.getLsbD l &&
        e.getLsbD (Glue.Cdna5.permSource (permKind cross) l (sel l) 16 32))
  | 0, _, l => by simp
  | n + 1, hn, l => by
    have ih := permWr_prefix cross e sel n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hp : (List.range n).foldl (permStep (permKind cross) e sel) (0, 0) = p at ih
    obtain ⟨rd, wr⟩ := p
    have hlt := permSource_lt cross (show n < 32 by omega) (sel n)
    by_cases hen : e.getLsbD n = true
    · by_cases hes : e.getLsbD (Glue.Cdna5.permSource (permKind cross) n (sel n) 16 32) = true
      · simp only [permStep, hen, hes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_false,
          show ¬ 32 ≤ Glue.Cdna5.permSource (permKind cross) n (sel n) 16 32 by omega]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, ih l]
        by_cases hln : l = n
        · subst hln; simp [hen, hes]; omega
        · have : (decide (l < n + 1)) = decide (l < n) := by
            by_cases h : l < n <;> simp [h] <;> omega
          rw [this]
          simp [show n ≠ l from fun h => hln h.symm]
      · simp only [permStep, hen, hes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show ¬ 32 ≤ Glue.Cdna5.permSource (permKind cross) n (sel n) 16 32 by omega,
          Bool.not_false, Bool.and_self]
        simp only [Bool.not_eq_true] at hes
        rw [ih l]
        by_cases hln : l = n
        · subst hln; simp [hes]
        · have : (decide (l < n + 1)) = decide (l < n) := by
            by_cases h : l < n <;> simp [h] <;> omega
          rw [this]
    · simp only [Bool.not_eq_true] at hen
      simp only [permStep, hen, Bool.not_false, ↓reduceIte]
      rw [ih l]
      by_cases hln : l = n
      · subst hln; simp [hen]
      · have : (decide (l < n + 1)) = decide (l < n) := by
          by_cases h : l < n <;> simp [h] <;> omega
        rw [this]

/-- The written lanes: `l` and its source in EXEC. -/
theorem permWr_getLsbD (cross : Bool) (e : BitVec 64) (sel : Nat → Nat) (l : Nat) :
    (permWr (permKind cross) e sel).getLsbD l =
      (decide (l < 32) && e.getLsbD l && e.getLsbD (permSrc (permKind cross) sel l)) := by
  rw [permWr, permLanes_eq]
  exact permWr_prefix cross e sel 32 (Nat.le_refl _) l

/-- The permutation reads the selectors only on EXEC lanes. -/
theorem permLanes_congr (k : PermKind) (e : BitVec 64) {sel sel' : Nat → Nat}
    (h : ∀ l < 32, e.getLsbD l = true → sel l = sel' l) :
    Glue.Cdna5.permLanes k e 32 16 true false false sel =
      Glue.Cdna5.permLanes k e 32 16 true false false sel' := by
  rw [permLanes_eq, permLanes_eq]
  have key : ∀ (ls : List Nat), (∀ l ∈ ls, l < 32) → ∀ p,
      ls.foldl (permStep k e sel) p = ls.foldl (permStep k e sel') p := by
    intro ls
    induction ls with
    | nil => intros; rfl
    | cons a ls ih =>
      intro hls p
      simp only [List.foldl_cons]
      have ha : a < 32 := hls a (List.mem_cons_self ..)
      have hstep : permStep k e sel p a = permStep k e sel' p a := by
        by_cases hea : e.getLsbD a = true
        · simp only [permStep, h a ha hea]
        · simp only [Bool.not_eq_true] at hea
          simp only [permStep, hea, Bool.not_false, ↓reduceIte]
      rw [hstep]
      exact ih (fun l hl => hls l (List.mem_cons_of_mem _ hl)) _
  exact key _ (fun l hl => List.mem_range.mp hl) _

theorem lowHalf : ∀ l < 32, (l &&& 8 != 0) = false →
    (0x00ff00ff00ff00ff : BitVec 64).getLsbD l = true := by decide

theorem highHalf : ∀ l < 32, (l &&& 8 != 0) = true →
    (0xff00ff00ff00ff00 : BitVec 64).getLsbD l = true := by decide

theorem and_ne_zero {e c : BitVec 64} {l : Nat} (he : e.getLsbD l = true)
    (hc : c.getLsbD l = true) :
    (e &&& c != 0) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h0
  have := congrArg (fun x => x.getLsbD l) h0
  simp [BitVec.getLsbD_and, he, hc] at this

/-- The glue's selector words agree with the SGPRs on the EXEC lanes. -/
theorem selOf_agree (e : BitVec 64) (L H : BitVec 32) {l : Nat} (hl : l < 32)
    (he : e.getLsbD l = true) :
    selOf (if (!false && e &&& 0x00ff00ff00ff00ff != 0) = true then L else 0)
      (if (!false && e &&& 0xff00ff00ff00ff00 != 0) = true then H else 0) l = selOf L H l := by
  unfold selOf
  cases h8 : (l &&& 8 != 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      and_ne_zero he (lowHalf l hl h8)]
  · simp only [↓reduceIte, Bool.not_false, Bool.true_and, and_ne_zero he (highHalf l hl h8)]

section
variable {s : WaveState cfg}

/-- A selector read guarded by the half's EXEC test: the selector word `L` when the half has an
active lane. -/
theorem scalar_selV {o : Opnd} {L : BitVec 32}
    (h : (srcScalar32P cfg { o := o }).run (readLoc s) = (L, [])) (c : Bool) :
    ∃ v, (if (!false && c) = true then srcScalar32P cfg { o := o } else pure (0, [])).run
        (readLoc s) =
      (v, []) ∧ (c = true → v = L) := by
  cases c
  · exact ⟨0, rfl, fun h => by cases h⟩
  · exact ⟨_, h, fun _ => rfl⟩

/-- PERMLANE16/X16 (no FI, no BOUND_CTRL) of `vA` into `vD` with selector words `L`, `H` (the
reads of `sel`, `hiSel`, without reports): lane `l` is written exactly when it and its source are
in EXEC, with `vA` of the source. -/
theorem exec_permlaneV (cross : Bool) (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {dst src sel hiSel : Opnd} {r a : Nat} {L H : BitVec 32}
    (hd : vgprOf? dst = some r) (ha : vgprOf? src = some a)
    (h1 : (srcScalar32P cfg { o := sel }).run (readLoc s) = (L, []))
    (h2 : (srcScalar32P cfg { o := hiSel }).run (readLoc s) = (H, [])) :
    (ExceptT.run (Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false 0
      dst { o := src } { o := sel } { o := hiSel })).run (readLoc s) =
      .ok { writes := vWrites r (permWr (permKind cross) (execOf s) (selOf L H))
              (fun l => s.readCell (.vgpr a (permSrc (permKind cross) (selOf L H) l)))
              (List.range 32) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · rw [vWrites_zero _ _ _ _ fun l => by rw [permWr_getLsbD, h0]; simp]
    unfold Glue.Cdna5.executePermlane16
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨lo, hlo, hloV⟩ := scalar_selV (s := s) h1 (execOf s &&& 0x00ff00ff00ff00ff != 0)
    obtain ⟨hi, hhi, hhiV⟩ := scalar_selV (s := s) h2 (execOf s &&& 0xff00ff00ff00ff00 != 0)
    have hfi : BitVec.getLsbD (0 : BitVec 64) 0 = false := rfl
    have hbc : BitVec.getLsbD (0 : BitVec 64) 1 = false := rfl
    have hln : (cfg).lanes = 32 := rfl
    have hk : (if cross = true then PermKind.x16 else PermKind.perm16) = permKind cross := rfl
    -- the selectors agree with `L`, `H` on the EXEC lanes
    have hagree : ∀ l < 32, (execOf s).getLsbD l = true →
        selOf lo hi l = selOf L H l := by
      intro l hl he
      unfold selOf
      cases h8 : (l &&& 8 != 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, hloV (and_ne_zero he (lowHalf l hl h8))]
      · simp only [↓reduceIte, hhiV (and_ne_zero he (highHalf l hl h8))]
    have hpw : permWr (permKind cross) (execOf s)
        (selOf L H) =
        (Glue.Cdna5.permLanes (permKind cross) (execOf s) 32 16 true false false
          (selOf lo hi)).2 := by
      rw [permWr, permLanes_congr _ _ hagree]
    have hps : ∀ l < 32, (execOf s).getLsbD l = true →
        permSrc (permKind cross) (selOf L H) l =
          Glue.Cdna5.permSource (permKind cross) l (selOf lo hi l) 16 32 := by
      intro l hl he
      rw [permSrc, hagree l hl he]
    rw [hpw]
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
    obtain ⟨hw1, hw2⟩ := srcInput_lane (laneSrc_vgpr hb ha) rd
    generalize hva : (srcInput32P cfg { o := src } rd).run (readLoc s) = va at hw1 hw2
    obtain ⟨va, wa⟩ := va
    simp only at hw1 hw2
    subst hw1
    simp only [List.append_nil, List.nil_append, failed_nil, Bool.false_eq_true, ↓reduceIte,
      run_bindX, run_liftRd, RjIsa.Operand.vgprWriteMaskP_run_state, hwm, beq_self_eq_true]
    have hwr : wr &&& s.vgprWriteMaskView = wr := by
      apply BitVec.eq_of_getLsbD_eq
      intro l _
      rw [BitVec.getLsbD_and]
      cases hw : wr.getLsbD l
      · rfl
      · obtain ⟨-, hel, -⟩ := hP l hw
        rw [← hwm, BitVec.getLsbD_and, Bool.and_eq_true] at hel
        simp [hel.2]
    generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
    have hm := perm_mirror cross (execOf s) va lo hi (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    by_cases he : (!D && wr &&& s.vgprWriteMaskView == 0) = true
    · have he' := he
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, hwr] at he'
      rw [vWrites_zero _ _ _ _ fun l => by simp [he'.2]]
      simp only [he, ↓reduceIte]
      rfl
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      simp only [run_bindX, callMirror_ok hm, run_liftRd, run_pureX, writeLanes32P_vgpr hb hd,
        hwr]
      rw [vWrites_congr r wr _ (fun l => s.readCell (.vgpr a (permSrc (permKind cross)
        (selOf L H) l))) (List.range 32) ?_]
      intro l _ hM
      obtain ⟨hl32, hel, hS32, heS, hrS⟩ := hP l hM
      rw [Examples.Cdna5.outLane_out1, lane_mapExec _ _ _ hl32, setWidth_getLsbD hl32, hel]
      simp only [↓reduceIte]
      rw [permSource_agree cross lo hi hl32, setWidth_getLsbD hS32, heS]
      simp only [↓reduceIte]
      rw [lane_vgprOf32 _ hS32, hw2 _ hS32 hrS, hps l hl32 hel]

/-- PERMLANE16/X16 (no FI, no BOUND_CTRL) of `vA` with the selector SGPRs `sLo`, `sHi` into
`vD`: lane `l` is written exactly when it and its source are in EXEC, with `vA` of the source. -/
theorem exec_permlane (cross : Bool) (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {dst src sel hiSel : Opnd} {r a k1 k2 : Nat}
    (hd : vgprOf? dst = some r) (ha : vgprOf? src = some a)
    (h1 : ssrcOf? sel = some k1) (h2 : ssrcOf? hiSel = some k2) :
    (ExceptT.run (Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false 0
      dst { o := src } { o := sel } { o := hiSel })).run (readLoc s) =
      .ok { writes := vWrites r (permWr (permKind cross) (execOf s)
                (selOf (s.readCell (.sgpr k1)) (s.readCell (.sgpr k2))))
              (fun l => s.readCell (.vgpr a (permSrc (permKind cross)
                (selOf (s.readCell (.sgpr k1)) (s.readCell (.sgpr k2))) l))) (List.range 32) } :=
  exec_permlaneV cross hb hwm hd ha (srcScalar_sgpr h1) (srcScalar_sgpr h2)
end

end RjIsa.Logic.Cdna5.Auto
