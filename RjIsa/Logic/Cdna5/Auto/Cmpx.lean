-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Cmp
import RjIsa.Logic.Cdna5.Auto.Branch
import RjIsa.Logic.Cdna5.Auto.Perm

/-!
# Automated gfx1250 region proofs: CMPX

A 32-bit integer CMPX without modifiers commits its mask to EXEC (`set_exec`): on a Wave32 wave
the low EXEC word takes the mask and EXEC_HI keeps its value under the zero lane mask (`wExec`).
The mask is the compare's lanes of EXEC (`cmpMask`), so EXEC only loses lanes (`Shrinks`) and
the issue keeps `Ready` (`ready_postX`). `instOkX_cmpx` is `instOk_cmp` with that commit.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP readLoc writeSet)

/-- The writes of a 32-bit mask `v` committed to EXEC on a Wave32 wave. -/
def wExec (v : BitVec 32) : List Write := [.word .execLo v, .bits .execHi 0 0]

/-- The commit of a 32-bit mask writes `wExec`. -/
def CommitX (commit : BitVec 64 → Rd (List Write)) : Prop :=
  ∀ (v : BitVec 32) (g : RjIsa.Operand.Loc → BitVec 64), (commit (v.setWidth 64)).run g = wExec v

/-- `set_exec` (CMPX). -/
theorem commitX_exec (x : RjIsa.Exec.Cdna5.Dpp.Ctx) (hx : x.dpp16 = false) (o : Opnd) :
    CommitX (fun r => Glue.Cdna5.runMaskCommit cfg o .exec
      (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult x r)) := by
  intro v g
  have hl : RjIsa.lo32 cfg.laneMask = BitVec.allOnes 32 := by decide
  have hh : RjIsa.hi32 cfg.laneMask = 0 := by decide
  simp only [Glue.Cdna5.runMaskCommit, RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult, hx,
    Bool.false_eq_true, ↓reduceIte, Rd.run_pure', RjIsa.Operand.setExecW, hl, hh, lo32_setWidth,
    hi32_setWidth, wExec, Write.word]

section
variable {s : WaveState cfg}

theorem exec_cmpx {name : String} {m : RjArith.Mirror} {P : BitVec 32 → BitVec 32 → Bool}
    {a b : Opnd} {commit : BitVec 64 → Rd (List Write)} {va vb : Nat → BitVec 32}
    (hxa : ([a, b].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : LaneSrc s a va) (hbs : LaneSrc s b vb) (hc : CommitX commit) (hm : MirrorK m P) :
    (ExceptT.run (cmpBody name m a b commit)).run (readLoc s) =
      .ok { writes := wExec (cmpMask ((execOf s).setWidth 32) fun l => P (va l) (vb l)) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have hu : ([({ o := a } : Src), { o := b }].any fun t =>
      RjIsa.Operand.scalarPairCrossesRegion cfg t.o.ev) = false := by
    simpa using hxa
  unfold cmpBody Glue.Cdna5.withSourceUb
  rw [hu]
  simp only [Bool.cond_false]
  have h64 : ((32 : Nat) == 64) = false := rfl
  have h16 : ((32 : Nat) == 16) = false := rfl
  by_cases h0 : execOf s = 0
  · obtain ⟨out, hout, hd⟩ := hm.2
    have hz : cmpMask ((execOf s).setWidth 32) (fun l => P (va l) (vb l)) = 0 := by
      rw [h0]; exact cmpMask_zero _
    have hc0 := hc 0 (readLoc s)
    have hz64 : ((0 : BitVec 32).setWidth 64) = 0 := by decide
    rw [hz64] at hc0
    rw [hz]
    unfold Glue.Cdna5.executeCompare Glue.Cdna5.compareInputsP
    simp only [run_bindX, run_liftRd, hex, h0, Bool.false_or, beq_self_eq_true, ↓reduceIte,
      Rd.run_pure', failed_nil, Bool.false_eq_true]
    rw [callMirror_ok hout]
    simp only [run_bindX, run_liftRd, hd, hc0, run_pureX, List.nil_append]
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨hw1, hw2⟩ := srcInput_lane ha (execOf s)
    obtain ⟨hv1, hv2⟩ := srcInput_lane hbs (execOf s)
    generalize hva : (srcInput32P cfg { o := a } (execOf s)).run (readLoc s) = va' at hw1 hw2
    generalize hvb : (srcInput32P cfg { o := b } (execOf s)).run (readLoc s) = vb' at hv1 hv2
    obtain ⟨va', wa⟩ := va'
    obtain ⟨vb', wb⟩ := vb'
    simp only at hw1 hw2 hv1 hv2
    subst hw1 hv1
    obtain ⟨out, hout, hd⟩ := hm.1 (execOf s) va' vb' (execOf_lt s)
      (setWidth_ne (execOf_lt s) h0)
    have hmask : (cmpMask ((execOf s).setWidth 32) fun l => P (va' l) (vb' l)) =
        cmpMask ((execOf s).setWidth 32) fun l => P (va l) (vb l) := by
      apply cmpMask_congr
      intro l hl he
      rw [setWidth_getLsbD hl] at he
      rw [hw2 l hl he, hv2 l hl he]
    unfold Glue.Cdna5.executeCompare Glue.Cdna5.compareInputsP Glue.Cdna5.compareInputP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      h64, h16, Rd.run_bind, Rd.run_pure', srcInput32BytesP_F, hva, hvb, List.append_nil,
      failed_nil]
    rw [callMirror_ok hout]
    simp only [run_bindX, run_liftRd, hd, hc _ (readLoc s), hmask, run_pureX, List.nil_append]

end

/-- A CMPX of sources `a`, `b` by `P`. -/
def wCmpx (P : BitVec 32 → BitVec 32 → Bool) (a b : SrcK) (s : WaveState cfg) : List Write :=
  wExec (cmpMask ((execOf s).setWidth 32) fun l => P (srcV s a l) (srcV s b l))

theorem xplain_wExec (v : BitVec 32) : XPlainW (wExec v) :=
  xplainW_cons rfl (xplainW_cons rfl xplainW_nil)

/-- EXEC after the commit of `v`: `v` in the low word. -/
theorem execOf_wExec (s : WaveState cfg) (v : BitVec 32) (n : Nat) :
    execOf (issuePost s (wExec v) n) = v.setWidth 64 := by
  rw [execOf_eq, readCell_issuePost_eq s _ n (by simp) (by simp),
    readCell_issuePost_eq s _ n (by simp) (by simp)]
  have hi1 : Cell.InBounds cfg .execLo := by decide
  have hi2 : Cell.InBounds cfg .execHi := by decide
  simp only [wExec, cellAfter_cons_word, cellAfter_cons_bits, cellAfter_nil, hi1, hi2, and_true,
    reduceCtorEq, ↓reduceIte]
  have hm : ∀ l, cfg.laneMask.getLsbD l = decide (l < 32) := fun l => by
    rw [show cfg.laneMask = BitVec.ofNat 64 (2 ^ 32 - 1) by decide, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    by_cases h : l < 32
    · simp [h, show l < 64 by omega]
    · simp [h]
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [BitVec.getLsbD_and, hm, BitVec.getLsbD_setWidth, pack, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : l < 32
  · simp [h, show l < 64 by omega]
  · have hv : v.getLsbD l = false := BitVec.getLsbD_of_ge v l (by omega)
    simp [h, hv]

/-- A CMPX only removes EXEC lanes. -/
theorem shrinks_cmpx (s : WaveState cfg) (f : Nat → Bool) (n : Nat) :
    Shrinks s (issuePost s (wExec (cmpMask ((execOf s).setWidth 32) f)) n) := by
  intro l hl
  rw [execOf_wExec, BitVec.getLsbD_setWidth, getLsbD_cmpMask] at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  have h32 : l < 32 := hl.2.1.1
  have he := hl.2.1.2
  rw [setWidth_getLsbD h32] at he
  exact he

/-- **A 32-bit integer CMPX without modifiers** (VOPC). -/
theorem instOkX_cmpx {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {P : BitVec 32 → BitVec 32 → Bool} {a c : Opnd}
    {commit : BitVec 64 → Rd (List Write)} {ka kc : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorK m P)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = cmpBody name m a c commit)
    (hxa : ([a, c].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : SrcIs a ka) (hc : SrcIs c kc) (hcm : CommitX commit) :
    InstOkX b code k n (wCmpx P ka kc) :=
  instOkX_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_cmpx hxa (laneSrc_srcIs hr.bank ha) (laneSrc_srcIs hr.bank hc) hcm hm))
    (fun s => xplain_wExec _) (fun s _ => shrinks_cmpx s _ n)

/-! ## The CMPX mirrors: the compare mirrors (`mirrorK_int`) -/

theorem mirrorKx_eq_u32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_eq_u32_w32 (icmp false .equal) :=
  mirrorK_int _ _
theorem mirrorKx_ne_u32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_ne_u32_w32 (icmp false .notEqual) :=
  mirrorK_int _ _
theorem mirrorKx_lt_u32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_lt_u32_w32 (icmp false .less) :=
  mirrorK_int _ _
theorem mirrorKx_le_u32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_le_u32_w32 (icmp false .lessEqual) :=
  mirrorK_int _ _
theorem mirrorKx_gt_u32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_gt_u32_w32 (icmp false .greater) :=
  mirrorK_int _ _
theorem mirrorKx_ge_u32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_ge_u32_w32 (icmp false .greaterEqual) :=
  mirrorK_int _ _
theorem mirrorKx_eq_i32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_eq_i32_w32 (icmp true .equal) :=
  mirrorK_int _ _
theorem mirrorKx_ne_i32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_ne_i32_w32 (icmp true .notEqual) :=
  mirrorK_int _ _
theorem mirrorKx_lt_i32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_lt_i32_w32 (icmp true .less) :=
  mirrorK_int _ _
theorem mirrorKx_le_i32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_le_i32_w32 (icmp true .lessEqual) :=
  mirrorK_int _ _
theorem mirrorKx_gt_i32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_gt_i32_w32 (icmp true .greater) :=
  mirrorK_int _ _
theorem mirrorKx_ge_i32 :
    MirrorK RjArith.Api.rj_arith_v_cmpx_ge_i32_w32 (icmp true .greaterEqual) :=
  mirrorK_int _ _

/-- A cell after a CMPX's writes: EXEC_LO takes the mask, every other cell keeps its value. -/
theorem cellAfter_wCmpx (x : Cell) (P : BitVec 32 → BitVec 32 → Bool) (a b : SrcK)
    (t : WaveState cfg) (v : BitVec 32) :
    cellAfter x (wCmpx P a b t) v =
      if x = .execLo then cmpMask ((execOf t).setWidth 32) (fun l => P (srcV t a l) (srcV t b l))
      else v := by
  have hi1 : Cell.InBounds cfg .execLo := by decide
  have hi2 : Cell.InBounds cfg .execHi := by decide
  by_cases h1 : x = .execLo
  · subst h1
    simp [wCmpx, wExec, hi1]
  · by_cases h2 : x = .execHi
    · subst h2
      have ho : (4294967295#32 : BitVec 32) = BitVec.allOnes 32 := by decide
      simp [wCmpx, wExec, hi2]
      rw [ho, BitVec.and_allOnes]
    · simp [wCmpx, wExec, h1, Ne.symm h1, Ne.symm h2]

/-- EXEC after a CMPX: its mask. -/
theorem execOf_wCmpx (s : WaveState cfg) (P : BitVec 32 → BitVec 32 → Bool) (a b : SrcK)
    (t : WaveState cfg) (n : Nat) :
    execOf (issuePost s (wCmpx P a b t) n) =
      (cmpMask ((execOf t).setWidth 32) fun l => P (srcV t a l) (srcV t b l)).setWidth 64 :=
  execOf_wExec s _ n

/-! ## Lane reads in `getElem` form

Under a bound in context `simp` reads bits as `x[l]`: the `getLsbD` lemmas of the compare mask
and the permutation's written lanes restated for it. -/

theorem getElem_cmpMask (e : BitVec 32) (f : Nat → Bool) (l : Nat) (h : l < 32) :
    (cmpMask e f)[l] = (e.getLsbD l && f l) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_cmpMask]
  simp [h]

theorem getElem_permWr (cross : Bool) (e : BitVec 64) (sel : Nat → Nat) (l : Nat) (h : l < 64) :
    (permWr (permKind cross) e sel)[l] =
      (decide (l < 32) && e.getLsbD l && e.getLsbD (permSrc (permKind cross) sel l)) := by
  rw [← BitVec.getLsbD_eq_getElem, permWr_getLsbD]

/-- A CMPX writes only EXEC: inside a footprint holding EXEC_LO and EXEC_HI. -/
theorem nw_wCmpx {W : Cell → Bool} (h1 : W .execLo = true) (h2 : W .execHi = true)
    (P : BitVec 32 → BitVec 32 → Bool) (a b : SrcK) :
    ∀ (s : WaveState cfg) y, W y = false → RjIsa.Operand.Loc.cell y ∉ writeSet (wCmpx P a b s) := by
  intro s y hy hm
  simp only [wCmpx, wExec, writeSet, List.flatMap_cons, List.flatMap_nil, Write.word, Write.locs,
    List.mem_append, List.mem_singleton, RjIsa.Operand.Loc.cell.injEq, List.append_nil] at hm
  rcases hm with rfl | rfl
  · rw [h1] at hy; cases hy
  · rw [h2] at hy; cases hy

end RjIsa.Logic.Cdna5.Auto
