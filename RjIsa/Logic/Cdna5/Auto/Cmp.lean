-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Salu
import RjIsa.Machine.Compare

/-!
# Automated region proofs on gfx1250: the 32-bit integer compares

The `cmp` shape of the VINT descriptors (`RjIsa.Exec.Cdna5.Vint.runShape`) at 32 bits without
modifiers: `execute_compare` reads both sources on EXEC (nothing on an empty EXEC), runs the
Wave32 entry and commits its mask `d`: VOPC (`V_CMP_*_e32`) to VCC (`set_vcc_mask`: VCC_LO, and
VCC_HI under the zero lane mask), VOP3 (`_e64`) to its scalar destination (one SGPR `s0`-`s101`).
CMPX (an EXEC commit) is not a plain issue and stays outside.

* `icmp signed p x y`: the lane predicate of the integer compare entries
  (`laneCompare` of one 32-bit word, combined by `integerCompareResult`);
* `cmpMask e f`: the mask of the lanes of `e` where `f` holds (`RjArith.laneMask`);
* `MirrorK m P`: the entry returns `cmpMask` of `P` on the frame's EXEC lanes, and the zero mask on
  an empty EXEC (`mirrorK_int` for every `CompareInt.mirrorWave32 .b32` entry);
* `CommitIs commit x hi`: the commit of a 32-bit mask `v` writes `wMask x hi v` (`commitIs_vcc`,
  `commitIs_sdst`);
* the family writes `wCmp x hi P a b` (`instOk_cmp`).

The closer facts: `GT`/`GE` are `LT`/`LE` with swapped operands, `EQ`/`NE` commute (`icmp_*`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP readLoc)

/-! ## The lane predicate and the mask -/

/-- The lane predicate of a 32-bit integer compare entry. -/
def icmp (signed : Bool) (p : RjArith.ComparePredicate) (x y : BitVec 32) : Bool :=
  let c := RjArith.Int.laneCompare .b32 signed 0 x 0 y 0
  (RjArith.integerCompareResult p (BitVec.ofBool c.1) (BitVec.ofBool c.2)).getLsbD 0

/-- The mask of the lanes of `e` where `f` holds. -/
def cmpMask (e : BitVec 32) (f : Nat → Bool) : BitVec 32 :=
  RjIsa.Machine.Compare.lanes e f

theorem getLsbD_cmpMask (e : BitVec 32) (f : Nat → Bool) (l : Nat) :
    (cmpMask e f).getLsbD l = (decide (l < 32) && e.getLsbD l && f l) := by
  rw [cmpMask, RjIsa.Machine.Compare.lanes, RjArith.getLsbD_laneMask]
  by_cases h : l < 32 <;> simp [h]

theorem cmpMask_congr {e : BitVec 32} {f g : Nat → Bool}
    (h : ∀ l < 32, e.getLsbD l = true → f l = g l) : cmpMask e f = cmpMask e g := by
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [getLsbD_cmpMask, getLsbD_cmpMask]
  cases he : e.getLsbD l
  · simp
  · simp [h l hl he]

theorem cmpMask_zero (f : Nat → Bool) : cmpMask 0 f = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro l _
  simp [getLsbD_cmpMask]

theorem getLsbD_icr {n : Nat} (p : RjArith.ComparePredicate) (L E : BitVec n) (l : Nat) :
    (RjArith.integerCompareResult p L E).getLsbD l = (decide (l < n) &&
      (RjArith.integerCompareResult p (BitVec.ofBool (L.getLsbD l))
        (BitVec.ofBool (E.getLsbD l))).getLsbD 0) := by
  by_cases h : l < n
  · cases p <;> cases hL : L.getLsbD l <;> cases hE : E.getLsbD l <;>
      (have hL2 := (BitVec.getLsbD_eq_getElem h).symm.trans hL
       have hE2 := (BitVec.getLsbD_eq_getElem h).symm.trans hE
       simp [RjArith.integerCompareResult, h, hL2, hE2])
  · have h1 : (RjArith.integerCompareResult p L E).getLsbD l = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp [h1, h]

theorem laneCompare_b32 (s : Bool) (m : BitVec 64) (x x' y y' : BitVec 32) :
    RjArith.Int.laneCompare .b32 s m x x' y y' = RjArith.Int.laneCompare .b32 s m x 0 y 0 := rfl

theorem laneWord_v0 (a : Nat → BitVec 32) {l : Nat} (hl : l < 32) :
    RjArith.Int.laneWord (k := RjArith.Int.Width.b32.words) #v[vgprOf32 a] 0 l = a l := by
  have hw : 0 < RjArith.Int.Width.b32.words := by decide
  simp only [RjArith.Int.laneWord, hw, dite_true]
  show (vgprOf32 a).lane l = a l
  simp [vgprOf32, RjArith.Vgpr.lane, hl]

theorem compareLanes_eq (s : Bool) (p : RjArith.ComparePredicate) (e : BitVec 32)
    (a b : Nat → BitVec 32) :
    RjArith.Int.compareLanes .b32 s p 0 e #v[vgprOf32 a] #v[vgprOf32 b] =
      cmpMask e fun l => icmp s p (a l) (b l) := by
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [getLsbD_cmpMask]
  unfold RjArith.Int.compareLanes
  rw [BitVec.getLsbD_and, getLsbD_icr, RjArith.getLsbD_laneMask, RjArith.getLsbD_laneMask]
  simp only [hl, decide_true, dite_true, Bool.true_and]
  rw [laneCompare_b32, laneWord_v0 a hl, laneWord_v0 b hl, Bool.and_comm]
  rfl

/-! ## The entries -/

theorem outMask_maskOut (d : BitVec 32) :
    outMask (RjArith.Api.CompareInt.maskOut 32 d) "d" = d.setWidth 64 := by
  simp [outMask, RjArith.Api.CompareInt.maskOut, RjArith.MirrorOut.single, RjArith.Output.mask]

theorem mirrorWave32_frame (s : Bool) (p : RjArith.ComparePredicate) (e : BitVec 64)
    (a b : Nat → BitVec 32) (he : e.toNat < 2 ^ 32) (hne : e.setWidth 32 ≠ 0#32) :
    RjArith.Api.CompareInt.mirrorWave32 .b32 s p
      (frame32 cfg.arithmeticFlags 0 e [("a", lanes32 a), ("b", lanes32 b)]) =
      .ok (RjArith.Api.CompareInt.maskOut 32
        (RjArith.Int.compareLanes .b32 s p 0 (e.setWidth 32) #v[vgprOf32 a] #v[vgprOf32 b])) := by
  simp only [frame32]
  frame_simp [RjArith.Api.CompareInt.mirrorWave32, flags5, readExec32 he, RjArith.Int.Width.words]
  simp [RjArith.Int.compareWave32, RjArith.Int.compareWave32Body, hne, validate0]
  rfl

theorem mirrorWave32_zero (s : Bool) (p : RjArith.ComparePredicate) :
    RjArith.Api.CompareInt.mirrorWave32 .b32 s p
      (frame32 cfg.arithmeticFlags 0 0 [("a", Glue.Cdna5.zeroInput 32),
        ("b", Glue.Cdna5.zeroInput 32)]) = .ok (RjArith.Api.CompareInt.maskOut 32 0) := by
  simp only [frame32, Glue.Cdna5.zeroInput]
  frame_simp [RjArith.Api.CompareInt.mirrorWave32, flags5, zeros32, RjArith.Int.Width.words]
  simp [RjArith.Frame.readExec, RjArith.Int.compareWave32, RjArith.Int.compareWave32Body,
    validate0]
  rfl

/-- A Wave32 compare entry: on the EXEC lanes `e` it returns the mask of the lanes where `P`
holds of the sources; on an empty EXEC and the zero inputs, the zero mask. -/
def MirrorK (m : RjArith.Mirror) (P : BitVec 32 → BitVec 32 → Bool) : Prop :=
  (∀ (e : BitVec 64) (a b : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (frame32 cfg.arithmeticFlags 0 e [("a", lanes32 a), ("b", lanes32 b)]) = .ok out ∧
      outMask out "d" = (cmpMask (e.setWidth 32) fun l => P (a l) (b l)).setWidth 64) ∧
  ∃ out, m (frame32 cfg.arithmeticFlags 0 0 [("a", Glue.Cdna5.zeroInput 32),
    ("b", Glue.Cdna5.zeroInput 32)]) = .ok out ∧ outMask out "d" = 0

/-- Every 32-bit integer compare entry (`CompareInt.mirrorWave32 .b32`). -/
theorem mirrorK_int (s : Bool) (p : RjArith.ComparePredicate) :
    MirrorK (RjArith.Api.CompareInt.mirrorWave32 .b32 s p) (icmp s p) :=
  ⟨fun e a b he hne => ⟨_, mirrorWave32_frame s p e a b he hne, by
    rw [outMask_maskOut, compareLanes_eq]⟩,
   ⟨_, mirrorWave32_zero s p, by rw [outMask_maskOut]; rfl⟩⟩

theorem mirrorK_eq_u32 : MirrorK RjArith.Api.rj_arith_v_cmp_eq_u32_w32 (icmp false .equal) :=
  mirrorK_int _ _
theorem mirrorK_ne_u32 : MirrorK RjArith.Api.rj_arith_v_cmp_ne_u32_w32 (icmp false .notEqual) :=
  mirrorK_int _ _
theorem mirrorK_lt_u32 : MirrorK RjArith.Api.rj_arith_v_cmp_lt_u32_w32 (icmp false .less) :=
  mirrorK_int _ _
theorem mirrorK_le_u32 : MirrorK RjArith.Api.rj_arith_v_cmp_le_u32_w32 (icmp false .lessEqual) :=
  mirrorK_int _ _
theorem mirrorK_gt_u32 : MirrorK RjArith.Api.rj_arith_v_cmp_gt_u32_w32 (icmp false .greater) :=
  mirrorK_int _ _
theorem mirrorK_ge_u32 :
    MirrorK RjArith.Api.rj_arith_v_cmp_ge_u32_w32 (icmp false .greaterEqual) :=
  mirrorK_int _ _
theorem mirrorK_eq_i32 : MirrorK RjArith.Api.rj_arith_v_cmp_eq_i32_w32 (icmp true .equal) :=
  mirrorK_int _ _
theorem mirrorK_ne_i32 : MirrorK RjArith.Api.rj_arith_v_cmp_ne_i32_w32 (icmp true .notEqual) :=
  mirrorK_int _ _
theorem mirrorK_lt_i32 : MirrorK RjArith.Api.rj_arith_v_cmp_lt_i32_w32 (icmp true .less) :=
  mirrorK_int _ _
theorem mirrorK_le_i32 : MirrorK RjArith.Api.rj_arith_v_cmp_le_i32_w32 (icmp true .lessEqual) :=
  mirrorK_int _ _
theorem mirrorK_gt_i32 : MirrorK RjArith.Api.rj_arith_v_cmp_gt_i32_w32 (icmp true .greater) :=
  mirrorK_int _ _
theorem mirrorK_ge_i32 :
    MirrorK RjArith.Api.rj_arith_v_cmp_ge_i32_w32 (icmp true .greaterEqual) :=
  mirrorK_int _ _

/-! ## The commit -/

/-- The writes of a committed 32-bit mask `v`: the word of cell `x`, then (`hi`) VCC_HI under the
zero lane mask. -/
def wMask (x : Cell) (hi : Bool) (v : BitVec 32) : List Write :=
  .word x v :: (if hi then [.bits .vccHi 0 0] else [])

/-- The commit of a 32-bit mask writes `wMask x hi`. -/
def CommitIs (commit : BitVec 64 → Rd (List Write)) (x : Cell) (hi : Bool) : Prop :=
  ∀ (v : BitVec 32) (g : RjIsa.Operand.Loc → BitVec 64),
    (commit (v.setWidth 64)).run g = wMask x hi v

theorem hi32_setWidth (v : BitVec 32) : RjIsa.hi32 (v.setWidth 64) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [RjIsa.hi32, hi]

/-- `set_vcc_mask` (VOPC). -/
theorem commitIs_vcc (x : RjIsa.Exec.Cdna5.Dpp.Ctx) (hx : x.dpp16 = false) (o : Opnd) :
    CommitIs (fun r => Glue.Cdna5.runMaskCommit cfg o .vcc
      (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult x r)) .vccLo true := by
  intro v g
  have hl : RjIsa.lo32 cfg.laneMask = BitVec.allOnes 32 := by decide
  have hh : RjIsa.hi32 cfg.laneMask = 0 := by decide
  have hw : cfg.waveSize = .w32 := rfl
  have hv0 : cfg.vccCell false = .vccLo := rfl
  have hv1 : cfg.vccCell true = .vccHi := rfl
  simp only [hw, hv0, hv1, Glue.Cdna5.runMaskCommit, RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult, hx,
    Bool.false_eq_true, ↓reduceIte, Rd.run_pure', RjIsa.Operand.setVccW, hl, hh, lo32_setWidth,
    hi32_setWidth, wMask, Write.word]

/-- `write_wave_mask_scalar(sdst)` (VOP3) to an SGPR `s0`-`s101`. -/
theorem commitIs_sdst (x : RjIsa.Exec.Cdna5.Dpp.Ctx) (hx : x.dpp16 = false) {o : Opnd} {k : Nat}
    (h : sdstOf? o = some k) :
    CommitIs (fun r => Glue.Cdna5.runMaskCommit cfg o .sdst
      (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult x r)) (.sgpr k) false := by
  intro v g
  have hw : cfg.waveSize = .w32 := rfl
  simp only [Glue.Cdna5.runMaskCommit, RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult, hx,
    Bool.false_eq_true, ↓reduceIte, writeWaveMaskScalarP, hw, lo32_setWidth,
    writeScalar32P_sdst h, wMask]

/-! ## The body -/

/-- The `cmp` body of a 32-bit compare without modifiers: the source diagnostics (none for
32-bit sources), then `execute_compare` with the commit. -/
def cmpBody (name : String) (m : RjArith.Mirror) (a b : Opnd)
    (commit : BitVec 64 → Rd (List Write)) : Body :=
  Glue.Cdna5.withSourceUb cfg [{ o := a }, { o := b }]
    (RjIsa.Exec.Hand.Cdna5.Vint.compareInputsUbP cfg { o := a } { o := b } 32 32 false) <|
  Glue.Cdna5.executeCompare cfg name m 32 32 0 { o := a } { o := b } false commit

section
variable {s : WaveState cfg}

theorem exec_cmp {name : String} {m : RjArith.Mirror} {P : BitVec 32 → BitVec 32 → Bool}
    {a b : Opnd} {commit : BitVec 64 → Rd (List Write)} {x : Cell} {hi : Bool}
    {va vb : Nat → BitVec 32}
    (hxa : ([a, b].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : LaneSrc s a va) (hbs : LaneSrc s b vb) (hc : CommitIs commit x hi) (hm : MirrorK m P) :
    (ExceptT.run (cmpBody name m a b commit)).run (readLoc s) =
      .ok { writes := wMask x hi
              (cmpMask ((execOf s).setWidth 32) fun l => P (va l) (vb l)) } := by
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

/-! ## The family -/

/-- A compare of sources `a`, `b` by `P` committed to cell `x` (and VCC_HI, `hi`). -/
def wCmp (x : Cell) (hi : Bool) (P : BitVec 32 → BitVec 32 → Bool) (a b : SrcK)
    (s : WaveState cfg) : List Write :=
  wMask x hi (cmpMask ((execOf s).setWidth 32) fun l => P (srcV s a l) (srcV s b l))

theorem okWrite_vccLo (v : BitVec 32) : okWrite (.word .vccLo v) = true := rfl

theorem okWrite_vccHi0 : okWrite (.bits .vccHi 0 0) = true := rfl

theorem okWrite_word (x : Cell) (v w : BitVec 32) : okWrite (.word x v) = okWrite (.word x w) :=
  rfl

theorem plain_wCmp {x : Cell} (hx : okWrite (.word x 0) = true) (hi : Bool)
    (P : BitVec 32 → BitVec 32 → Bool) (a b : SrcK) (s : WaveState cfg) :
    PlainW (wCmp x hi P a b s) := by
  unfold wCmp wMask
  apply plainW_cons ((okWrite_word x _ 0).trans hx)
  cases hi
  · exact plainW_nil
  · exact plainW_cons (by decide) plainW_nil

/-- A 32-bit integer compare without modifiers (VOPC or VOP3, not CMPX). -/
theorem instOk_cmp {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {P : BitVec 32 → BitVec 32 → Bool} {a c : Opnd}
    {commit : BitVec 64 → Rd (List Write)} {ka kc : SrcK} {x : Cell} {hi : Bool}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorK m P)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = cmpBody name m a c commit)
    (hxa : ([a, c].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : SrcIs a ka) (hc : SrcIs c kc) (hcm : CommitIs commit x hi)
    (hx : okWrite (.word x 0) = true) :
    InstOk b code k n (wCmp x hi P ka kc) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_cmp hxa (laneSrc_srcIs hr.bank ha) (laneSrc_srcIs hr.bank hc) hcm hm))
    (plain_wCmp hx hi P ka kc)

/-! ## Closer facts -/

theorem icr_bit (p : RjArith.ComparePredicate) (L E : Bool) :
    (RjArith.integerCompareResult p (BitVec.ofBool L) (BitVec.ofBool E)).getLsbD 0 =
      match p with
      | .less => L
      | .equal => E
      | .lessEqual => L || E
      | .greater => !(L || E)
      | .notEqual => !E
      | _ => !L := by
  cases p <;> cases L <;> cases E <;> rfl

theorem ult_swap (x y : BitVec 64) : (!(y.ult x || y == x)) = x.ult y := by
  apply Bool.eq_iff_iff.2
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  omega

theorem ule_swap (x y : BitVec 64) : (x.ult y || x == y) = !(y.ult x) := by
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, ← BitVec.toNat_inj]
  omega

theorem icmp_greater_swap (s : Bool) (x y : BitVec 32) :
    icmp s .greater y x = icmp s .less x y := by
  simp only [icmp, icr_bit, RjArith.Int.laneCompare]
  exact ult_swap _ _

theorem icmp_greaterEqual_swap (s : Bool) (x y : BitVec 32) :
    icmp s .greaterEqual y x = icmp s .lessEqual x y := by
  simp only [icmp, icr_bit, RjArith.Int.laneCompare]
  exact (ule_swap _ _).symm

theorem icmp_equal_comm (s : Bool) (x y : BitVec 32) : icmp s .equal x y = icmp s .equal y x := by
  simp only [icmp, icr_bit, RjArith.Int.laneCompare]
  exact Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm)

theorem icmp_notEqual_comm (s : Bool) (x y : BitVec 32) :
    icmp s .notEqual x y = icmp s .notEqual y x := by
  simp only [icmp, icr_bit, RjArith.Int.laneCompare]
  congr 1
  exact Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm)

end RjIsa.Logic.Cdna5.Auto
