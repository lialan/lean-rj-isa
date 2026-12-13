-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Closer

/-!
# Automated region proofs on gfx1250: `V_CNDMASK_B32`

The `cndmask` shape of the VINT descriptors (`RjIsa.Exec.Cdna5.Vint.runShape`): an empty EXEC
does nothing; otherwise the condition mask is read (`condRead`: `vcc_mask()` for VOP2, the
scalar source `src2` for VOP3) and `execute_conditional` selects B on the EXEC lanes the
condition sets and A on the others (`exec_cnd`). The family writes VGPR lanes only (`wCnd`).

* `ScalarIs o x`: the scalar read of operand `o` is the cell `x` (an SGPR `s0`-`s101` or
  VCC_LO), on every state;
* `CondIs cr x`: the condition read `cr` is the cell `x` as a lane mask (`condIs_vcc`,
  `condIs_scalar`);
* `MirrorC m`: the Wave32 entry selects `b` where its condition word is set and `a` elsewhere,
  on the EXEC lanes (`mirrorC_cndmask` for `rj_arith_v_cndmask_b32_w32`).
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
open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP vccMaskP readLoc getCell_run)

/-! ## Scalar and mask reads -/

/-- The scalar read of `o` is the cell `x` on every state. -/
def ScalarIs (o : Opnd) (x : Cell) : Prop :=
  ∀ s : WaveState cfg, (readScalar32P cfg o).run (readLoc s) = (s.readCell x, [])

/-- The condition read `cr` is the cell `x`, zero-extended, on every state. -/
def CondIs (cr : Rd (BitVec 64 × List Write)) (x : Cell) : Prop :=
  ∀ s : WaveState cfg, cr.run (readLoc s) = ((s.readCell x).setWidth 64, [])

theorem scalarIs_sgpr {o : Opnd} {k : Nat} (h : ssrcOf? o = some k) : ScalarIs o (.sgpr k) :=
  fun s => by
    have e := srcScalar_sgpr (s := s) h
    simpa [srcScalar32P] using e

/-- A plain scalar-only source operand that selects VCC_LO (106). -/
def vccLoSrc (o : Opnd) : Bool :=
  !o.type.isVgprType && o.readsValue && o.lit64 == none && !o.type.isImmediate &&
    o.ev == RjIsa.Operand.Sel.vccLo

theorem scalarIs_vccLo {o : Opnd} (h : vccLoSrc o = true) : ScalarIs o .vccLo := by
  intro s
  simp only [vccLoSrc, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hf : (cfg).family.usesLegacyFlatScratchSgprs = false := rfl
  simp [readScalar32P, Opnd.isVgpr, h1, readScalarExecP, h2, h3, h4,
    RjIsa.Operand.resolveSrcScalarP, h5, hf, RjIsa.Operand.Sel.vccLo, RjIsa.Operand.Sel.sgprLast,
    RjIsa.Operand.noW,
    RjIsa.Operand.vccRawP, Rd.run_map, Rd.run_bind, Rd.run_pure', getCell_run]
  with_unfolding_all rfl

theorem laneMask_getLsbD : ∀ i < 64, (cfg).laneMask.getLsbD i = decide (i < 32) := by cfg_decide

theorem lo32_setWidth (v : BitVec 32) : RjIsa.lo32 (v.setWidth 64) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [RjIsa.lo32, hi]
  exact fun _ => by omega

theorem condIs_vcc (ss : List Src) (dsts : List Opnd) :
    CondIs (Vint.condRead cfg ss dsts .vcc) .vccLo := by
  intro s
  simp only [Vint.condRead, vccMaskP, RjIsa.Operand.vccRawP, Rd.run_map, Rd.run_bind, getCell_run,
    Rd.run_pure']
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, laneMask_getLsbD i hi]
  by_cases h32 : i < 32
  · simp [RjIsa.pack, h32, hi]
    rfl
  · have hv : (s.readCell Cell.vccLo).getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [h32, hv]

theorem condIs_scalar (ss : List Src) (dsts : List Opnd) (sl : RjIsa.Exec.Cdna5.Vint.Slot)
    {x : Cell} (h : ScalarIs (Vint.slotSrc ss dsts sl).o x) :
    CondIs (Vint.condRead cfg ss dsts (.sgpr sl)) x := by
  intro s
  have hw : (cfg).waveSize = .w32 := rfl
  simp only [Vint.condRead, readWaveMaskScalarP, hw, Rd.run_map, h s]

/-! ## The entry -/

/-- A Wave32 select entry: `d` is `b` where the condition word `w` is set and `a` elsewhere, on
the EXEC lanes. -/
def MirrorC (m : RjArith.Mirror) : Prop :=
  ∀ (e : BitVec 64) (d a b : Nat → BitVec 32) (w : BitVec 32), e.toNat < 2 ^ 32 →
    e.setWidth 32 ≠ 0#32 →
    ∃ out, m (frame32 (cfg).arithmeticFlags 0 e [("d", lanes32 d), ("a", lanes32 a),
      ("b", lanes32 b), ("condition", .ofWord w)]) = .ok out ∧
      ∀ l < 32, outLane out "d" l =
        if (e.setWidth 32).getLsbD l then (if w.getLsbD l then b l else a l) else d l

theorem mirrorC_cndmask : MirrorC RjArith.Api.rj_arith_v_cndmask_b32_w32 := by
  intro e d a b w he hne
  have h : RjArith.Api.rj_arith_v_cndmask_b32_w32 (frame32 (cfg).arithmeticFlags 0 e
      [("d", lanes32 d), ("a", lanes32 a), ("b", lanes32 b), ("condition", .ofWord w)]) =
      .ok (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d) fun i =>
        RjArith.Lane.cndmaskWord false 0 (w.getLsbD i) (vgprOf32 d)[i] (vgprOf32 a)[i]
          (vgprOf32 b)[i])) := by
    mirror_unfold [RjArith.Api.rj_arith_v_cndmask_b32_w32, readExec32 he, hne,
      RjArith.Lane.cndmask]
    rfl
  refine ⟨_, h, fun l hl => ?_⟩
  rw [Examples.Cdna5.outLane_out1, lane_mapExec _ _ _ hl]
  simp [vgprOf32, hl, RjArith.Lane.cndmaskWord, RjArith.Vgpr.lane, and_ones32]

/-! ## The body -/

/-- The `cndmask` body of a B32 instruction without modifiers: the condition read `cr`, then
`execute_conditional`. -/
def cndBody (name : String) (m : RjArith.Mirror) (dst a b : Opnd)
    (cr : Rd (BitVec 64 × List Write)) : Body := do
  let exec ← liftRd (execMaskP cfg)
  if exec == 0 then return { writes := [] }
  let (cv, rs) ← liftRd cr
  Glue.Cdna5.executeConditional cfg name m (cfg).arithmeticFlags 0 false dst { o := a } { o := b }
    cv rs

section
variable {s : WaveState cfg}

/-- The `cndmask` body of a select entry: B on the EXEC lanes the condition cell `x` sets, A on
the others. -/
theorem exec_cnd (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {dst a b : Opnd} {cr : Rd (BitVec 64 × List Write)}
    {x : Cell} {r : Nat} {va vb : Nat → BitVec 32} (hd : vgprOf? dst = some r)
    (ha : LaneSrc s a va) (hbs : LaneSrc s b vb) (hc : CondIs cr x) (hm : MirrorC m) :
    (ExceptT.run (cndBody name m dst a b cr)).run (readLoc s) =
      .ok { writes :=
              vWrites r (execOf s) (fun l => if (s.readCell x).getLsbD l then vb l else va l)
                (List.range 32) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · have hz : vWrites r (execOf s)
        (fun l => if (s.readCell x).getLsbD l then vb l else va l) (List.range 32) = [] :=
      vWrites_zero _ _ _ _ fun l => by rw [h0]; simp
    rw [hz]
    unfold cndBody
    simp only [run_bindX, run_liftRd, hex, h0]
    with_unfolding_all rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    have hcs := hc s
    generalize hcv : (s.readCell x).setWidth 64 = cv at hcs
    obtain ⟨hw1, hw2⟩ := srcInput_lane ha (execOf s &&& ~~~cv)
    obtain ⟨hv1, hv2⟩ := srcInput_lane hbs (execOf s &&& cv)
    generalize hva : (srcInput32P cfg { o := a } (execOf s &&& ~~~cv)).run (readLoc s) = va'
      at hw1 hw2
    generalize hvb : (srcInput32P cfg { o := b } (execOf s &&& cv)).run (readLoc s) = vb'
      at hv1 hv2
    obtain ⟨va', wa⟩ := va'
    obtain ⟨vb', wb⟩ := vb'
    simp only at hw1 hw2 hv1 hv2
    subst hw1 hv1
    generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
    obtain ⟨out, hout, hlane⟩ := hm (execOf s) zeroLanes va' vb' (RjIsa.lo32 cv) (execOf_lt s)
      (setWidth_ne (execOf_lt s) h0)
    unfold cndBody Glue.Cdna5.executeConditional Glue.Cdna5.vector32ResultP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, hcs,
      Bool.not_false, srcInput32BytesP_F, hva, hvb, List.nil_append, failed_nil,
      hD, RjIsa.Operand.vgprWriteMaskP_run_state, hwm, ite_self, Rd.run_pure', run_pureX, bm15,
      Bool.true_and, Option.getD_none, Bool.or_false]
    rw [callMirror_ok hout]
    have hv : vWrites r (execOf s &&& s.vgprWriteMaskView) (outLane out "d") (List.range 32) =
        vWrites r (execOf s) (fun l => if (s.readCell x).getLsbD l then vb l else va l)
          (List.range 32) := by
      rw [hwm]
      apply vWrites_congr
      intro l hl he
      have hl' : l < 32 := List.mem_range.mp hl
      rw [hlane l hl', setWidth_getLsbD hl', he, ← hcv, lo32_setWidth]
      have h64 : l < 64 := by omega
      cases hc' : (s.readCell x).getLsbD l
      · have hc2 : (s.readCell x)[l] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact hc'
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hw2 l hl' (by
          rw [← hcv]; simp [he, hc2, hl', h64])
      · have hc2 : (s.readCell x)[l] = true := by rw [← BitVec.getLsbD_eq_getElem]; exact hc'
        simp only [↓reduceIte]
        exact hv2 l hl' (by rw [← hcv]; simp [he, hc2, hl', h64])
    have hws : (if D = true then writeLanes32P cfg dst (execOf s) (outLane out "d")
        else Glue.Cdna5.writeLanesBytesP cfg dst (execOf s) (outLane out "d") 15).run
          (readLoc s) = vWrites r (execOf s)
            (fun l => if (s.readCell x).getLsbD l then vb l else va l) (List.range 32) := by
      cases D
      · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vgpr hb hd]
        exact hv
      · simp only [↓reduceIte, writeLanes32P_vgpr hb hd]
        exact hv
    simp only [run_bindX, run_liftRd, run_pureX, hws]

end

/-! ## The family -/

/-- `V_CNDMASK_B32` of sources `a`, `b` under the condition cell `x` into VGPR `r`: the EXEC
lanes. -/
def wCnd (r : Nat) (a b : SrcK) (x : Cell) (s : WaveState cfg) : List Write :=
  vWrites r (execOf s)
    (fun l => if (s.readCell x).getLsbD l then srcV s b l else srcV s a l) (List.range 32)

theorem plain_wCnd {r : Nat} (hr : r < 1024) (a b : SrcK) (x : Cell) (s : WaveState cfg) :
    PlainW (wCnd r a b x s) :=
  plainW_vWrites_range hr _ _

/-- A `V_CNDMASK_B32` instruction without modifiers. -/
theorem instOk_cnd {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {dst a c : Opnd} {cr : Rd (BitVec 64 × List Write)}
    {r : Nat} {ka kc : SrcK} {x : Cell}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorC m)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = cndBody name m dst a c cr)
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) (hc : SrcIs c kc) (hx : CondIs cr x) :
    InstOk b code k n (wCnd r ka kc x) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_cnd hr.bank hr.wmEq hdst (laneSrc_srcIs hr.bank ha) (laneSrc_srcIs hr.bank hc)
        hx hm))
    (plain_wCnd (vgprOf?_lt hdst) ka kc x)

end RjIsa.Logic.Cdna5.Auto
