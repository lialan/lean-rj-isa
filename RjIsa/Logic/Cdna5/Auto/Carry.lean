-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Cmp

/-!
# Automated region proofs on gfx1250: 32-bit carry ops

The `carry` shape of the VINT descriptors (`RjIsa.Exec.Cdna5.Vint.runShape`) without CLAMP:
`V_ADD_CO_U32`, `V_SUB_CO_U32`, `V_SUBREV_CO_U32` and their carry-in (`_CI`) forms. The carry-in
mask is read first (`carryInRead`: none, VCC for VOP2, the scalar source `src2` for VOP3, all 0 on
an empty EXEC); `execute_carry32` writes the lane results on EXEC and commits the carry-out mask
of the EXEC lanes (0 for an empty EXEC) to VCC (VOP2) or the scalar destination (VOP3)
(`exec_carry`). The family writes VGPR lanes and the mask (`wCarry`).

* `MirrorY m op wc`: the Wave32 entry computes `cyLane op` (`RjArith.Int.carryLane` without CLAMP)
  on the EXEC lanes, the carry-in bit of lane `l` being bit `l` of `input_carry` (`wc`);
* `CarryInIs cr wc x`: the carry-in read `cr` reads nothing that can fail and, on a non-empty
  EXEC, gives the cell `x` (`carryInIs_zero`, `carryInIs_vcc`, `carryInIs_scalar`);
* `CommitIs`: the carry-out commit narrowed by the DPP context (`commitIs_carry_vcc`,
  `commitIs_carry_sdst`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP readLoc getCell_run)

/-! ## The entry -/

/-- One lane of a carry entry without CLAMP: the result word and the carry (borrow) out. -/
def cyLane (op : RjArith.Int.CarryOp) (a b : BitVec 32) (ci : Bool) : BitVec 32 × Bool :=
  RjArith.Int.carryLane op false a b ci

theorem outs_dcarry (v : RjArith.Vgpr 32) (c : BitVec 32) (l : Nat) :
    outLane (RjArith.Api.IntegerWide.outDCarry1 (v, c)) "d" l = v.lane l ∧
      outMask (RjArith.Api.IntegerWide.outDCarry1 (v, c)) "carry" = c.setWidth 64 := by
  constructor
  · simp [outLane, outVgpr?, RjArith.Api.IntegerWide.outDCarry1, RjArith.Api.IntegerWide.outDCarry,
      RjArith.OutOperand.exact]
  · simp [outMask, RjArith.Api.IntegerWide.outDCarry1, RjArith.Api.IntegerWide.outDCarry,
      RjArith.Output.mask]

/-- A Wave32 carry entry (`Int.carry op wc`, no CLAMP): `d` is the lane result on the EXEC lanes
(kept elsewhere), the carry mask the lane carries on the EXEC lanes. -/
def MirrorY (m : RjArith.Mirror) (op : RjArith.Int.CarryOp) (wc : Bool) : Prop :=
  ∀ (e : BitVec 64) (d a b : Nat → BitVec 32) (ci : BitVec 32), e.toNat < 2 ^ 32 →
    ∃ out, m (frame32 cfg.arithmeticFlags 0 e ([("d", lanes32 d), ("a", lanes32 a),
        ("b", lanes32 b)] ++ (if wc then [("input_carry", .ofWord ci)] else []))) = .ok out ∧
      (∀ l < 32, outLane out "d" l = if (e.setWidth 32).getLsbD l then
        (cyLane op (a l) (b l) (wc && ci.getLsbD l)).1 else d l) ∧
      outMask out "carry" = (cmpMask (e.setWidth 32) fun l =>
        (cyLane op (a l) (b l) (wc && ci.getLsbD l)).2).setWidth 64

theorem mirrorY_of {m : RjArith.Mirror} {op : RjArith.Int.CarryOp} {wc : Bool}
    (h : ∀ (e : BitVec 64) (d a b : Nat → BitVec 32) (ci : BitVec 32), e.toNat < 2 ^ 32 →
      m (frame32 cfg.arithmeticFlags 0 e ([("d", lanes32 d), ("a", lanes32 a),
        ("b", lanes32 b)] ++ (if wc then [("input_carry", .ofWord ci)] else []))) =
      .ok (RjArith.Api.IntegerWide.outDCarry1 (if e.setWidth 32 = 0#32 then (vgprOf32 d, 0) else
        (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d) fun i =>
          (cyLane op (a i) (b i) (wc && ci.getLsbD i)).1,
         RjArith.laneMask (fun i : Fin 32 => (cyLane op (a i) (b i) (wc && ci.getLsbD i)).2) &&&
           e.setWidth 32)))) :
    MirrorY m op wc := by
  intro e d a b ci he
  refine ⟨_, h e d a b ci he, ?_, ?_⟩
  · intro l hl
    rw [(outs_dcarry _ _ l).1]
    by_cases h0 : e.setWidth 32 = 0#32
    · simp [h0, vgprOf32, RjArith.Vgpr.lane, hl]
    · simp only [h0, ↓reduceIte]
      rw [lane_mapExec _ _ _ hl]
      simp [vgprOf32, RjArith.Vgpr.lane, hl]
  · rw [(outs_dcarry _ _ 0).2]
    congr 1
    by_cases h0 : e.setWidth 32 = 0#32
    · simp only [h0, ↓reduceIte]
      exact (cmpMask_zero _).symm
    · simp only [h0, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro l hl
      rw [getLsbD_cmpMask, BitVec.getLsbD_and, RjArith.getLsbD_laneMask]
      simp [hl, Bool.and_comm]

theorem mirrorY_add : MirrorY RjArith.Api.rj_arith_v_add_co_u32_w32 .add false := by
  refine mirrorY_of fun e d a b ci he => ?_
  simp only [frame32, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  frame_simp [RjArith.Api.rj_arith_v_add_co_u32_w32, flags5, readExec32 he]
  by_cases h0 : e.setWidth 32 = 0#32
  · simp [RjArith.Int.carry, h0, validate0]
    rfl
  · simp [RjArith.Int.carry, h0, validate0, cyLane, vgprOf32]
    rfl

theorem mirrorY_add_ci : MirrorY RjArith.Api.rj_arith_v_add_co_ci_u32_w32 .add true := by
  refine mirrorY_of fun e d a b ci he => ?_
  simp only [frame32, ↓reduceIte, List.cons_append, List.nil_append]
  frame_simp [RjArith.Api.rj_arith_v_add_co_ci_u32_w32, flags5, readExec32 he]
  by_cases h0 : e.setWidth 32 = 0#32
  · simp [RjArith.Int.carry, h0, validate0]
    rfl
  · simp [RjArith.Int.carry, h0, validate0, cyLane, vgprOf32]
    rfl

theorem mirrorY_sub : MirrorY RjArith.Api.rj_arith_v_sub_co_u32_w32 .sub false := by
  refine mirrorY_of fun e d a b ci he => ?_
  simp only [frame32, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  frame_simp [RjArith.Api.rj_arith_v_sub_co_u32_w32, flags5, readExec32 he]
  by_cases h0 : e.setWidth 32 = 0#32
  · simp [RjArith.Int.carry, h0, validate0]
    rfl
  · simp [RjArith.Int.carry, h0, validate0, cyLane, vgprOf32]
    rfl

theorem mirrorY_sub_ci : MirrorY RjArith.Api.rj_arith_v_sub_co_ci_u32_w32 .sub true := by
  refine mirrorY_of fun e d a b ci he => ?_
  simp only [frame32, ↓reduceIte, List.cons_append, List.nil_append]
  frame_simp [RjArith.Api.rj_arith_v_sub_co_ci_u32_w32, flags5, readExec32 he]
  by_cases h0 : e.setWidth 32 = 0#32
  · simp [RjArith.Int.carry, h0, validate0]
    rfl
  · simp [RjArith.Int.carry, h0, validate0, cyLane, vgprOf32]
    rfl

theorem mirrorY_subrev : MirrorY RjArith.Api.rj_arith_v_subrev_co_u32_w32 .subrev false := by
  refine mirrorY_of fun e d a b ci he => ?_
  simp only [frame32, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  frame_simp [RjArith.Api.rj_arith_v_subrev_co_u32_w32, flags5, readExec32 he]
  by_cases h0 : e.setWidth 32 = 0#32
  · simp [RjArith.Int.carry, h0, validate0]
    rfl
  · simp [RjArith.Int.carry, h0, validate0, cyLane, vgprOf32]
    rfl

theorem mirrorY_subrev_ci : MirrorY RjArith.Api.rj_arith_v_subrev_co_ci_u32_w32 .subrev true := by
  refine mirrorY_of fun e d a b ci he => ?_
  simp only [frame32, ↓reduceIte, List.cons_append, List.nil_append]
  frame_simp [RjArith.Api.rj_arith_v_subrev_co_ci_u32_w32, flags5, readExec32 he]
  by_cases h0 : e.setWidth 32 = 0#32
  · simp [RjArith.Int.carry, h0, validate0]
    rfl
  · simp [RjArith.Int.carry, h0, validate0, cyLane, vgprOf32]
    rfl

/-! ## Carry-in and commit -/

/-- The carry-in read `cr` writes nothing and, for a carry-in form (`wc`) on a non-empty EXEC,
reads the cell `x` as its low word. -/
def CarryInIs (cr : Rd (BitVec 64 × List Write)) (wc : Bool) (x : Cell) : Prop :=
  ∀ s : WaveState cfg, (cr.run (readLoc s)).2 = [] ∧
    (wc = true → execOf s ≠ 0 → RjIsa.lo32 (cr.run (readLoc s)).1 = s.readCell x)

theorem carryInIs_zero (ss : List Src) (dsts : List Opnd) (x : Cell) :
    CarryInIs (Vint.carryInRead cfg ss dsts .zero) false x :=
  fun _ => ⟨rfl, fun h => absurd h (by decide)⟩

theorem carryInIs_vcc (ss : List Src) (dsts : List Opnd) :
    CarryInIs (Vint.carryInRead cfg ss dsts .vcc) true .vccLo := by
  intro s
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have hv0 : cfg.vccCell false = .vccLo := rfl
  by_cases h0 : execOf s = 0
  · simp [Vint.carryInRead, Rd.run_bind, hex, h0, Rd.run_pure']
  · have h0' : ¬execOf s = 0#64 := h0
    simp [Vint.carryInRead, Rd.run_bind, hex, h0', Rd.run_pure', RjIsa.Operand.vccRawP,
      getCell_run, hv0]

theorem carryInIs_scalar (ss : List Src) (dsts : List Opnd) (sl : RjIsa.Exec.Cdna5.Vint.Slot)
    {x : Cell} (h : ScalarIs (Vint.slotSrc ss dsts sl).o x) :
    CarryInIs (Vint.carryInRead cfg ss dsts (.sgpr sl)) true x := by
  intro s
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have hw : cfg.waveSize = .w32 := rfl
  by_cases h0 : execOf s = 0
  · simp [Vint.carryInRead, Rd.run_bind, hex, h0, Rd.run_pure']
  · have h0' : ¬execOf s = 0#64 := h0
    simp [Vint.carryInRead, Rd.run_bind, hex, h0', readWaveMaskScalarP, hw, Rd.run_map, h s,
      lo32_setWidth]

theorem carry_eq_cmpResult {x : RjIsa.Exec.Cdna5.Dpp.Ctx} (hx : x.dpp16 = false) (r : BitVec 64) :
    RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.carry x r = RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult x r := by
  simp [RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.carry, RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult, hx]

/-- The VOP2 carry-out commit, `set_vcc_mask`. -/
theorem commitIs_carry_vcc (x : RjIsa.Exec.Cdna5.Dpp.Ctx) (hx : x.dpp16 = false) (o : Opnd) :
    CommitIs (fun r => Glue.Cdna5.runMaskCommit cfg o .vcc
      (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.carry x r)) .vccLo true := by
  simp only [carry_eq_cmpResult hx]
  exact commitIs_vcc x hx o

/-- The VOP3 carry-out commit to an SGPR `s0`-`s101`. -/
theorem commitIs_carry_sdst (x : RjIsa.Exec.Cdna5.Dpp.Ctx) (hx : x.dpp16 = false) {o : Opnd}
    {k : Nat} (h : sdstOf? o = some k) :
    CommitIs (fun r => Glue.Cdna5.runMaskCommit cfg o .sdst
      (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.carry x r)) (.sgpr k) false := by
  simp only [carry_eq_cmpResult hx]
  exact commitIs_sdst x hx h

/-! ## The body -/

/-- The `carry` body without modifiers: the carry-in read `cr`, then `execute_carry32`. -/
def carryBody (name : String) (m : RjArith.Mirror) (dst a b : Opnd) (wc : Bool)
    (cr : Rd (BitVec 64 × List Write)) (commit : BitVec 64 → Rd (List Write)) : Body := do
  let (ci, rs) ← liftRd cr
  Glue.Cdna5.executeCarry32 cfg name m cfg.arithmeticFlags 0 dst { o := a } { o := b } wc ci rs
    commit

section
variable {s : WaveState cfg}

theorem exec_carry (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {op : RjArith.Int.CarryOp} {wc : Bool} {dst a b : Opnd}
    {cr : Rd (BitVec 64 × List Write)} {commit : BitVec 64 → Rd (List Write)} {xc x : Cell}
    {hi : Bool} {r : Nat} {va vb : Nat → BitVec 32} (hd : vgprOf? dst = some r)
    (ha : LaneSrc s a va) (hbs : LaneSrc s b vb) (hci : CarryInIs cr wc xc)
    (hc : CommitIs commit x hi) (hm : MirrorY m op wc) :
    (ExceptT.run (carryBody name m dst a b wc cr commit)).run (readLoc s) =
      .ok { writes :=
        vWrites r (execOf s) (fun l => (cyLane op (va l) (vb l)
          (wc && (s.readCell xc).getLsbD l)).1) (List.range 32) ++
        wMask x hi (cmpMask ((execOf s).setWidth 32) fun l => (cyLane op (va l) (vb l)
          (wc && (s.readCell xc).getLsbD l)).2) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  obtain ⟨hr0, hr1⟩ := hci s
  generalize hcr : cr.run (readLoc s) = cv at hr0 hr1
  obtain ⟨ci, rs⟩ := cv
  simp only at hr0 hr1
  subst hr0
  obtain ⟨hw1, hw2⟩ := srcInput_lane ha (execOf s)
  obtain ⟨hv1, hv2⟩ := srcInput_lane hbs (execOf s)
  generalize hva : (srcInput32P cfg { o := a } (execOf s)).run (readLoc s) = va' at hw1 hw2
  generalize hvb : (srcInput32P cfg { o := b } (execOf s)).run (readLoc s) = vb' at hv1 hv2
  obtain ⟨va', wa⟩ := va'
  obtain ⟨vb', wb⟩ := vb'
  simp only at hw1 hw2 hv1 hv2
  subst hw1 hv1
  have hcy : ∀ l < 32, (execOf s).getLsbD l = true →
      cyLane op (va' l) (vb' l) (wc && (RjIsa.lo32 ci).getLsbD l) =
        cyLane op (va l) (vb l) (wc && (s.readCell xc).getLsbD l) := by
    intro l hl he
    rw [hw2 l hl he, hv2 l hl he]
    cases wc
    · rfl
    · have hne : execOf s ≠ 0 := fun h => by rw [h] at he; simp at he
      rw [hr1 rfl hne]
  obtain ⟨out, hout, hdl, hcar⟩ := hm (execOf s) zeroLanes va' vb' (RjIsa.lo32 ci) (execOf_lt s)
  have hout' : m (frame32 cfg.arithmeticFlags 0 (execOf s) (("d", lanes32 zeroLanes) ::
      ([("a", lanes32 va'), ("b", lanes32 vb')] ++
        (if wc = true then [("input_carry", RjArith.Operand.ofWord (RjIsa.lo32 ci))] else [])))) =
      .ok out := hout
  have hvw : vWrites r (execOf s) (outLane out "d") (List.range 32) =
      vWrites r (execOf s) (fun l => (cyLane op (va l) (vb l)
        (wc && (s.readCell xc).getLsbD l)).1) (List.range 32) := by
    apply vWrites_congr
    intro l hl he
    have hl' : l < 32 := List.mem_range.mp hl
    rw [hdl l hl', setWidth_getLsbD hl', he]
    simp only [↓reduceIte]
    rw [hcy l hl' he]
  have hws : ∀ D : Bool, (if D = true then writeLanes32P cfg dst (execOf s) (outLane out "d")
      else Glue.Cdna5.writeLanesBytesP cfg dst (execOf s) (outLane out "d") 15).run (readLoc s) =
        vWrites r (execOf s) (fun l => (cyLane op (va l) (vb l)
          (wc && (s.readCell xc).getLsbD l)).1) (List.range 32) := by
    intro D
    cases D
    · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vgpr hb hd, hwm]
      exact hvw
    · simp only [↓reduceIte, writeLanes32P_vgpr hb hd, hwm]
      exact hvw
  have hmask : (cmpMask ((execOf s).setWidth 32) fun l =>
      (cyLane op (va' l) (vb' l) (wc && (RjIsa.lo32 ci).getLsbD l)).2) =
        cmpMask ((execOf s).setWidth 32) fun l =>
          (cyLane op (va l) (vb l) (wc && (s.readCell xc).getLsbD l)).2 := by
    apply cmpMask_congr
    intro l hl he
    rw [setWidth_getLsbD hl] at he
    rw [hcy l hl he]
  unfold carryBody Glue.Cdna5.executeCarry32 Glue.Cdna5.vector32ResultP
  simp only [run_bindX, run_liftRd, hcr, hex, RjIsa.Operand.vgprWriteMaskP_run_state, hwm, hva,
    hvb, List.nil_append, failed_nil, Bool.not_false, Rd.run_pure', bm15, Option.getD_some,
    Bool.false_eq_true, ↓reduceIte]
  rw [callMirror_ok hout']
  simp only [run_bindX, run_liftRd, hws, failed_vWrites, Bool.false_eq_true, ↓reduceIte, hcar,
    hmask, run_pureX]
  rw [hc]

end

/-! ## The family -/

/-- A carry op `op` of sources `a`, `b` (carry-in cell `xc` when `wc`) into VGPR `r`, the
carry-out mask committed to cell `x` (and VCC_HI, `hi`). -/
def wCarry (r : Nat) (x : Cell) (hi : Bool) (op : RjArith.Int.CarryOp) (a b : SrcK) (wc : Bool)
    (xc : Cell) (s : WaveState cfg) : List Write :=
  vWrites r (execOf s) (fun l => (cyLane op (srcV s a l) (srcV s b l)
    (wc && (s.readCell xc).getLsbD l)).1) (List.range 32) ++
  wMask x hi (cmpMask ((execOf s).setWidth 32) fun l => (cyLane op (srcV s a l) (srcV s b l)
    (wc && (s.readCell xc).getLsbD l)).2)

theorem plainW_append_iff (ws ws' : List Write) :
    PlainW (ws ++ ws') ↔ PlainW ws ∧ PlainW ws' :=
  ⟨fun h => ⟨fun w hw => h w (List.mem_append_left _ hw),
    fun w hw => h w (List.mem_append_right _ hw)⟩, fun ⟨h, h'⟩ => plainW_append h h'⟩

theorem plain_wMask {x : Cell} (hx : okWrite (.word x 0) = true) (hi : Bool) (v : BitVec 32) :
    PlainW (wMask x hi v) := by
  unfold wMask
  apply plainW_cons ((okWrite_word x _ 0).trans hx)
  cases hi
  · exact plainW_nil
  · exact plainW_cons (by decide) plainW_nil

theorem plain_wCarry {r : Nat} (hr : r < 1024) {x : Cell} (hx : okWrite (.word x 0) = true)
    (hi : Bool) (op : RjArith.Int.CarryOp) (a b : SrcK) (wc : Bool) (xc : Cell)
    (s : WaveState cfg) : PlainW (wCarry r x hi op a b wc xc s) :=
  plainW_append (plainW_vWrites_range hr _ _) (plain_wMask hx hi _)

/-- A 32-bit carry op without modifiers (VOP2 or VOP3). -/
theorem instOk_carry {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {op : RjArith.Int.CarryOp} {wc : Bool} {dst a c : Opnd}
    {cr : Rd (BitVec 64 × List Write)} {commit : BitVec 64 → Rd (List Write)} {r : Nat}
    {ka kc : SrcK} {xc x : Cell} {hi : Bool}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorY m op wc)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = carryBody name m dst a c wc cr commit)
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) (hc : SrcIs c kc) (hci : CarryInIs cr wc xc)
    (hcm : CommitIs commit x hi) (hx : okWrite (.word x 0) = true) :
    InstOk b code k n (wCarry r x hi op ka kc wc xc) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_carry hr.bank hr.wmEq hdst (laneSrc_srcIs hr.bank ha) (laneSrc_srcIs hr.bank hc)
        hci hcm hm))
    (plain_wCarry (vgprOf?_lt hdst) hx hi op ka kc wc xc)

/-! ## Closer facts -/

theorem cyLane_add_comm (a b : BitVec 32) (ci : Bool) :
    cyLane .add a b ci = cyLane .add b a ci := by
  unfold cyLane RjArith.Int.carryLane
  simp only
  rw [BitVec.add_comm (a.setWidth 64) (b.setWidth 64)]

theorem cyLane_subrev (a b : BitVec 32) (ci : Bool) :
    cyLane .subrev a b ci = cyLane .sub b a ci :=
  rfl

end RjIsa.Logic.Cdna5.Auto
