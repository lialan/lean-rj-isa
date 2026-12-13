-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Step

/-!
# Automated region proofs on gfx1250: VALU operands and the lane-wise VINT bodies

Operand facts that hold for any decoded operand passing a decidable check (`vgprOf?`,
`sgprOf?`), and the bodies of `execute_unary32` (`exec_unary`) and `execute_binary32`
(`exec_binary`) on a `Ready` wave, for any entry that is lane-wise on the EXEC lanes
(`MirrorU`, `MirrorB`): the writes are the entry's lane function on the EXEC lanes of the
destination VGPR. The instance lemmas of `RjIsa.Logic.Examples.Cdna5` (`exec_mov`,
`writeLanesAux_vD0`, `readLane_sS0`) are the special cases `v_mov_b32_e32 v0, s0`.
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
open RjIsa.Operand (Rd Write failed execMaskP readLoc resolveSrcScalarP ownsVgpr)

/-! ## Operands -/

/-- The register of a plain 32-bit VGPR operand (read and written whole, not packed, inside the
block), or none. -/
def vgprOf? (o : Opnd) : Option Nat :=
  if o.readsValue && o.writable && !o.preserveBytes && packedSrc o == none &&
      packedDst o == none then
    match staticVgprOffset o.type o.ev with
    | some r => if ownsVgpr cfg r 1 then some r else none
    | none => none
  else none

/-- The SGPR of a plain 32-bit scalar source (`s0`-`s101`), or none. -/
def sgprOf? (o : Opnd) : Option Nat :=
  if o.readsValue && packedSrc o == none && packedDst o == none &&
      staticVgprOffset o.type o.ev == none && !o.type.isImmediate && o.size != 16 &&
      o.lit64 == none && o.ev ≤ 101 then some o.ev
  else none

/-- The SGPR of a plain 32-bit scalar operand of a non-VGPR type (a scalar-only source), or
none. -/
def ssrcOf? (o : Opnd) : Option Nat :=
  if o.type.isVgprType then none else sgprOf? o

theorem vgprOf?_spec {o : Opnd} {r : Nat} (h : vgprOf? o = some r) :
    o.readsValue = true ∧ o.writable = true ∧ o.preserveBytes = false ∧ packedSrc o = none ∧
      packedDst o = none ∧ staticVgprOffset o.type o.ev = some r ∧ ownsVgpr cfg r 1 = true := by
  unfold vgprOf? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    split at h
    · rename_i r' hs
      split at h
      · rename_i ho
        cases h
        exact ⟨h1, h2, h3, h4, h5, hs, ho⟩
      · cases h
    · cases h
  · cases h

theorem vgprOf?_lt {o : Opnd} {r : Nat} (h : vgprOf? o = some r) : r < 1024 := by
  have ho := (vgprOf?_spec h).2.2.2.2.2.2
  have hb : (cfg).vgprBlock = 1024 := rfl
  simp [ownsVgpr, RegAllocation.contains] at ho
  omega

theorem sgprOf?_spec {o : Opnd} {k : Nat} (h : sgprOf? o = some k) :
    o.readsValue = true ∧ packedSrc o = none ∧ packedDst o = none ∧
      staticVgprOffset o.type o.ev = none ∧ o.type.isImmediate = false ∧ (o.size == 16) = false ∧
      o.lit64 = none ∧ o.ev = k ∧ k ≤ 101 := by
  unfold sgprOf? at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h9⟩, h8⟩ := hc
    exact ⟨h1, h2, h3, h4, h5, by simpa using h6, h9, rfl, h8⟩
  · cases h

section
variable {s : WaveState cfg}

/-- The lanes a source reads on `s`. -/
def LaneSrc (s : WaveState cfg) (o : Opnd) (v : Nat → BitVec 32) : Prop :=
  ∀ l, (readLane32P cfg o l).run (readLoc s) = (v l, [])

theorem laneSrc_vgpr (hb : s.vgprMsbMode = 0) {o : Opnd} {r : Nat} (h : vgprOf? o = some r) :
    LaneSrc s o fun l => s.readCell (.vgpr r l) := by
  obtain ⟨hr, -, -, hp, hpd, hoff, hin⟩ := vgprOf?_spec h
  intro l
  have h' := readLane32P_banked (o := o) rfl s l hr hp hpd hoff (by rw [msb0 hb]; simpa using hin)
  rw [msb0 hb] at h'
  simpa using h'

theorem laneSrc_sgpr {o : Opnd} {k : Nat} (h : sgprOf? o = some k) :
    LaneSrc s o fun _ => s.readCell (.sgpr k) := by
  obtain ⟨hr, hp, hpd, hst, hi, hsz, -, hev, hk⟩ := sgprOf?_spec h
  intro l
  have e : (readLane32P cfg o l).run (readLoc s) =
      (resolveSrcScalarP cfg o.ev m0Ev).run (readLoc s) := by
    simp [readLane32P, simdVgprBaseP, resolvedVgprOffsetExecP, hr, hp, resolvedVgprOffsetP, hst,
      readLaneExecP, hi, hsz, hpd]
  rw [e, hev]
  exact sgpr_scalar s hk

/-- A source whose scalar read is the state-independent `v` (an inline constant). -/
theorem laneSrc_const {o : Opnd} {v : BitVec 32}
    (h : ∀ l (g : RjIsa.Operand.Loc → BitVec 64), (readLane32P cfg o l).run g = (v, [])) :
    LaneSrc s o fun _ => v :=
  fun l => h l _

theorem srcScalar_sgpr {o : Opnd} {k : Nat} (h' : ssrcOf? o = some k) :
    (srcScalar32P cfg { o }).run (readLoc s) = (s.readCell (.sgpr k), []) := by
  unfold ssrcOf? at h'
  split at h'
  · cases h'
  rename_i hv
  simp only [Bool.not_eq_true] at hv
  have h := h'
  obtain ⟨hr, -, -, -, hi, -, hl, hev, hk⟩ := sgprOf?_spec h
  have e := sgpr_scalar s hk
  rw [← hev] at e ⊢
  simp [srcScalar32P, readScalar32P, Opnd.isVgpr, hv, readScalarExecP, hi, hr, hl]
  exact e

theorem writeLane_vgpr (hb : s.vgprMsbMode = 0) {o : Opnd} {r : Nat} (h : vgprOf? o = some r)
    (l : Nat) (v : BitVec 32) :
    (writeLane32P cfg o l v).run (readLoc s) =
      if s.vgprWriteMaskView.getLsbD l then [.word (.vgpr r l) v] else [] := by
  obtain ⟨hr, hw, hbm, hp, hpd, hoff, hin⟩ := vgprOf?_spec h
  have h' := writeLane32P_banked (o := o) rfl s l v hr hw hbm hp hpd hoff
  rw [msb0 hb] at h'
  rw [h']
  simp [hin]

theorem writeLanesAux_vgpr (hb : s.vgprMsbMode = 0) {o : Opnd} {r : Nat} (h : vgprOf? o = some r)
    (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    ∀ ls : List Nat, (writeLanesAux cfg o lanes vals ls).run (readLoc s) =
      vWrites r (lanes &&& s.vgprWriteMaskView) vals ls
  | [] => rfl
  | l :: ls => by
    have ih := writeLanesAux_vgpr hb h lanes vals ls
    by_cases hl : lanes.getLsbD l = true
    · simp [writeLanesAux, hl, ih, writeLane_vgpr hb h, vWrites, BitVec.getLsbD_and]
      done
    · simp [writeLanesAux, hl, ih, vWrites, BitVec.getLsbD_and]
      done

theorem writeLanes32P_vgpr (hb : s.vgprMsbMode = 0) {o : Opnd} {r : Nat} (h : vgprOf? o = some r)
    (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    (writeLanes32P cfg o lanes vals).run (readLoc s) =
      vWrites r (lanes &&& s.vgprWriteMaskView) vals (List.range 32) :=
  writeLanesAux_vgpr hb h lanes vals _

theorem writeLanesBytesP_vgpr (hb : s.vgprMsbMode = 0) {o : Opnd} {r : Nat}
    (h : vgprOf? o = some r) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    (Glue.Cdna5.writeLanesBytesP cfg o lanes vals 15).run (readLoc s) =
      vWrites r (lanes &&& s.vgprWriteMaskView) vals (List.range 32) := by
  simp only [Glue.Cdna5.writeLanesBytesP, show ((15 : BitVec 4) == 0xF) = true from rfl,
    Bool.true_or, ↓reduceIte]
  exact writeLanes32P_vgpr hb h lanes vals

end

/-! ## Lane-wise entries -/

/-- A unary Wave32 entry that writes `F a` on the EXEC lanes and keeps `d` elsewhere. -/
def MirrorU (m : RjArith.Mirror) (F : BitVec 32 → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (d a : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    m (frame32 (cfg).arithmeticFlags 0 e [("d", lanes32 d), ("a", lanes32 a)]) =
      .ok (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d)
        fun i => F ((vgprOf32 a)[i])))

theorem mirrorU_mov : MirrorU RjArith.Api.rj_arith_v_mov_b32_w32 id :=
  fun e d a he hne => mov_mirror e d a he hne

theorem getElem_vgprOf32 (f : Nat → BitVec 32) (i : Fin 32) : (vgprOf32 f)[i] = f i.val := by
  simp [vgprOf32]

section
variable {s : WaveState cfg}

theorem srcInput_lane {o : Opnd} {v : Nat → BitVec 32} (h : LaneSrc s o v) (m : BitVec 64) :
    ((srcInput32P cfg { o } m).run (readLoc s)).2 = [] ∧
      ∀ k < 32, m.getLsbD k = true → ((srcInput32P cfg { o } m).run (readLoc s)).1 k = v k :=
  srcInput_of o (readLoc s) v h m

/-- `execute_unary32` of a lane-wise entry: `F` of the source on the EXEC lanes of the
destination. -/
theorem exec_unary (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32} {dst a : Opnd} {r : Nat}
    {va : Nat → BitVec 32} (hd : vgprOf? dst = some r) (ha : LaneSrc s a va) (hm : MirrorU m F) :
    (ExceptT.run (Glue.Cdna5.executeUnary32 cfg name m (cfg).arithmeticFlags 0 dst { o := a } 0xF
      0xF)).run (readLoc s) =
        .ok { writes := vWrites r (execOf s) (fun l => F (va l)) (List.range 32) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · have hz : vWrites r (execOf s) (fun l => F (va l)) (List.range 32) = [] :=
      vWrites_zero _ _ _ _ fun l => by rw [h0]; simp
    rw [hz]
    unfold Glue.Cdna5.executeUnary32
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨hw1, hw2⟩ := srcInput_lane ha (execOf s)
    generalize hva : (srcInput32P cfg { o := a } (execOf s)).run (readLoc s) = va' at hw1 hw2
    obtain ⟨va', wa⟩ := va'
    simp only at hw1 hw2
    subst hw1
    generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
    have hx : (if D then execOf s &&& s.vgprWriteMaskView else execOf s) = execOf s := by
      cases D <;> simp [hwm]
    have hm' := hm (execOf s) zeroLanes va' (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    unfold Glue.Cdna5.executeUnary32 Glue.Cdna5.vector32ResultP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, srcInput32BytesP_F,
      hva, failed_nil, hD, RjIsa.Operand.vgprWriteMaskP_run_state, hx, Bool.not_false,
      Rd.run_pure', run_pureX, bm15, Bool.true_and, Bool.true_or, Option.getD_none]
    rw [callMirror_ok hm']
    have hv : vWrites r (execOf s &&& s.vgprWriteMaskView)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => F ((vgprOf32 va')[i]))) "d") (List.range 32) =
        vWrites r (execOf s) (fun l => F (va l)) (List.range 32) := by
      rw [hwm]
      apply vWrites_congr
      intro l hl he
      have hl' : l < 32 := List.mem_range.mp hl
      rw [Examples.Cdna5.outLane_out1, lane_mapExec _ _ _ hl', setWidth_getLsbD hl', he,
        ← hw2 l hl' he]
      simp [vgprOf32]
    have hws : (if D = true then writeLanes32P cfg dst (execOf s)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => F ((vgprOf32 va')[i]))) "d")
      else Glue.Cdna5.writeLanesBytesP cfg dst (execOf s)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => F ((vgprOf32 va')[i]))) "d") 15).run (readLoc s) =
        vWrites r (execOf s) (fun l => F (va l)) (List.range 32) := by
      cases D
      · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vgpr hb hd]
        exact hv
      · simp only [↓reduceIte, writeLanes32P_vgpr hb hd]
        exact hv
    simp only [run_bindX, run_liftRd, run_pureX, hws, List.nil_append]

end


/-! ## Binary lane-wise entries -/

/-- A binary Wave32 entry whose `d` is `F a b` on the EXEC lanes and `d` elsewhere. -/
def MirrorB (m : RjArith.Mirror) (F : BitVec 32 → BitVec 32 → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (d a b : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (frame32 (cfg).arithmeticFlags 0 e [("d", lanes32 d), ("a", lanes32 a),
      ("b", lanes32 b)]) = .ok out ∧
      ∀ l < 32, outLane out "d" l = if (e.setWidth 32).getLsbD l then F (a l) (b l) else d l

theorem outLane_vgprOut (v : RjArith.Vgpr 32) (l : Nat) :
    outLane (RjArith.MirrorOut.vgpr "d" .int v) "d" l = v.lane l := by
  simp [outLane, outVgpr?, RjArith.MirrorOut.vgpr, RjArith.MirrorOut.single,
    RjArith.Output.vgpr, RjArith.OutOperand.exact]

/-- An entry whose result is the integer VGPR `d` of `mapExec` with `F`. -/
theorem mirrorB_of {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32 → BitVec 32}
    (h : ∀ (e : BitVec 64) (d a b : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
      m (frame32 (cfg).arithmeticFlags 0 e [("d", lanes32 d), ("a", lanes32 a),
        ("b", lanes32 b)]) =
        .ok (RjArith.MirrorOut.vgpr "d" .int (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d)
          fun i => F ((vgprOf32 a)[i]) ((vgprOf32 b)[i])))) :
    MirrorB m F := by
  intro e d a b he hne
  refine ⟨_, h e d a b he hne, fun l hl => ?_⟩
  rw [outLane_vgprOut, lane_mapExec _ _ _ hl]
  simp [vgprOf32, RjArith.Vgpr.lane, hl]

theorem validate0 : RjArith.validate 131072#64 0#64 0#64 = .ok () := rfl

theorem mirrorB_and : MirrorB RjArith.Api.rj_arith_v_and_b32_w32 (· &&& ·) := by
  refine mirrorB_of fun e d a b he hne => ?_
  simp only [frame32]
  frame_simp [RjArith.Api.rj_arith_v_and_b32_w32, flags5, readExec32 he]
  unfold RjArith.Int.boolean RjArith.Dpp.dispatch
  simp [hne, RjArith.Int.BooleanOp.apply, RjArith.Int.BooleanOp.readsB, validate0]
  rfl

theorem mirrorB_or : MirrorB RjArith.Api.rj_arith_v_or_b32_w32 (· ||| ·) := by
  refine mirrorB_of fun e d a b he hne => ?_
  simp only [frame32]
  frame_simp [RjArith.Api.rj_arith_v_or_b32_w32, flags5, readExec32 he]
  unfold RjArith.Int.boolean RjArith.Dpp.dispatch
  simp [hne, RjArith.Int.BooleanOp.apply, RjArith.Int.BooleanOp.readsB, validate0]
  rfl

theorem mirrorB_xor : MirrorB RjArith.Api.rj_arith_v_xor_b32_w32 (· ^^^ ·) := by
  refine mirrorB_of fun e d a b he hne => ?_
  simp only [frame32]
  frame_simp [RjArith.Api.rj_arith_v_xor_b32_w32, flags5, readExec32 he]
  unfold RjArith.Int.boolean RjArith.Dpp.dispatch
  simp [hne, RjArith.Int.BooleanOp.apply, RjArith.Int.BooleanOp.readsB, validate0]
  rfl

/-- `V_ADD_NC_U32`'s lane function (the entry's own form). -/
def addNc (x y : BitVec 32) : BitVec 32 :=
  BitVec.setWidth 32 (RjArith.Int.Add.value false x + RjArith.Int.Add.value false y)

theorem mirrorB_add : MirrorB RjArith.Api.rj_arith_v_add_nc_u32_w32 addNc := by
  refine mirrorB_of fun e d a b he hne => ?_
  simp only [frame32]
  frame_simp [RjArith.Api.rj_arith_v_add_nc_u32_w32, RjArith.Api.IntegerArith.vop2,
    RjArith.Api.IntegerArith.prologue, flags5, readExec32 he]
  unfold RjArith.Int.Add.binary RjArith.Int.Add.arithmetic RjArith.Dpp.dispatch
  simp [hne, RjArith.Int.Add.lane, validate0]
  rfl

section
variable {s : WaveState cfg}

/-- `execute_binary32` of a lane-wise entry: `F` of the sources on the EXEC lanes of the
destination. -/
theorem exec_binary (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32 → BitVec 32}
    {dst a b : Opnd} {r : Nat} {va vb : Nat → BitVec 32} (hd : vgprOf? dst = some r)
    (ha : LaneSrc s a va) (hbs : LaneSrc s b vb) (hm : MirrorB m F) :
    (ExceptT.run (Glue.Cdna5.executeBinary32 cfg name m (cfg).arithmeticFlags 0 dst { o := a }
      { o := b } 0xF 0xF false)).run (readLoc s) =
        .ok { writes := vWrites r (execOf s) (fun l => F (va l) (vb l)) (List.range 32) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · have hz : vWrites r (execOf s) (fun l => F (va l) (vb l)) (List.range 32) = [] :=
      vWrites_zero _ _ _ _ fun l => by rw [h0]; simp
    rw [hz]
    unfold Glue.Cdna5.executeBinary32
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨hw1, hw2⟩ := srcInput_lane ha (execOf s)
    obtain ⟨hv1, hv2⟩ := srcInput_lane hbs (execOf s)
    generalize hva : (srcInput32P cfg { o := a } (execOf s)).run (readLoc s) = va' at hw1 hw2
    generalize hvb : (srcInput32P cfg { o := b } (execOf s)).run (readLoc s) = vb' at hv1 hv2
    obtain ⟨va', wa⟩ := va'
    obtain ⟨vb', wb⟩ := vb'
    simp only at hw1 hw2 hv1 hv2
    subst hw1 hv1
    generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
    have hx : (if D then execOf s &&& s.vgprWriteMaskView else execOf s) = execOf s := by
      cases D <;> simp [hwm]
    obtain ⟨out, hout, hlane⟩ := hm (execOf s) zeroLanes va' vb' (execOf_lt s)
      (setWidth_ne (execOf_lt s) h0)
    unfold Glue.Cdna5.executeBinary32 Glue.Cdna5.vector32ResultP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte,
      srcInput32BytesP_F, hva, hvb, List.append_nil, failed_nil, hD,
      RjIsa.Operand.vgprWriteMaskP_run_state, hx, Bool.not_false, Rd.run_pure', run_pureX, bm15,
      Bool.true_and, Option.getD_none, Bool.or_false]
    rw [callMirror_ok hout]
    have hv : vWrites r (execOf s &&& s.vgprWriteMaskView) (outLane out "d") (List.range 32) =
        vWrites r (execOf s) (fun l => F (va l) (vb l)) (List.range 32) := by
      rw [hwm]
      apply vWrites_congr
      intro l hl he
      have hl' : l < 32 := List.mem_range.mp hl
      rw [hlane l hl', setWidth_getLsbD hl', he, ← hw2 l hl' he, ← hv2 l hl' he]
      rfl
    have hws : (if D = true then writeLanes32P cfg dst (execOf s) (outLane out "d")
        else Glue.Cdna5.writeLanesBytesP cfg dst (execOf s) (outLane out "d") 15).run
          (readLoc s) = vWrites r (execOf s) (fun l => F (va l) (vb l)) (List.range 32) := by
      cases D
      · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vgpr hb hd]
        exact hv
      · simp only [↓reduceIte, writeLanes32P_vgpr hb hd]
        exact hv
    simp only [run_bindX, run_liftRd, run_pureX, hws, List.nil_append]

end

end RjIsa.Logic.Cdna5.Auto
