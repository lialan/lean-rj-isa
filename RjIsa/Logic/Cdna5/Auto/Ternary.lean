-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Family

/-!
# Automated region proofs on gfx1250: three-source and lane-indexed VINT bodies

Two more lane-wise shapes of the VINT descriptors, as `exec_unary`/`exec_binary` do for one and
two sources (`RjIsa.Logic.Cdna5.Auto.Vint`):

* `MirrorT m mv F`: a three-source Wave32 entry whose `d` is `F a b c` on the EXEC lanes under the
  modifier word `mv` (zero for every entry but `V_BITOP3_B32`, whose truth table is that word);
  `exec_ternary` is `execute_ternary32` of such an entry on a `Ready` wave, and `instOk_ternary`
  the issue of an instruction whose body is that helper (`wTernary`);
* `MirrorBL m F`: a two-source entry whose lane function also takes the lane index
  (`V_MBCNT_LO/HI_U32_B32`); `exec_binaryL`, `wBinaryL` and `instOk_binaryL`.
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
open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP readLoc)

/-! ## Three sources -/

/-- A three-source Wave32 entry under the modifier word `mv` whose `d` is `F a b c` on the EXEC
lanes and `d` elsewhere. -/
def MirrorT (m : RjArith.Mirror) (mv : BitVec 64)
    (F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (d a b c : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (frame32 (cfg).arithmeticFlags mv e [("d", lanes32 d), ("a", lanes32 a),
      ("b", lanes32 b), ("c", lanes32 c)]) = .ok out ∧
      ∀ l < 32, outLane out "d" l = if (e.setWidth 32).getLsbD l then F (a l) (b l) (c l) else d l

/-- An entry whose result is the integer VGPR `d` of `mapExec` with `F`. -/
theorem mirrorT_of {m : RjArith.Mirror} {mv : BitVec 64}
    {F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (h : ∀ (e : BitVec 64) (d a b c : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
      m (frame32 (cfg).arithmeticFlags mv e [("d", lanes32 d), ("a", lanes32 a),
        ("b", lanes32 b), ("c", lanes32 c)]) =
        .ok (RjArith.MirrorOut.vgpr "d" .int (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d)
          fun i => F ((vgprOf32 a)[i]) ((vgprOf32 b)[i]) ((vgprOf32 c)[i])))) :
    MirrorT m mv F := by
  intro e d a b c he hne
  refine ⟨_, h e d a b c he hne, fun l hl => ?_⟩
  rw [outLane_vgprOut, lane_mapExec _ _ _ hl]
  simp [vgprOf32, RjArith.Vgpr.lane, hl]

section
variable {s : WaveState cfg}

/-- `execute_ternary32` of a lane-wise entry: `F` of the sources on the EXEC lanes of the
destination. -/
theorem exec_ternary (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s) {name : String} {m : RjArith.Mirror}
    {mv : BitVec 64} {F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32} {dst a b c : Opnd}
    {r : Nat} {va vb vc : Nat → BitVec 32} (hd : vgprOf? dst = some r) (ha : LaneSrc s a va)
    (hbs : LaneSrc s b vb) (hcs : LaneSrc s c vc) (hm : MirrorT m mv F) :
    (ExceptT.run (Glue.Cdna5.executeTernary32 cfg name m (cfg).arithmeticFlags mv dst { o := a }
      { o := b } { o := c } 0xF 0xF)).run (readLoc s) =
        .ok { writes :=
          vWrites r (execOf s) (fun l => F (va l) (vb l) (vc l)) (List.range 32) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · have hz : vWrites r (execOf s) (fun l => F (va l) (vb l) (vc l)) (List.range 32) = [] :=
      vWrites_zero _ _ _ _ fun l => by rw [h0]; simp
    rw [hz]
    unfold Glue.Cdna5.executeTernary32
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨hw1, hw2⟩ := srcInput_lane ha (execOf s)
    obtain ⟨hv1, hv2⟩ := srcInput_lane hbs (execOf s)
    obtain ⟨hu1, hu2⟩ := srcInput_lane hcs (execOf s)
    generalize hva : (srcInput32P cfg { o := a } (execOf s)).run (readLoc s) = va' at hw1 hw2
    generalize hvb : (srcInput32P cfg { o := b } (execOf s)).run (readLoc s) = vb' at hv1 hv2
    generalize hvc : (srcInput32P cfg { o := c } (execOf s)).run (readLoc s) = vc' at hu1 hu2
    obtain ⟨va', wa⟩ := va'
    obtain ⟨vb', wb⟩ := vb'
    obtain ⟨vc', wc⟩ := vc'
    simp only at hw1 hw2 hv1 hv2 hu1 hu2
    subst hw1 hv1 hu1
    generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
    obtain ⟨out, hout, hlane⟩ := hm (execOf s) zeroLanes va' vb' vc' (execOf_lt s)
      (setWidth_ne (execOf_lt s) h0)
    unfold Glue.Cdna5.executeTernary32 Glue.Cdna5.vector32ResultP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte,
      srcInput32BytesP_F, hva, hvb, hvc, List.append_nil, failed_nil, hD,
      RjIsa.Operand.vgprWriteMaskP_run_state, hwm, ite_self, Bool.not_false, Rd.run_pure',
      run_pureX, bm15, Bool.true_and, Option.getD_none, Bool.or_false]
    rw [callMirror_ok hout]
    have hv : vWrites r (execOf s &&& s.vgprWriteMaskView) (outLane out "d") (List.range 32) =
        vWrites r (execOf s) (fun l => F (va l) (vb l) (vc l)) (List.range 32) := by
      rw [hwm]
      apply vWrites_congr
      intro l hl he
      have hl' : l < 32 := List.mem_range.mp hl
      rw [hlane l hl', setWidth_getLsbD hl', he, ← hw2 l hl' he, ← hv2 l hl' he, ← hu2 l hl' he]
      rfl
    have hws : (if D = true then writeLanes32P cfg dst (execOf s) (outLane out "d")
        else Glue.Cdna5.writeLanesBytesP cfg dst (execOf s) (outLane out "d") 15).run
          (readLoc s) = vWrites r (execOf s) (fun l => F (va l) (vb l) (vc l)) (List.range 32) := by
      cases D
      · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vgpr hb hd]
        exact hv
      · simp only [↓reduceIte, writeLanes32P_vgpr hb hd]
        exact hv
    simp only [run_bindX, run_liftRd, run_pureX, hws, List.nil_append]

end

/-! ## Two sources and the lane index -/

/-- A two-source Wave32 entry whose `d` is `F l a b` on EXEC lane `l` and `d` elsewhere. -/
def MirrorBL (m : RjArith.Mirror) (F : Nat → BitVec 32 → BitVec 32 → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (d a b : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (frame32 (cfg).arithmeticFlags 0 e [("d", lanes32 d), ("a", lanes32 a),
      ("b", lanes32 b)]) = .ok out ∧
      ∀ l < 32, outLane out "d" l = if (e.setWidth 32).getLsbD l then F l (a l) (b l) else d l

/-- An entry whose result is the integer VGPR `d` of `mapExec` with `F` at the lane index. -/
theorem mirrorBL_of {m : RjArith.Mirror} {F : Nat → BitVec 32 → BitVec 32 → BitVec 32}
    (h : ∀ (e : BitVec 64) (d a b : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
      m (frame32 (cfg).arithmeticFlags 0 e [("d", lanes32 d), ("a", lanes32 a),
        ("b", lanes32 b)]) =
        .ok (RjArith.MirrorOut.vgpr "d" .int (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d)
          fun i => F i.val ((vgprOf32 a)[i]) ((vgprOf32 b)[i])))) :
    MirrorBL m F := by
  intro e d a b he hne
  refine ⟨_, h e d a b he hne, fun l hl => ?_⟩
  rw [outLane_vgprOut, lane_mapExec _ _ _ hl]
  simp [vgprOf32, RjArith.Vgpr.lane, hl]

section
variable {s : WaveState cfg}

/-- `execute_binary32` of a lane-indexed entry: `F l` of the sources on EXEC lane `l` of the
destination. -/
theorem exec_binaryL (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s) {name : String} {m : RjArith.Mirror}
    {F : Nat → BitVec 32 → BitVec 32 → BitVec 32} {dst a b : Opnd} {r : Nat}
    {va vb : Nat → BitVec 32} (hd : vgprOf? dst = some r) (ha : LaneSrc s a va)
    (hbs : LaneSrc s b vb) (hm : MirrorBL m F) :
    (ExceptT.run (Glue.Cdna5.executeBinary32 cfg name m (cfg).arithmeticFlags 0 dst { o := a }
      { o := b } 0xF 0xF false)).run (readLoc s) =
        .ok { writes := vWrites r (execOf s) (fun l => F l (va l) (vb l)) (List.range 32) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · have hz : vWrites r (execOf s) (fun l => F l (va l) (vb l)) (List.range 32) = [] :=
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
        vWrites r (execOf s) (fun l => F l (va l) (vb l)) (List.range 32) := by
      rw [hwm]
      apply vWrites_congr
      intro l hl he
      have hl' : l < 32 := List.mem_range.mp hl
      rw [hlane l hl', setWidth_getLsbD hl', he, ← hw2 l hl' he, ← hv2 l hl' he]
      rfl
    have hws : (if D = true then writeLanes32P cfg dst (execOf s) (outLane out "d")
        else Glue.Cdna5.writeLanesBytesP cfg dst (execOf s) (outLane out "d") 15).run
          (readLoc s) = vWrites r (execOf s) (fun l => F l (va l) (vb l)) (List.range 32) := by
      cases D
      · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vgpr hb hd]
        exact hv
      · simp only [↓reduceIte, writeLanes32P_vgpr hb hd]
        exact hv
    simp only [run_bindX, run_liftRd, run_pureX, hws, List.nil_append]

end

/-! ## The families -/

/-- `execute_ternary32` of the lane function `F` of sources `a`, `b`, `c` into VGPR `r`: the
EXEC lanes. -/
def wTernary (r : Nat) (F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (a b c : SrcK)
    (s : WaveState cfg) : List Write :=
  vWrites r (execOf s) (fun l => F (srcV s a l) (srcV s b l) (srcV s c l)) (List.range 32)

/-- `execute_binary32` of the lane-indexed function `F` of sources `a`, `b` into VGPR `r`: the
EXEC lanes. -/
def wBinaryL (r : Nat) (F : Nat → BitVec 32 → BitVec 32 → BitVec 32) (a b : SrcK)
    (s : WaveState cfg) : List Write :=
  vWrites r (execOf s) (fun l => F l (srcV s a l) (srcV s b l)) (List.range 32)

theorem plain_wTernary {r : Nat} (hr : r < 1024)
    (F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (a b c : SrcK) (s : WaveState cfg) :
    PlainW (wTernary r F a b c s) :=
  plainW_vWrites_range hr _ _

theorem plain_wBinaryL {r : Nat} (hr : r < 1024) (F : Nat → BitVec 32 → BitVec 32 → BitVec 32)
    (a b : SrcK) (s : WaveState cfg) : PlainW (wBinaryL r F a b s) :=
  plainW_vWrites_range hr _ _

/-- An `execute_ternary32` instruction of a lane-wise entry. -/
theorem instOk_ternary {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {mv : BitVec 64}
    {F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32} {dst a c e : Opnd} {r : Nat}
    {ka kc ke : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorT m mv F)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executeTernary32 cfg name m (cfg).arithmeticFlags mv dst { o := a } { o := c }
        { o := e } 0xF 0xF)
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) (hc : SrcIs c kc) (he : SrcIs e ke) :
    InstOk b code k n (wTernary r F ka kc ke) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_ternary hr.bank hr.wmEq hdst (laneSrc_srcIs hr.bank ha)
        (laneSrc_srcIs hr.bank hc) (laneSrc_srcIs hr.bank he) hm))
    (plain_wTernary (vgprOf?_lt hdst) F ka kc ke)

/-- An `execute_binary32` instruction of a lane-indexed entry. -/
theorem instOk_binaryL {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {F : Nat → BitVec 32 → BitVec 32 → BitVec 32}
    {dst a c : Opnd} {r : Nat} {ka kc : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorBL m F)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executeBinary32 cfg name m (cfg).arithmeticFlags 0 dst { o := a } { o := c } 0xF
        0xF false)
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) (hc : SrcIs c kc) :
    InstOk b code k n (wBinaryL r F ka kc) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_binaryL hr.bank hr.wmEq hdst (laneSrc_srcIs hr.bank ha)
        (laneSrc_srcIs hr.bank hc) hm))
    (plain_wBinaryL (vgprOf?_lt hdst) F ka kc)

end RjIsa.Logic.Cdna5.Auto
