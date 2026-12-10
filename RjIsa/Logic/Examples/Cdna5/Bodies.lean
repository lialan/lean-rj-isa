-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Cdna5.Perm

/-!
# V5 case studies on gfx1250: bodies and issue steps

The locked bodies of `v_mov_b32_e32 v0, s0` (`body_mov`), `s_delay_alu` (`body_delay`) and
`v_permlane16_b32`/`v_permlanex16_b32 v0, v0, s1, s2` (`body_perm`) on a `Ready` wave, and their
issue steps on `Logic.Cdna5.aluMachine` (`step_of`; `ready_post`: VGPR-lane writes keep `Ready`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.Cdna5

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP execRawP vgprWriteMaskP readLoc applyWrites writeSet
  getCell_run readLoc_applyWrites readCell_applyWrites applyWrites_frame)
open RjIsa.Logic.WavePilot (PcLoc)

/-! ## EXEC on a wave32 -/

theorem execOf_eq (s : WaveState cfg) :
    execOf s = pack (s.readCell .execHi) (s.readCell .execLo) &&& cfg.laneMask := by
  simp only [execOf, execMaskP, execRawP, Rd.run_map, Rd.run_bind, getCell_run, Rd.run_pure']

theorem execOf_lt (s : WaveState cfg) : (execOf s).toNat < 2 ^ 32 := by
  rw [execOf_eq, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem execOf_ge (s : WaveState cfg) {l : Nat} (hl : 32 ≤ l) : (execOf s).getLsbD l = false := by
  rw [execOf_eq, BitVec.getLsbD_and]
  have : cfg.laneMask.getLsbD l = false := by
    by_cases h64 : l < 64
    · have key : ∀ k < 64, 32 ≤ k → cfg.laneMask.getLsbD k = false := by decide
      exact key l h64 hl
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  rw [this, Bool.and_false]

theorem setWidth_ne {e : BitVec 64} (he : e.toNat < 2 ^ 32) (h0 : e ≠ 0) : e.setWidth 32 ≠ 0#32 := by
  intro h
  apply h0
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt he] at this
  simpa using this

theorem setWidth_getLsbD {e : BitVec 64} {l : Nat} (hl : l < 32) :
    (e.setWidth 32).getLsbD l = e.getLsbD l := by
  simp [hl]

/-! ## Glue helpers -/

theorem bm15 : ((15 : BitVec 4) == 15) = true := rfl

theorem failed_nil : failed ([] : List Write) = false := rfl

theorem srcInput32BytesP_F (src : Src) (e : BitVec 64) (g : RjIsa.Operand.Loc → BitVec 64) :
    (srcInput32BytesP cfg src e 15).run g = (srcInput32P cfg src e).run g := by
  simp [srcInput32BytesP]

theorem callMirror_ok {name : String} {m : RjArith.Mirror} {f : RjArith.Frame} {o : RjArith.MirrorOut}
    (h : m f = .ok o) (g : RjIsa.Operand.Loc → BitVec 64) :
    (ExceptT.run (callMirror name m f)).run g = .ok (some o) := by
  simp [callMirror, h]

/-- A non-SALU locked body is its body (no TTMP SCC restore). -/
theorem lockedBody_run {f : Cdna5.Form} (hs : f.isSalu = false) (i : Cdna5.Inst) (body : Body)
    {g : RjIsa.Operand.Loc → BitVec 64} {r : Result} (h : (ExceptT.run body).run g = .ok r) :
    (ExceptT.run (Step.Cdna5.lockedBody f i body)).run g = .ok r := by
  simp only [Step.Cdna5.lockedBody, hs, run_bindX, run_liftRd,
    RjIsa.Verify.Cdna5Wmma.preserveSccP_valu5, Bool.false_eq_true, ↓reduceIte, run_pureX,
    List.append_nil, h]

theorem writeLanes32P_vD0 {s : WaveState cfg} (hb : s.vgprMsbMode = 0) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) :
    (writeLanes32P cfg vD0 lanes vals).run (readLoc s) =
      vWrites 0 (lanes &&& s.vgprWriteMaskView) vals (List.range 32) :=
  writeLanesAux_vD0 hb lanes vals _

theorem writeLanesBytesP_vD0 {s : WaveState cfg} (hb : s.vgprMsbMode = 0) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) :
    (Glue.Cdna5.writeLanesBytesP cfg vD0 lanes vals 15).run (readLoc s) =
      vWrites 0 (lanes &&& s.vgprWriteMaskView) vals (List.range 32) := by
  simp only [Glue.Cdna5.writeLanesBytesP, show ((15 : BitVec 4) == 0xF) = true from rfl,
    Bool.true_or, ↓reduceIte]
  exact writeLanes32P_vD0 hb lanes vals

/-! ## `v_mov_b32_e32 v0, s0` -/

section
variable {s : WaveState cfg}

theorem Ready.wmEq (h : Ready s) : execOf s &&& s.vgprWriteMaskView = execOf s := by
  apply BitVec.eq_of_getLsbD_eq
  intro l _
  rw [BitVec.getLsbD_and]
  cases he : (execOf s).getLsbD l
  · rfl
  · simp [h.wm l he]

/-- The writes of the move: `s0` on the lanes of `EXEC & vgpr_write_mask` of `v0`. -/
def movWrites (s : WaveState cfg) : List Write :=
  vWrites 0 (execOf s &&& s.vgprWriteMaskView) (fun _ => s.readCell (.sgpr 0)) (List.range 32)

/-- `execute_unary32` of the move: `s0` on the lanes of `EXEC & vgpr_write_mask`. -/
theorem exec_mov (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s) :
    (ExceptT.run (Glue.Cdna5.executeUnary32 cfg "rj_arith_v_mov_b32_w32"
      RjArith.Api.rj_arith_v_mov_b32_w32 cfg.arithmeticFlags 0 vD0 { o := sS0 } 0xF 0xF)).run
        (readLoc s) = .ok { writes := movWrites s } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · have hz : movWrites s = [] := vWrites_zero _ _ _ _ fun l => by rw [h0]; simp
    rw [hz]
    unfold Glue.Cdna5.executeUnary32
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨hw1, hw2⟩ := srcInput_of sS0 (readLoc s) (fun _ => s.readCell (.sgpr 0))
      (readLane_sS0 s) (execOf s)
    generalize hva : (srcInput32P cfg { o := sS0 } (execOf s)).run (readLoc s) = va at hw1 hw2
    obtain ⟨va, wa⟩ := va
    simp only at hw1 hw2
    subst hw1
    generalize hD : (Glue.Cdna5.bulkWritableP cfg vD0 1).run (readLoc s) = D
    have hx : (if D then execOf s &&& s.vgprWriteMaskView else execOf s) = execOf s := by
      cases D <;> simp [hwm]
    have hm := mov_mirror (execOf s) zeroLanes va (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    unfold Glue.Cdna5.executeUnary32 Glue.Cdna5.vector32ResultP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, srcInput32BytesP_F,
      hva, failed_nil, hD, RjIsa.Operand.vgprWriteMaskP_run_state, hx, Bool.not_false,
      Rd.run_pure', run_pureX, bm15, Bool.true_and, Bool.true_or, Option.getD_none]
    rw [callMirror_ok hm]
    have hws : (if D = true then writeLanes32P cfg vD0 (execOf s)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => (vgprOf32 va)[i])) "d")
      else Glue.Cdna5.writeLanesBytesP cfg vD0 (execOf s)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => (vgprOf32 va)[i])) "d") 15).run (readLoc s) = movWrites s := by
      have hv : vWrites 0 (execOf s &&& s.vgprWriteMaskView)
          (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
            (vgprOf32 zeroLanes) fun i => (vgprOf32 va)[i])) "d") (List.range 32) = movWrites s := by
        rw [movWrites]
        apply vWrites_congr
        intro l hl hm
        have hl' : l < 32 := List.mem_range.mp hl
        have he : (execOf s).getLsbD l = true := by
          rw [BitVec.getLsbD_and] at hm
          exact (Bool.and_eq_true _ _ ▸ hm).1
        rw [outLane_out1, lane_mapExec _ _ _ hl', setWidth_getLsbD hl', he, ← hw2 l hl' he]
        simp [vgprOf32]
      cases D
      · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vD0 hb]
        exact hv
      · simp only [↓reduceIte, writeLanes32P_vD0 hb]
        exact hv
    simp only [run_bindX, run_liftRd, run_pureX, hws, List.nil_append]

/-- The move's form. -/
abbrev fMov : Cdna5.Form := Vint.specForm Families.Cdna5.Gen.VintAlu.c292

theorem forms_mov : Table.forms5 dMov.cls = some fMov := by rfl

/-- The locked body of the move on a `Ready` wave. -/
theorem body_mov (h : Ready s) :
    (ExceptT.run (Step.Cdna5.lockedBody fMov (Step.Cdna5.instOfDecoded dMov)
      (Vint.specBody Families.Cdna5.Gen.VintAlu.c292 cfg (Step.Cdna5.instOfDecoded dMov)))).run
        (readLoc s) = .ok { writes := movWrites s } := by
  apply lockedBody_run rfl
  rw [RjIsa.Verify.Cdna5Vint.specBody_off_modifier _ _ _ rfl, srcs_mov, dsts_mov]
  exact exec_mov h.bank h.wmEq

/-! ## `s_delay_alu` -/

/-- The delay's form. -/
abbrev fDelay : Cdna5.Form :=
  Families.Cdna5.Sctrl.bodyForm "s_delay_alu" fun _ _ => Glue.Cdna5.ScalarCtrl.emptyBody

theorem forms_delay : Table.forms5 dDelay.cls = some fDelay := by rfl

theorem dsts_delay : (Step.Cdna5.instOfDecoded dDelay).dsts = [] := by rfl

/-- The locked body of the delay: no writes. -/
theorem body_delay (g : RjIsa.Operand.Loc → BitVec 64) :
    (ExceptT.run (Step.Cdna5.lockedBody fDelay (Step.Cdna5.instOfDecoded dDelay)
      Glue.Cdna5.ScalarCtrl.emptyBody)).run g = .ok { writes := [] } := by
  simp only [Step.Cdna5.lockedBody, dsts_delay, run_bindX, run_liftRd]
  rfl
end

end RjIsa.Logic.Examples.Cdna5
