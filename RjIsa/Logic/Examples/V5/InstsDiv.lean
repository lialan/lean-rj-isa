-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Run
import RjIsa.Verify.V5Cmp
import RjIsa.Verify.ExecSctrl

/-!
# V5 case studies: the instructions of the divergent variants

The gfx950 code of the divergent tests of #230701 and #243196 (`Pr230701Div`, `Pr243196Div`)
compares a VGPR into VCC (VOPC), waits with `s_nop` for the VALU-writes-VCC hazard and selects
with `v_cndmask` (VOP2, or VOP3 on the `src2` pair). One issue-step equation per instruction, as
in `Insts`: decoding, the table lookup and the body's operands by `rfl`, the bodies by the specs
of `RjIsa.Verify.V5` (`V5Cmp.executeCompare_b32`, `condRead_vcc`, `executeConditional_spec`).

Class ids: `s_nop` 74 (SCTRL, generated); `v_cmp_eq_u32_e32` 496, `v_cmp_ne_u32_e32` 499 (VOPC);
`v_cndmask_b32_e64` 804 (VOP3); and the VOP2 classes of `Insts` on other registers
(`v_cndmask_b32_e32` 550, `v_lshrrev_b32_e32` 566, `v_and_b32_e32` 569, `v_or_b32_e32` 570).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu

/-! ## Frame facts -/

/-- In Wave64 the VCC mask is the raw pair. -/
theorem vccMask_raw (s : WaveState cfg) : s.vccMask = s.vccRaw := BitVec.and_allOnes

/-- VCC across an issue whose writes do not name it. -/
theorem vcc_keep {s : WaveState cfg} {ws : List Write} (n : Nat)
    (h1 : Loc.cell .vccLo ∉ writeSet ws) (h2 : Loc.cell .vccHi ∉ writeSet ws) :
    (issuePost s (.clearError :: ws) n).vccMask = s.vccMask := by
  have hlo := post_cell (s := s) (n := n) h1 (by decide) (by decide)
  have hhi := post_cell (s := s) (n := n) h2 (by decide) (by decide)
  simp only [vccMask_raw, WaveState.vccRaw]
  have e1 : cfg.vccCell false = .vccLo := rfl
  have e2 : cfg.vccCell true = .vccHi := rfl
  rw [e1, e2, hlo, hhi]

/-! ## `s_nop` -/

/-- `s_nop 0`. -/
def iNop0 : Decode.DecodedInst := { cls := 74, words := #[0xbf800000#32] }
/-- `s_nop 1`. -/
def iNop1 : Decode.DecodedInst := { cls := 74, words := #[0xbf800001#32] }

/-- The generated `s_nop` form (`S_NOP` only discards the wavefront). -/
abbrev fNop : Cdna4.Form := Families.Sctrl.mk "s_nop" true fun _ _ _ _ => Gen.Cdna4.Sctrl.sNopSopp

theorem forms_nop : Table.forms 74 = some fNop := Sctrl.forms_of_sctrl rfl

theorem nt_nop0 : NoTtmp iNop0 := by rfl
theorem nt_nop1 : NoTtmp iNop1 := by rfl

section Nop

variable {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}

/-- `s_nop` at issue: no writes but the error clear. -/
theorem step_nop {i : Decode.DecodedInst} (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (i, 1)) (hc : i.cls = 74) (hnt : NoTtmp i) :
    (aluMachine cfg).step b code s = .next (issuePost s [.clearError] 1) :=
  step_salu (f := fNop) (ws := []) hr hfetch hd (by rw [hc]; exact forms_nop) rfl rfl rfl hnt rfl
    rfl dataW_nil (hmem := by rw [hc]; rfl)

theorem step_nop0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iNop0, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s [.clearError] 1) :=
  step_nop hr hfetch hd rfl nt_nop0

theorem step_nop1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iNop1, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s [.clearError] 1) :=
  step_nop hr hfetch hd rfl nt_nop1

end Nop

/-! ## VOPC compares -/

/-- `v_cmp_eq_u32_e32 vcc, 0, v0`. -/
def iCmpEqV : Decode.DecodedInst := { cls := 496, words := #[0x7d940080#32] }
/-- `v_cmp_ne_u32_e32 vcc, 0, v0`. -/
def iCmpNeV : Decode.DecodedInst := { cls := 499, words := #[0x7d9a0080#32] }

/-- The VOPC destination: VCC (implicit in the encoding, read and written by the commit). -/
def vccD : Opnd :=
  { type := .vcc, size := 64, ev := 0, readsValue := false, writable := false, fieldless := true }

open Gen.Cdna4.VintCmpVopc in
theorem forms_496 : Table.forms 496 = some (vint 496 c496) := forms_vint (by decide) rfl
open Gen.Cdna4.VintCmpVopc in
theorem forms_499 : Table.forms 499 = some (vint 499 c499) := forms_vint (by decide) rfl

open Gen.Cdna4.VintCmpVopc in
theorem cb_cmpEqV : (vint 496 c496).callback cfg iCmpEqV =
    Glue.executeCompare cfg "rj_arith_v_cmp_eq_u32_w64" (.int .b32 false .equal) 32 32 0 (vS0 128)
      (vV1 0) false (Glue.runMaskCommit cfg vccD .vcc) := by rfl
open Gen.Cdna4.VintCmpVopc in
theorem cb_cmpNeV : (vint 499 c499).callback cfg iCmpNeV =
    Glue.executeCompare cfg "rj_arith_v_cmp_ne_u32_w64" (.int .b32 false .notEqual) 32 32 0
      (vS0 128) (vV1 0) false (Glue.runMaskCommit cfg vccD .vcc) := by rfl

theorem ds_cmpEqV : dstOperandsMeta iCmpEqV = [vccD] := by rfl
theorem ds_cmpNeV : dstOperandsMeta iCmpNeV = [vccD] := by rfl

/-- The VOPC compare of the constant 0 with `v0` lane by lane. -/
abbrev cmp0 (p : RjArith.ComparePredicate) (s : WaveState cfg) : BitVec 64 :=
  cmpMask p s.execMask (fun _ => 0) (fun l => s.readCell (.vgpr 0 l))

section Cmp

variable {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}

/-- A VOPC unsigned 32-bit compare of the constant 0 with `v0`: VCC becomes the mask. -/
theorem step_cmpV {i : Decode.DecodedInst} {f : Cdna4.Form} (p : RjArith.ComparePredicate)
    (name : String) (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (i, 1)) (hf : Table.forms i.cls = some f)
    (hvalu : f.isValu = true) (hsalu : f.isSalu = false)
    (hcb : f.callback cfg i = Glue.executeCompare cfg name (.int .b32 false p) 32 32 0 (vS0 128)
      (vV1 0) false (Glue.runMaskCommit cfg vccD .vcc))
    (hds : dstOperandsMeta i = [vccD]) (htrap : f.softwareTrap = false := by rfl)
    (hind : f.indirectPc = false := by rfl)
    (hmem : RjIsa.Machine.isMemClass i.cls = false := by rfl) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      setVccRawW cfg (cmp0 p s)) 1) :=
  step_of hr.3 hfetch hd hmem hf htrap hind (by simp [hr.1]) (by rw [hvalu, hds]; rfl)
    (by rw [hsalu]; exact preserve_valu _ _)
    (by rw [hcb]; exact executeCompare_b32 name p _ _ vccD _ _ (lane_0 _) (vv1_v0.read hr.2))
    (by simp [failed, setVccRawW, Write.word, Write.isError]) (dataW_vcc _)

theorem step_cmpEqV (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpEqV, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      setVccRawW cfg (cmp0 .equal s)) 1) :=
  step_cmpV .equal _ hr hfetch hd forms_496 rfl rfl cb_cmpEqV ds_cmpEqV

theorem step_cmpNeV (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpNeV, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      setVccRawW cfg (cmp0 .notEqual s)) 1) :=
  step_cmpV .notEqual _ hr hfetch hd forms_499 rfl rfl cb_cmpNeV ds_cmpNeV

end Cmp

theorem cmp0_congr (p : RjArith.ComparePredicate) {s s' : WaveState cfg}
    (he : s'.execMask = s.execMask) (hv : ∀ l, s'.readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l)) :
    cmp0 p s' = cmp0 p s := by
  simp only [cmp0, he, hv]

/-- An active lane of a compare mask on EXEC: the predicate on the lane words. -/
theorem cmp0_act {s : WaveState cfg} (p : RjArith.ComparePredicate) {l : Nat} (hl : l < 64)
    (ha : (act s).getLsbD l = true) :
    (cmp0 p s).getLsbD l = cmpBit p 0 (s.readCell (.vgpr 0 l)) := by
  have he : s.execMask.getLsbD l = true := by
    simp only [act, BitVec.getLsbD_and, Bool.and_eq_true] at ha
    exact ha.1
  rw [getLsbD_cmpMask _ _ _ _ hl, he, Bool.true_and]

/-! ## VALU instructions on `v1` -/

/-- `v_lshrrev_b32_e32 v1, 31, v1`. -/
def iLshr31v1 : Decode.DecodedInst := { cls := 566, words := #[0x2002029f#32] }
/-- `v_and_b32_e32 v0, v0, v1`. -/
def iAnd01 : Decode.DecodedInst := { cls := 569, words := #[0x26000300#32] }
/-- `v_or_b32_e32 v0, v0, v1`. -/
def iOr01 : Decode.DecodedInst := { cls := 570, words := #[0x28000300#32] }
/-- `v_cndmask_b32_e32 v0, 0, v1, vcc`. -/
def iCnd0v1 : Decode.DecodedInst := { cls := 550, words := #[0x00000280#32] }
/-- `v_cndmask_b32_e32 v0, -1, v1, vcc`. -/
def iCndM1v1 : Decode.DecodedInst := { cls := 550, words := #[0x000002c1#32] }
/-- `v_cndmask_b32_e64 v0, 0, 1, vcc`. -/
def iCnd3_1 : Decode.DecodedInst := { cls := 804, words := #[0xd1000000#32, 0x01a90280#32] }
/-- `v_cndmask_b32_e64 v0, 0, -1, vcc`. -/
def iCnd3_M1 : Decode.DecodedInst := { cls := 804, words := #[0xd1000000#32, 0x01a98280#32] }

open Gen.Cdna4.VintAlu in
theorem forms_804 : Table.forms 804 = some (vint 804 c804) := forms_vint (by decide) rfl

open Gen.Cdna4.VintAlu in
theorem cb_lshr31v1 : (vint 566 c566).callback cfg iLshr31v1 =
    Glue.executeBinary32 cfg "rj_arith_v_lshrrev_b32_w64" RjArith.Api.rj_arith_v_lshrrev_b32_w64
      cfg.arithmeticFlags 0 (vD 1) (vS0 159 .srcNolds) (vV1 1) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_and01 : (vint 569 c569).callback cfg iAnd01 =
    Glue.executeBinary32 cfg "rj_arith_v_and_b32_w64" RjArith.Api.rj_arith_v_and_b32_w64
      cfg.arithmeticFlags 0 (vD 0) (vS0 256) (vV1 1) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_or01 : (vint 570 c570).callback cfg iOr01 =
    Glue.executeBinary32 cfg "rj_arith_v_or_b32_w64" RjArith.Api.rj_arith_v_or_b32_w64
      cfg.arithmeticFlags 0 (vD 0) (vS0 256) (vV1 1) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_cnd0v1 : (vint 550 c550).callback cfg iCnd0v1 = cndBody (vD 0) (vS0 128) (vV1 1) := by
  rfl
open Gen.Cdna4.VintAlu in
theorem cb_cndM1v1 : (vint 550 c550).callback cfg iCndM1v1 =
    cndBody (vD 0) (vS0 193) (vV1 1) := by
  rfl

/-- The VOP3 `V_CNDMASK_B32` body on the `src2` pair (VCC), without modifiers. -/
abbrev cndBody3 (dst a a' : Opnd) : Body := do
  let exec ← liftRd (execMaskP cfg)
  if exec == 0 then return { writes := [] }
  let (cv, rs) ← liftRd (readWaveMaskScalarP cfg vccSrc2)
  Glue.executeConditional cfg "rj_arith_v_cndmask_b32_w64"
    RjArith.Api.rj_arith_v_cndmask_b32_w64 cfg.arithmeticFlags 0 dst a a' cv rs

open Gen.Cdna4.VintAlu in
theorem cb_cnd3_1 : (vint 804 c804).callback cfg iCnd3_1 =
    cndBody3 (vD 0) (v3 .srcNolit 128 .src0) (v3 .srcSimple 129 .src1) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_cnd3_M1 : (vint 804 c804).callback cfg iCnd3_M1 =
    cndBody3 (vD 0) (v3 .srcNolit 128 .src0) (v3 .srcSimple 193 .src1) := by rfl

theorem ds_lshr31v1 : dstOperandsMeta iLshr31v1 = [vD 1] := by rfl
theorem ds_and01 : dstOperandsMeta iAnd01 = [vD 0] := by rfl
theorem ds_or01 : dstOperandsMeta iOr01 = [vD 0] := by rfl
theorem ds_cnd0v1 : dstOperandsMeta iCnd0v1 = [vD 0] := by rfl
theorem ds_cndM1v1 : dstOperandsMeta iCndM1v1 = [vD 0] := by rfl
theorem ds_cnd3_1 : dstOperandsMeta iCnd3_1 = [vD 0] := by rfl
theorem ds_cnd3_M1 : dstOperandsMeta iCnd3_M1 = [vD 0] := by rfl

theorem lane_v3_s0_0 (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg (v3 .srcNolit 128 .src0) l).run g = (0, []) := by rfl
theorem lane_v3_1 (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg (v3 .srcSimple 129 .src1) l).run g = (1, []) := by rfl
theorem lane_v3_m1 (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg (v3 .srcSimple 193 .src1) l).run g = (-1, []) := by rfl

section Valu

variable {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}

/-- `V_CNDMASK_B32` (VOP3, condition the `src2` pair VCC, no modifiers) on a whole-word VGPR
destination: B where VCC is set, A elsewhere. -/
theorem step_cndmask3 {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w) (hd : Decode.decodeWindow w = .ok (i, n))
    (hf : Table.forms i.cls = some f) (hvalu : f.isValu = true) (hsalu : f.isSalu = false)
    (dst a a' : Opnd) {r : Nat} (hcb : f.callback cfg i = cndBody3 dst a a')
    (hds : dstOperandsMeta i = [dst]) (hdst : VDst dst r) (fa fb : Nat → BitVec 32)
    (ha : ∀ l, (readLane32P cfg a l).run (readLoc s) = (fa l, []))
    (hb : ∀ l, (readLane32P cfg a' l).run (readLoc s) = (fb l, []))
    (htrap : f.softwareTrap = false := by rfl) (hind : f.indirectPc = false := by rfl)
    (hmem : RjIsa.Machine.isMemClass i.cls = false := by rfl) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites r (act s) (fun l => if s.vccMask.getLsbD l then fb l else fa l)
        (List.range 64)) n) := by
  refine step_of hr.3 hfetch hd hmem hf htrap hind (by simp [hr.1])
    (by rw [hvalu, hds]; exact discard_vdst hr.2 hdst)
    (by rw [hsalu]; exact preserve_valu _ _) ?_ (failed_vWrites _ _ _ _) (dataW_vWrites _ _ _ _)
  rw [hcb]
  by_cases he : s.execMask = 0
  · simp only [run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state, he, beq_self_eq_true,
      ↓reduceIte, run_pureX, act, zero_and64, vWrites_zero]
  · have he' : (s.execMask == 0) = false := by simpa using he
    simp only [run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state, he', Bool.false_eq_true,
      ↓reduceIte, condRead_vcc, vccMask_raw]
    exact executeConditional_spec hr.2 _ _ dst a a' hdst.bm hdst.rv hdst.off hdst.range hdst.wr
      hdst.own s.vccRaw fa fb _ ha hb (cndmask_lanes s.vccRaw fa fb)

theorem step_lshr31v1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iLshr31v1, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 1 (act s) (fun l => s.readCell (.vgpr 1 l) >>> (31#32 &&& 31))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_566 rfl rfl _ RjArith.Api.rj_arith_v_lshrrev_b32_w64 (vD 1)
    (vS0 159 .srcNolds) (vV1 1) cb_lshr31v1 ds_lshr31v1 vD1 (fun _ => 31) _ _ (lane_31 _)
    (vv1_v1.read hr.2) (lshrrev_lanes _ _)

theorem step_and01 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAnd01, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.vgpr 0 l) &&& s.readCell (.vgpr 1 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_569 rfl rfl _ RjArith.Api.rj_arith_v_and_b32_w64 (vD 0)
    (vS0 256) (vV1 1) cb_and01 ds_and01 vD0 _ _ _ (vs0_v0.read hr.2) (vv1_v1.read hr.2)
    (and_lanes _ _)

theorem step_or01 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iOr01, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.vgpr 0 l) ||| s.readCell (.vgpr 1 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_570 rfl rfl _ RjArith.Api.rj_arith_v_or_b32_w64 (vD 0)
    (vS0 256) (vV1 1) cb_or01 ds_or01 vD0 _ _ _ (vs0_v0.read hr.2) (vv1_v1.read hr.2)
    (or_lanes _ _)

theorem step_cnd0v1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCnd0v1, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => if s.vccMask.getLsbD l then s.readCell (.vgpr 1 l) else 0)
        (List.range 64)) 1) :=
  step_cndmask hr hfetch hd forms_550 rfl rfl (vD 0) (vS0 128) (vV1 1) cb_cnd0v1 ds_cnd0v1 vD0
    (fun _ => 0) _ (lane_0 _) (vv1_v1.read hr.2)

theorem step_cndM1v1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCndM1v1, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => if s.vccMask.getLsbD l then s.readCell (.vgpr 1 l) else -1)
        (List.range 64)) 1) :=
  step_cndmask hr hfetch hd forms_550 rfl rfl (vD 0) (vS0 193) (vV1 1) cb_cndM1v1 ds_cndM1v1 vD0
    (fun _ => -1) _ (lane_m1 _) (vv1_v1.read hr.2)

theorem step_cnd3_1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCnd3_1, 2)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => if s.vccMask.getLsbD l then 1 else 0) (List.range 64)) 2) :=
  step_cndmask3 hr hfetch hd forms_804 rfl rfl (vD 0) (v3 .srcNolit 128 .src0)
    (v3 .srcSimple 129 .src1) cb_cnd3_1 ds_cnd3_1 vD0 (fun _ => 0) (fun _ => 1) (lane_v3_s0_0 _)
    (lane_v3_1 _)

theorem step_cnd3_M1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCnd3_M1, 2)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => if s.vccMask.getLsbD l then -1 else 0) (List.range 64)) 2) :=
  step_cndmask3 hr hfetch hd forms_804 rfl rfl (vD 0) (v3 .srcNolit 128 .src0)
    (v3 .srcSimple 193 .src1) cb_cnd3_M1 ds_cnd3_M1 vD0 (fun _ => 0) (fun _ => -1)
    (lane_v3_s0_0 _) (lane_v3_m1 _)

end Valu

end RjIsa.Logic.Examples.V5
