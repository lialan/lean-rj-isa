-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Cdna5.Common
import RjIsa.Verify.ExecPilot
import RjIsa.Verify.Cdna5Vint
import RjIsa.Logic.CfgDecide

/-!
# V5 case studies on gfx1250: the instructions

The bodies of the gfx1250 instructions the case studies run, evaluated on a symbolic `Ready`
wave (`WaveConfig.gfx1250Full`, VGPR-MSB banks 0):

* `v_mov_b32_e32 v0, s0` (class 292, `v_mov_b32_vop1`): writes `s0` to the lanes of
  `EXEC & vgpr_write_mask` of `v0` (`body_mov`);
* `s_delay_alu` (class 143): no writes (`body_delay`);
* `v_permlane16_b32 v0, v0, s1, s2` / `v_permlanex16_b32 v0, v0, s1, s2` (classes 842/843, VOP3,
  no FI, no BOUND_CTRL): writes `v0` only on lanes of `EXEC & vgpr_write_mask`, each with the
  value of an EXEC lane of `v0` (`body_perm`). The glue's lane routing
  (`Glue.Cdna5.permSource`, the selector nibbles of `s1`/`s2`) is the mirror's
  (`RjArith.Lane.permlaneLane`, `permlaneSelector`) on every lane of a wave32 (`permSource_agree`),
  so the mirror reads only lanes the glue staged.

`step_mov`, `step_delay` and `step_perm` are the issue steps of `Logic.Cdna5.aluMachine`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.Cdna5

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP readLoc applyWrites writeSet
  resolveSrcScalarP scalarGprOutOfRange readSgprP noW ownsVgpr)

/-! ## The instructions -/

/-- `v_mov_b32_e32 v0, s0`. -/
def dMov : Decode.Cdna5.DecodedInst := { cls := 292, words := #[0x7e000200#32] }

/-- `s_delay_alu instid0(VALU_DEP_1)`. -/
def dDelay : Decode.Cdna5.DecodedInst := { cls := 143, words := #[0xbf870001#32] }

/-- `v_permlane16_b32 v0, v0, s1, s2` (`cross` false) or `v_permlanex16_b32 v0, v0, s1, s2`. -/
def dPerm (cross : Bool) : Decode.Cdna5.DecodedInst :=
  { cls := if cross then 843 else 842,
    words := #[if cross then 0xd65c0000#32 else 0xd65b0000#32, 0x00080300#32] }

/-- `s0` as the VOP1 `src0`. -/
def sS0 : Opnd := { type := .src, size := 32, ev := 0, role := .src0 }
/-- `v0` as the destination. -/
def vD0 : Opnd := { type := .vgpr, size := 32, ev := 0, role := .dst }
/-- `v0` as the VOP3 `src0`. -/
def vS0 : Opnd := { type := .srcVgpr, size := 32, ev := 256, role := .src0 }
/-- `s1`, `s2` as the selector words. -/
def sS (k : Nat) : Opnd := { type := .ssrc, size := 32, ev := k }

theorem srcs_mov : (Step.Cdna5.instOfDecoded dMov).srcs = [sS0] := by rfl
theorem dsts_mov : (Step.Cdna5.instOfDecoded dMov).dsts = [vD0] := by rfl
set_option maxHeartbeats 4000000 in
theorem srcs_perm (cross : Bool) :
    (Step.Cdna5.instOfDecoded (dPerm cross)).srcs = [vS0, sS 1, sS 2] := by
  cases cross <;> rfl
set_option maxHeartbeats 4000000 in
theorem dsts_perm (cross : Bool) : (Step.Cdna5.instOfDecoded (dPerm cross)).dsts = [vD0] := by
  cases cross <;> rfl

/-! ## Operands on a wave with VGPR-MSB banks 0 -/

section
variable {s : WaveState cfg}

theorem msb0 (hb : s.vgprMsbMode = 0) (r : VgprMsbRole) : s.vgprMsbForRole r = 0 := by
  cases r <;> simp [WaveState.vgprMsbForRole, hb, vgprMsbBank]

theorem sgpr_scalar (s : WaveState cfg) {k : Nat} (hk : k ≤ 101) :
    (resolveSrcScalarP cfg k m0Ev).run (readLoc s) = (s.readCell (.sgpr k), []) := by
  have hf : (cfg).family.isCdna4OrLower = false := rfl
  have h1 : k ≤ RjIsa.Operand.Sel.sgprLast := by
    simp only [RjIsa.Operand.Sel.sgprLast]; omega
  have h2 : scalarGprOutOfRange cfg k 1 = false := by
    simp [scalarGprOutOfRange, RjIsa.Operand.exceedsRoundedSgprAllocation, hf]
  have ho : RjIsa.Operand.ownsSgpr cfg k 1 = true := by
    have hb : 102 ≤ (cfg).sgprBlock := by cfg_decide
    have hn : (cfg).numSgprs ≠ 0 := by cfg_decide
    simp [RjIsa.Operand.ownsSgpr, RegAllocation.contains, hn]
    omega
  simp [resolveSrcScalarP, IsaFamily.usesLegacyFlatScratchSgprs, hf, h1, h2, noW, readSgprP, ho]
  done

theorem readLane_sS0 (s : WaveState cfg) (l : Nat) :
    (readLane32P cfg sS0 l).run (readLoc s) = (s.readCell (.sgpr 0), []) := by
  have h := sgpr_scalar s (k := 0) (by decide)
  simp [readLane32P, simdVgprBaseP, resolvedVgprOffsetExecP, sS0, packedSrc, packedDst,
    resolvedVgprOffsetP, staticVgprOffset, OprType.isVgprOnly, OprType.isImmediate, readLaneExecP]
  exact h

theorem srcScalar_sS (s : WaveState cfg) {k : Nat} (hk : k ≤ 101) :
    (srcScalar32P cfg { o := sS k }).run (readLoc s) = (s.readCell (.sgpr k), []) := by
  have h := sgpr_scalar s hk
  simp [srcScalar32P, readScalar32P, Opnd.isVgpr, OprType.isVgprType, sS, readScalarExecP,
    OprType.isImmediate]
  exact h

theorem readLane_vS0 (hb : s.vgprMsbMode = 0) (l : Nat) :
    (readLane32P cfg vS0 l).run (readLoc s) = (s.readCell (.vgpr 0 l), []) := by
  have h := readLane32P_banked (o := vS0) (off := 0) rfl s l rfl rfl rfl rfl
    (by rw [msb0 hb]; rfl)
  rw [msb0 hb] at h
  exact h

theorem writeLane_vD0 (hb : s.vgprMsbMode = 0) (l : Nat) (v : BitVec 32) :
    (writeLane32P cfg vD0 l v).run (readLoc s) =
      if s.vgprWriteMaskView.getLsbD l then [.word (.vgpr 0 l) v] else [] := by
  have h := writeLane32P_banked (o := vD0) (off := 0) rfl s l v rfl rfl rfl rfl rfl rfl
  rw [msb0 hb] at h
  rw [h]
  have ho : ownsVgpr cfg 0 1 = true := by cfg_decide
  simp [ho]

theorem writeLanesAux_vD0 (hb : s.vgprMsbMode = 0) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    ∀ ls : List Nat, (writeLanesAux cfg vD0 lanes vals ls).run (readLoc s) =
      vWrites 0 (lanes &&& s.vgprWriteMaskView) vals ls
  | [] => rfl
  | l :: ls => by
    have ih := writeLanesAux_vD0 hb lanes vals ls
    by_cases hl : lanes.getLsbD l = true
    · simp [writeLanesAux, hl, ih, writeLane_vD0 hb, vWrites, BitVec.getLsbD_and]
      done
    · simp [writeLanesAux, hl, ih, vWrites, BitVec.getLsbD_and]
      done

/-- A lane-uniform read loop. -/
theorem readLanesAux_of (o : Opnd) (g : RjIsa.Operand.Loc → BitVec 64) (v : Nat → BitVec 32)
    (h : ∀ l, (readLane32P cfg o l).run g = (v l, [])) (m : BitVec 64) :
    ∀ ls : List Nat, ((readLanesAux cfg o m ls).run g).2 = [] ∧
      ∀ k ∈ ls, m.getLsbD k = true → ((readLanesAux cfg o m ls).run g).1 k = v k
  | [] => ⟨rfl, fun _ hk => by cases hk⟩
  | l :: ls => by
    obtain ⟨ih1, ih2⟩ := readLanesAux_of o g v h m ls
    by_cases hl : m.getLsbD l = true
    · refine ⟨by simp [readLanesAux, hl, h, ih1], fun k hk hm => ?_⟩
      simp only [readLanesAux, hl, ↓reduceIte, Rd.run_bind, Rd.run_pure', h]
      by_cases hkl : k = l
      · simp [hkl]
      · simp only [hkl, ↓reduceIte]
        exact ih2 k (by simpa [hkl] using hk) hm
    · refine ⟨by simp [readLanesAux, hl, ih1], fun k hk hm => ?_⟩
      simp only [readLanesAux, hl, Bool.false_eq_true, ↓reduceIte, Rd.run_bind, Rd.run_pure']
      have hkl : k ≠ l := fun e => hl (e ▸ hm)
      simp only [hkl, ↓reduceIte]
      exact ih2 k (by simpa [hkl] using hk) hm

/-- `srcInput32P` of an unstaged lane-uniform source. -/
theorem srcInput_of (o : Opnd) (g : RjIsa.Operand.Loc → BitVec 64) (v : Nat → BitVec 32)
    (h : ∀ l, (readLane32P cfg o l).run g = (v l, [])) (m : BitVec 64) :
    ((srcInput32P cfg { o } m).run g).2 = [] ∧
      ∀ k < 32, m.getLsbD k = true → ((srcInput32P cfg { o } m).run g).1 k = v k := by
  by_cases hm : m = 0
  · subst hm
    simp [srcInput32P, vectorInput32P]
  · have hm' : (m == 0) = false := by simpa using hm
    obtain ⟨h1, h2⟩ := readLanesAux_of o g v h m (List.range 32)
    refine ⟨?_, fun k hk hb => ?_⟩
    · simp only [srcInput32P, vectorInput32P, hm', Bool.false_eq_true, ↓reduceIte]
      exact h1
    · simp only [srcInput32P, vectorInput32P, hm', Bool.false_eq_true, ↓reduceIte]
      exact h2 k (List.mem_range.2 hk) hb

end

/-! ## The mirrors -/

theorem flags5 : RjArith.resolveAndValidate (cfg).arithmeticFlags RjArith.semStrict = .ok 0x20000#64 := by
  have h : (cfg).arithmeticFlags = WaveConfig.gfx1250Full.arithmeticFlags := rfl
  rw [h]; rfl

theorem readExec32 {e : BitVec 64} (he : e.toNat < 2 ^ 32) :
    RjArith.Frame.readExec (some e.toNat) 32 = .ok (e.setWidth 32) := by
  simp [RjArith.Frame.readExec, he]

theorem mw0 (x : BitVec 32) : RjArith.Lane.movB32Word 0#64 x = x := RjIsa.Exec.movB32Word_zero' x

theorem mov_mirror (e : BitVec 64) (d a : Nat → BitVec 32) (he : e.toNat < 2 ^ 32)
    (hne : e.setWidth 32 ≠ 0#32) :
    RjArith.Api.rj_arith_v_mov_b32_w32 (frame32 (cfg).arithmeticFlags 0 e
      [("d", lanes32 d), ("a", lanes32 a)]) =
      .ok (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d)
        fun i => (vgprOf32 a)[i])) := by
  simp only [frame32]
  frame_simp [RjArith.Api.rj_arith_v_mov_b32_w32, flags5, readExec32 he]
  unfold RjArith.Lane.vMovB32 RjArith.Dpp.dispatch
  have hv : RjArith.validate 131072#64 0#64 0#64 = .ok () := rfl
  frame_simp [hv]
  simp only [hne, ↓reduceIte, mw0]
  rfl

/-- The PERMLANE16 (`cross` false) or PERMLANEX16 entry. -/
def plMirror (cross : Bool) : RjArith.Mirror :=
  if cross then RjArith.Api.rj_arith_v_permlanex16_b32_w32 else RjArith.Api.rj_arith_v_permlane16_b32_w32

/-- The mirror's source lane of `i`. -/
def mSrc (cross : Bool) (lo hi : BitVec 32) (i : Nat) : Nat :=
  (RjArith.Lane.permlaneLane cross (RjArith.Lane.permlaneSelector lo hi (BitVec.ofNat 5 i))
    (BitVec.ofNat 5 i)).toNat

theorem perm_mirror (cross : Bool) (e : BitVec 64) (a : Nat → BitVec 32) (lo hi : BitVec 32)
    (he : e.toNat < 2 ^ 32) (hne : e.setWidth 32 ≠ 0#32) :
    plMirror cross (frame32 (cfg).arithmeticFlags 0 e
      [("d", zeros32 1), ("a", lanes32 a), ("lo", .ofWord lo), ("hi", .ofWord hi)]) =
      .ok (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 fun _ => 0)
        fun i => if (e.setWidth 32).getLsbD (mSrc cross lo hi i.val) then
          (vgprOf32 a).lane (mSrc cross lo hi i.val) else 0)) := by
  have hv : RjArith.validate 131072#64 0#64
      (RjArith.fpFlushInputDenormals ||| RjArith.fpFlushOutputDenormals) = .ok () := rfl
  cases cross <;>
  · simp only [plMirror, frame32, zeros32, Bool.false_eq_true, ↓reduceIte]
    frame_simp [RjArith.Api.rj_arith_v_permlane16_b32_w32, RjArith.Api.rj_arith_v_permlanex16_b32_w32,
      flags5, readExec32 he]
    unfold RjArith.Lane.permlaneWave32 RjArith.Lane.permlane
    frame_simp [hv, vgprOf32]
    simp only [hne, ↓reduceIte]
    rfl

theorem outLane_out1 (v : RjArith.Vgpr 32) (l : Nat) :
    outLane (RjArith.Lane.out1 "d" v) "d" l = v.lane l := by
  simp [outLane, outVgpr?, RjArith.Lane.out1, RjArith.MirrorOut.vgpr, RjArith.MirrorOut.single,
    RjArith.Output.vgpr, RjArith.OutOperand.exact]

theorem lane_mapExec (e : BitVec 32) (d : RjArith.Vgpr 32) (F : Fin 32 → BitVec 32) {l : Nat}
    (hl : l < 32) : (RjArith.Vgpr.mapExec e d F).lane l = if e.getLsbD l then F ⟨l, hl⟩ else d.lane l := by
  simp [RjArith.Vgpr.mapExec, RjArith.Vgpr.lane, hl]
  done

theorem lane_vgprOf32 (f : Nat → BitVec 32) {l : Nat} (hl : l < 32) : (vgprOf32 f).lane l = f l := by
  simp [vgprOf32, RjArith.Vgpr.lane, hl]

end RjIsa.Logic.Examples.Cdna5
