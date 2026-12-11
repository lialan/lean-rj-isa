-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Family

/-!
# Automated region proofs on gfx1250: the FP32 binary VFP family

The VFP classes whose tail is `execute_float_binary32` on a Wave32 entry (`floatBinary32`:
`v_add_f32`, `v_sub_f32`, `v_subrev_f32`, `v_min_num_f32`, `v_max_num_f32`, `v_minimum_f32`,
`v_maximum_f32`, e32 and e64), off the DPP16/DPP8 path and with a zero modifier word:

* `FlagsOk`, `flagsOk_mode`: the checks the entries make on their flags hold for the CU flags
  (Compatibility) with the FP32 controls of every MODE (`Glue.float32Flags`; the 32 cases of the
  round, denormal and IEEE bits are decided);
* `MirrorF m mods`: on every such flags word and nonempty EXEC the entry succeeds, reports no FP
  causes (`outCauses32` is 0, so the plain issue step applies: no TRAPSTS write, no pending ALU
  causes), and its `d` on the EXEC lanes does not depend on the destination's old value (the
  direct publication hands the entry the stored words, the staged one zeros). `mirrorF_add`, ...
  prove it from the entry's definition (`vfp_policy` for `binaryPolicy` entries, whose exact
  model is the FMA; `vfp_entry` for `binaryEntry` entries); the FP value itself stays the entry's
  (`vfpLane`), so a proof compares two programs that call the same entry on the same inputs.
  `V_MUL_F32` is not here: under Compatibility gfx1250 MUL reports FP causes;
* `exec_floatBinary32`, `exec_vfpTail`, `exec_vfpTail0`: the body on a `Ready` wave writes
  `wVfpB`: `vfpLane` on the EXEC lanes of the destination VGPR, for either publication path
  (`bulkWritableP`); `vfpTail` is the tail with the EXEC and semantics guards (ADD, SUB, SUBREV),
  `vfpTail0` the one without (MIN_NUM, MAX_NUM, MINIMUM, MAXIMUM);
* `instOk_vfpB`, `instOk_vfpB0`: the `InstOk` of such an instruction (`instOk_of_run`: a body
  result with allowances, no causes and no events); `vfp_body_rfl` checks that the class body is
  the tail (`kernelOf_off`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Operand (Rd Write failed execMaskP readLoc)
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Exec.Cdna5.Vfp (Call outCauses32 statusWords vgprs32 w1)

/-- The call frame of a `floatBinary32` entry call. -/
def vfpFrame (mods flags e : BitVec 64) (d va vb : Nat → BitVec 32) : RjArith.Frame :=
  .complete flags (some mods) (some e.toNat)
    ([("d", vgprs32 [d])] ++ [("a", w1 va), ("b", w1 vb)] ++ [] ++ statusWords ++
      [("mode", .ofWord mods)])

theorem vgprs32_one (f : Nat → BitVec 32) :
    vgprs32 [f] = RjArith.Operand.ofVgprs #v[vgprOf32 f] := by
  simp [vgprs32, RjArith.Operand.ofVgprs]

theorem g1250 : RjArith.Amdgpu.Fp32Target.gfx1250.isGfx1250 = true := rfl
theorem r1250 : RjArith.Amdgpu.Fp32Target.gfx1250.isRdna3 = false := rfl
theorem compatNeStrict : (RjArith.semCompatibility = RjArith.semStrict) = False := by
  simp only [eq_iff_iff, iff_false]; decide
theorem lookupStatus (x : RjArith.Operand) :
    List.lookup "excp_flag_user" (statusWords ++ [("mode", x)]) =
      some (RjArith.Operand.ofWord (0 : BitVec 32)) := rfl

/-- The flag facts the FP32 binary entries check, on the CU flags with the MODE controls. -/
structure FlagsOk (F : BitVec 64) : Prop where
  sem : F &&& RjArith.semanticsMask = RjArith.semCompatibility
  rep : RjArith.reportsFpStatus F = false
  vsem : RjArith.validateSemantics (RjArith.resolveCompatibility F RjArith.semStrict) = .ok ()
  rep2 : RjArith.reportsFpStatus (RjArith.resolveCompatibility F RjArith.semStrict) = false
  val : RjArith.validate (RjArith.resolveCompatibility F RjArith.semStrict) 0#64
      (RjArith.fpFlushInputDenormals ||| RjArith.fpFlushOutputDenormals ||| RjArith.fpIeeeMode |||
        RjArith.fpRoundMask) = .ok ()
  exact : RjArith.isExact (RjArith.resolveCompatibility F RjArith.semStrict) = true
  valF : RjArith.validate (RjArith.resolveCompatibility (RjArith.withoutFpStatus
      (RjArith.resolveCompatibility F RjArith.semStrict)) RjArith.semStrict) 0#64
      RjArith.kFmaGuestFpFlags = .ok ()
  repF : RjArith.reportsFpStatus (RjArith.resolveCompatibility (RjArith.withoutFpStatus
      (RjArith.resolveCompatibility F RjArith.semStrict)) RjArith.semStrict) = false
  exactF : RjArith.isExact (RjArith.resolveCompatibility (RjArith.withoutFpStatus
      (RjArith.resolveCompatibility F RjArith.semStrict)) RjArith.semStrict) = true
  strict : ¬ RjArith.semStrict <
      RjArith.resolveCompatibility F RjArith.semStrict &&& RjArith.semanticsMask

/-- Lane `l` of the entry's `d` on the call with a zero `d`. -/
def vfpLane (m : RjArith.Mirror) (mods F e : BitVec 64) (va vb : Nat → BitVec 32) (l : Nat) :
    BitVec 32 :=
  match m (vfpFrame mods F e zeroLanes va vb) with
  | .ok o => outLane o "d" l
  | .error _ => 0

/-- A `floatBinary32` entry that succeeds without causes and whose EXEC lanes of `d` do not depend
on the destination's old value. -/
def MirrorF (m : RjArith.Mirror) (mods : BitVec 64) : Prop :=
  ∀ (F e : BitVec 64) (d va vb : Nat → BitVec 32), FlagsOk F → e.toNat < 2 ^ 32 →
    e.setWidth 32 ≠ 0#32 →
    ∃ out, m (vfpFrame mods F e d va vb) = .ok out ∧ outCauses32 out = 0 ∧
      ∀ l < 32, e.getLsbD l = true → outLane out "d" l = vfpLane m mods F e va vb l

theorem mirrorF_of {m : RjArith.Mirror} {mods : BitVec 64}
    (h : ∀ (F e : BitVec 64) (va vb : Nat → BitVec 32), FlagsOk F → e.toNat < 2 ^ 32 →
      e.setWidth 32 ≠ 0#32 → ∃ (G : Fin 32 → BitVec 32) (W : BitVec 32), ∀ d : Nat → BitVec 32,
      m (vfpFrame mods F e d va vb) = .ok (RjArith.Api.fpBinaryOut F "excp_flag_user" 0
        { d := RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d) G, written := W, causes := 0 })) :
    MirrorF m mods := by
  intro F e d va vb hF he hne
  obtain ⟨G, W, hG⟩ := h F e va vb hF he hne
  refine ⟨_, hG d, ?_, fun l hl hel => ?_⟩
  · simp [outCauses32, RjArith.Api.fpBinaryOut, outStatus, outWord]
  · unfold vfpLane
    rw [hG zeroLanes]
    simp [outLane, outVgpr?, RjArith.Api.fpBinaryOut, lane_mapExec _ _ _ hl, setWidth_getLsbD hl,
      hel]

/-- Unfold a `binaryPolicy` FP32 entry on its frame (`mirrorF_of`). -/
macro "vfp_policy" e:term : tactic => `(tactic| (
  refine mirrorF_of fun F _ va vb h he hne => ?_
  apply Exists.intro
  apply Exists.intro
  intro d
  simp only [vfpFrame, w1, vgprs32_one]
  frame_simp [$e:term, readExec32 he, lookupStatus]
  unfold RjArith.Amdgpu.Fp.binaryPolicy RjArith.Amdgpu.Fp.binaryPolicyG
    RjArith.Amdgpu.Fp.binaryPolicyCoreG RjArith.Amdgpu.Fp.binaryG RjArith.Dpp.dispatch
    RjArith.Amdgpu.Fp.binaryBodyG
  simp [h.sem, h.rep, h.vsem, h.rep2, h.val, h.exact, hne, g1250, r1250, compatNeStrict,
    RjArith.Amdgpu.Fp.BinaryOp.isArithmetic]
  try unfold RjArith.Amdgpu.Fp.subtractExactG
  unfold RjArith.Amdgpu.Fp.binaryExactG RjArith.Amdgpu.Fp.fmaEntryG RjArith.Amdgpu.Fp.fmaWithDppG
    RjArith.Amdgpu.Fp.fmaCoreG RjArith.Dpp.dispatch RjArith.Amdgpu.Fp.fmaExact
  simp [hne, r1250, h.valF, h.repF, h.exactF, RjArith.aluNegA, RjArith.aluNegB, RjArith.aluAbsB,
    RjArith.kFma32InstructionFlags, RjArith.aluNegC, RjArith.aluAbsA, RjArith.aluAbsC,
    RjArith.aluOmodMask, RjArith.aluClamp]
  rfl))

/-- Unfold a `binaryEntry` FP32 entry (`strictPrologue`, then `binary`) on its frame. -/
macro "vfp_entry" e:term : tactic => `(tactic| (
  refine mirrorF_of fun F _ va vb h he hne => ?_
  apply Exists.intro
  apply Exists.intro
  intro d
  simp only [vfpFrame, w1, vgprs32_one]
  frame_simp [$e:term, readExec32 he, lookupStatus]
  unfold RjArith.Amdgpu.Fp.binaryEntry RjArith.Amdgpu.Fp.strictPrologue RjArith.Amdgpu.Fp.binaryG
    RjArith.Dpp.dispatch RjArith.Amdgpu.Fp.binaryBodyG
  simp [h.vsem, h.rep2, h.val, h.exact, h.strict, hne, g1250, r1250,
    RjArith.Amdgpu.Fp.BinaryOp.isArithmetic]
  rfl))

theorem mirrorF_add : MirrorF RjArith.Api.rj_arith_v_add_f32_w32_gfx1250 0 := by
  vfp_policy RjArith.Api.rj_arith_v_add_f32_w32_gfx1250

theorem mirrorF_sub : MirrorF RjArith.Api.rj_arith_v_sub_f32_w32_gfx1250 0 := by
  vfp_policy RjArith.Api.rj_arith_v_sub_f32_w32_gfx1250

theorem mirrorF_subrev : MirrorF RjArith.Api.rj_arith_v_subrev_f32_w32_gfx1250 0 := by
  vfp_policy RjArith.Api.rj_arith_v_subrev_f32_w32_gfx1250

theorem mirrorF_minNum : MirrorF RjArith.Api.rj_arith_v_min_num_f32_w32_gfx1250 0 := by
  vfp_entry RjArith.Api.rj_arith_v_min_num_f32_w32_gfx1250

theorem mirrorF_maxNum : MirrorF RjArith.Api.rj_arith_v_max_num_f32_w32_gfx1250 0 := by
  vfp_entry RjArith.Api.rj_arith_v_max_num_f32_w32_gfx1250

theorem mirrorF_minimum : MirrorF RjArith.Api.rj_arith_v_minimum_f32_w32_gfx1250 0 := by
  vfp_entry RjArith.Api.rj_arith_v_minimum_f32_w32_gfx1250

theorem mirrorF_maximum : MirrorF RjArith.Api.rj_arith_v_maximum_f32_w32_gfx1250 0 := by
  vfp_entry RjArith.Api.rj_arith_v_maximum_f32_w32_gfx1250

theorem and3_cases (mode : BitVec 32) :
    mode &&& 3 = 0 ∨ mode &&& 3 = 1 ∨ mode &&& 3 = 2 ∨ mode &&& 3 = 3 := by
  have h : (mode &&& 3).toNat < 4 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h' : (mode &&& 3).toNat = 0 ∨ (mode &&& 3).toNat = 1 ∨ (mode &&& 3).toNat = 2 ∨
      (mode &&& 3).toNat = 3 := by omega
  rcases h' with h' | h' | h' | h'
  · exact .inl (BitVec.eq_of_toNat_eq h')
  · exact .inr (.inl (BitVec.eq_of_toNat_eq h'))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h')))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq h')))

/-- The FP32 controls of every MODE pass the checks. -/
theorem flagsOk_mode (mode : BitVec 32) :
    FlagsOk (Glue.float32Flags mode cfg.arithmeticFlags false) := by
  unfold Glue.float32Flags
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases and3_cases mode with h | h | h | h <;> rw [h] <;>
    cases mode.getLsbD 4 <;> cases mode.getLsbD 5 <;> cases mode.getLsbD 9 <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩


/-- A source's lanes as `srcInput32P` hands them to an entry: the lanes of the mask below 32,
0 elsewhere. -/
def maskL (m : BitVec 64) (v : Nat → BitVec 32) (l : Nat) : BitVec 32 :=
  if l < 32 ∧ m.getLsbD l = true then v l else 0

section
variable {s : WaveState cfg}

theorem readLanesAux_mask {o : Opnd} {v : Nat → BitVec 32} (h : LaneSrc s o v) (m : BitVec 64) :
    ∀ ls : List Nat, (readLanesAux cfg o m ls).run (readLoc s) =
      (fun k => if k ∈ ls ∧ m.getLsbD k = true then v k else 0, [])
  | [] => by simp [readLanesAux]
  | l :: ls => by
    have ih := readLanesAux_mask h m ls
    have e : (readLanesAux cfg o m (l :: ls)).run (readLoc s) =
        (fun k => if k = l then (if m.getLsbD l = true then v l else 0)
          else (if k ∈ ls ∧ m.getLsbD k = true then v k else 0), []) := by
      by_cases hl : m.getLsbD l = true
      · simp [readLanesAux, hl, h l, ih]
      · simp [readLanesAux, hl, ih]
    rw [e]
    congr 1
    funext k
    by_cases hk : k = l
    · subst hk; simp
    · simp [hk]

theorem srcInput_mask {o : Opnd} {v : Nat → BitVec 32} (h : LaneSrc s o v) (m : BitVec 64) :
    (srcInput32P cfg { o } m).run (readLoc s) = (maskL m v, []) := by
  by_cases hm : m = 0
  · subst hm
    simp only [srcInput32P, vectorInput32P, beq_self_eq_true, ↓reduceIte, Rd.run_pure',
      Prod.mk.injEq, and_true]
    funext k
    simp [maskL]
  · have hm' : (m == 0) = false := by simpa using hm
    simp only [srcInput32P, vectorInput32P, hm', Bool.false_eq_true, ↓reduceIte]
    rw [readLanesAux_mask h m]
    simp only [Prod.mk.injEq, and_true]
    funext k
    simp [maskL, show cfg.lanes = 32 from rfl]

theorem simdBase_vgpr (hb : s.vgprMsbMode = 0) {o : Opnd} {r : Nat} (h : vgprOf? o = some r) :
    (simdVgprBaseP cfg o true).run (readLoc s) = some r := by
  obtain ⟨hr, -, -, hp, hpd, hoff, -⟩ := vgprOf?_spec h
  simp [simdVgprBaseP, resolvedVgprOffsetExecP, hr, hp, hpd, resolvedVgprOffsetP, hoff,
    RjIsa.Operand.Cdna5.applyGprIdxP_run_cdna5 (c := cfg) rfl,
    RjIsa.Operand.Cdna5.vgprMsbForRoleP_run, msb0 hb]

end

theorem regWords32_one (r : Nat) (M : BitVec 64) (val : Nat → Nat → BitVec 32) :
    RjIsa.Exec.Cdna5.Vfp.regWords32 cfg r M val 1 = vWrites r M (val 0) (List.range 32) := by
  simp [RjIsa.Exec.Cdna5.Vfp.regWords32, vWrites, show cfg.lanes = 32 from rfl]

theorem outLaneReg_zero (o : RjArith.MirrorOut) (n : String) :
    RjIsa.Exec.Vfp.outLaneReg o n 0 = outLane o n := rfl

theorem failed_vWrites (r : Nat) (M : BitVec 64) (F : Nat → BitVec 32) (ls : List Nat) :
    failed (vWrites r M F ls) = false := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [vWrites_cons]
    unfold failed at ih ⊢
    rw [List.any_append, ih]
    split <;> simp [Write.isError, Write.word]

theorem regs32_one (r : Nat) (g : RjIsa.Operand.Loc → BitVec 64) :
    (RjIsa.Exec.Cdna5.Vfp.regs32 cfg r 1).run g =
      [(RjIsa.Exec.Cdna5.Vfp.regLanes r (List.range 32)).run g] := by
  simp [RjIsa.Exec.Cdna5.Vfp.regs32, show cfg.lanes = 32 from rfl]

section
variable {s : WaveState cfg}

theorem exec_floatBinary32 (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {mods : BitVec 64} {dst a b : Opnd} {r : Nat}
    {va vb : Nat → BitVec 32} (hd : vgprOf? dst = some r) (ha : LaneSrc s a va)
    (hbs : LaneSrc s b vb) (hm : MirrorF m mods) (h0 : execOf s ≠ 0) :
    ∃ res : Result, (ExceptT.run (Glue.Cdna5.Vfp.floatBinary32 cfg ⟨name, m⟩ cfg.arithmeticFlags
      mods dst { o := a } { o := b } false false)).run (readLoc s) = .ok res ∧
      res.writes = vWrites r (execOf s) (vfpLane m mods
        (Glue.float32Flags (s.readCell .mode) cfg.arithmeticFlags false) (execOf s)
        (maskL (execOf s) va) (maskL (execOf s) vb)) (List.range 32) ∧
      res.causes = 0 ∧ res.events = [] := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have h0' : (execOf s == 0) = false := by simpa using h0
  have hwm0 : (execOf s &&& s.vgprWriteMaskView == 0) = false := by rw [hwm]; exact h0'
  unfold Glue.Cdna5.Vfp.floatBinary32
  simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte,
    RjIsa.Operand.vgprWriteMaskP_run_state, RjIsa.Operand.getCell_run, Glue.Cdna5.Vfp.vin32,
    bm15, srcInput_mask ha, srcInput_mask hbs, failed_nil, List.append_nil, Bool.false_and,
    hwm0]
  rw [hwm]
  have hw32 : (cfg.waveSize != .w32) = false := rfl
  unfold Glue.Cdna5.Vfp.runCall Glue.Cdna5.Vfp.publish
  generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
  simp only [run_bindX, run_liftRd, hw32, Bool.false_eq_true, ↓reduceIte, failed_nil, bm15,
    Bool.true_or, Bool.true_and, hD, simdBase_vgpr hb hd, Option.getD_some]
  have hF := flagsOk_mode (s.readCell .mode)
  cases D
  · obtain ⟨out, hout, hc, hl⟩ := hm _ (execOf s) (fun _ => 0) (maskL (execOf s) va)
      (maskL (execOf s) vb) hF (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    simp only [Bool.false_eq_true, ↓reduceIte, run_bindX, run_pureX, Cdna5.Vfp.Call.initD,
      Cdna5.Vfp.invoke]
    erw [callMirror_ok hout]
    simp only [failed_nil, Bool.false_eq_true, ↓reduceIte, run_bindX, run_liftRd,
      writeLanesBytesP_vgpr hb hd, hwm, run_pureX, failed_vWrites, Bool.not_false, hc,
      beq_self_eq_true, List.nil_append, List.append_nil]
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    apply vWrites_congr
    intro l hl' he
    exact hl l (List.mem_range.1 hl') he
  · obtain ⟨out, hout, hc, hl⟩ := hm _ (execOf s)
      ((RjIsa.Exec.Cdna5.Vfp.regLanes r (List.range 32)).run (readLoc s))
      (maskL (execOf s) va) (maskL (execOf s) vb) hF (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    simp only [↓reduceIte, run_bindX, run_liftRd, RjIsa.Operand.vgprWriteMaskP_run_state, hwm,
      regs32_one, Cdna5.Vfp.Call.initD, Cdna5.Vfp.invoke]
    erw [callMirror_ok hout]
    simp only [run_pureX, regWords32_one, failed_vWrites, Bool.not_false, hc, ↓reduceIte,
      beq_self_eq_true, List.nil_append, List.append_nil]
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    apply vWrites_congr
    intro l hl' he
    exact hl l (List.mem_range.1 hl') he

end

/-! ## The class bodies -/

/-- The modifier dispatch of a VFP class body off the DPP16/DPP8 selectors, without static
diagnostics: the tail on the decoded sources. -/
theorem kernelOf_off (c : WaveConfig) (i : Inst) (name : String) (disp : RjIsa.Exec.Cdna5.Vfp.Disp)
    (spec : RjIsa.Exec.Cdna5.Dpp.Spec) (tail : WaveConfig → Inst → Dpp.Ctx → List Src → Body)
    (iu reserved : Decode.Cdna5.DecodedInst → Bool) (overlap : Bool)
    (h : Hand.Cdna5.Dpp.isModifierPath { cls := i.cls, words := i.words } = false)
    (hu : iu { cls := i.cls, words := i.words } = false)
    (hr : reserved { cls := i.cls, words := i.words } = false) (ho : overlap = false) :
    Glue.Cdna5.Vfp.kernelOf c i name disp spec tail iu reserved overlap =
      tail c i Dpp.Ctx.plain (Src.ofList i.srcs) := by
  have h' : (({ cls := i.cls, words := i.words } : Decode.Cdna5.DecodedInst).get "src0" == 250) =
      false := by
    simp only [Hand.Cdna5.Dpp.isModifierPath, isDppSrc0, Bool.or_eq_false_iff] at h
    exact h.1.1
  unfold Glue.Cdna5.Vfp.kernelOf
  cases disp <;> simp [Hand.Cdna5.Dpp.body, h, h', hu, hr, ho]

/-- The tail of a `floatBinary32` class (`execute_impl` after the modifier dispatch): nothing on
an empty EXEC, strict semantics rejected, then the helper. -/
def vfpTail (name : String) (m : RjArith.Mirror) (mods : BitVec 64) (dst : Opnd) (a b : Src) :
    Body :=
  liftRd (execMaskP cfg) >>= fun exec =>
  if exec == 0 then RjIsa.Exec.Vfp.noOp else
  let semantics : BitVec 64 := cfg.arithmeticFlags &&& RjArith.semanticsMask
  if ((semantics == RjArith.semStrict) || (semantics == RjArith.semStrictWithFpStatus)) then
    RjIsa.Exec.Hand.Cdna4.Vfp.rejectUnsupported
  else
    Glue.Cdna5.Vfp.floatBinary32 cfg ⟨name, m⟩ (flags := cfg.arithmeticFlags) (mods := mods)
      (dst := dst) (a := a) (b := b) (rdna3 := false) (compatMul := false)

/-- The FP32 controls of a wave's MODE. -/
def vfpFlags (s : WaveState cfg) : BitVec 64 :=
  Glue.float32Flags (s.readCell .mode) cfg.arithmeticFlags false

/-- Lane `l` of a source value as the entry receives it (`maskL`). -/
def maskV (e : BitVec 64) (x : BitVec 32) (l : Nat) : BitVec 32 :=
  if l < 32 ∧ e.getLsbD l = true then x else 0

/-- `floatBinary32` of entry `m` (modifier word `mods`) of sources `a`, `b` into VGPR `r`: the
entry's `d` on the EXEC lanes, from the MODE controls (`vfpFlags`) and the sources on the EXEC
lanes. The sources are lane functions with the lane in the body, so that `lane_simp` rewrites
their reads. -/
def wVfpB (r : Nat) (m : RjArith.Mirror) (mods : BitVec 64) (a b : SrcK) (s : WaveState cfg) :
    List Write :=
  vWrites r (execOf s) (vfpLane m mods (vfpFlags s) (execOf s)
    (fun l => maskV (execOf s) (srcV s a l) l) (fun l => maskV (execOf s) (srcV s b l) l))
    (List.range 32)

theorem plain_wVfpB {r : Nat} (hr : r < 1024) (m : RjArith.Mirror) (mods : BitVec 64) (a b : SrcK)
    (s : WaveState cfg) : PlainW (wVfpB r m mods a b s) :=
  plainW_vWrites_range hr _ _

section
variable {s : WaveState cfg}

theorem exec_vfpTail (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {mods : BitVec 64} {dst a b : Opnd} {r : Nat}
    {ka kb : SrcK} (hd : vgprOf? dst = some r) (ha : SrcIs a ka) (hbs : SrcIs b kb)
    (hm : MirrorF m mods) :
    ∃ res : Result, (ExceptT.run (vfpTail name m mods dst { o := a } { o := b })).run (readLoc s) =
      .ok res ∧ res.writes = wVfpB r m mods ka kb s ∧ res.causes = 0 ∧ res.events = [] := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · refine ⟨{ writes := [] }, ?_, ?_, rfl, rfl⟩
    · unfold vfpTail
      simp only [run_bindX, run_liftRd, hex, h0, beq_self_eq_true, ↓reduceIte]
      rfl
    · exact (vWrites_zero _ _ _ _ fun l => by rw [h0]; simp).symm
  · have h0' : (execOf s == 0) = false := by simpa using h0
    have hsem : ((cfg.arithmeticFlags &&& RjArith.semanticsMask == RjArith.semStrict) ||
        (cfg.arithmeticFlags &&& RjArith.semanticsMask == RjArith.semStrictWithFpStatus)) =
        false := rfl
    obtain ⟨res, hrun, hw, hc, he⟩ := exec_floatBinary32 (name := name) hb hwm hd
      (laneSrc_srcIs hb ha) (laneSrc_srcIs hb hbs) hm h0
    refine ⟨res, ?_, hw, hc, he⟩
    unfold vfpTail
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, hsem]
    exact hrun

/-- The tail of a `floatBinary32` class without the EXEC and semantics guards (`V_MIN_NUM_F32`,
`V_MAX_NUM_F32`, `V_MINIMUM_F32`, `V_MAXIMUM_F32`): the helper, which writes nothing on an empty
EXEC itself. -/
def vfpTail0 (name : String) (m : RjArith.Mirror) (mods : BitVec 64) (dst : Opnd) (a b : Src) :
    Body :=
  Glue.Cdna5.Vfp.floatBinary32 cfg ⟨name, m⟩ (flags := cfg.arithmeticFlags) (mods := mods)
    (dst := dst) (a := a) (b := b) (rdna3 := false) (compatMul := false)

theorem exec_vfpTail0 (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {mods : BitVec 64} {dst a b : Opnd} {r : Nat}
    {ka kb : SrcK} (hd : vgprOf? dst = some r) (ha : SrcIs a ka) (hbs : SrcIs b kb)
    (hm : MirrorF m mods) :
    ∃ res : Result, (ExceptT.run (vfpTail0 name m mods dst { o := a } { o := b })).run (readLoc s) =
      .ok res ∧ res.writes = wVfpB r m mods ka kb s ∧ res.causes = 0 ∧ res.events = [] := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · refine ⟨{ writes := [] }, ?_, ?_, rfl, rfl⟩
    · unfold vfpTail0 Glue.Cdna5.Vfp.floatBinary32
      simp only [run_bindX, run_liftRd, hex, h0, beq_self_eq_true, ↓reduceIte]
      rfl
    · exact (vWrites_zero _ _ _ _ fun l => by rw [h0]; simp).symm
  · exact exec_floatBinary32 (name := name) hb hwm hd (laneSrc_srcIs hb ha) (laneSrc_srcIs hb hbs)
      hm h0

end

/-- An instruction whose body yields `W s` without ALU causes or events on every `Ready` state. -/
theorem instOk_of_run {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {W : WaveState cfg → List Write}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (hb : ∀ s : WaveState cfg, Ready s → ∃ res : Result, bodyRun d s = .ok res ∧
      res.writes = W s ∧ res.causes = 0 ∧ res.events = [])
    (hw : ∀ s : WaveState cfg, PlainW (W s)) : InstOk b code k n W := by
  refine ⟨hk, fun s hr hpc => ⟨hw s, ?_⟩⟩
  obtain ⟨res, hrun, hwr, hc, he⟩ := hb s hr
  have hok : BodyOk d s := BodyOk.of_run hrun hc he (hwr ▸ hw s)
  rw [step_alu hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz hok,
    writesOf_of_run hrun, hwr]

/-- A `floatBinary32` instruction of an entry without causes (`MirrorF`). -/
theorem instOk_vfpB {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {mods : BitVec 64} {dst a c : Opnd} {r : Nat}
    {ka kc : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorF m mods)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = vfpTail name m mods dst { o := a } { o := c })
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) (hc : SrcIs c kc) :
    InstOk b code k n (wVfpB r m mods ka kc) :=
  instOk_of_run hp hk hs hd hsz
    (fun s hr => by
      obtain ⟨res, hrun, hw, hc', he⟩ := exec_vfpTail (name := name) hr.bank hr.wmEq hdst ha hc hm
      exact ⟨res, bodyRun_of hf hkern hsalu (by rw [hbody]; exact hrun), hw, hc', he⟩)
    (plain_wVfpB (vgprOf?_lt hdst) m mods ka kc)

/-- `instOk_vfpB` for a class whose tail has no EXEC and semantics guards (`vfpTail0`). -/
theorem instOk_vfpB0 {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {mods : BitVec 64} {dst a c : Opnd} {r : Nat}
    {ka kc : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorF m mods)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = vfpTail0 name m mods dst { o := a } { o := c })
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) (hc : SrcIs c kc) :
    InstOk b code k n (wVfpB r m mods ka kc) :=
  instOk_of_run hp hk hs hd hsz
    (fun s hr => by
      obtain ⟨res, hrun, hw, hc', he⟩ := exec_vfpTail0 (name := name) hr.bank hr.wmEq hdst ha hc hm
      exact ⟨res, bodyRun_of hf hkern hsalu (by rw [hbody]; exact hrun), hw, hc', he⟩)
    (plain_wVfpB (vgprOf?_lt hdst) m mods ka kc)

/-- A VFP class body off the modifier path, as its tail (`kernelOf_off`). -/
macro "vfp_body_rfl" : tactic => `(tactic| first
  | (rw [kernelOf_off _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl]; rfl)
  | rfl)

end RjIsa.Logic.Cdna5.Auto
