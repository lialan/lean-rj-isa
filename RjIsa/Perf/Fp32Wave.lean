-- SPDX-License-Identifier: MIT
import RjIsa.Perf.Fp32Lane
import RjArith.Amdgpu.Fp.Binary
import RjArith.Amdgpu.Fp.FmaFamily

/-!
# Wave64 binary32 kernels on machine words (plan Phase 6, P108)

Lanes are independent: a Wave64 kernel that runs its two Wave32 halves with lane-wise operations
is the lane-wise operation on the whole wave (`ofHalves_mapExec`). With controls that need no DPP
or SDWA routing and pass validation, the exact ADD, MUL and FMA entries are `Vgpr.mapExec` of
`fmaInstructionValue`; the fast kernels test those controls on words and run `fmaLaneU` over the
wave (`mapExecU`), falling back to the specification otherwise.
-/

namespace RjIsa.Perf.Fp32

open RjArith RjArith.Float RjArith.Amdgpu RjArith.Amdgpu.Fp

/-! ## Lane independence -/

theorem lane_of_lt {n : Nat} (a : Vgpr n) (i : Nat) (h : i < n) : a.lane i = a[i] := by
  simp [Vgpr.lane, h]

theorem execHalf_getElem (exec : BitVec 64) (h i : Nat) (hi : i < 32) (hh : h < 2) :
    (execHalf exec h)[i] = exec[32 * h + i]'(by omega) := by
  simp only [execHalf, BitVec.getElem_extractLsb']
  exact BitVec.getLsbD_eq_getElem (by omega)

theorem ofHalves_mapExec (exec : BitVec 64) (d : Vgpr 64) (G : Nat → BitVec 32) :
    Vgpr.ofHalves (Vgpr.mapExec (execHalf exec 0) (d.half 0) (fun i => G i.val))
      (Vgpr.mapExec (execHalf exec 1) (d.half 1) (fun i => G (32 + i.val))) =
    Vgpr.mapExec exec d (fun i => G i.val) := by
  apply Vector.ext
  intro i hi
  simp only [Vgpr.ofHalves, Vgpr.mapExec, Vgpr.half, Vector.getElem_ofFn]
  by_cases h : i < 32
  · simp only [h, ↓reduceIte, Vgpr.lane, Vector.getElem_ofFn, dite_true]
    rw [execHalf_getElem exec 0 i h (by decide)]
    simp [h, hi]
  · have h1 : i - 32 < 32 := by omega
    simp only [h, ↓reduceIte, Vgpr.lane, h1, Vector.getElem_ofFn, dite_true]
    rw [execHalf_getElem exec 1 (i - 32) h1 (by decide)]
    have h2 : 32 * 1 + (i - 32) = i := by omega
    have h3 : 32 + (i - 32) = i := by omega
    simp [h2, h3, hi]

theorem execHalf_append (exec : BitVec 64) : execHalf exec 1 ++ execHalf exec 0 = exec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  simp only [execHalf, BitVec.extractLsb'_toNat]
  have := exec.isLt
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show (exec.toNat / 2 ^ 32 % 2 ^ 32) * 2 ^ 32 ||| exec.toNat / 2 ^ 0 % 2 ^ 32 = exec.toNat
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

/-! ## Words for EXEC and lanes -/

/-- Lane `i` of an EXEC word. -/
@[inline] def execBit (exec : UInt64) (i : Nat) : Bool := (exec >>> i.toUInt64) &&& 1 != 0

theorem execBit_eq (exec : BitVec 64) (i : Nat) (hi : i < 64) :
    execBit (UInt64.ofBitVec exec) i = exec[i] := by
  unfold execBit
  have h1 : ((UInt64.ofBitVec exec >>> i.toUInt64) &&& 1).toNat = exec.toNat / 2 ^ i % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
    have : i.toUInt64.toNat % 64 = i := by simp; omega
    rw [this]; rfl
  rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff,
    bne_iff_ne, decide_eq_true_iff, ne_eq, toNat_eq_zero_iff, h1]
  omega

/-! ## Validation on words -/

/-- `validate … = .ok ()` as a test. -/
def okB (x : Except RjError Unit) : Bool :=
  match x with
  | .ok _ => true
  | .error _ => false

theorem okB_eq {x : Except RjError Unit} (h : okB x = true) : x = .ok () := by
  cases x with
  | ok u => rfl
  | error e => simp [okB] at h

/-- The test of `validate` on words. -/
@[inline] def validateU (flags m s : UInt64) : Bool :=
  !(flags &&& ~~~((0xf ||| 0x70000 ||| 0x80000) ||| s) != 0 || (3 : UInt64) < flags &&& 0xf ||
    m != 0 || (0x30000 : UInt64) < flags &&& 0x70000)

/-- `validate` on words. -/
def validateFast (flags unsupportedInstructionFlags supportedFpFlags : BitVec 64) :
    Except RjError Unit :=
  if validateU (UInt64.ofBitVec flags) (UInt64.ofBitVec unsupportedInstructionFlags)
      (UInt64.ofBitVec supportedFpFlags) then .ok ()
  else .error .invalidFlags

@[csimp] theorem validate_fast : @validate = @validateFast := by
  funext flags m s
  have h : validateU (UInt64.ofBitVec flags) (UInt64.ofBitVec m) (UInt64.ofBitVec s) =
      !(flags &&& ~~~((cpuLevelMask ||| semanticsMask ||| fp16Ovfl) ||| s) != 0 ||
        decide (cpuX86_64Zen4 < flags &&& cpuLevelMask) || m != 0 ||
        decide (semStrictWithFpStatus < flags &&& semanticsMask)) := rfl
  unfold validateFast validate
  rw [h]
  split <;> rename_i hc <;> simp_all

/-! ## Lane loops -/

/-- `Array.ofFn.go`, specialized by the compiler at each call. -/
@[specialize] def ofFnGo {α : Type} {n : Nat} (f : Fin n → α) (acc : Array α) :
    (i : Nat) → i ≤ n → Array α
  | i + 1, h =>
    ofFnGo f (acc.push (f ⟨n - i - 1,
      Nat.lt_of_lt_of_le (Nat.sub_one_lt (Nat.sub_ne_zero_iff_lt.mpr h)) (Nat.sub_le n i)⟩)) i
      (Nat.le_of_succ_le h)
  | 0, _ => acc

theorem ofFnGo_eq {α : Type} {n : Nat} (f : Fin n → α) (acc : Array α) (i : Nat) (h : i ≤ n) :
    ofFnGo f acc i h = Array.ofFn.go f acc i h := by
  induction i generalizing acc with
  | zero => rfl
  | succ i ih =>
    rw [ofFnGo, Array.ofFn.go]
    exact ih _ _

/-- `Vector.ofFn` through `ofFnGo`. -/
@[inline] def vecOfFn {n : Nat} (f : Fin n → BitVec 32) : Vgpr n :=
  ⟨ofFnGo f (Array.emptyWithCapacity n) n (Nat.le_refl n), by
    rw [ofFnGo_eq]; exact Array.size_ofFn⟩

theorem vecOfFn_eq {n : Nat} (f : Fin n → BitVec 32) : vecOfFn f = Vector.ofFn f := by
  apply Vector.toArray_inj.1
  exact ofFnGo_eq _ _ _ _

/-! ## The exact FMA under valid controls -/

/-- The RDNA3 OMOD gate of `fmaCoreG` without DX9. -/
def fmaCoreInst (t : Fp32Target) (g : GuestFp) (inst : BitVec 64) : BitVec 64 :=
  if t.isRdna3 then rdna3OutputModifiers { g with flushOut := g.flushOut || false } inst else inst

theorem fmaWithDppG_exact (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (e : BitVec 32)
    (inst : BitVec 64) (D A B C : Vgpr 32)
    (hv : validate flags ((inst &&& 0xffffffff) &&& ~~~kFma32InstructionFlags)
      (kFmaGuestFpFlags ||| if t.isRdna3 then fpDx10ClampOff else 0) = .ok ())
    (hd : (inst >>> 32 != 0) = false) (hs : reportsFpStatus flags = false)
    (hx : isExact flags = true) :
    fmaWithDppG t false flags g e inst D A B C =
      .ok (Vgpr.mapExec e D fun i =>
        fmaInstructionValue A[i] B[i] C[i] g (fmaCoreInst t g inst) t false) := by
  unfold fmaWithDppG Dpp.dispatch fmaCoreG fmaExact fmaCoreInst
  simp only [hv, hd, hs, hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
    bind, Except.bind, pure, Except.pure]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst he
    rw [Vgpr.mapExec_zero]
  · rfl

/-- ADD as FMA: B's modifiers move to C (`binaryExactG false`). -/
def addInst (inst : BitVec 64) : BitVec 64 :=
  (inst &&& ~~~(aluAbsB ||| aluNegB)) ||| ((inst &&& (aluAbsB ||| aluNegB)) <<< 1)

/-- The FMA flags of the binary family (`fmaEntryG` on `withoutFpStatus`). -/
def fmaFlags (flags : BitVec 64) : BitVec 64 :=
  resolveCompatibility (withoutFpStatus flags) semStrict

theorem binaryExactG_add (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (e : BitVec 32)
    (inst : BitVec 64) (D A B : Vgpr 32)
    (hv : validate (fmaFlags flags) ((addInst inst &&& 0xffffffff) &&& ~~~kFma32InstructionFlags)
      (kFmaGuestFpFlags ||| if t.isRdna3 then fpDx10ClampOff else 0) = .ok ())
    (hd : (addInst inst >>> 32 != 0) = false) (hs : reportsFpStatus (fmaFlags flags) = false)
    (hx : isExact (fmaFlags flags) = true) :
    binaryExactG false t flags g e inst D A B =
      .ok ⟨Vgpr.mapExec e D fun i =>
        fmaInstructionValue A[i] 0x3f800000 B[i] g (fmaCoreInst t g (addInst inst)) t false, e, 0⟩ := by
  unfold binaryExactG fmaEntryG
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold fmaFlags addInst at *
  rw [fmaWithDppG_exact t _ g e _ D A _ B hv hd hs hx]
  simp only [bind, Except.bind, pure, Except.pure, Fin.getElem_fin, Vector.getElem_replicate]

/-- The guest FP controls `binaryBodyG` validates. -/
def binaryFpFlags (t : Fp32Target) : BitVec 64 :=
  fpFlushInputDenormals ||| fpFlushOutputDenormals ||| fpIeeeMode ||| fpRoundMask |||
    if t.isRdna3 then fpDx10ClampOff else 0

/-- The instruction controls `binaryBodyG` accepts. -/
def binaryKnown : BitVec 64 :=
  aluNegA ||| aluNegB ||| aluAbsA ||| aluAbsB ||| aluOmodHalf ||| aluClamp

/-- The RDNA3 OMOD gate of `binaryBodyG`. -/
def binaryInst (t : Fp32Target) (g : GuestFp) (inst : BitVec 64) : BitVec 64 :=
  if t.isRdna3 then rdna3OutputModifiers g inst else inst

theorem binaryBodyG_add (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (e : BitVec 32)
    (inst : BitVec 64) (D A B : Vgpr 32)
    (hv1 : validate flags (inst &&& ~~~binaryKnown) (binaryFpFlags t) = .ok ())
    (hx1 : isExact flags = true)
    (hv : validate (fmaFlags flags) ((addInst (binaryInst t g inst) &&& 0xffffffff) &&&
      ~~~kFma32InstructionFlags) (kFmaGuestFpFlags ||| if t.isRdna3 then fpDx10ClampOff else 0) =
      .ok ())
    (hd : (addInst (binaryInst t g inst) >>> 32 != 0) = false)
    (hs : reportsFpStatus (fmaFlags flags) = false) (hx : isExact (fmaFlags flags) = true) :
    binaryBodyG .add t flags g e inst D A B =
      .ok ⟨Vgpr.mapExec e D fun i => fmaInstructionValue A[i] 0x3f800000 B[i] g
        (fmaCoreInst t g (addInst (binaryInst t g inst))) t false, e, 0⟩ := by
  unfold binaryBodyG
  unfold binaryKnown binaryFpFlags at hv1
  simp only [hv1, hx1, bind, Except.bind, pure, Except.pure, BinaryOp.isArithmetic,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_true]
  rw [show (if t.isRdna3 = true then rdna3OutputModifiers g inst else inst) = binaryInst t g inst
    from rfl]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst he
    rw [Vgpr.mapExec_zero]
    rfl
  · exact binaryExactG_add t flags g e _ D A B hv hd hs hx

theorem binaryG_body (op : BinaryOp) (t : Fp32Target) (flags : BitVec 64) (g : GuestFp)
    (e : BitVec 32) (inst : BitVec 64) (D A B : Vgpr 32) (hs : reportsFpStatus flags = false)
    (hd : (inst >>> 32 != 0) = false) :
    binaryG op t flags g e inst D A B = binaryBodyG op t flags g e inst D A B := by
  unfold binaryG Dpp.dispatch
  simp only [hs, hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
    Except.pure]

/-! ## Lifting a lane-wise Wave32 kernel to Wave64 -/

theorem binaryWave64G_lanes (op : BinaryOp) (t : Fp32Target) (flags : BitVec 64) (g : GuestFp)
    (exec inst : BitVec 64) (d a b : Vgpr 64) (G : BitVec 32 → BitVec 32 → BitVec 32)
    (hrun : ∀ e D A B, binaryG op t flags g e inst D A B =
      .ok ⟨Vgpr.mapExec e D (fun i => G A[i] B[i]), e, 0⟩)
    (hdpp : (inst &&& dpp16 == 0) = true) :
    binaryWave64G op t flags g exec inst d a b =
      .ok ⟨Vgpr.mapExec exec d (fun i => G a[i] b[i]), exec, 0⟩ := by
  have hh : ∀ h, Dpp.halfWaveFlags inst h = inst := by
    intro h
    unfold Dpp.halfWaveFlags
    simp only [hdpp, ↓reduceIte]
  unfold binaryWave64G Dpp.wave64Halves
  simp only [hh, hrun, bind, Except.bind, pure, Except.pure]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst he
    rw [Vgpr.mapExec_zero]
    rfl
  · simp only [BinaryResult.ofHalves, execHalf_append]
    have hz : (0 : BitVec 32) ||| 0 = 0 := rfl
    have hf : (fun i : Fin 64 => G a[i] b[i]) =
        fun i : Fin 64 => G (a.lane i.val) (b.lane i.val) := by
      funext i
      simp only [Fin.getElem_fin, lane_of_lt a i.val i.isLt, lane_of_lt b i.val i.isLt]
    have hx := ofHalves_mapExec exec d (fun j => G (a.lane j) (b.lane j))
    rw [hz, hf, ← hx]
    simp only [Vgpr.half, Vector.getElem_ofFn, Fin.getElem_fin, Nat.mul_zero, Nat.zero_add,
      Nat.mul_one]

theorem strictPrologue_status {flags flags' : BitVec 64} (h : strictPrologue flags = .ok flags') :
    reportsFpStatus flags' = false := by
  unfold strictPrologue at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hr
      cases h
      simpa using hr

theorem binaryEntryWave64_lanes (op : BinaryOp) (t : Fp32Target) (sdwa : Bool)
    (flags inst exec : BitVec 64) (d a b : Vgpr 64) (flags' : BitVec 64)
    (G : BitVec 32 → BitVec 32 → BitVec 32) (hp : strictPrologue flags = .ok flags')
    (hs : (inst &&& aluSdwa == 0) = true) (hdpp : (inst &&& dpp16 == 0) = true)
    (hrun : ∀ e D A B, binaryG op t flags' (GuestFp.ofFlags flags') e inst D A B =
      .ok ⟨Vgpr.mapExec e D (fun i => G A[i] B[i]), e, 0⟩) :
    binaryEntryWave64 op t sdwa flags inst exec d a b =
      .ok ⟨Vgpr.mapExec exec d (fun i => G a[i] b[i]), exec, 0⟩ := by
  unfold binaryEntryWave64
  rw [hp]
  simp only [bind, Except.bind]
  cases sdwa
  · exact binaryWave64G_lanes op t flags' _ exec inst d a b G hrun hdpp
  · simp only [↓reduceIte, withSdwaOutput, hs]
    exact binaryWave64G_lanes op t flags' _ exec inst d a b G hrun hdpp

/-! ## Words for the wave -/

/-- A lane-wise binary operation on words over the EXEC lanes of a Wave64 VGPR. -/
@[inline] def mapLanesU (exec : BitVec 64) (d a b : Vgpr 64) (f : UInt32 → UInt32 → UInt32) :
    Vgpr 64 :=
  let e := UInt64.ofBitVec exec
  vecOfFn fun i =>
    if execBit e i.val then (f (UInt32.ofBitVec a[i]) (UInt32.ofBitVec b[i])).toBitVec else d[i]

theorem mapLanesU_eq (exec : BitVec 64) (d a b : Vgpr 64) (f : UInt32 → UInt32 → UInt32)
    (G : BitVec 32 → BitVec 32 → BitVec 32)
    (h : ∀ x y : UInt32, (f x y).toBitVec = G x.toBitVec y.toBitVec) :
    mapLanesU exec d a b f = Vgpr.mapExec exec d (fun i => G a[i] b[i]) := by
  unfold mapLanesU Vgpr.mapExec
  dsimp only
  rw [vecOfFn_eq]
  refine congrArg Vector.ofFn (funext fun i => ?_)
  rw [execBit_eq exec i.val i.isLt, h]

/-! ## ADD -/

/-- The FMA instruction of an exact ADD lane. -/
def addLaneInst (t : Fp32Target) (g : GuestFp) (inst : BitVec 64) : BitVec 64 :=
  fmaCoreInst t g (addInst (binaryInst t g inst))

/-- The controls under which `binaryEntryWave64 .add` with resolved flags `flags` is the exact
lane-wise ADD: no SDWA or DPP, valid controls, exact semantics without FP status. -/
def addOk (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (inst : BitVec 64) : Bool :=
  inst &&& aluSdwa == 0 && inst &&& dpp16 == 0 && !(inst >>> 32 != 0) &&
    okB (validate flags (inst &&& ~~~binaryKnown) (binaryFpFlags t)) && isExact flags &&
    okB (validate (fmaFlags flags) ((addInst (binaryInst t g inst) &&& 0xffffffff) &&&
      ~~~kFma32InstructionFlags) (kFmaGuestFpFlags ||| if t.isRdna3 then fpDx10ClampOff else 0)) &&
    !(addInst (binaryInst t g inst) >>> 32 != 0) && !reportsFpStatus (fmaFlags flags) &&
    isExact (fmaFlags flags)

theorem binaryG_add (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (inst : BitVec 64)
    (hs : reportsFpStatus flags = false) (h : addOk t flags g inst = true) (e : BitVec 32)
    (D A B : Vgpr 32) :
    binaryG .add t flags g e inst D A B =
      .ok ⟨Vgpr.mapExec e D (fun i =>
        fmaInstructionValue A[i] 0x3f800000 B[i] g (addLaneInst t g inst) t false), e, 0⟩ := by
  unfold addOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hd⟩, hv1⟩, hx1⟩, hv⟩, hd2⟩, hs2⟩, hx⟩ := h
  rw [binaryG_body _ _ _ _ _ _ _ _ _ hs hd]
  exact binaryBodyG_add t flags g e inst D A B (okB_eq hv1) hx1 (okB_eq hv) hd2 hs2 hx

/-- `binaryEntryWave64` with a word kernel for the exact ADD. -/
def binaryEntryWave64Fast (op : BinaryOp) (t : Fp32Target) (sdwa : Bool)
    (flags inst exec : BitVec 64) (d a b : Vgpr 64) : Except RjError (BinaryResult 64) :=
  match op with
  | .add =>
    match strictPrologue flags with
    | .ok f =>
      let g := GuestFp.ofFlags f
      if addOk t f g inst then
        let k := FmaCtl.of g (addLaneInst t g inst) t
        .ok ⟨mapLanesU exec d a b (fun x y => fmaLaneU k x 0x3f800000 y), exec, 0⟩
      else binaryEntryWave64 .add t sdwa flags inst exec d a b
    | .error _ => binaryEntryWave64 .add t sdwa flags inst exec d a b
  | op => binaryEntryWave64 op t sdwa flags inst exec d a b

@[csimp] theorem binaryEntryWave64_fast : @binaryEntryWave64 = @binaryEntryWave64Fast := by
  funext op t sdwa flags inst exec d a b
  unfold binaryEntryWave64Fast
  split
  · split
    · rename_i f hp
      dsimp only
      split
      · rename_i h
        have hs := strictPrologue_status hp
        have h' := h
        unfold addOk at h'
        simp only [Bool.and_eq_true] at h'
        have hl := binaryEntryWave64_lanes .add t sdwa flags inst exec d a b f
          (fun x y => fmaInstructionValue x 0x3f800000 y (GuestFp.ofFlags f)
            (addLaneInst t (GuestFp.ofFlags f) inst) t false)
          hp h'.1.1.1.1.1.1.1.1 h'.1.1.1.1.1.1.1.2 (binaryG_add t f _ inst hs h)
        have hm := mapLanesU_eq exec d a b
          (fun x y => fmaLaneU (FmaCtl.of (GuestFp.ofFlags f)
            (addLaneInst t (GuestFp.ofFlags f) inst) t) x 0x3f800000 y)
          (fun x y => fmaInstructionValue x 0x3f800000 y (GuestFp.ofFlags f)
            (addLaneInst t (GuestFp.ofFlags f) inst) t false)
          (fun x y => by rw [fmaLaneU_eq]; rfl)
        rw [hl, hm]
      · rfl
    · rfl
  · rfl

/-! ## FMA -/

theorem wave64Halves_lanes3 (exec inst : BitVec 64) (d a b c : Vgpr 64)
    (run : BitVec 64 → BitVec 32 → Vgpr 32 → Vgpr 32 → Vgpr 32 → Vgpr 32 →
      Except RjError (Vgpr 32))
    (G : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (hrun : ∀ e D A B C, run inst e D A B C = .ok (Vgpr.mapExec e D (fun i => G A[i] B[i] C[i])))
    (hdpp : (inst &&& dpp16 == 0) = true) :
    Dpp.wave64Halves exec inst d
      (fun h mode e => run mode e (d.half h) (a.half h) (b.half h) (c.half h)) Vgpr.ofHalves =
      .ok (Vgpr.mapExec exec d (fun i => G a[i] b[i] c[i])) := by
  have hh : ∀ h, Dpp.halfWaveFlags inst h = inst := by
    intro h
    unfold Dpp.halfWaveFlags
    simp only [hdpp, ↓reduceIte]
  unfold Dpp.wave64Halves
  simp only [hh, hrun, bind, Except.bind, pure, Except.pure]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst he
    rw [Vgpr.mapExec_zero]
  · have hf : (fun i : Fin 64 => G a[i] b[i] c[i]) =
        fun i : Fin 64 => G (a.lane i.val) (b.lane i.val) (c.lane i.val) := by
      funext i
      simp only [Fin.getElem_fin, lane_of_lt a i.val i.isLt, lane_of_lt b i.val i.isLt,
        lane_of_lt c i.val i.isLt]
    have hx := ofHalves_mapExec exec d (fun j => G (a.lane j) (b.lane j) (c.lane j))
    rw [hf, ← hx]
    simp only [Vgpr.half, Vector.getElem_ofFn, Fin.getElem_fin, Nat.mul_zero, Nat.zero_add,
      Nat.mul_one]

/-- The controls under which `fmaWithDpp t false flags` is the exact lane-wise FMA. -/
def fmaOk (t : Fp32Target) (flags inst : BitVec 64) : Bool :=
  inst &&& dpp16 == 0 && !(inst >>> 32 != 0) &&
    okB (validate flags ((inst &&& 0xffffffff) &&& ~~~kFma32InstructionFlags)
      (kFmaGuestFpFlags ||| if t.isRdna3 then fpDx10ClampOff else 0)) &&
    !reportsFpStatus flags && isExact flags

/-- A lane-wise ternary operation on words over the EXEC lanes of a Wave64 VGPR. -/
@[inline] def mapLanes3U (exec : BitVec 64) (d a b c : Vgpr 64)
    (f : UInt32 → UInt32 → UInt32 → UInt32) : Vgpr 64 :=
  let e := UInt64.ofBitVec exec
  vecOfFn fun i =>
    if execBit e i.val then
      (f (UInt32.ofBitVec a[i]) (UInt32.ofBitVec b[i]) (UInt32.ofBitVec c[i])).toBitVec
    else d[i]

theorem mapLanes3U_eq (exec : BitVec 64) (d a b c : Vgpr 64)
    (f : UInt32 → UInt32 → UInt32 → UInt32) (G : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (h : ∀ x y z : UInt32, (f x y z).toBitVec = G x.toBitVec y.toBitVec z.toBitVec) :
    mapLanes3U exec d a b c f = Vgpr.mapExec exec d (fun i => G a[i] b[i] c[i]) := by
  unfold mapLanes3U Vgpr.mapExec
  dsimp only
  rw [vecOfFn_eq]
  refine congrArg Vector.ofFn (funext fun i => ?_)
  rw [execBit_eq exec i.val i.isLt, h]

/-- `fmaEntryWave64` with a word kernel for the exact FMA without DX9. -/
def fmaEntryWave64Fast (t : Fp32Target) (dx9 : Bool) (flags exec inst : BitVec 64)
    (d a b c : Vgpr 64) : Except RjError (Vgpr 64) :=
  match dx9 with
  | false =>
    let f := resolveCompatibility flags semStrict
    if fmaOk t f inst then
      let g := GuestFp.ofFlags f
      let k := FmaCtl.of g (fmaCoreInst t g inst) t
      .ok (mapLanes3U exec d a b c (fmaLaneU k))
    else FmaFamily.fmaEntryWave64 t false flags exec inst d a b c
  | true => FmaFamily.fmaEntryWave64 t true flags exec inst d a b c

@[csimp] theorem fmaEntryWave64_fast :
    @FmaFamily.fmaEntryWave64 = @fmaEntryWave64Fast := by
  funext t dx9 flags exec inst d a b c
  unfold fmaEntryWave64Fast
  split
  · dsimp only
    split
    · rename_i h
      have h' := h
      unfold fmaOk at h'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
      obtain ⟨⟨⟨⟨hdpp, hd⟩, hv⟩, hs⟩, hx⟩ := h'
      let f := resolveCompatibility flags semStrict
      let g := GuestFp.ofFlags f
      have hl := wave64Halves_lanes3 exec inst d a b c
        (fun mode e D A B C => fmaWithDpp t false f e mode D A B C)
        (fun x y z => fmaInstructionValue x y z g (fmaCoreInst t g inst) t false)
        (fun e D A B C => fmaWithDppG_exact t f g e inst D A B C (okB_eq hv) hd hs hx) hdpp
      have hm := mapLanes3U_eq exec d a b c (fmaLaneU (FmaCtl.of g (fmaCoreInst t g inst) t))
        (fun x y z => fmaInstructionValue x y z g (fmaCoreInst t g inst) t false)
        (fun x y z => fmaLaneU_eq _ _ t x y z)
      unfold FmaFamily.fmaEntryWave64 FmaFamily.fmaWave64
      rw [hl, hm]
    · rfl
  · rfl

/-- `dppWrittenWave64` without DPP: the EXEC lanes. -/
def dppWrittenWave64Fast (exec inst : BitVec 64) (a : Vgpr 64) : BitVec 64 :=
  if inst &&& dpp16 == 0 && !(inst >>> 32 != 0) then exec
  else FmaFamily.dppWrittenWave64 exec inst a

@[csimp] theorem dppWrittenWave64_fast :
    @FmaFamily.dppWrittenWave64 = @dppWrittenWave64Fast := by
  funext exec inst a
  unfold dppWrittenWave64Fast
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hh : ∀ h, Dpp.halfWaveFlags inst h = inst := by
      intro h'
      unfold Dpp.halfWaveFlags
      simp only [h.1, ↓reduceIte]
    have hw : ∀ (e : BitVec 32) (A : Vgpr 32), FmaFamily.dppWritten e inst A = e := by
      intro e A
      unfold FmaFamily.dppWritten Dpp.dispatch
      simp only [h.2, Bool.false_eq_true, ↓reduceIte]
    unfold FmaFamily.dppWrittenWave64
    simp only [hh, hw, execHalf_append]
    split
    · rename_i he
      rw [beq_iff_eq] at he
      exact he.symm
    · rfl
  · rfl

/-! ## MUL -/

/-- The sign flip of an exact MUL lane's product. -/
def mulNeg (inst : BitVec 64) : BitVec 32 :=
  (if inst &&& aluNegA != 0 then 0x80000000 else 0) ^^^
    (if inst &&& aluNegB != 0 then 0x80000000 else 0)

/-- The C operand of an exact MUL lane: the zero of the modified product's sign. -/
def mulExtra (inst : BitVec 64) (x y : BitVec 32) : BitVec 32 :=
  ((if inst &&& aluAbsA != 0 then 0 else x) ^^^ (if inst &&& aluAbsB != 0 then 0 else y) ^^^
    mulNeg inst) &&& 0x80000000

/-- `mulExtra` on words, the controls decoded. -/
@[inline] def mulExtraU (absA absB : Bool) (neg x y : UInt32) : UInt32 :=
  ((if absA then 0 else x) ^^^ (if absB then 0 else y) ^^^ neg) &&& 0x80000000

theorem mulExtraU_eq (inst : BitVec 64) (x y : UInt32) :
    (mulExtraU (inst &&& aluAbsA != 0) (inst &&& aluAbsB != 0) (UInt32.ofBitVec (mulNeg inst))
      x y).toBitVec = mulExtra inst x.toBitVec y.toBitVec := by
  unfold mulExtraU mulExtra
  cases (inst &&& aluAbsA != 0) <;> cases (inst &&& aluAbsB != 0) <;> rfl

theorem binaryExactG_mul (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (e : BitVec 32)
    (inst : BitVec 64) (D A B : Vgpr 32) (hs0 : reportsFpStatus flags = false)
    (hv : validate (fmaFlags flags) ((inst &&& 0xffffffff) &&& ~~~kFma32InstructionFlags)
      (kFmaGuestFpFlags ||| if t.isRdna3 then fpDx10ClampOff else 0) = .ok ())
    (hd : (inst >>> 32 != 0) = false) (hs : reportsFpStatus (fmaFlags flags) = false)
    (hx : isExact (fmaFlags flags) = true) :
    binaryExactG true t flags g e inst D A B =
      .ok ⟨Vgpr.mapExec e D fun i =>
        fmaInstructionValue A[i] B[i] (mulExtra inst A[i] B[i]) g (fmaCoreInst t g inst) t false,
        e, 0⟩ := by
  unfold binaryExactG fmaEntryG
  simp only [↓reduceIte, hs0, Bool.false_eq_true]
  unfold fmaFlags at *
  rw [fmaWithDppG_exact t _ g e _ D A B _ hv hd hs hx]
  simp only [bind, Except.bind, pure, Except.pure, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

theorem binaryBodyG_mul (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (e : BitVec 32)
    (inst : BitVec 64) (D A B : Vgpr 32)
    (hv1 : validate flags (inst &&& ~~~binaryKnown) (binaryFpFlags t) = .ok ())
    (hx1 : isExact flags = true) (hs0 : reportsFpStatus flags = false)
    (hv : validate (fmaFlags flags) ((binaryInst t g inst &&& 0xffffffff) &&&
      ~~~kFma32InstructionFlags) (kFmaGuestFpFlags ||| if t.isRdna3 then fpDx10ClampOff else 0) =
      .ok ())
    (hd : (binaryInst t g inst >>> 32 != 0) = false)
    (hs : reportsFpStatus (fmaFlags flags) = false) (hx : isExact (fmaFlags flags) = true) :
    binaryBodyG .mul t flags g e inst D A B =
      .ok ⟨Vgpr.mapExec e D fun i => fmaInstructionValue A[i] B[i]
        (mulExtra (binaryInst t g inst) A[i] B[i]) g (fmaCoreInst t g (binaryInst t g inst)) t
        false, e, 0⟩ := by
  unfold binaryBodyG
  unfold binaryKnown binaryFpFlags at hv1
  simp only [hv1, hx1, bind, Except.bind, pure, Except.pure, BinaryOp.isArithmetic,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [show (if t.isRdna3 = true then rdna3OutputModifiers g inst else inst) = binaryInst t g inst
    from rfl]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst he
    rw [Vgpr.mapExec_zero]
    rfl
  · exact binaryExactG_mul t flags g e _ D A B hs0 hv hd hs hx

/-- The controls under which `binaryG .mul` with resolved flags `flags` is the exact lane-wise
MUL without SDWA or DPP. -/
def mulOk (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (inst : BitVec 64) : Bool :=
  inst &&& aluSdwa == 0 && inst &&& dpp16 == 0 && !(inst >>> 32 != 0) &&
    inst &&& 0xffffffff == inst &&
    okB (validate flags (inst &&& ~~~binaryKnown) (binaryFpFlags t)) && isExact flags &&
    !reportsFpStatus flags &&
    okB (validate (fmaFlags flags) ((binaryInst t g inst &&& 0xffffffff) &&&
      ~~~kFma32InstructionFlags) (kFmaGuestFpFlags ||| if t.isRdna3 then fpDx10ClampOff else 0)) &&
    !(binaryInst t g inst >>> 32 != 0) && !reportsFpStatus (fmaFlags flags) &&
    isExact (fmaFlags flags)

/-- The lane function of the exact MUL. -/
def mulLane (t : Fp32Target) (g : GuestFp) (inst : BitVec 64) (x y : BitVec 32) : BitVec 32 :=
  fmaInstructionValue x y (mulExtra (binaryInst t g inst) x y) g
    (fmaCoreInst t g (binaryInst t g inst)) t false

theorem binaryG_mul (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (inst : BitVec 64)
    (h : mulOk t flags g inst = true) (e : BitVec 32) (D A B : Vgpr 32) :
    binaryG .mul t flags g e inst D A B =
      .ok ⟨Vgpr.mapExec e D (fun i => mulLane t g inst A[i] B[i]), e, 0⟩ := by
  unfold mulOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hd⟩, _⟩, hv1⟩, hx1⟩, hs0⟩, hv⟩, hd2⟩, hs2⟩, hx⟩ := h
  rw [binaryG_body _ _ _ _ _ _ _ _ _ hs0 hd]
  exact binaryBodyG_mul t flags g e inst D A B (okB_eq hv1) hx1 hs0 (okB_eq hv) hd2 hs2 hx

/-- The Compatibility causes of one Wave32 half of `binaryPolicyCoreG .mul` without DPP and with
every lane published. -/
def mulHalfCauses (t : Fp32Target) (g : GuestFp) (e : BitVec 32) (inst : BitVec 64)
    (A B : Vgpr 32) : BitVec 32 :=
  if e == 0 then 0
  else compatibilityBinaryCauses .mul t g e e
    (if t.isRdna3 then rdna3OutputModifiers g (inst &&& 0xffffffff) else inst &&& 0xffffffff) A B

theorem binaryPolicyG_mul (t : Fp32Target) (flags : BitVec 64) (g : GuestFp) (inst : BitVec 64)
    (h1250 : t.isGfx1250 = false)
    (hsem : validateSemantics (resolveCompatibility flags semStrict) = .ok ())
    (h : mulOk t (resolveCompatibility flags semStrict) g inst = true) (e : BitVec 32)
    (D A B : Vgpr 32) :
    binaryPolicyG .mul t flags g e inst D A B (BitVec.allOnes 32) =
      .ok ⟨Vgpr.mapExec e D (fun i => mulLane t g inst A[i] B[i]), e,
        if flags &&& semanticsMask == semCompatibility then mulHalfCauses t g e inst A B
        else 0⟩ := by
  have h' := h
  unfold mulOk at h'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h'
  have hsd : (inst &&& aluSdwa != 0) = false := by simp [h'.1.1.1.1.1.1.1.1.1.1]
  have hd : (inst >>> 32 != 0) = false := h'.1.1.1.1.1.1.1.1.2
  have hm : inst &&& 0xffffffff = inst := h'.1.1.1.1.1.1.1.2
  have hrun := binaryG_mul t _ g inst h
  unfold binaryPolicyG binaryPolicyCoreG
  simp only [hsd, h1250, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.true_or, Bool.true_and, hsem, hrun, bind, Except.bind, pure, Except.pure, hd, hm,
    BitVec.and_allOnes, bne_self_eq_false, Bool.false_and]
  unfold mulHalfCauses
  by_cases hc : (flags &&& semanticsMask == semCompatibility) = true
  · simp only [hc, Bool.not_true, Bool.false_or, ↓reduceIte, hm]
    by_cases he : (e == 0) = true
    · simp only [he, ↓reduceIte]
    · have hz : ∀ x : BitVec 32, (0 : BitVec 32) ||| x = x := fun x => by simp
      simp only [he, ↓reduceIte, Bool.false_eq_true, hz]
  · simp only [hc, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true]

theorem execHalf_allOnes (h : Nat) (hh : h < 2) : execHalf (BitVec.allOnes 64) h = BitVec.allOnes 32 := by
  rcases h with _ | _ | h
  · rfl
  · rfl
  · omega

/-- `binaryPolicyWave64` with a word kernel for the exact MUL (every lane published, no gfx1250);
in Compatibility the causes are the specification's. -/
def binaryPolicyWave64Fast (op : BinaryOp) (t : Fp32Target) (flags exec mode : BitVec 64)
    (d a b : Vgpr 64) (allowed : BitVec 64) : Except RjError (BinaryResult 64) :=
  match op with
  | .mul =>
    let f := resolveCompatibility flags semStrict
    let g := GuestFp.ofFlags flags
    if !t.isGfx1250 && allowed == BitVec.allOnes 64 && okB (validateSemantics f) &&
        !reportsFpStatus flags && mulOk t f g mode then
      let inst := binaryInst t g mode
      let k := FmaCtl.of g (fmaCoreInst t g inst) t
      let absA := inst &&& aluAbsA != 0
      let absB := inst &&& aluAbsB != 0
      let neg := UInt32.ofBitVec (mulNeg inst)
      let d' := mapLanesU exec d a b fun x y => fmaLaneU k x y (mulExtraU absA absB neg x y)
      let causes := if flags &&& semanticsMask == semCompatibility then
          (if exec == 0 then 0 else
            mulHalfCauses t g (execHalf exec 0) mode (a.half 0) (b.half 0) |||
              mulHalfCauses t g (execHalf exec 1) mode (a.half 1) (b.half 1))
        else 0
      .ok ⟨d', exec, causes⟩
    else binaryPolicyWave64 .mul t flags exec mode d a b allowed
  | op => binaryPolicyWave64 op t flags exec mode d a b allowed

theorem wave64Halves_binary (exec inst : BitVec 64) (d a b : Vgpr 64)
    (run : Nat → BitVec 64 → BitVec 32 → Except RjError (BinaryResult 32))
    (G : BitVec 32 → BitVec 32 → BitVec 32) (C : Nat → BitVec 32 → BitVec 32)
    (hrun : ∀ h e, h < 2 → run h inst e =
      .ok ⟨Vgpr.mapExec e (d.half h) (fun i => G (a.half h)[i] (b.half h)[i]), e, C h e⟩)
    (hdpp : (inst &&& dpp16 == 0) = true) :
    Dpp.wave64Halves exec inst (.unchanged d) run BinaryResult.ofHalves =
      .ok ⟨Vgpr.mapExec exec d (fun i => G a[i] b[i]), exec,
        if exec == 0 then 0 else C 0 (execHalf exec 0) ||| C 1 (execHalf exec 1)⟩ := by
  have hh : ∀ h, Dpp.halfWaveFlags inst h = inst := by
    intro h
    unfold Dpp.halfWaveFlags
    simp only [hdpp, ↓reduceIte]
  unfold Dpp.wave64Halves
  simp only [hh, hrun 0 _ (by decide), hrun 1 _ (by decide), bind, Except.bind, pure,
    Except.pure]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst he
    rw [Vgpr.mapExec_zero]
    rfl
  · rename_i he
    simp only [BinaryResult.ofHalves, execHalf_append, he, Bool.false_eq_true, ↓reduceIte]
    have hf : (fun i : Fin 64 => G a[i] b[i]) =
        fun i : Fin 64 => G (a.lane i.val) (b.lane i.val) := by
      funext i
      simp only [Fin.getElem_fin, lane_of_lt a i.val i.isLt, lane_of_lt b i.val i.isLt]
    have hx := ofHalves_mapExec exec d (fun j => G (a.lane j) (b.lane j))
    rw [hf, ← hx]
    simp only [Vgpr.half, Vector.getElem_ofFn, Fin.getElem_fin, Nat.mul_zero, Nat.zero_add,
      Nat.mul_one]

@[csimp] theorem binaryPolicyWave64_fast : @binaryPolicyWave64 = @binaryPolicyWave64Fast := by
  funext op t flags exec mode d a b allowed
  unfold binaryPolicyWave64Fast
  split
  · dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨h1250, hal⟩, hsem⟩, hrs⟩, hok⟩ := h
      subst hal
      have hok' := hok
      unfold mulOk at hok'
      simp only [Bool.and_eq_true] at hok'
      have hdpp := hok'.1.1.1.1.1.1.1.1.1.2
      let g := GuestFp.ofFlags flags
      let compat := flags &&& semanticsMask == semCompatibility
      have hrun : ∀ h e, h < 2 → binaryPolicyG .mul t flags g e mode (d.half h) (a.half h)
          (b.half h) (execHalf (BitVec.allOnes 64) h) =
          .ok ⟨Vgpr.mapExec e (d.half h) (fun i => mulLane t g mode (a.half h)[i] (b.half h)[i]),
            e, if compat then mulHalfCauses t g e mode (a.half h) (b.half h) else 0⟩ := by
        intro h e hlt
        rw [execHalf_allOnes h hlt]
        exact binaryPolicyG_mul t flags g mode h1250 (okB_eq hsem) hok e _ _ _
      have hw := wave64Halves_binary exec mode d a b
        (fun h mode e => binaryPolicyG .mul t flags g e mode (d.half h) (a.half h) (b.half h)
          (execHalf (BitVec.allOnes 64) h))
        (mulLane t g mode)
        (fun h e => if compat then mulHalfCauses t g e mode (a.half h) (b.half h) else 0)
        hrun hdpp
      have hm := mapLanesU_eq exec d a b
        (fun x y => fmaLaneU (FmaCtl.of g (fmaCoreInst t g (binaryInst t g mode)) t) x y
          (mulExtraU (binaryInst t g mode &&& aluAbsA != 0) (binaryInst t g mode &&& aluAbsB != 0)
            (UInt32.ofBitVec (mulNeg (binaryInst t g mode))) x y))
        (mulLane t g mode)
        (fun x y => by rw [fmaLaneU_eq, mulExtraU_eq]; rfl)
      unfold binaryPolicyWave64 binaryPolicyWave64G
      rw [hw]
      simp only [bind, Except.bind, pure, Except.pure, hrs, h1250, Bool.not_false, Bool.true_or,
        Bool.true_and, Bool.or_false]
      rw [hm]
      by_cases hc : (flags &&& semanticsMask == semCompatibility) = true
      · have hc' : compat = true := hc
        simp only [hc', hc, ↓reduceIte]
        rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    · rfl
  · rfl

end RjIsa.Perf.Fp32
