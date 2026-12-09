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

end RjIsa.Perf.Fp32
