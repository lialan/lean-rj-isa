-- SPDX-License-Identifier: MIT
import RjIsa.State.Hwreg
import RjIsa.Glue.VfpCore

/-!
# Floating-point control observations

Project successful SETREG writes to MODE onto DP_ROUND and FP16_OVFL.
Callers supply MODE encodings only. Access checks and the gfx1250 VGPR-MSB
latch are outside this projection.
-/

namespace RjIsa.Machine.Mode

open Glue.Vfp

/-- HW_REG_MODE operand for a valid field, using the layout in Hwreg.decode. -/
def field (offset size : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (1 + offset * 64 + (size - 1) * 2048)

def write (mode : BitVec 32) (encoding : BitVec 16) (src : BitVec 32) : BitVec 32 :=
  Hwreg.insertField mode src (Hwreg.decode encoding)

/-- Reduce a symbolic rounding observation to the two relevant bits. -/
theorem round_bits (m : BitVec 32) :
    modeRoundF16F64 m = ((m &&& 12) >>> 2).setWidth 64 := by
  ext i hi
  have masks : ∀ j : Fin 64, (3#64).getLsbD j.val = (12#64).getLsbD (2 + j.val) := by
    decide
  have h := masks ⟨i, hi⟩
  simp [BitVec.getLsbD_eq_getElem, hi] at h
  simp [modeRoundF16F64, h]

/-- The additional gfx1250 fixup cannot affect either observation. -/
theorem fixup_preserves_fp (m src : BitVec 32) :
    modeRoundF16F64 (Hwreg.modeVgprMsbFixup m src) = modeRoundF16F64 m ∧
    modeFp16Ovfl (Hwreg.modeVgprMsbFixup m src) = modeFp16Ovfl m := by
  simp [round_bits, modeFp16Ovfl, Hwreg.modeVgprMsbFixup, WaveState.vgprMsbModeMask,
    fieldMask32, BitVec.and_or_distrib_right, BitVec.and_assoc]

/-- A read observes the current overflow bit. A write carries the encoded
field and the unshifted source, including writes to disjoint fields. -/
def ovflReads (mode : BitVec 32) :
    List (Option (BitVec 16 × BitVec 32)) → List (BitVec 1)
  | [] => []
  | some (encoding, src) :: rest => ovflReads (write mode encoding src) rest
  | none :: rest => BitVec.ofBool (modeFp16Ovfl mode) :: ovflReads mode rest

example : field 23 1 = 1473 := by decide
example : ovflReads 0 [some (1473, 1), some (2177, 0), none, some (1473, 0), none] =
    [1, 0] := by decide
example : modeRoundF16F64 (write 0 2305 3) = 0 := by decide
example : modeRoundF16F64 (write 0 2177 3) = 3 := by decide

end RjIsa.Machine.Mode
