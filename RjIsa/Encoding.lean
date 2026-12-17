-- SPDX-License-Identifier: MIT
import RjIsa.Arch
import RjIsa.Decode.Cdna5.Wmma

/-!
# Encoding constraints for instruction selection

These predicates check individual fields. They do not validate a whole encoding
or extend the set of targets supported by the binary decoder.
-/

namespace RjIsa.Encoding

/-- Width in bits of an ordinary V_ADD_CO_U32 on the modeled GFX generations.
LLVM VOP2Instructions.td (dad0d102e174) assigns e32 and e64 on GFX9 and
VOP3-only forms on GFX10–13. Reject generations outside this table. -/
def addCoU32Width (gfx bits : Nat) : Bool :=
  match gfx with
  | 9 => bits == 32 || bits == 64
  | 10 | 11 | 12 | 13 => bits == 64
  | _ => false

/-- The unextended VGPR selector of an ordinary gfx1250 WMMA scale operand.
Keep the full index until after validation so that v256 cannot alias v0. -/
def scaleVgpr (v : Nat) : Bool :=
  Decode.Cdna5.wmmaScaleSource (256 + v) false

theorem scaleVgpr_iff (v : Nat) :
    scaleVgpr v = true ↔ v < Arch.gfx1250.maxVgprs := by
  change Decode.Cdna5.wmmaScaleSource (256 + v) false = true ↔ v < 256
  simp [Decode.Cdna5.wmmaScaleSource]
  omega

example : addCoU32Width 9 32 = true := by decide
example : [10, 11, 12, 13].all (fun g => addCoU32Width g 64 && !addCoU32Width g 32) := by decide
example : addCoU32Width 14 64 = false := by decide
example : scaleVgpr 255 && !scaleVgpr 256 := by decide

end RjIsa.Encoding
