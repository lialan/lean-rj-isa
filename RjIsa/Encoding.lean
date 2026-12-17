-- SPDX-License-Identifier: MIT
import RjIsa.Arch
import RjIsa.Machine.Dependencies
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

/-- Check a contiguous gfx1250 VGPR group under a caller's allocation limit.
The allocation may be smaller than the addressable register file. -/
def vgprGroup (limit start words : Nat) : Bool :=
  0 < words && start + words ≤ min limit Arch.gfx1250.family.maxAddressableVgprs

/-- Three-address WMMA_SCALE_F32_16X16X128 with two FP8 inputs and an
early-clobber destination. Each group gives its start and word count.
An absent scale represents inline zero. Inputs may alias each other. -/
def wmmaScaleF8 (limit : Nat) (dst lhs rhs : Nat × Nat) (a b : Option Nat) : Bool :=
  let separate := fun (r n : Nat) => dst.1 + dst.2 ≤ r || r + n ≤ dst.1
  let bits := (Decode.Cdna5.E.matBits (.c 0) 16 128).eval 0 |>.toNat
  let matrix := fun (r, n) => n == bits / 32 && vgprGroup limit r n && separate r n
  let scale := fun r => scaleVgpr r && r < limit && separate r 1
  dst.2 == Machine.Dependencies.Valu.wmmaScale.width && vgprGroup limit dst.1 dst.2 &&
    matrix lhs && matrix rhs && a.all scale && b.all scale

-- Check the operand widths against the decoder constructor with the ordinary
-- scale and FP8 format fields (all zero). No instruction classification here.
open Decode.Cdna5 in
example : ((runProg 0 6 wmmaProg).slots.toList.map fun o => o.size.toNat / 32) =
    [Machine.Dependencies.Valu.wmmaScale.width, 16, 16, 8, 1, 1] := by decide

example : vgprGroup 2048 1023 2 = false := by decide
example : wmmaScaleF8 512 (504, 8) (8, 16) (8, 16) (some 255) none = true := by decide
example : wmmaScaleF8 512 (505, 8) (8, 16) (8, 16) none none = false := by decide
example : wmmaScaleF8 512 (0, 8) (7, 16) (8, 16) none none = false := by decide
example : wmmaScaleF8 512 (0, 8) (8, 16) (8, 16) none (some 7) = false := by decide
example : wmmaScaleF8 512 (0, 8) (8, 16) (8, 16) (some 256) none = false := by decide

example : addCoU32Width 9 32 = true := by decide
example : [10, 11, 12, 13].all (fun g => addCoU32Width g 64 && !addCoU32Width g 32) := by decide
example : addCoU32Width 14 64 = false := by decide
example : scaleVgpr 255 && !scaleVgpr 256 := by decide

end RjIsa.Encoding
