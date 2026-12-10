-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5.Vfp

/-!
# V1 structure lemmas for the cdna5 VFP family (unit p8-vfp)

Every cdna5 VFP form is `RjIsa.Glue.Cdna5.Vfp.kernelOf` around a generated tail
(`RjIsa.Exec.Gen.Cdna5.Vfp`, `tools/exec_gen/vfp.py --arch cdna5`). These lemmas hold for every
form:

* Routing: off the DPP16/DPP8 selectors a class without armed static diagnostics runs its tail on
  the undelegated sources with the plain context, whatever its dispatch (`kernelOf_off_modifier`);
  a DPP16-only class runs a DPP8 selector the same way (`kernelOf_dpp16_dpp8`); a class without
  a modifier path never reaches `execute_modifier_impl` (`kernelOf_none`).
* Static diagnostics: armed diagnostics only prepend the `ub` events of `staticUbP` to the body
  the unarmed form runs (`kernelOf_static`).
* DIV_SCALE_F64's DPP16 source-write suppression is empty off DPP16 (`suppressedMask_plain`).
* NaN allowances: the cdna5 staged allowance with no placement shift is the cdna4 one
  (`stagedNanSet_zero`, `allowStaged_zero`), and only a packed 16-bit destination half shifts
  (`stagedShift_of_packedDst_none`).
* The family has 394 classes (`classes_length`).

The per-helper write frame (writes within the destination, inactive lanes unchanged; the
cdna4 one is `RjIsa.Verify.ExecVfp`) is `RjIsa.Verify.Cdna5VfpFrame` and
`RjIsa.Verify.Cdna5VfpFrameForms` (`classes_frame`, `vfp_unchanged`, `vfp_inactive`).
-/

namespace RjIsa.Verify.Cdna5Vfp

open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vfp RjIsa.Glue.Cdna5.Vfp

/-- The decoded instruction a form sees. -/
abbrev dec (i : Inst) : Decode.Cdna5.DecodedInst := { cls := i.cls, words := i.words }

/-! ## Routing -/

/-- Off the DPP16/DPP8 selectors, with no static diagnostic armed, a form runs its tail on the
undelegated sources with the plain context, whatever its dispatch. -/
theorem kernelOf_off_modifier (c : WaveConfig) (i : Inst) (name : String) (disp : Disp)
    (spec : Dpp.Spec) (tail : WaveConfig → Inst → Dpp.Ctx → List Src → Body)
    (iu reserved : Decode.Cdna5.DecodedInst → Bool)
    (hm : Hand.Cdna5.Dpp.isModifierPath (dec i) = false)
    (hu : iu (dec i) = false) (hr : reserved (dec i) = false) :
    kernelOf c i name disp spec tail iu reserved false =
      tail c i Dpp.Ctx.plain (Src.ofList i.srcs) := by
  have h250 : ((dec i).get "src0" == 250) = false := by
    simp only [Hand.Cdna5.Dpp.isModifierPath, Hand.Cdna5.isDppSrc0, Bool.or_eq_false_iff] at hm
    exact hm.1.1
  unfold kernelOf
  cases disp <;> simp_all [Hand.Cdna5.Dpp.body]

/-- A DPP16-only class (`modifier_dispatch_dpp`) runs a DPP8 selector (`src0 ≠ 250`) as
`execute_impl` does: its tail on the undelegated sources with the plain context. -/
theorem kernelOf_dpp16_dpp8 (c : WaveConfig) (i : Inst) (name : String) (spec : Dpp.Spec)
    (tail : WaveConfig → Inst → Dpp.Ctx → List Src → Body)
    (iu reserved : Decode.Cdna5.DecodedInst → Bool)
    (h8 : ((dec i).get "src0" == 250) = false)
    (hu : iu (dec i) = false) (hr : reserved (dec i) = false) :
    kernelOf c i name .dpp16 spec tail iu reserved false =
      tail c i Dpp.Ctx.plain (Src.ofList i.srcs) := by
  unfold kernelOf
  simp_all

/-- A class without a modifier path runs its tail on the undelegated sources with the plain
context, on every selector. -/
theorem kernelOf_none (c : WaveConfig) (i : Inst) (name : String) (spec : Dpp.Spec)
    (tail : WaveConfig → Inst → Dpp.Ctx → List Src → Body)
    (iu reserved : Decode.Cdna5.DecodedInst → Bool)
    (hu : iu (dec i) = false) (hr : reserved (dec i) = false) :
    kernelOf c i name .none spec tail iu reserved false =
      tail c i Dpp.Ctx.plain (Src.ofList i.srcs) := by
  unfold kernelOf
  simp_all

/-! ## Static diagnostics -/

/-- Armed static diagnostics run the unarmed form under `withStaticUb`, which only prepends the
events of `staticUbP`. -/
theorem kernelOf_static (c : WaveConfig) (i : Inst) (name : String) (disp : Disp)
    (spec : Dpp.Spec) (tail : WaveConfig → Inst → Dpp.Ctx → List Src → Body)
    (iu reserved : Decode.Cdna5.DecodedInst → Bool) (overlap : Bool)
    (h : (iu (dec i) || reserved (dec i) || overlap) = true) :
    kernelOf c i name disp spec tail iu reserved overlap =
      withStaticUb c i (iu (dec i)) (reserved (dec i)) overlap
        (kernelOf c i name disp spec tail (fun _ => false) (fun _ => false) false) := by
  unfold kernelOf
  simp only [Bool.or_false, h, ite_true]
  rfl

/-- Off DPP16 the DIV_SCALE commit suppresses no lane. -/
theorem suppressedMask_plain : suppressedMask Dpp.Ctx.plain = 0 := rfl

/-! ## NaN allowances -/

/-- With no placement shift the cdna5 staged data form is the cdna4 one. -/
theorem stagedNanSet_zero (m : RjArith.MirrorOut) (name : String) (old bits : BitVec 32)
    (l : Nat) :
    Exec.Cdna5.Vfp.stagedNanSet m name old bits 0 l = Exec.Vfp.stagedNanSet m name old bits l := by
  unfold Exec.Cdna5.Vfp.stagedNanSet Exec.Vfp.stagedNanSet
  cases nanSetOf m name 0 l <;> simp

/-- With no placement shift the cdna5 staged allowance is the cdna4 one. -/
theorem allowStaged_zero (m : RjArith.MirrorOut) (name : String) (old : Nat → BitVec 32)
    (ws : List RjIsa.Operand.Write) :
    Exec.Cdna5.Vfp.allowStaged m name old 0 ws = Exec.Vfp.allowStaged m name old ws := by
  unfold Exec.Cdna5.Vfp.allowStaged Exec.Vfp.allowStaged
  congr 1
  funext w
  split <;> simp [stagedNanSet_zero]

/-- Only a packed 16-bit destination half (`packed_16bit_vgpr_dst`) moves the output's bytes. -/
theorem stagedShift_of_packedDst_none (o : Opnd) (h : packedDst o = none) :
    Exec.Cdna5.Vfp.stagedShift o = 0 := by
  simp [Exec.Cdna5.Vfp.stagedShift, h]

/-! ## The table -/

/-- The family has 394 classes. -/
theorem classes_length : Families.Cdna5.Vfp.classes.length = 394 := by decide +kernel

end RjIsa.Verify.Cdna5Vfp
