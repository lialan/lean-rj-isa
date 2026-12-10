-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5.Vint

/-!
# V1 structure lemmas for the cdna5 VINT family (unit p8-vint)

The cdna5 VINT forms are generated descriptors (`RjIsa.Exec.Cdna5.Vint.Spec`, one per class,
`RjIsa.Exec.Families.Cdna5.Gen.Vint*`) run by one interpreter (`specBody`, `runShape`). These
lemmas hold for every descriptor:

* Routing: off the DPP16/DPP8 selectors a class runs its shape on the undelegated sources with the
  plain context (`specBody_off_modifier`); a DPP16-only class (`modifier_dispatch_dpp`) runs a
  DPP8 selector the same way (`specBody_dpp16_dpp8`); the plain context narrows nothing
  (`ctx_plain_*`).
* DPP16 narrowing: the committed compare mask lies in the old EXEC and the row/bank and
  source-write lanes (`cmpResult_within`), the floating compares' EXEC argument in EXEC and those
  lanes (`execMask_within`), the carry-out in those lanes (`carry_within`).
* Wave32 mask commits: on gfx1250 `set_vcc_mask` and `set_exec` write the low word on every bit and
  the high word under an empty mask (`setVccW_gfx1250`, `setExecW_gfx1250`), so VCC_HI and EXEC_HI
  keep their values (`bits_empty_mask`); `runMaskCommit` to VCC or EXEC is exactly that write
  (`runMaskCommit_vcc`, `runMaskCommit_exec`).
* Descriptors: the family has 539 classes (`classes_length`); the guards below check that every
  compare commits where its encoding says (VOPC CMP: VCC; VOP3 CMP: an SGPR pair; CMPX: EXEC), that
  only VALU classes have a modifier path, and that the LDS lane ops are not VALU.

The per-shape write frame (writes ⊆ the ExecSpec write set, lanes outside the write mask
unchanged), which `RjIsa.Verify.ExecVint` proves for cdna4, is not yet proved for cdna5.
-/

namespace RjIsa.Verify.Cdna5Vint

open RjIsa.Operand (setVccW setExecW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vint RjIsa.Exec.Hand.Cdna5.Vint

/-! ## Routing -/

/-- Off the DPP16/DPP8 selectors a class runs its shape on the undelegated sources with the plain
context, whatever its dispatch. -/
theorem specBody_off_modifier (s : Spec) (c : WaveConfig) (i : Inst)
    (h : Hand.Cdna5.Dpp.isModifierPath { cls := i.cls, words := i.words } = false) :
    specBody s c i = runShape s.shape Dpp.Ctx.plain s.entry c { cls := i.cls, words := i.words }
      (Src.ofList i.srcs) i.dsts := by
  unfold specBody
  cases s.dispatch <;> simp [Hand.Cdna5.Dpp.body, h]

/-- A DPP16-only class (`modifier_dispatch_dpp`) runs a DPP8 selector (`src0 ≠ 250`) as
`execute_impl` does: its shape on the undelegated sources with the plain context. -/
theorem specBody_dpp16_dpp8 (s : Spec) (c : WaveConfig) (i : Inst) (hd : s.dispatch = .dpp16)
    (h8 : (({ cls := i.cls, words := i.words } : Decode.Cdna5.DecodedInst).get "src0" == 250) = false) :
    specBody s c i = runShape s.shape Dpp.Ctx.plain s.entry c { cls := i.cls, words := i.words }
      (Src.ofList i.srcs) i.dsts := by
  unfold specBody
  simp [hd, Hand.Cdna5.Dpp.body, h8]

@[simp] theorem ctx_plain_execMask (e : BitVec 64) : Hand.Cdna5.Dpp.Ctx.execMask Dpp.Ctx.plain e = e :=
  rfl

@[simp] theorem ctx_plain_cmpResult (r : BitVec 64) :
    Hand.Cdna5.Dpp.Ctx.cmpResult Dpp.Ctx.plain r = r :=
  rfl

@[simp] theorem ctx_plain_carry (r : BitVec 64) : Hand.Cdna5.Dpp.Ctx.carry Dpp.Ctx.plain r = r :=
  rfl

/-! ## DPP16 narrowing -/

/-- Bitwise: `a & b & c & d` has no bit outside `b & c & d`. -/
theorem and4_within (a b c d : BitVec 64) : (a &&& b &&& c &&& d) &&& ~~~(b &&& c &&& d) = 0 := by
  ext i hi
  have h0 : (0 : BitVec 64)[i] = false := by simp
  simp only [BitVec.getElem_and, BitVec.getElem_not, h0]
  generalize a[i] = p; generalize b[i] = q; generalize c[i] = r; generalize d[i] = t
  revert p q r t; decide

/-- Bitwise: `a & b & c` has no bit outside `b & c`. -/
theorem and3_within (a b c : BitVec 64) : (a &&& b &&& c) &&& ~~~(b &&& c) = 0 := by
  ext i hi
  have h0 : (0 : BitVec 64)[i] = false := by simp
  simp only [BitVec.getElem_and, BitVec.getElem_not, h0]
  generalize a[i] = p; generalize b[i] = q; generalize c[i] = r
  revert p q r; decide

/-- A DPP16 compare commits no lane outside the old EXEC, the row/bank lanes and the source-write
lanes (`dpp_compare_result`). -/
theorem cmpResult_within (x : Dpp.Ctx) (r : BitVec 64) (h : x.dpp16 = true) :
    Hand.Cdna5.Dpp.Ctx.cmpResult x r &&& ~~~(x.oldExec &&& x.rowBank &&& x.sw) = 0 := by
  simp only [Hand.Cdna5.Dpp.Ctx.cmpResult, h, ↓reduceIte]
  exact and4_within _ _ _ _

/-- The EXEC argument of a DPP16 floating compare lies in EXEC, the row/bank lanes and the
source-write lanes. -/
theorem execMask_within (x : Dpp.Ctx) (e : BitVec 64) (h : x.dpp16 = true) :
    Hand.Cdna5.Dpp.Ctx.execMask x e &&& ~~~(x.rowBank &&& x.sw) = 0 := by
  simp only [Hand.Cdna5.Dpp.Ctx.execMask, h, ↓reduceIte]
  exact and3_within _ _ _

/-- A DPP16 carry op commits no carry-out lane outside the row/bank and source-write lanes. -/
theorem carry_within (x : Dpp.Ctx) (r : BitVec 64) (h : x.dpp16 = true) :
    Hand.Cdna5.Dpp.Ctx.carry x r &&& ~~~(x.rowBank &&& x.sw) = 0 := by
  simp only [Hand.Cdna5.Dpp.Ctx.carry, h, ↓reduceIte]
  exact and3_within _ _ _

/-! ## Wave32 mask commits -/

theorem gfx1250_lo32_laneMask : lo32 WaveConfig.gfx1250Full.laneMask = BitVec.allOnes 32 := by
  decide

theorem gfx1250_hi32_laneMask : hi32 WaveConfig.gfx1250Full.laneMask = 0 := by
  decide

theorem gfx1250_vccCell (hi : Bool) :
    WaveConfig.gfx1250Full.vccCell hi = if hi then .vccHi else .vccLo := by
  cases hi <;> decide

/-- `set_vcc_mask` on gfx1250 (Wave32): VCC_LO on every bit, VCC_HI under an empty mask. -/
theorem setVccW_gfx1250 (v : BitVec 64) :
    setVccW WaveConfig.gfx1250Full v =
      [.bits .vccLo (BitVec.allOnes 32) (lo32 v), .bits .vccHi 0 (hi32 v)] := by
  have hw : WaveConfig.gfx1250Full.waveSize = .w32 := rfl
  simp only [setVccW, hw, gfx1250_vccCell, gfx1250_lo32_laneMask, gfx1250_hi32_laneMask]
  rfl

/-- `set_exec` on gfx1250 (Wave32): EXEC_LO on every bit, EXEC_HI under an empty mask. -/
theorem setExecW_gfx1250 (v : BitVec 64) :
    setExecW WaveConfig.gfx1250Full v =
      [.bits .execLo (BitVec.allOnes 32) (lo32 v), .bits .execHi 0 (hi32 v)] := by
  simp only [setExecW, gfx1250_lo32_laneMask, gfx1250_hi32_laneMask]

/-- A write under an empty mask stores the word's old value (`applyWrite`). -/
theorem bits_empty_mask (old v : BitVec 32) : (old &&& ~~~(0 : BitVec 32)) ||| (v &&& 0) = old := by
  ext i hi
  have h0 : (0 : BitVec 32)[i] = false := by simp
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, h0]
  simp

theorem runMaskCommit_vcc (c : WaveConfig) (sd : Opnd) (r : BitVec 64) :
    Glue.Cdna5.runMaskCommit c sd .vcc r = pure (setVccW c r) :=
  rfl

theorem runMaskCommit_exec (c : WaveConfig) (sd : Opnd) (r : BitVec 64) :
    Glue.Cdna5.runMaskCommit c sd .exec r = pure (setExecW c r) :=
  rfl

/-! ## Descriptors -/

/-- The mask commit of a compare shape. -/
def maskCommit? : Shape → Option MaskCommit
  | .cmp _ _ _ _ _ _ _ m _ => some m
  | .fcmp _ _ _ _ _ _ m _ => some m
  | _ => none

/-- The LDS lane ops (`DS_SWIZZLE_B32`, `DS_(B)PERMUTE_B32`). -/
def isDs : Shape → Bool
  | .dsPermute .. => true
  | .dsSwizzle .. => true
  | _ => false

theorem classes_length : Families.Cdna5.Vint.classes.length = 539 := by
  decide +kernel

-- Compares commit where their encoding says: CMPX to EXEC, VOPC CMP to VCC, VOP3 CMP to an SGPR
-- pair.
#guard Families.Cdna5.Vint.specs.all fun (_, s) =>
  match maskCommit? s.shape with
  | none => !s.name.startsWith "v_cmp"
  | some m =>
    if s.name.startsWith "v_cmpx_" then m == .exec
    else if s.name.endsWith "_vopc" then m == .vcc
    else s.name.endsWith "_vop3" && m == .sdst

-- 162 VOPC and 162 VOP3 compares.
#guard (Families.Cdna5.Vint.specs.filter fun (_, s) => (maskCommit? s.shape).isSome).length == 324

-- Only VALU classes have a modifier path; the LDS lane ops are not VALU.
#guard Families.Cdna5.Vint.specs.all fun (_, s) =>
  (s.dispatch == .plain || s.isValu) && (isDs s.shape == !s.isValu)

end RjIsa.Verify.Cdna5Vint
