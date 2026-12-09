-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Pilot
import RjIsa.Operand.FromDecoded

/-!
# cdna4 execution table

`forms` maps a cdna4 class id (the index of rocjitsu's dispatch table, `DecodedInst.cls`) to the
Lean body of that class and the instruction kind `execute_instruction_locked` and the issue loop
consult (VALU, SALU, VSKIP-affected). Classes without an entry are not covered. The operands are
the decoder's, with the setters it records (`srcOperandsMeta`, `dstOperandsMeta`).

`Form.callback` is the class callback (`inst->execute`) on a decoded instruction: the O1
executor runs it inside `execute_instruction_locked` (`RjIsa.Step`), the FFI backend registers it
as the class handler (`RjIsaFfi.Cdna4.handlers`), so both run one definition.

Covered: the pilot forms 127 `s_add_u32`, 265 `v_mov_b32` (VOP1), 551 `v_add_f32` (VOP2),
805 `v_add_f32` (VOP3).
-/

namespace RjIsa.Exec.Cdna4

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Hand.Cdna4

/-- One covered class. -/
structure Form where
  name : String
  isValu : Bool
  isSalu : Bool
  /-- `is_vskip_affected`: MODE.VSKIP skips the instruction at issue. -/
  vskip : Bool
  /-- The body on the decoded instruction, its sources and its destinations. -/
  body : (c : WaveConfig) → Decode.DecodedInst → List Opnd → List Opnd → Body
  /-- `SOFTWARE_TRAP` (`s_trap`): the issue loop enters the trap handler instead of running the
  body (`RjIsa.Step.issue`). -/
  softwareTrap : Bool := false
  /-- An indirect PC write (`s_setpc_b64`, `s_swappc_b64`): at issue a null target (source 0)
  ends the program instead of running the body. -/
  indirectPc : Bool := false

/-- An encoding field of a decoded instruction (0 when the encoding has none). -/
def fieldOf (i : Decode.DecodedInst) (name : String) : Nat := (i.fields.lookup name).getD 0

/-- Operand `j` of a list, inert when absent (never for a decoded pilot form). -/
def opnd (os : List Opnd) (j : Nat) : Opnd := os.getD j (Opnd.inert .vgpr 32)

/-- The bodies of the covered classes. `wrongMask` is the seeded wrong-write-mask variant of the
VOP2 `v_add_f32` publication mask; only the O1 test executor sets it (`forms` passes `none`). -/
def formsWith (wrongMask : Option (BitVec 64 → BitVec 64)) : Nat → Option Form
  | 127 => some {
      name := "s_add_u32", isValu := false, isSalu := true, vskip := false
      body := fun c _ srcs dsts => sAddU32Sop2 c (opnd srcs 0) (opnd srcs 1) (opnd dsts 0) }
  | 265 => some {
      name := "v_mov_b32_e32", isValu := true, isSalu := false, vskip := true
      body := fun c i srcs dsts => vMovB32Vop1 c (fieldOf i "src0") (opnd dsts 0) (opnd srcs 0) }
  | 551 => some {
      name := "v_add_f32_e32", isValu := true, isSalu := false, vskip := true
      body := fun c i srcs dsts =>
        vAddF32Vop2 c (fieldOf i "src0") (opnd dsts 0) (opnd srcs 0) (opnd srcs 1)
          (wrongMask.getD id) }
  | 805 => some {
      name := "v_add_f32_e64", isValu := true, isSalu := false, vskip := true
      body := fun c i srcs dsts =>
        vAddF32Vop3 c (fieldOf i "abs") (fieldOf i "neg") (fieldOf i "omod") (fieldOf i "clamp")
          (opnd dsts 0) (opnd srcs 0) (opnd srcs 1) }
  | _ => none

/-- The class callback on a decoded instruction: the body on the decoder's operands. -/
def Form.callback (f : Form) (c : WaveConfig) (i : Decode.DecodedInst) : Body :=
  f.body c i (srcOperandsMeta i) (dstOperandsMeta i)

/-- The production table. -/
def forms : Nat → Option Form := formsWith none

/-- The covered class ids. -/
def coveredClasses : List Nat := [127, 265, 551, 805]

end RjIsa.Exec.Cdna4
