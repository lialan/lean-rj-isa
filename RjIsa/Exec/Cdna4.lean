-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Hand.Cdna4.Pilot
import RjIsa.Operand.FromDecoded

/-!
# cdna4 execution table

`forms` maps a cdna4 class id (the index of rocjitsu's dispatch table, `DecodedInst.cls`) to the
Lean body of that class with the construction-time operand setters the decoder does not record
(`RjIsa.Operand.Setters`: the VGPR-index roles of the generated constructors) and the
instruction kind `execute_instruction_locked` and the issue loop consult (VALU, SALU,
VSKIP-affected). Classes without an entry are not covered.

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
  srcSet : Nat → Setters := fun _ => {}
  dstSet : Nat → Setters := fun _ => {}
  /-- The body on the decoded instruction, its sources and its destinations. -/
  body : (c : WaveConfig) → Decode.DecodedInst → List Opnd → List Opnd → Body

/-- An encoding field of a decoded instruction (0 when the encoding has none). -/
def fieldOf (i : Decode.DecodedInst) (name : String) : Nat := (i.fields.lookup name).getD 0

/-- VALU roles: sources `Src0`, `Src1`, ... in order; destinations `Dst`. -/
def valuSrcRole (j : Nat) : Setters :=
  { role := match j with | 0 => .src0 | 1 => .src1 | _ => .src2 }

def valuDstRole (_ : Nat) : Setters := { role := .dst }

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
      srcSet := valuSrcRole, dstSet := valuDstRole
      body := fun c i srcs dsts => vMovB32Vop1 c (fieldOf i "src0") (opnd dsts 0) (opnd srcs 0) }
  | 551 => some {
      name := "v_add_f32_e32", isValu := true, isSalu := false, vskip := true
      srcSet := valuSrcRole, dstSet := valuDstRole
      body := fun c i srcs dsts =>
        vAddF32Vop2 c (fieldOf i "src0") (opnd dsts 0) (opnd srcs 0) (opnd srcs 1)
          (wrongMask.getD id) }
  | 805 => some {
      name := "v_add_f32_e64", isValu := true, isSalu := false, vskip := true
      srcSet := valuSrcRole, dstSet := valuDstRole
      body := fun c i srcs dsts =>
        vAddF32Vop3 c (fieldOf i "abs") (fieldOf i "neg") (fieldOf i "omod") (fieldOf i "clamp")
          (opnd dsts 0) (opnd srcs 0) (opnd srcs 1) }
  | _ => none

/-- The production table. -/
def forms : Nat → Option Form := formsWith none

/-- The covered class ids. -/
def coveredClasses : List Nat := [127, 265, 551, 805]

end RjIsa.Exec.Cdna4
