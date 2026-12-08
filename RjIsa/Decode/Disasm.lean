-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core

/-!
# Disassembly

`DecodedInst.disasm` is rocjitsu's `Instruction::disassemble` with the cdna4 encoding-class
overrides (`generated/cdna4/encodings.h`): mnemonic, the printed destinations and sources,
then the encoding's modifiers.
-/

namespace RjIsa.Decode

open Gen.Cdna4

/-- `amdgpu::sdwa::selection_name`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/sdwa_disassembly.h:44-51 @ e74d2436 -/
def sdwaSelName (s : Int) : String :=
  match s with
  | 0 => "BYTE_0" | 1 => "BYTE_1" | 2 => "BYTE_2" | 3 => "BYTE_3" | 4 => "WORD_0"
  | 5 => "WORD_1" | 6 => "DWORD"
  | _ => "invalid(" ++ toString s ++ ")"

/-- `amdgpu::sdwa::destination_unused_name`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/sdwa_disassembly.h:53-60 @ e74d2436 -/
def sdwaUnusedName (s : Int) : String :=
  match s with
  | 0 => "UNUSED_PAD" | 1 => "UNUSED_SEXT" | 2 => "UNUSED_PRESERVE"
  | _ => "invalid(" ++ toString s ++ ")"

/-- `amdgpu::sdwa::append_source`: `sext(...)` for integer sources, `-`/`|...|` for
floating-point ones.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/sdwa_disassembly.h:24-42 @ e74d2436 -/
def sdwaSource (name : String) (fmt sext neg abs : Int) : String :=
  let intg := fmt == 0
  (if intg && sext != 0 then "sext(" else "") ++ (if !intg && neg != 0 then "-" else "") ++
    (if !intg && abs != 0 then "|" else "") ++ name ++ (if !intg && abs != 0 then "|" else "") ++
    (if intg && sext != 0 then ")" else "")

/-- `amdgpu::sdwa::append_source_attributes`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/sdwa_disassembly.h:62-70 @ e74d2436 -/
def sdwaSourceAttrs (st : St) : String :=
  " src0_sel:" ++ sdwaSelName (st.get .sdwaSrc0Sel) ++
    (if st.get .sdwaSrc1Opnd != 0 then " src1_sel:" ++ sdwaSelName (st.get .sdwaSrc1Sel) else "")

/-- `omod` spelling.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:668-674 @ e74d2436 -/
def omodText (omod : Int) : String :=
  if omod == 1 then " mul:2" else if omod == 2 then " mul:4" else if omod == 3 then " div:2"
  else ""

/-- `amdgpu::sdwa::append_destination_attributes`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/sdwa_disassembly.h:72-97 @ e74d2436 -/
def sdwaDestAttrs (st : St) : String :=
  (if st.get .sdwaClamp != 0 then " clamp" else "") ++ omodText (st.get .sdwaOmod) ++
    " dst_sel:" ++ sdwaSelName (st.get .sdwaDstSel) ++ " dst_unused:" ++
    sdwaUnusedName (st.get .sdwaDstUnused) ++ sdwaSourceAttrs st

/-- Three lower-case hexadecimal digits. -/
def hex3 (n : Nat) : String :=
  String.ofList [Nat.digitChar ((n >>> 8) % 16), Nat.digitChar ((n >>> 4) % 16),
    Nat.digitChar (n % 16)]

/-- `amdgpu::dpp::append_dpp16_disassembly` in the Gfx9 dialect, without `fi`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:516-577 @ e74d2436 -/
def dpp16Text (ctrl rowMask bankMask boundCtrl : Nat) : String :=
  let c := ctrl
  let ctl :=
    if c ≤ 0xFF then
      " quad_perm:[" ++ ",".intercalate ((List.range 4).map fun l => toString ((c >>> (2 * l)) % 4)) ++ "]"
    else if 0x101 ≤ c && c ≤ 0x10F then " row_shl:" ++ toString (c % 16)
    else if 0x111 ≤ c && c ≤ 0x11F then " row_shr:" ++ toString (c % 16)
    else if 0x121 ≤ c && c ≤ 0x12F then " row_ror:" ++ toString (c % 16)
    else if c == 0x130 then " wave_shl:1"
    else if c == 0x134 then " wave_rol:1"
    else if c == 0x138 then " wave_shr:1"
    else if c == 0x13C then " wave_ror:1"
    else if c == 0x140 then " row_mirror"
    else if c == 0x141 then " row_half_mirror"
    else if c == 0x142 then " row_bcast:15"
    else if c == 0x143 then " row_bcast:31"
    else if 0x150 ≤ c && c ≤ 0x15F then " row_newbcast:" ++ toString (c % 16)
    else " dpp_ctrl:0x" ++ hex3 c
  ctl ++ " row_mask:0x" ++ String.singleton (Nat.digitChar (rowMask % 16)) ++ " bank_mask:0x" ++
    String.singleton (Nat.digitChar (bankMask % 16)) ++ (if boundCtrl != 0 then " bound_ctrl:1" else "")

/-- `amdgpu::vop::append_vop3_operand` without half-width suffixes (cdna4 passes `false`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:598-613 @ e74d2436 -/
def vop3Operand (name : String) (abs neg : Bool) : String :=
  (if neg then "-" else "") ++ (if abs then "|" else "") ++ name ++ (if abs then "|" else "")

/-- `amdgpu::vop::append_bit_array`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:615-627 @ e74d2436 -/
def bitArray (name : String) (bits count : Nat) : String :=
  " " ++ name ++ ":[" ++
    ",".intercalate ((List.range count).map fun k => if (bits >>> k) % 2 != 0 then "1" else "0") ++ "]"

/-- `amdgpu::vop::append_vop3p_disassembly`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:630-651 @ e74d2436 -/
def vop3pText (opSel opSelHi negLo negHi clamp count : Nat) (packed : Bool) : String :=
  let mask := 2 ^ count - 1
  let dflt := if packed then mask else 0
  (if opSel &&& mask != 0 then bitArray "op_sel" opSel count else "") ++
    (if opSelHi &&& mask != dflt then bitArray "op_sel_hi" opSelHi count else "") ++
    (if negLo &&& mask != 0 then bitArray "neg_lo" negLo count else "") ++
    (if negHi &&& mask != 0 then bitArray "neg_hi" negHi count else "") ++
    (if clamp != 0 then " clamp" else "")

/-- `amdgpu::vop::append_vop3_disassembly`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:654-675 @ e74d2436 -/
def vop3Text (opSel clamp omod count : Nat) (showOpSel : Bool) : String :=
  let shown := (opSel &&& (2 ^ count - 1)) ||| (((opSel >>> 3) % 2) <<< count)
  (if showOpSel && shown != 0 then bitArray "op_sel" shown (count + 1) else "") ++
    (if clamp != 0 then " clamp" else "") ++ omodText omod

/-- Whether source `j` is fieldless or the same object as a destination. -/
def St.skipsEncoded (st : St) (s : Nat) : Bool :=
  (st.slots.getD s default).fieldless || (st.dst.take st.ndst).contains s

/-- `vop3_encoded_source_count`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:882-897 @ e74d2436 -/
def St.encodedCount (st : St) : Nat :=
  ((st.src.take st.nsrc).filter fun s => !st.skipsEncoded s).length

/-- `vop3_encoded_source_index`: the position of source `i` among the encoded sources, or
none when it is fieldless or repeats a destination.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:899-921 @ e74d2436 -/
def St.encodedIndex (st : St) (i : Nat) : Option Nat :=
  let srcs := st.src.take st.nsrc
  let s := srcs.getD i 0
  if st.skipsEncoded s then none
  else some (((srcs.take i).filter fun t => !st.skipsEncoded t).length)

/-- One printed source operand.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.h:504-517,743-756,922-935 @ e74d2436 -/
def srcText (fam : Fam) (fi : FamInfo) (fwin : Nat) (st : St) (i s : Nat) : String :=
  let name := (st.slots.getD s default).name
  match fam with
  | .vop1 | .vop2 | .vopc =>
    if fi.get fwin "src0" == 249 && st.get .sdwaSrc0Opnd == (s + 1 : Nat) then
      sdwaSource name (st.get .sdwaSrc0Fmt) (st.get .sdwaSrc0Sext) (st.get .sdwaSrc0Neg)
        (st.get .sdwaSrc0Abs)
    else if fi.get fwin "src0" == 249 && st.get .sdwaSrc1Opnd == (s + 1 : Nat) then
      sdwaSource name (st.get .sdwaSrc1Fmt) (st.get .sdwaSrc1Sext) (st.get .sdwaSrc1Neg)
        (st.get .sdwaSrc1Abs)
    else name
  | .vop3 =>
    match st.encodedIndex i with
    | some m =>
      vop3Operand name ((fi.get fwin "abs" >>> m) % 2 != 0) ((fi.get fwin "neg" >>> m) % 2 != 0)
    | none => name
  | .vop3sdst =>
    match st.encodedIndex i with
    | some m => vop3Operand name false ((fi.get fwin "neg" >>> m) % 2 != 0)
    | none => name
  | _ => name

/-- The encoding's modifiers (`build_modifiers`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.h:457-469,518-529,589-594,667-678,717-726,737-742,773-792,810-834,842-860,883-904,916-921 @ e74d2436 -/
def modifiers (fam : Fam) (fi : FamInfo) (fwin : Nat) (st : St) : String :=
  let g := fi.get fwin
  let flag (n s : String) := if g n != 0 then s else ""
  match fam with
  | .smem =>
    (if g "soffset_en" != 0 && g "imm" != 0 then " offset:" ++ toString (g "offset") else "") ++
      flag "glc" " glc" ++ flag "nv" " nv"
  | .vop1 | .vop2 =>
    (if g "src0" == 249 then sdwaDestAttrs st else "") ++
      (if fi.dpp.holds fwin then
        dpp16Text (st.get .dppCtrl).toNat (st.get .dppRowMask).toNat (st.get .dppBankMask).toNat
          (st.get .dppBoundCtrl).toNat
      else "")
  | .vopc => if g "src0" == 249 then sdwaSourceAttrs st else ""
  | .vop3p =>
    vop3pText (g "op_sel") (g "op_sel_hi" ||| (g "op_sel_hi_2" <<< 2)) (g "neg") (g "neg_hi")
      (g "clamp") (if fi.omitMods.holds fwin then 0 else st.encodedCount) (fi.packed.holds fwin)
  | .vop3 => vop3Text (g "op_sel") (g "clamp") (g "omod") st.encodedCount (fi.opsel.holds fwin)
  | .vop3sdst => vop3Text 0 (g "clamp") (g "omod") st.encodedCount false
  | .ds =>
    (if fi.split.holds fwin then
      (if g "offset0" != 0 then " offset0:" ++ toString (g "offset0") else "") ++
        (if g "offset1" != 0 then " offset1:" ++ toString (g "offset1") else "")
    else
      let off := g "offset0" ||| (g "offset1" <<< 8)
      if off != 0 then " offset:" ++ toString off else "") ++ flag "gds" " gds"
  | .mubuf =>
    flag "offen" " offen" ++ flag "idxen" " idxen" ++
      (if g "offset" != 0 then " offset:" ++ toString (g "offset") else "") ++ flag "sc0" " sc0" ++
      flag "sc1" " sc1" ++ flag "nt" " nt" ++ flag "lds" " lds"
  | .mtbuf =>
    flag "offen" " offen" ++ (if g "offset" != 0 then " offset:" ++ toString (g "offset") else "") ++
      flag "sc0" " sc0" ++ flag "sc1" " sc1" ++ flag "nt" " nt"
  | .flat =>
    let raw := g "offset" ||| (g "pad_12" <<< 12)
    let off : Int := if g "seg" == 0 then (g "offset" : Int)
      else if raw &&& 0x1000 != 0 then (raw : Int) - 0x2000 else raw
    (if off != 0 then " offset:" ++ toString off else "") ++ flag "sc0" " sc0" ++ flag "sc1" " sc1" ++
      flag "nt" " nt"
  | _ => ""

/-- `append_mnemonic`: VOP1/VOP2 DPP forms print `_e32` as `_dpp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:292-299 @ e74d2436 -/
def mnemonicText (fam : Fam) (fi : FamInfo) (fwin : Nat) (mn : String) : String :=
  match fam with
  | .vop1 | .vop2 =>
    if fi.dpp.holds fwin && mn.endsWith "_e32" then
      String.ofList (mn.toList.take (mn.length - 4)) ++ "_dpp"
    else mn
  | _ => mn

/-- `Instruction::disassemble`: destinations that are not fieldless, then sources with a
size and not fieldless, separated by `", "`, then the modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/instruction.h:641-674,747-766 @ e74d2436 -/
def DecodedInst.disasm (i : DecodedInst) : String :=
  let c := clsOf i.cls
  let fi := famInfo c.fam
  let fwin := i.fwin
  let st := i.state
  let dsts := (st.dst.take st.ndst).filterMap fun s =>
    let o := st.slots.getD s default
    if o.fieldless then none else some o.name
  let srcs := ((st.src.take st.nsrc).zipIdx).filterMap fun (s, k) =>
    let o := st.slots.getD s default
    if o.size == 0 || o.fieldless then none else some (srcText c.fam fi fwin st k s)
  let ops := dsts ++ srcs
  mnemonicText c.fam fi fwin i.mnemonic ++ (if ops.isEmpty then "" else " " ++ ", ".intercalate ops) ++
    modifiers c.fam fi fwin st

end RjIsa.Decode
