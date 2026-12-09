-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Disasm
import RjIsa.Decode.Cdna5.Core

/-!
# gfx1250 disassembly

`DecodedInst.disasm` is rocjitsu's `Instruction::disassemble` with the cdna5 encoding-class
overrides (`generated/cdna5/encodings.h`) and the VOP3P per-class `build_modifiers` overrides
(`generated/cdna5/vop3p.cpp`): the mnemonic with its DPP decoration, the printed destinations and
sources (VOP3 negation, absolute value and true16 half suffixes), then the encoding's modifiers
(DPP16 in the GFX10+ dialect with `fi`, DPP8, VOP3/VOP3P bit arrays, GFX12 cache policy). VOPD
prints both operations (`Vopd::disassemble`).

The shared text helpers (`bitArray`, `omodText`, `vop3Text`, `hex3`) are the cdna4 ones.
-/

namespace RjIsa.Decode.Cdna5

open RjIsa.Decode.Cdna5.Gen

/-- `append_gfx12_hex_hint`. -/
def gfx12Hex (v : Nat) : String := "0x" ++ String.singleton (Nat.digitChar (v % 16))

/-- `amdgpu::append_gfx12_cache_policy`; `kind` is 0 load, 1 store, 2 atomic.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/gfx12_cache_flags.h:55-127 @ e74d2436 -/
def cachePolicy (th scope kind : Nat) : String :=
  let thText :=
    if th == 0 then ""
    else if kind == 2 then
      " th:TH_ATOMIC_" ++
        if th &&& 4 != 0 then
          (if scope ≥ 2 then (if th &&& 2 != 0 then "CASCADE_NT" else "CASCADE_RT") else gfx12Hex th)
        else if th &&& 2 != 0 then (if th &&& 1 != 0 then "NT_RETURN" else "NT")
        else if th &&& 1 != 0 then "RETURN"
        else gfx12Hex th
    else if kind == 0 && th == 7 then " th:" ++ gfx12Hex th
    else
      " th:" ++ (if kind == 1 then "TH_STORE_" else "TH_LOAD_") ++
        match th with
        | 1 => "NT"
        | 2 => "HT"
        | 3 => if scope == 3 then "BYPASS" else if kind == 1 then "WB" else "LU"
        | 4 => "NT_RT"
        | 5 => "RT_NT"
        | 6 => "NT_HT"
        | 7 => "NT_WB"
        | _ => gfx12Hex th
  thText ++
    match scope with
    | 1 => " scope:SCOPE_SE"
    | 2 => " scope:SCOPE_DEV"
    | 3 => " scope:SCOPE_SYS"
    | _ => ""

/-- `amdgpu::dpp::append_dpp16_disassembly` in the GFX10+ dialect (`row_share`, `row_xmask`, no
`row_bcast`) with `fi`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:515-578 @ e74d2436 -/
def dpp16Text (ctrl rowMask bankMask boundCtrl fi : Nat) : String :=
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
    else if 0x150 ≤ c && c ≤ 0x15F then " row_share:" ++ toString (c % 16)
    else if 0x160 ≤ c && c ≤ 0x16F then " row_xmask:" ++ toString (c % 16)
    else " dpp_ctrl:0x" ++ hex3 c
  ctl ++ " row_mask:0x" ++ String.singleton (Nat.digitChar (rowMask % 16)) ++ " bank_mask:0x" ++
    String.singleton (Nat.digitChar (bankMask % 16)) ++
    (if boundCtrl != 0 then " bound_ctrl:1" else "") ++ (if fi != 0 then " fi:1" else "")

/-- `amdgpu::dpp::append_dpp8_disassembly`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:579-592 @ e74d2436 -/
def dpp8Text (laneSel fi : Nat) : String :=
  " dpp8:[" ++ ",".intercalate ((List.range 8).map fun l => toString ((laneSel >>> (3 * l)) % 8)) ++
    "]" ++ (if fi != 0 then " fi:1" else "")

/-- `amdgpu::vop::append_vop3_operand`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:598-613 @ e74d2436 -/
def vop3Operand (name : String) (abs neg half high : Bool) : String :=
  (if neg then "-" else "") ++ (if abs then "|" else "") ++ name ++
    (if half then (if high then ".h" else ".l") else "") ++ (if abs then "|" else "")

/-- `amdgpu::vop::append_vop3p_disassembly` with `display_op_sel_hi`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:629-651 @ e74d2436 -/
def vop3pText (opSel opSelHi negLo negHi clamp count : Nat) (packed showHi : Bool) : String :=
  let mask := 2 ^ count - 1
  let dflt := if packed then mask else 0
  (if opSel &&& mask != 0 then bitArray "op_sel" opSel count else "") ++
    (if showHi && opSelHi &&& mask != dflt then bitArray "op_sel_hi" opSelHi count else "") ++
    (if negLo &&& mask != 0 then bitArray "neg_lo" negLo count else "") ++
    (if negHi &&& mask != 0 then bitArray "neg_hi" negHi count else "") ++
    (if clamp != 0 then " clamp" else "")

/-- Whether a source slot is fieldless or the same object as a destination. -/
def St.skipsEncoded (st : St) (s : Nat) : Bool :=
  (st.slots.getD s default).fieldless || (st.dst.take st.ndst).contains s

/-- `vop3_encoded_source_count` / `vop3p_encoded_source_count`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.cpp:1691-1706,2382-2397 @ e74d2436 -/
def St.encodedCount (st : St) : Nat :=
  ((st.src.take st.nsrc).filter fun s => !st.skipsEncoded s).length

/-- `vop3_encoded_source_index`: the position of source `i` among the encoded sources, or none
when it is fieldless or repeats a destination.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.cpp:1708-1729 @ e74d2436 -/
def St.encodedIndex (st : St) (i : Nat) : Option Nat :=
  let srcs := st.src.take st.nsrc
  let s := srcs.getD i 0
  if st.skipsEncoded s then none
  else some (((srcs.take i).filter fun t => !st.skipsEncoded t).length)

/-- `half_width`: a 16-bit operand whose register reference is a VGPR. -/
def Opnd.halfWidth (o : Opnd) : Bool := o.size == 16 && o.regVgpr

/-- One printed source operand (`append_src_operand`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.h:844-857,1341-1354 @ e74d2436 -/
def srcText (fam : Fam) (fi : FamInfo) (fwin : Nat) (st : St) (i s : Nat) : String :=
  let o := st.slots.getD s default
  let bit (n : String) (m : Nat) := (fi.get fwin n >>> m) % 2 != 0
  match fam with
  | .vop3 =>
    match st.encodedIndex i with
    | some m => vop3Operand o.name (bit "abs" m) (bit "neg" m) o.halfWidth (bit "opsel" m)
    | none => o.name
  | .vop3sdst =>
    match st.encodedIndex i with
    | some m => vop3Operand o.name false (bit "neg" m) false false
    | none => o.name
  | _ => o.name

/-- One printed destination operand (`append_dst_operand`): VOP3 prints the true16 half of a
16-bit VGPR from `op_sel[3]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.h:858-863 @ e74d2436 -/
def dstText (fam : Fam) (fi : FamInfo) (fwin : Nat) (o : Opnd) : String :=
  match fam with
  | .vop3 => vop3Operand o.name false false o.halfWidth ((fi.get fwin "opsel" >>> 3) % 2 != 0)
  | _ => o.name

/-- The DPP16/DPP8 text of `build_modifiers`. -/
def dppText (fi : FamInfo) (fwin : Nat) (st : St) : String :=
  let n m := (st.get m).toNat
  (if fi.dpp.holds fwin then
    dpp16Text (n .dppCtrl) (n .dppRowMask) (n .dppBankMask) (n .dppBoundCtrl) (n .dppFi)
  else "") ++
    (if fi.dpp8.holds fwin then dpp8Text (n .dpp8LaneSel) (n .dppFi) else "")

/-- The GFX12 temporal-hint kind of a memory instruction: atomic, store, else load. -/
def hintKind (fi : FamInfo) (fwin : Nat) : Nat :=
  match fi.hint with
  | some (a, s) => if a.holds fwin then 2 else if s.holds fwin then 1 else 0
  | none => 0

/-- The VOP3P per-class `build_modifiers` overrides (`Cls.mods` 1-3; 4 is the WMMA-scale pair).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:2442-2447,3233-3243,6196-6204 @ e74d2436 -/
def vop3pClassMods (kind : Nat) (g : String → Nat) : String :=
  match kind with
  | 1 =>
    " matrix_a_fmt:" ++ matrixFmtName (g "opsel") ++ " matrix_b_fmt:" ++
      matrixFmtName ((g "opsel_hi_2" <<< 2) ||| g "opsel_hi")
  | 2 =>
    (if g "opsel" &&& 1 != 0 then " index_key:1" else "") ++
      (if g "opsel" &&& 4 != 0 then " matrix_a_reuse" else "") ++
      (if g "opsel_hi_2" != 0 then " matrix_b_reuse" else "")
  | _ =>
    (if g "opsel" &&& 4 != 0 then " matrix_a_reuse" else "") ++
      (if g "opsel_hi_2" != 0 then " matrix_b_reuse" else "") ++
      vop3pText 0 0 (g "neg") (g "neg_hi") 0 3 false true

/-- The encoding's modifiers (`build_modifiers`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.h:504-515,564-573,649-658,730-739,828-841,948-969,1002-1070,1079-1094,1102-1161,1170-1193,1201-1266,1325-1338 @ e74d2436 -/
def modifiers (c : Cls) (fi : FamInfo) (fwin : Nat) (st : St) : String :=
  let g := fi.get fwin
  let flag (n s : String) := if g n != 0 then s else ""
  match c.fam with
  | .smem =>
    (if g "soffset" != 124 && g "ioffset" != 0 then " offset:" ++ toString (g "ioffset") else "") ++
      cachePolicy (g "th") (g "scope") 0 ++ flag "nv" " nv"
  | .vbuffer =>
    flag "offen" " offen" ++ flag "idxen" " idxen" ++
      (if g "ioffset" != 0 then " offset:" ++ toString (g "ioffset") else "") ++
      cachePolicy (g "th") (g "scope") (hintKind fi fwin) ++ flag "nv" " nv"
  | .vimage | .vflat | .vscratch | .vglobal =>
    cachePolicy (g "th") (g "scope") (hintKind fi fwin) ++ flag "nv" " nv"
  | .vop1 | .vop2 | .vopc => dppText fi fwin st
  | .vop3 =>
    vop3Text (g "opsel") (g "clamp") (g "omod") st.encodedCount (fi.opsel.holds fwin) ++
      dppText fi fwin st
  | .vop3sdst => vop3Text 0 (g "clamp") (g "omod") st.encodedCount false ++ dppText fi fwin st
  | .vop3p =>
    if c.mods == 0 then
      vop3pText (g "opsel") (g "opsel_hi" ||| (g "opsel_hi_2" <<< 2)) (g "neg") (g "neg_hi")
          (g "clamp") st.encodedCount (fi.packed.holds fwin) (fi.showOpSelHi.holds fwin) ++
        dppText fi fwin st
    else vop3pClassMods c.mods g
  | _ => ""

/-- `append_mnemonic`: under DPP16/DPP8, VOP1/VOP2 print `_e32` as `_dpp`, VOPC drops it,
VOP3/VOP3P/VOP3-SDST append `_e64_dpp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.cpp:642-649,956-963,1357-1364,1661-1666,2375-2380,2633-2638 @ e74d2436 -/
def mnemonicText (fi : FamInfo) (fwin : Nat) (mn : String) : String :=
  let dpp := fi.dpp.holds fwin || fi.dpp8.holds fwin
  match fi.mnKind with
  | 1 =>
    if dpp && mn.endsWith "_e32" then String.ofList (mn.toList.take (mn.length - 4)) ++ fi.mnSuffix
    else mn
  | 2 => if dpp then mn ++ fi.mnSuffix else mn
  | _ => mn

/-- `Instruction::disassemble`: destinations that are not fieldless, then sources with a size,
not fieldless and (under `omit_repeated_destination_sources_`) not a printed destination,
separated by `", "`, then the modifiers. The classes of `dstNameSlots` print another operand
member (`vdst`) for destination 0; the WMMA-scale pair prints its own modifiers; VOPD prints both
operations.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/instruction.h:640-674,750-766 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:3523-3530 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:431 @ e74d2436 -/
def DecodedInst.disasm (i : DecodedInst) : String :=
  let c := clsOf i.cls
  if c.special == 1 then vopdDisasm (field i.win 0 32) (field i.win 32 32) (field i.win 64 32)
  else
    let fi := famInfo c.fam
    let fwin := i.fwin
    let st := i.state
    let printedDst := (st.dst.take st.ndst).filter fun s => !(st.slots.getD s default).fieldless
    let dsts := ((st.dst.take st.ndst).zipIdx).filterMap fun (s, d) =>
      let o := st.slots.getD s default
      if o.fieldless then none
      else some <| match (if d == 0 then dstNameSlots.lookup i.cls else none) with
        | some v => (st.slots.getD v default).name
        | none => dstText c.fam fi fwin o
    let srcs := ((st.src.take st.nsrc).zipIdx).filterMap fun (s, k) =>
      let o := st.slots.getD s default
      if o.size == 0 || o.fieldless || (st.omitRep && printedDst.contains s) then none
      else some (srcText c.fam fi fwin st k s)
    let ops := dsts ++ srcs
    let mods := if c.special == 2 then wmmaModifiers i.win else modifiers c fi fwin st
    mnemonicText fi fwin i.mnemonic ++ (if ops.isEmpty then "" else " " ++ ", ".intercalate ops) ++
      mods

end RjIsa.Decode.Cdna5
