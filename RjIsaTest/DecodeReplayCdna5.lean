-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjIsa.Decode.Cdna5.Disasm

/-!
`decode_replay_cdna5`: replay the gfx1250 O0 decoder oracle records (`oracle/o0/corpus/cdna5`)
against the Lean cdna5 decoder with the gfx1250 feature mask.

The record schema is the gfx950 one (`RjIsaTest/DecodeReplay.lean`) with the cdna5 additions:
`int.feat` (`required_isa_features()`), 64-bit literals in the operand observation, the wave-mask
capability bit, `fields` null for VOPD, and the DPP8 member. Every observation is compared;
mismatches are listed per category. Exit status 1 on any mismatch.

Usage: decode_replay_cdna5 FILE.jsonl...
-/

open Lean RjIsa.Decode.Cdna5 RjIsa.Decode.Cdna5.Gen
open RjIsa.Decode (Role LaneFmt hexLower)

namespace DecodeReplayCdna5

/-- Parse `"0x..."`. -/
def hexNat (s : String) : Option Nat :=
  let cs := s.toList
  match cs with
  | '0' :: 'x' :: ds =>
    ds.foldl (fun acc c => acc.bind fun a =>
      if '0' ≤ c && c ≤ '9' then some (16 * a + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (16 * a + (c.toNat - 'a'.toNat + 10))
      else if 'A' ≤ c && c ≤ 'F' then some (16 * a + (c.toNat - 'A'.toNat + 10))
      else none) (some 0)
  | _ => none

/-- Lower-case `0x%08x`. -/
def hex8 (n : Nat) : String :=
  let d := Nat.toDigits 16 n
  "0x" ++ String.ofList (List.replicate (8 - d.length) '0' ++ d)

/-- `amdgpu::VgprMsbRole` enumerator name. -/
def roleName : Role → String
  | .none => "None" | .src0 => "Src0" | .src1 => "Src1" | .src2 => "Src2" | .dst => "Dst"

/-- `Operand::LaneInlineFloatFormat` enumerator name. -/
def laneFmtName : LaneFmt → String
  | .f16 => "F16" | .f32 => "F32" | .bf16 => "BF16"

/-- The capability flags `is_vgpr | reads_value << 1 | is_writable << 2 | is_wave_mask << 3 |
is_vopd_source << 4`: a fieldless operand is inert, no cdna5 operand is marked a VOPD source. -/
def capsOf (o : Opnd) : Nat :=
  (if o.isVgpr then 1 else 0) + (if o.fieldless then 0 else 2 + 4) + (if o.waveMask then 8 else 0)

/-- The operand observation `[type, size, encoding, fieldless, literal64, name, role,
lane format, byte mask, preserve, caps, decoded VGPR]`. -/
def opJson (o : Opnd) : Json :=
  Json.arr #[Json.str o.ty.cname, Json.num o.size, Json.num o.val,
    Json.num (if o.fieldless then 1 else 0),
    (match o.has64, o.lit64 with
     | true, some v => Json.str ("0x" ++ hexLower v)
     | _, _ => Json.null),
    Json.str o.name, Json.str (roleName o.role), Json.str (laneFmtName o.laneFmt), Json.num o.bmask,
    Json.num (if o.preserve then 1 else 0), Json.num (capsOf o),
    match o.decodedVgpr with
    | some (r, w) => Json.arr #[Json.num r, Json.num w]
    | none => Json.null]

/-- The SDWA/DPP/DPP8 members the class declares (`null` for classes without any), with
`dpp_modifiers_` as `[absolute, negate]`. -/
def modsJson (i : DecodedInst) : Json :=
  let fi := famInfo (clsOf i.cls).fam
  if (clsOf i.cls).special == 1 || (fi.mods.isEmpty && fi.dppMods.isNone) then Json.null
  else
    let vals := fi.mods.map fun m => (m.cname, Json.num (i.meta m))
    let dm := if fi.dppMods.isSome then
      [("dpp_modifiers_", Json.arr #[Json.num i.dppMods.1, Json.num i.dppMods.2])] else []
    Json.mkObj (vals ++ dm)

/-- Lean's `int` observation of a decoded instruction. -/
def intJson (i : DecodedInst) : Json :=
  let st := i.state
  let dsts := st.dst.take st.ndst
  let srcs := st.src.take st.nsrc
  let alias := srcs.map fun s => match dsts.idxOf? s with
    | some d => (d : Int)
    | none => -1
  let fi := famInfo (clsOf i.cls).fam
  Json.mkObj [
    ("cls", Json.num i.cls), ("pubcls", Json.num i.cls), ("enc", Json.num i.encodingId),
    ("op", Json.num i.opcode),
    ("raw", Json.arr (i.words.map fun w => Json.str (hex8 w.toNat))),
    ("dst", Json.arr (i.dsts.map opJson).toArray), ("src", Json.arr (i.srcs.map opJson).toArray),
    ("alias", Json.arr (alias.map fun a => Json.num a).toArray),
    ("fields", match i.fields with
      | some fs => Json.mkObj [("struct", Json.str fi.struct),
          ("f", Json.mkObj (fs.map fun (n, v) => (n, Json.num v)))]
      | none => Json.null),
    ("mods", modsJson i), ("feat", Json.num i.features)]

/-- JSON equality: both values rendered by the same printer (objects in key order). -/
def jeq (a b : Json) : Bool := a.compress == b.compress

/-- One record's comparison: the list of differing aspects. -/
def check (r : Json) : Except String (String × List String) := do
  let feats := gfx1250Features
  let cat ← r.getObjValAs? String "cat"
  let n ← r.getObjValAs? Nat "n"
  let wordsJ ← r.getObjValAs? (Array String) "words"
  let words ← wordsJ.mapM fun s => match hexNat s with
    | some v => pure (BitVec.ofNat 32 v)
    | none => throw s!"bad word {s}"
  let window := words.extract 0 n
  let padded := window ++ Array.replicate (4 - window.size) 0
  let mut diffs : List String := []
  -- Public C API on the padded buffer.
  let pub ← r.getObjVal? "pub"
  let pubOk := (pub.getObjValAs? Nat "ok").toOption == some 1
  match decodeWindow feats padded with
  | .ok (i, _) =>
    if !pubOk then diffs := diffs ++ ["pub.ok: native rejects, Lean decodes"]
    else
      if (pub.getObjValAs? Nat "size").toOption != some i.size then
        diffs := diffs ++ [s!"pub.size: {pub.getObjValD "size"} vs {i.size}"]
      if (pub.getObjValAs? String "mn").toOption != some i.mnemonic then
        diffs := diffs ++ [s!"pub.mn: {pub.getObjValD "mn"} vs {i.mnemonic}"]
      if (pub.getObjValAs? String "dis").toOption != some i.disasm then
        diffs := diffs ++ [s!"pub.dis: {pub.getObjValD "dis"} vs \"{i.disasm}\""]
  | .error _ => if pubOk then diffs := diffs ++ ["pub.ok: native decodes, Lean rejects"]
  -- Length-aware window.
  let win ← r.getObjVal? "win"
  let winOk := (win.getObjValAs? Nat "ok").toOption == some 1
  match decodeWindow feats window with
  | .ok (i, _) =>
    if !winOk then diffs := diffs ++ [s!"win: native error {win.getObjValD "err"}, Lean decodes"]
    else if (win.getObjValAs? Nat "size").toOption != some i.size then
      diffs := diffs ++ [s!"win.size: {win.getObjValD "size"} vs {i.size}"]
  | .error e =>
    if winOk then diffs := diffs ++ [s!"win: native decodes, Lean error {e}"]
    else if (win.getObjValAs? String "err").toOption != some e then
      diffs := diffs ++ [s!"win.err: {win.getObjValD "err"} vs \"{e}\""]
  -- Internal identity of the padded decode.
  let int ← r.getObjVal? "int"
  match decodeWindow feats padded with
  | .ok (i, _) =>
    match int.getObjVal? "cls" with
    | .ok _ =>
      let mine := intJson i
      for k in ["cls", "pubcls", "enc", "op", "raw", "dst", "src", "alias", "fields", "mods",
          "feat"] do
        unless jeq (int.getObjValD k) (mine.getObjValD k) do
          diffs := diffs ++ [s!"int.{k}: {(int.getObjValD k).compress} vs {(mine.getObjValD k).compress}"]
    | .error _ => diffs := diffs ++ [s!"int: native error {int.getObjValD "err"}, Lean decodes"]
  | .error e =>
    match int.getObjValAs? String "err" with
    | .ok m => if m != e then diffs := diffs ++ [s!"int.err: \"{m}\" vs \"{e}\""]
    | .error _ => diffs := diffs ++ [s!"int: native decodes, Lean error {e}"]
  return (cat, diffs)

end DecodeReplayCdna5

open DecodeReplayCdna5 in
def main (args : List String) : IO UInt32 := do
  let mut total := 0
  let mut bad := 0
  let mut perCat : Std.HashMap String (Nat × Nat) := {}
  let mut shown := 0
  let mut aspects : Std.HashMap String Nat := {}
  for path in args do
    for line in ← IO.FS.lines path do
      if line.isEmpty then continue
      total := total + 1
      let res : Except String (String × List String × String) := match Json.parse line with
        | .ok j => (check j).map fun (cat, d) => (cat, d, (j.getObjValAs? String "seed").toOption.getD "?")
        | .error e => .error e
      match res with
      | .error e =>
        bad := bad + 1
        IO.eprintln s!"record {total}: {e}"
      | .ok (cat, diffs, seed) =>
        let (a, b) := perCat.getD cat (0, 0)
        perCat := perCat.insert cat (a + 1, b + (if diffs.isEmpty then 0 else 1))
        unless diffs.isEmpty do
          bad := bad + 1
          for d in diffs do
            let key := (d.splitOn ":").headD d
            aspects := aspects.insert key (aspects.getD key 0 + 1)
          if shown < 60 then
            shown := shown + 1
            IO.println s!"MISMATCH {seed} [{cat}]: {diffs}"
  for (cat, (a, b)) in perCat.toList.mergeSort (fun x y => x.1 ≤ y.1) do
    IO.println s!"category {cat}: {a} records, {a - b} agree, {b} differ"
  for (k, v) in aspects.toList.mergeSort (fun x y => x.1 ≤ y.1) do
    IO.println s!"aspect {k}: {v}"
  IO.println s!"decode_replay_cdna5: {total} records, {total - bad} agree, {bad} differ"
  return if bad == 0 && total > 0 then 0 else 1
