-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsaTest.BufFmt.Common
import RjIsaTest.O1.MemImage

/-!
The O1 memory corpus's formatted buffer records (`oracle/isarec/records_mem`, MTBUF and MUBUF
`*_FORMAT_*`) against `RjIsa.Mem.BufFmt` (docs/buffmt.md, "Memory cross-check").

From the instruction fields (`srsrc`, `vdata`, `acc`, MTBUF `dfmt`/`nfmt`), the mnemonic
(components, D16, D16_HI, load or store), the V# in the pre-state SGPRs and the pre-state EXEC,
`prepare` gives the request's format fields. Per record:

* `mem-req <format>`: `prepare`'s failure is exactly the record's `unsupportedOperandValue` with no
  request; otherwise the request's `buffer_format`, `buffer_format_encoding`,
  `buffer_components`, `decoded_buffer_format`, `buffer_selectors`, `buffer_d16`, `d16_hi`,
  `elem_size`, `num_elems`, `wf_size`, `exec_mask` (loads: `dst_reg_base`), and `lane_mask` 0
  when `prepare` returns `false`;
* `mem-store <format>`: the request's `store_data` against `captureStore` of the pre-state data
  VGPRs over the request's `lane_mask`;
* `mem-bytes <format>` (stores, not cancelled): the issue boundary's final page bytes against the
  pre-image with each `lane_mask` lane's `store_data` bytes written at its `per_lane_addr`;
* `mem-load <format>` (loads, not cancelled): the destination VGPRs after the issue boundary
  against `completeLoad` of the pre-image bytes at each `lane_mask` lane's `per_lane_addr`
  (`exec_mask` lanes written, SRAM ECC on, ownership from the dispatch's VGPR block).

The address calculation (`lane_mask`, `per_lane_addr`) is the record's (U-ADDR). Cancelled records
(an injected access outcome cancels the instruction) get the first two checks only.
-/

namespace RjIsaTest.BufFmt

open Lean RjIsa.Mem.BufFmt RjIsaTest.O1
open RjIsaTest.O1.Mem (ByteRun MemSetup pageInitial diffRuns runsEq parseRun parseElems bgByte
  memKey hexStr)

/-- MTBUF, and MUBUF `*_FORMAT_*`. -/
def isFormatMnemonic (m : String) : Bool :=
  m.startsWith "TBUFFER_" || (m.startsWith "BUFFER_" && (m.splitOn "_FORMAT_").length > 1)

def hasPart (m p : String) : Bool := (m.splitOn p).length > 1

/-- The component count of a mnemonic's channel suffix. -/
def componentsOf (m : String) : Except String Nat :=
  match (m.splitOn "_").getLast? with
  | some "X" => pure 1
  | some "XY" => pure 2
  | some "XYZ" => pure 3
  | some "XYZW" => pure 4
  | _ => throw s!"no channel suffix in {m}"

def fieldOf (fs : List (String × Nat)) (k : String) : Except String Nat :=
  match fs.lookup k with
  | some v => pure v
  | none => throw s!"instruction has no field {k}"

/-- Byte `a` of the global-memory pre-image: the override with the greatest start `≤ a` when `a`
is inside it, else the background (`RjIsaTest.O1.Mem.pageInitial`). -/
def initByte (seed : UInt64) (init : Array ByteRun) (a : Nat) : UInt8 :=
  match (init.toList.filter (·.at_ ≤ a)).getLast? with
  | some e => if a < e.at_ + e.bytes.size then e.bytes[a - e.at_]! else bgByte seed memKey a
  | none => bgByte seed memKey a

/-- VGPR `r` of a record side's `v` slice. -/
def vreg? (side : Json) (r : Nat) : Except String (Option (Array (BitVec 32))) := do
  match (← side.getObjVal? "v").getObjValAs? String (toString r) with
  | .ok s => pure (some (← parseLanes s))
  | .error _ => pure none

/-- The callback request with the issue boundary's delta applied. -/
def requestOf (j : Json) : Except String Json := do
  let rq ← (← j.getObjVal? "callback").getObjVal? "request"
  let delta ← (← j.getObjVal? "issue").getObjVal? "request_delta"
  pure ((← delta.getObj?).toList.foldl (fun r (k, v) => r.setObjVal! k v) rq)

/-- The request's byte layout of a lane (`texel_byte_range.h` `any_texel_byte_range`, U-ADDR):
byte `k` of a lane is at `per_lane_addr + k`, or, for a lane of `scratch_lane_mask` when
`scratch_swizzle` is set, its swizzle unit `(first + k) / unit` is `scratch_addr_stride` bytes
past the previous one (`first`: the address's offset in its unit after
`scratch_addr_base_offset`). -/
structure LaneLayout where
  addrs : Array Nat
  swizzle : Bool
  swizzleLanes : BitVec 64
  stride : Nat
  unit : Nat
  baseOffset : Nat

def LaneLayout.parse (rq : Json) : Except String LaneLayout := do
  let addrs ← parseElems 16 (← strF rq "per_lane_addr")
  unless addrs.size = 64 do throw "per_lane_addr is not 64 lanes"
  let ems ← rq.getObjValAs? (Array Json) "element_lane_masks"
  unless ems.isEmpty do throw "element_lane_masks (not modelled)"
  let unit ← natF rq "scratch_swizzle_unit"
  unless unit > 0 do throw "scratch_swizzle_unit 0"
  pure { addrs, swizzle := ← boolF rq "scratch_swizzle",
         swizzleLanes := ← hex64F rq "scratch_lane_mask", stride := ← natF rq "scratch_addr_stride",
         unit, baseOffset := ← natF rq "scratch_addr_base_offset" }

/-- The address of byte `k` of `lane`. -/
def LaneLayout.byteAddr (l : LaneLayout) (lane k : Nat) : Nat :=
  let base := l.addrs[lane]!
  if l.swizzle && l.swizzleLanes.getLsbD lane then
    let first := (base - l.baseOffset) % l.unit
    let logical := first + k
    base - first + logical / l.unit * l.stride + logical % l.unit
  else base + k

/-- CDNA4's destination qualification before routing (`compute_unit.cpp`
`qualify_cdna4_memory_destination`, U-MEMSYS): a load whose destination tuple is not inside the
wave's VGPR block (`cfg.vgprs`) and its VGPR or AccVGPR bank (`Wavefront::vgpr_bank`: ordinary
registers below `cfg.accum`, AccVGPRs from 256) has `exec_mask` and `lane_mask` 0. -/
def resultOwned (vgprs accum base count : Nat) : Bool :=
  let ordinary := if accum != 0 then min vgprs accum else vgprs
  let acc := base ≥ 256
  let bankBase := if acc then 256 else 0
  let bankCount := min (if acc && accum != 0 then vgprs - ordinary else ordinary) 256
  base + count ≤ vgprs && bankBase ≤ base && base + count ≤ bankBase + bankCount

/-- Compare named fields; the differing ones. -/
def diffFields (want : Json) (got : List (String × Json)) : Except String (Array String) := do
  let mut out := #[]
  for (k, v) in got do
    let w ← (want.getObjVal? k).mapError fun _ => s!"request has no {k}"
    unless jeq v w do out := out.push s!"{k} lean {v.compress} rocjitsu {w.compress}"
  pure out

/-- Check one memory record; records of other instructions are counted as skipped. -/
def checkMem (t : Tally) (j : Json) : Except String Tally := do
  let mn ← strF j "mnemonic"
  if !isFormatMnemonic mn then return t.count "mem-skipped (not a format instruction)"
  let ws ← (← j.getObjValAs? (Array String) "words").mapM (hexBV 32)
  let some (inst, _) := RjIsa.Decode.decode ws | throw s!"{mn}: words do not decode"
  let fs := inst.fields
  let mtbuf := mn.startsWith "TBUFFER_"
  let srsrc ← fieldOf fs "srsrc"
  let vdata ← fieldOf fs "vdata"
  let acc ← fieldOf fs "acc"
  let format ← if mtbuf then pure (some ((← fieldOf fs "dfmt") ||| ((← fieldOf fs "nfmt") <<< 4)))
    else pure none
  if !mtbuf then
    if (← fieldOf fs "lds") != 0 then throw s!"{mn}: LDS destination (not modelled)"
  let comps ← componentsOf mn
  let d16 := hasPart mn "_D16_"
  let d16Hi := hasPart mn "_D16_HI_"
  let isLoad := hasPart mn "_LOAD_"
  let cfg ← j.getObjVal? "cfg"
  let sgprs ← natF cfg "sgprs"
  let vgprs ← natF cfg "vgprs"
  let accum ← natF cfg "accum"
  let pre ← j.getObjVal? "pre"
  let resource := srsrc * 4
  unless resource + 4 ≤ sgprs do throw s!"{mn}: V# at s{resource} is not four ordinary SGPRs"
  let word3 ← hexBV 32 (← (← pre.getObjVal? "s").getObjValAs? String (toString (resource + 3)))
  let exec ← hexBV 64 (← (← pre.getObjVal? "frame").getObjValAs? String "exec")
  let p := prepare { word3, format, components := comps, isLoad, exec }
  let key := fmtKey p.encoding p.bufferFormat
  let cb ← j.getObjVal? "callback"
  let tag ← strF cb "request_tag"
  let execError ← strF (← cb.getObjVal? "effects") "exec_error"
  let cancelled ← boolF (← j.getObjVal? "effects") "cancelled"
  let mut t := t.count s!"mem-{if isLoad then "load" else "store"} records"
  if p.result = .failure then
    let ok := tag == "none" && execError == "unsupportedOperandValue"
    return (t.count "mem-failure").note s!"mem-req {key}" ok fun _ =>
      s!"{mn} {key}: lean prepare fails, rocjitsu request {tag} exec_error {execError}"
  if tag != "global" || execError != "none" then
    return t.note s!"mem-req {key}" false fun _ =>
      s!"{mn} {key}: lean prepare {repr p.result}, rocjitsu request {tag} exec_error {execError}"
  let rq ← requestOf j
  let laneMask ← hex64F rq "lane_mask"
  let dataBase := vdata + (if acc != 0 then 256 else 0)
  let regs := registerCount comps d16
  -- The block ownership of `complete_buffer_format_load` and `capture_buffer_format_store`.
  let owned := dataBase + regs ≤ vgprs
  let qualified := !isLoad || resultOwned vgprs accum dataBase regs
  let execMask : BitVec 64 := if qualified then p.execMask else 0
  let mine : List (String × Json) := [
    ("buffer_format", hexStr 8 p.bufferFormat),
    ("buffer_format_encoding", toJson p.encoding.value),
    ("buffer_components", toJson p.components),
    ("decoded_buffer_format", Json.mkObj [
      ("widths", toJson ((List.range 4).map p.decoded.widthAt)),
      ("number", toJson p.decoded.number.value)]),
    ("buffer_selectors", hexStr 8 p.selectors),
    ("buffer_d16", toJson d16), ("d16_hi", toJson d16Hi),
    ("elem_size", toJson p.elemSize), ("num_elems", toJson p.numElems),
    ("wf_size", toJson p.wfSize), ("exec_mask", hexStr 16 execMask.toNat)] ++
    (if isLoad then [("dst_reg_base", toJson dataBase)] else [])
  let mut diffs ← diffFields rq mine
  if (p.result = .skipped || !qualified) && laneMask != 0 then
    diffs := diffs.push s!"lean lane_mask 0, rocjitsu lane_mask {hex64 laneMask}"
  t := t.note s!"mem-req {key}" diffs.isEmpty fun _ => s!"{mn} {key}: {diffs}"
  if p.result = .skipped then t := t.count "mem-prepare-false"
  if !qualified then t := t.count "mem-load-destination-unowned"
  if cancelled then t := t.count "mem-cancelled"
  let r : Req := { prep := p, d16, d16Hi }
  let es := p.elemSize
  let layout ← LaneLayout.parse rq
  if layout.swizzle then t := t.count "mem-swizzled"
  let seed := (← hex64F j "seed").toNat.toUInt64
  let setup ← MemSetup.parse (← j.getObjVal? "mem")
  let issue ← j.getObjVal? "issue"
  if !isLoad then
    -- store_data: data VGPRs of the pre-state; a tuple crossing the VGPR block reads as zero.
    let mut data : Array (Array (BitVec 32)) := #[]
    for g in [0:regs] do
      if owned then
        let some v ← vreg? pre (dataBase + g) | throw s!"{mn}: pre-state lacks v{dataBase + g}"
        data := data.push v
      else data := data.push (Array.replicate 64 0)
    let got := captureStore r cdna4Missing laneMask (fun lane g => (data[g]!)[lane]!)
    let want ← strF rq "store_data"
    t := t.note s!"mem-store {key}" (hexOfBytes got == want) fun _ =>
      s!"{mn} {key} sel {p.selectors} lane_mask {hex64 laneMask}: store_data lean {hexOfBytes got}, rocjitsu {want}"
    if cancelled then return t
    -- Final bytes: the touched pages' pre-images with every lane's bytes written in lane order.
    let pb := setup.layout.pageBytes
    let touched ← (← issue.getObjValAs? (Array String) "pages_touched").mapM fun s => do
      pure (← hexBV 64 s).toNat
    let pages ← (← issue.getObjValAs? (Array Json) "pages").mapM (parseRun "addr" 16)
    let preImgs := touched.map fun b => (b, (pageInitial seed setup.init pb b).bytes)
    let mut imgs := preImgs
    let mut outside : Array Nat := #[]
    for lane in [0:64] do
      if laneMask.getLsbD lane then
        for i in [0:es] do
          let a := layout.byteAddr lane i
          match imgs.findIdx? (fun (b, _) => b ≤ a && a < b + pb) with
          | some k => imgs := imgs.modify k fun (b, img) => (b, img.set! (a - b) got[lane * es + i]!)
          | none => outside := outside.push a
    let rendered := (preImgs.zip imgs).foldl (fun acc ((b, x), (_, y)) => acc ++ diffRuns b x y) #[]
    let ok := outside.isEmpty && runsEq rendered pages
    let render (rs : Array ByteRun) : String :=
      ", ".intercalate (rs.toList.map fun r => s!"{hex64 (BitVec.ofNat 64 r.at_)}:{hexOfBytes r.bytes.data}")
    return t.note s!"mem-bytes {key}" ok fun _ =>
      s!"{mn} {key}: final bytes lean [{render rendered}], rocjitsu [{render pages}], unmapped {outside.size}"
  -- Loads.
  if cancelled then return t
  let execMask ← hex64F rq "exec_mask"
  let mut old : Array (Array (BitVec 32)) := #[]
  for g in [0:regs] do
    if owned then
      let some v ← vreg? pre (dataBase + g) | throw s!"{mn}: pre-state lacks v{dataBase + g}"
      old := old.push v
  let resp : Array UInt8 := (List.range (64 * es)).toArray.map fun k =>
    if laneMask.getLsbD (k / es) then initByte seed setup.init (layout.byteAddr (k / es) (k % es))
    else 0
  let written := completeLoad r cdna4SramEcc owned execMask laneMask resp
    (fun lane g => (old[g]!)[lane]!)
  let diff ← j.getObjVal? "diff"
  let changed := (← (← diff.getObjVal? "v").getObj?).toList.map (·.1)
  let mut bad : Array String := #[]
  for k in changed do
    unless owned && k.toNat?.any (fun n => dataBase ≤ n && n < dataBase + regs) do
      bad := bad.push s!"v{k} changed"
  if owned then
    for g in [0:regs] do
      let post ← match ← vreg? diff (dataBase + g) with
        | some v => pure v
        | none => pure old[g]!
      for lane in [0:64] do
        let want := post[lane]!
        let exp := match written.lookup lane with
          | some ws => ws.getD g 0
          | none => (old[g]!)[lane]!
        if exp != want && bad.size < 4 then
          bad := bad.push s!"v{dataBase + g} lane {lane}: lean {hex32 exp}, rocjitsu {hex32 want} (pre {hex32 (old[g]!)[lane]!})"
  return t.note s!"mem-load {key}" bad.isEmpty fun _ =>
    s!"{mn} {key} sel {p.selectors} lane_mask {hex64 laneMask}: {bad}"

end RjIsaTest.BufFmt
