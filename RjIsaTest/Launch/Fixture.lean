-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjIsa.Launch

/-!
# Launch fixtures (`oracle/launch/fixtures.json`, schema `rjisa-launch-inputs/1`)

One fixture is one launch (`docs/launch.md`, "Fixtures"): the object name, kernel, grid,
workgroup, dimension count, code base, kernarg address, kernarg (`hex`, or `args` by
explicit-argument index with `u64`/`u32`/`hex` values and the `hidden` rule), buffers (`hex`,
`word` repeated, or `ramp32` [start, step] words), dynamic group and private segment sizes, and on
gfx1250 an optional cluster size (`cluster`). Addresses and 64-bit values are "0x" hex strings or
JSON numbers. The fixture file's `target` (absent: gfx950) selects the device (`deviceFor`).
-/

namespace RjIsaTest.Launch

open Lean RjIsa RjIsa.Launch

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Hex digits (an optional "0x" prefix) as a number. -/
def parseHex (s : String) : Except String Nat := do
  let cs := s.toList
  let cs := if cs.take 2 == ['0', 'x'] then cs.drop 2 else cs
  if cs.isEmpty then throw s!"not a hex number: {s}"
  cs.foldlM (fun acc c => match hexDigit? c with
    | some d => pure (acc * 16 + d)
    | none => throw s!"not a hex number: {s}") 0

/-- Pairs of hex digits as bytes. -/
def hexPairs : List Char → Array UInt8 → Except String (Array UInt8)
  | a :: b :: rest, acc =>
    match hexDigit? a, hexDigit? b with
    | some x, some y => hexPairs rest (acc.push (x * 16 + y).toUInt8)
    | _, _ => throw "not a hex byte string"
  | [], acc => pure acc
  | [_], _ => throw "odd hex byte string"

def parseHexBytes (s : String) : Except String ByteArray := do
  return ⟨← hexPairs s.toList #[]⟩

/-- A JSON natural or a hex string. -/
def jsonNat (j : Json) : Except String Nat :=
  match j with
  | .str s => parseHex s
  | _ => j.getNat?

def dim3 (j : Json) : Except String Dim3 := do
  let a ← j.getArr?
  unless a.size == 3 do throw "a dimension triple has three numbers"
  return { x := ← (a[0]?.getD Json.null).getNat?, y := ← (a[1]?.getD Json.null).getNat?,
           z := ← (a[2]?.getD Json.null).getNat? }

/-- An explicit kernel argument's bytes. -/
def argBytes (j : Json) : Except String ByteArray := do
  if let .ok h := j.getObjValAs? String "hex" then return ← parseHexBytes h
  if let .ok v := j.getObjVal? "u64" then return leBytesOf (← jsonNat v) 8
  return leBytesOf (← jsonNat (← j.getObjVal? "u32")) 4

/-- A buffer's bytes (`tools/launch/launch_fixtures.py` `buffer_bytes`). -/
def bufferBytes (j : Json) : Except String ByteArray := do
  if let .ok h := j.getObjValAs? String "hex" then return ← parseHexBytes h
  let n ← jsonNat (← j.getObjVal? "size")
  if let .ok w := j.getObjVal? "word" then
    let w ← jsonNat w
    return ⟨(Array.range n).map fun k => (w >>> (8 * (k % 4))).toUInt8⟩
  let r ← (← j.getObjVal? "ramp32").getArr?
  let s ← jsonNat (r[0]?.getD Json.null)
  let d ← jsonNat (r[1]?.getD Json.null)
  return ⟨(Array.range n).map fun k => (((s + d * (k / 4)) % 2 ^ 32) >>> (8 * (k % 4))).toUInt8⟩

structure Fixture where
  name : String
  codeObject : String
  kernel : String
  grid : Dim3
  workgroup : Dim3
  dims : Nat
  codeBase : Nat
  kernargAddress : Nat
  kernarg : KernargSpec
  /-- "clr" or "zero" for built kernargs, "" for raw bytes. -/
  hidden : String
  buffers : List (Nat × ByteArray)
  groupSegmentSize : Nat
  privateSegmentSize : Nat
  cluster : Option Dim3 := none

def Fixture.parse (j : Json) : Except String Fixture := do
  let name ← j.getObjValAs? String "name"
  let k ← j.getObjVal? "kernarg"
  let (spec, hidden) ← match k.getObjValAs? String "hex" with
    | .ok h => pure (KernargSpec.raw (← parseHexBytes h), "")
    | .error _ => do
      let args ← (← k.getObjVal? "args").getArr?
      let args ← args.toList.mapM fun a => do
        pure ((← a.getObjValAs? Nat "index"), ← argBytes a)
      let hidden ← k.getObjValAs? String "hidden"
      let h ← match hidden with
        | "clr" => pure HiddenArgs.clr
        | "zero" => pure HiddenArgs.zero
        | _ => throw s!"{name}: hidden must be clr or zero"
      pure (KernargSpec.build args h, hidden)
  let bufs ← (← j.getObjVal? "buffers").getArr?
  let buffers ← bufs.toList.mapM fun b => do
    pure ((← jsonNat (← b.getObjVal? "address")), ← bufferBytes b)
  return {
    name, kernarg := spec, hidden, buffers,
    codeObject := ← j.getObjValAs? String "code_object",
    kernel := ← j.getObjValAs? String "kernel",
    grid := ← dim3 (← j.getObjVal? "grid"),
    workgroup := ← dim3 (← j.getObjVal? "workgroup"),
    dims := ← j.getObjValAs? Nat "dims",
    codeBase := ← jsonNat (← j.getObjVal? "code_base"),
    kernargAddress := ← jsonNat (← j.getObjVal? "kernarg_address"),
    groupSegmentSize := ← j.getObjValAs? Nat "group_segment_size",
    privateSegmentSize := ← j.getObjValAs? Nat "private_segment_size",
    cluster := ← match j.getObjVal? "cluster" with
      | .ok c => some <$> dim3 c
      | .error _ => pure none }

/-- The device of a fixture file's `target` and `device`: the mi350x defaults for gfx950 (no
`target`), `DeviceConfig.mi455x` for gfx1250. -/
def deviceFor (target device : Option String) : Except String DeviceConfig :=
  match target, device with
  | none, _ | some "gfx950", _ => pure {}
  | some "gfx1250", some "mi455x" => pure DeviceConfig.mi455x
  | t, d => throw s!"no device for target {t} and device {d}"

/-- The launch inputs of a fixture with its object's bytes on the device `dev`. -/
def Fixture.inputs (f : Fixture) (obj : ByteArray) (dev : DeviceConfig := {}) : LaunchInputs :=
  { codeObject := obj, kernel := f.kernel, grid := f.grid, workgroup := f.workgroup,
    dims := f.dims, codeBase := f.codeBase, kernargAddress := f.kernargAddress,
    kernarg := f.kernarg, buffers := f.buffers, groupSegmentSize := f.groupSegmentSize,
    privateSegmentSize := f.privateSegmentSize, device := dev, cluster := f.cluster }

end RjIsaTest.Launch
