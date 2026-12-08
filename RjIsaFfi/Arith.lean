-- SPDX-License-Identifier: MIT
import RjArith.Api.Registry
import RjIsaFfi.Bytes
import RjIsaFfi.Version
import RjIsaFfi.Gen.ArithEntries

/-!
# Level A: one rj-arith call through its lean-rj-arith mirror

`rjisa_lean_arith_call entry frame` decodes a Level A frame (`docs/ffi.md`, "Level A frame"),
builds the `RjArith.Frame` of that call, runs the registered `Mirror` of entry `entry` (an index
into `Gen.ArithEntries.names`, the descriptor order of lean-rj-arith's
`tools/record_tests/gen_wrappers.py`) and encodes the outcome:

- success: every output operand's representative value, by its position in the frame;
- an rj-arith error (codes 1..3): the code, no outputs (the C contract leaves outputs unchanged);
- `notTranslated`, `badFrame`, an unregistered entry or an output the shim cannot store: a
  fallback status with a diagnostic; the C shim then calls the native entry (`__real_`).

The frame is strict (`fill = none`): a mirror that reads storage the shim did not send fails with
`badFrame` and the call falls back.
-/

namespace RjIsaFfi.Arith
open RjArith

/-- Level A reply status byte. -/
def stOk : UInt8 := 0
def stRjError : UInt8 := 1
def stNotTranslated : UInt8 := 2
def stBadFrame : UInt8 := 3
def stNoMirror : UInt8 := 4
def stRejected : UInt8 := 5

/-- Operand tags of the frame. -/
def tagVgprs : UInt8 := 0
def tagWord : UInt8 := 1
def tagElems : UInt8 := 2
def tagNull : UInt8 := 3
def tagEmpty : UInt8 := 4
/-- Output tag of a status register. -/
def tagStatus : UInt8 := 3

/-- The mirror of every descriptor entry, `none` when lean-rj-arith registers none. Computed once
at module initialization. -/
def mirrorTable : Array (Option Mirror) :=
  let reg : Std.HashMap String Mirror := Std.HashMap.ofList RjArith.Api.registry
  Gen.ArithEntries.names.map (reg[·]?)

/-- A decoded Level A frame. -/
structure Decoded where
  entry : UInt32
  lanes : Nat
  names : Array String
  frame : Frame

open Reader in
def decodeOperand : ReadM (String × Operand) := do
  let len ← u8
  let nameBytes ← bytes len.toNat
  let some name := String.fromUTF8? nameBytes | fail "operand name is not UTF-8"
  let tag ← u8
  if tag == tagVgprs then
    let regs ← u16
    let lanes ← u16
    let mut rs : Array (Array (BitVec 32)) := #[]
    for _ in [0:regs.toNat] do
      let ws ← words lanes.toNat
      rs := rs.push (ws.map fun w => BitVec.ofNat 32 w.toNat)
    return (name, .vgprs rs)
  else if tag == tagWord then
    return (name, .word (← u64).toNat)
  else if tag == tagElems then
    let n ← u32
    let mut es : Array Nat := #[]
    for _ in [0:n.toNat] do
      es := es.push (← u64).toNat
    return (name, .elems es)
  else if tag == tagNull then
    return (name, .null)
  else if tag == tagEmpty then
    return (name, .empty)
  else
    fail s!"operand {name}: unknown tag {tag}"

open Reader in
def decodeFrame : ReadM Decoded := do
  let magic ← u32
  unless magic == arithFrameMagic do fail s!"bad frame magic {magic}"
  let ver ← u16
  unless ver == arithWireVersion do fail s!"frame wire version {ver}, expected {arithWireVersion}"
  let nops ← u16
  let entry ← u32
  let lanes ← u32
  let flags ← u64
  let iflags ← u64
  let exec ← u64
  let hasIflags ← u8
  let hasExec ← u8
  let _reserved ← u16
  let mut ops : Array (String × Operand) := #[]
  for _ in [0:nops.toNat] do
    ops := ops.push (← decodeOperand)
  expectEnd
  let frame : Frame :=
    { flags := BitVec.ofNat 64 flags.toNat,
      instructionFlags? := if hasIflags != 0 then some (BitVec.ofNat 64 iflags.toNat) else none,
      exec? := if hasExec != 0 then some exec.toNat else none,
      operands := ops.toList }
  return { entry, lanes := lanes.toNat, names := ops.map (·.1), frame }

def header (status code : UInt8) (nouts : Nat) (detail : String) : ByteArray :=
  let b := putU32 ByteArray.empty arithReplyMagic
  let b := putU16 b arithWireVersion
  let b := putU8 (putU8 b status) code
  let b := putU32 b nouts.toUInt32
  putText32 b detail

def reply (status : UInt8) (detail : String) (code : UInt8 := 0) : ByteArray :=
  header status code 0 detail

def bitsWords {n : Nat} (v : Vgpr n) : Array UInt32 :=
  v.toArray.map fun w => w.toNat.toUInt32

/-- One output, or why it cannot be stored by the C shim. -/
def encodeOutput {n : Nat} (lanes : Nat) (names : Array String) (b : ByteArray) (o : Output n) :
    Except String ByteArray := do
  let some idx := names.findIdx? (· == o.name)
    | throw s!"output {o.name} is not an operand of the frame"
  let b := putU16 b idx.toUInt16
  match o with
  | .vgprs op =>
    unless n == lanes do throw s!"output {o.name}: {n} lanes, frame has {lanes}"
    let b := putU16 (putU16 (putU8 (putU8 b tagVgprs) 0) op.layout.regs.toUInt16) n.toUInt16
    return op.rep.toArray.foldl (fun b r => putWords b (bitsWords r)) b
  | .word w =>
    unless w.width ≤ 64 do throw s!"output {o.name}: {w.width}-bit word"
    let b := putU16 (putU16 (putU8 (putU8 b tagWord) 0) w.width.toUInt16) 0
    return putU64 b w.rep.toNat.toUInt64
  | .elems e =>
    let b := putU32 (putU8 (putU8 b tagElems) 0) e.rep.size.toUInt32
    return putWords b (e.rep.map fun w => w.toNat.toUInt32)
  | .status _ rep =>
    return putU32 (putU8 (putU8 b tagStatus) 0) rep.toNat.toUInt32
  | .struct _ _ => throw s!"output {o.name}: struct outputs are not supported by the Level A shim"

def encodeOk (d : Decoded) (m : MirrorOut) : ByteArray :=
  let body := m.outs.foldlM (encodeOutput d.lanes d.names) ByteArray.empty
  match body with
  | .ok b => header stOk 0 m.outs.length "" ++ b
  | .error e => reply stBadFrame e

/-- Run entry `entry` on a Level A frame.
Spec: docs/ffi.md, "Level A" -/
def call (entry : UInt32) (frameBytes : ByteArray) : ByteArray :=
  match Reader.run decodeFrame frameBytes with
  | .error e => reply stRejected e
  | .ok d =>
    if d.entry != entry then reply stRejected s!"frame names entry {d.entry}, call names {entry}"
    else match mirrorTable[entry.toNat]? with
      | none => reply stRejected s!"entry {entry} is outside the table of {mirrorTable.size}"
      | some none => reply stNoMirror s!"{Gen.ArithEntries.names[entry.toNat]!} has no mirror"
      | some (some mirror) =>
        match mirror d.frame with
        | .ok m => encodeOk d m
        | .error (.notTranslated why) => reply stNotTranslated why
        | .error (.badFrame why) => reply stBadFrame why
        | .error e => reply stRjError s!"{repr e}" ((e.code?.getD 0).toUInt8)

end RjIsaFfi.Arith
