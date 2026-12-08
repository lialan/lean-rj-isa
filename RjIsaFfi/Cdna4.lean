-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsaFfi.Slice
import RjIsaFfi.Gen.Cdna4Classes

/-!
# Level B, gfx950 (`cdna4`): the Lean side of the execution backend

`rjisa_lean_exec_cdna4 classId words literal slice` decodes a request (`RjIsaFfi.Slice`), looks
the class up in `handlers` and returns the reply bytes. A class without a handler answers
`notCovered`, and the adapter runs the native callback.

**Covering a class** (unit 1e onward) is one entry in `handlers`: the class id (the 0-based index
in `G/cdna4/execution_backend_exec.cpp`, `Gen.Cdna4Classes.names`) and a `Handler` that turns the
request into a reply.

**Request check.** Before any handler runs, the encoding words are decoded with the Lean cdna4
decoder (`RjIsa.Decode.decodeWindow`). The request is rejected (a malformed request, which fails
the adapter) unless the decoded class equals the class id rocjitsu passed, the decoder consumes
exactly the words passed, and the literal agrees. `coverage` (exported to the adapter at start-up) is derived from the same
list, so the adapter skips the gather for every other class in `lean` mode.

**Test hook.** `RJISA_STUB_INJECT=<class id>:<mode>` (read once at module initialization) makes
the stub answer that class with a given reply, so that the adapter's paths can be exercised
before any class is covered:
- `copy`: served; destination 0 receives source 0 in every active lane (a correct `v_mov_b32`
  for plain VOP1 encodings, which lean and shadow runs must reproduce bit for bit);
- `value`: served; as `copy` with bit 0 flipped (wrong values, which shadow mode must detect);
- `mask`: served; destination 0 receives source 0 in the inactive lanes only (a wrong lane mask,
  which shadow mode must detect);
- `gap`: a model gap (the adapter must fall back and count it);
- `malformed`: a truncated reply (the adapter must fail).
The served modes need a resolved vector destination 0, a resolved source 0 and a plain encoding
(one word, or a literal); otherwise they answer a model gap.
-/

namespace RjIsaFfi.Cdna4
open RjIsaFfi.Slice

/-- A Lean execute function for one class. -/
abbrev Handler := Request → Reply

/-- Lean-covered cdna4 classes. Empty until unit 1e adds the pilot forms. -/
def handlers : List (Nat × Handler) := []

/-- Injection modes of the test hook. -/
inductive Inject where
  | copy | value | mask | gap | malformed
  deriving DecidableEq, Repr, Inhabited

def parseInject (s : String) : Option (Nat × Inject) := do
  let [c, m] := s.splitOn ":" | none
  let cls ← c.toNat?
  let mode ← match m with
    | "copy" => some Inject.copy
    | "value" => some Inject.value
    | "mask" => some Inject.mask
    | "gap" => some Inject.gap
    | "malformed" => some Inject.malformed
    | _ => none
  guard (cls < Gen.Cdna4Classes.names.size)
  return (cls, mode)

def readInject : IO (Option (Nat × Inject)) := do
  match ← IO.getEnv "RJISA_STUB_INJECT" with
  | none => return none
  | some "" => return none
  | some s =>
    match parseInject s with
    | some r => return some r
    | none => throw (IO.userError s!"RJISA_STUB_INJECT: cannot parse '{s}'")

/-- The test hook, read once when the module is initialized. -/
initialize stubInject : Option (Nat × Inject) ← readInject

/-- Lane `l` of a record: the word of register 0 (vector kinds) or the scalar value. -/
def laneValue (o : OperandRec) (l : Nat) : UInt32 :=
  if isVector o.kind then o.values[l]?.getD 0 else o.values[0]?.getD 0

def laneMask (n : Nat) : UInt64 := if n ≥ 64 then 0xffffffffffffffff else (1 <<< n.toUInt64) - 1

/-- The injected reply: source 0 into destination 0 (`copy`), or wrong on purpose. -/
def injected (mode : Inject) (r : Request) : Reply :=
  match r.operand? 1 0, r.operand? 0 0 with
  | some d, some s =>
    if !isVector d.kind || d.flags &&& 4 == 0 || s.flags &&& 4 == 0 then
      { status := .modelGap, detail := "injection needs a resolved vector destination 0" }
    else if r.words.size != 1 && r.literal.isNone then
      { status := .modelGap, detail := "injection needs a plain encoding" }
    else
      let lanes := laneMask r.waveSize
      let exec := r.exec &&& lanes &&& r.vgprWriteMask
      let mask := match mode with
        | .mask => (~~~exec) &&& lanes
        | _ => exec
      let flip : UInt32 := if mode == .value then 1 else 0
      let values := (Array.range r.waveSize).map fun l =>
        if (mask >>> l.toUInt64) &&& 1 == 1 then laneValue s l ^^^ flip
        else d.values[l]?.getD 0
      { status := .served,
        writes := #[{ kind := d.kind, index := d.index, width := 1, laneMask := mask, values }],
        detail := s!"RJISA_STUB_INJECT {repr mode}" }
  | _, _ => { status := .modelGap, detail := "injection needs source 0 and destination 0" }

/-- The handler for a class, honouring the test hook. -/
def handler? (cls : Nat) : Option (Sum Handler Inject) :=
  match stubInject with
  | some (c, m) => if c == cls then some (.inr m) else (handlers.lookup cls).map .inl
  | none => (handlers.lookup cls).map .inl

/-- One byte per class: 1 when Lean answers it (a handler or the test hook), else 0. -/
def coverage : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity Gen.Cdna4Classes.names.size
  for i in [0:Gen.Cdna4Classes.names.size] do
    b := b.push (if (handler? i).isSome then 1 else 0)
  return b

/-- Why the Lean decode of the request's words disagrees with the request, if it does: the
decoded class, the consumed word count and the literal must all match. -/
def checkDecode (r : Request) : Option String :=
  match RjIsa.Decode.decodeWindow (r.words.map fun w => BitVec.ofNat 32 w.toNat) with
  | .error e => some s!"Lean decode of the words failed: {e}"
  | .ok (d, n) =>
    if d.cls != r.classId.toNat then
      some s!"class mismatch: rocjitsu passes {r.classId} \
        ({Gen.Cdna4Classes.names[r.classId.toNat]!}), Lean decodes {d.cls} \
        ({Gen.Cdna4Classes.names[d.cls]?.getD "?"})"
    else if n != r.words.size then
      some s!"word count mismatch: rocjitsu passes {r.words.size}, Lean decodes {n}"
    else if d.literal.map (·.toNat) != r.literal.map (·.toNat) then
      some s!"literal mismatch: rocjitsu passes {r.literal}, Lean decodes {d.literal.map (·.toNat)}"
    else none

/-- Execute one class on a request.
Spec: docs/ffi.md, "Level B" -/
def exec (classId : UInt32) (wordBytes : ByteArray) (literal : UInt64) (slice : ByteArray) :
    ByteArray :=
  let rejected (why : String) := encodeReply classId { status := .rejected, detail := why }
  match wordsOf wordBytes with
  | .error e => rejected e
  | .ok ws =>
    if classId.toNat ≥ Gen.Cdna4Classes.names.size then
      rejected s!"class {classId} is outside the cdna4 table of {Gen.Cdna4Classes.names.size}"
    else match Reader.run (decodeRequest classId ws literal) slice with
      | .error e => rejected e
      | .ok req =>
        if req.target != targetGfx950 then rejected s!"request target {req.target} is not gfx950"
        else match checkDecode req with
        | some why => rejected why
        | none => match handler? classId.toNat with
          | none => encodeReply classId
              { status := .notCovered, detail := Gen.Cdna4Classes.names[classId.toNat]! }
          | some (.inl h) => encodeReply classId (h req)
          | some (.inr .malformed) =>
            let full := encodeReply classId (injected .value req)
            full.extract 0 (full.size - 3)
          | some (.inr .gap) => encodeReply classId
              { status := .modelGap, detail := "RJISA_STUB_INJECT gap" }
          | some (.inr m) => encodeReply classId (injected m req)

end RjIsaFfi.Cdna4
