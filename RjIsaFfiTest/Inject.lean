-- SPDX-License-Identifier: MIT
import RjIsaFfi.Cdna4
import RjIsaFfi.BatchSpec

/-!
# Fault injection for the FFI tests (`libRjIsaFfiTest.so` only)

`RJISA_STUB_INJECT=<class id>:<mode>` (read once, when this module is initialized; an unparsable
value fails initialization) makes the test library answer one class with an injected reply, so
that the adapter's and the contract tests' paths can be exercised on purpose. The production
library (`RjIsaFfi`) has no such hook: it neither reads the variable nor contains these answers.

Served modes are bodies over the operand layer (`readLane32P`, `writeLanes32P`) on the decoded
operands; they need a VGPR destination 0, a source 0 and a plain encoding (one word, or a
literal), and answer a model gap otherwise:
- `copy`: destination 0 receives source 0 in every lane of EXEC (a correct `v_mov_b32` for plain
  VOP1 encodings);
- `value`: as `copy` with bit 0 flipped (wrong values, which shadow mode must detect);
- `mask`: destination 0 receives source 0 in the lanes outside EXEC (a wrong lane mask);
- `pc`: `copy`, plus a PC write of the instruction's own PC (what a native body writes for a
  branch to the next instruction: `wf.pc = target - size`), which leaves the program unchanged;
- `causes`: `copy`, plus the pending ALU cause INVALID (bit 0), which the native `v_mov_b32`
  never raises (lean mode takes the slow issue path; shadow mode must detect it);
- `nanflip`: `copy`, except that lanes whose value is an f32 NaN receive it with the sign bit
  flipped, each written word with the allowance "any f32 NaN" (shadow mode must count allowed
  differences, not mismatches);
- `event`: `copy`, plus a `setSleepCycles 7` event, which the native `v_mov_b32` never reports
  (lean mode applies it; shadow mode must detect the sleep count);
- `ub`: `copy`, plus an `undefinedBehavior` event, which the native `v_mov_b32` never reports
  (lean mode reports it; shadow mode must detect the differing diagnostic count);
- `gap`: a model gap;
- `malformed`: the `value` reply truncated by 3 bytes (the adapter must fail);
- `wmask`: class 551 only: the pilot handler with the seeded wrong VGPR write mask
  (`RjIsa.Exec.Table.formsWith`: every lane published), which shadow mode must detect.

Two more switches, also read once:
- `RJISA_BATCH_CHECK=1` checks every production answer byte for byte against the reference reply
  (`RjIsaFfi.BatchSpec.specExecute`, wire version 3's per-read semantics) and answers rejected,
  which fails the adapter, on a difference (`checkedAnswer`);
- `RJISA_STUB_WIRE_VERSION=<n>` makes every reply claim wire version `n`, as a library built from
  another checkout would (the adapter must refuse it at start-up).
-/

namespace RjIsaFfiTest

open RjIsa RjIsa.Operand RjIsaFfi RjIsaFfi.Slice RjIsaFfi.Exec RjIsaFfi.Cdna4

/-- Injection modes of the test hook. -/
inductive Inject where
  | copy | value | mask | pc | causes | nanflip | event | ub | gap | malformed | wmask
  deriving DecidableEq, Repr, Inhabited

def Inject.name : Inject → String
  | .copy => "copy" | .value => "value" | .mask => "mask" | .pc => "pc" | .causes => "causes"
  | .nanflip => "nanflip" | .event => "event" | .ub => "ub" | .gap => "gap"
  | .malformed => "malformed" | .wmask => "wmask"

def Inject.all : List Inject := [.copy, .value, .mask, .pc, .causes, .nanflip, .event, .ub, .gap,
  .malformed, .wmask]

def parseInject (s : String) : Option (Nat × Inject) := do
  let [c, m] := s.splitOn ":" | none
  let cls ← c.toNat?
  let mode ← Inject.all.find? (·.name == m)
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

/-- `read_lane` of `o` for every lane of `lanes` (0 for the others), with the reads' error
reports. -/
def readLanesP (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) :
    Rd (Array (BitVec 32) × List Operand.Write) := do
  let mut vals := #[]
  let mut errs := []
  for l in [0:c.lanes] do
    if lanes.getLsbD l then
      let (v, w) ← readLane32P c o l
      vals := vals.push v
      errs := errs ++ w
    else
      vals := vals.push 0
  return (vals, errs)

/-- IEEE binary32 NaN. -/
def isNaN32 (v : BitVec 32) : Bool := RjArith.ElemFormat.isNaN .f32 v

/-- The injected body: source 0 into destination 0 (`copy`), or changed on purpose. -/
def injected (mode : Inject) (c : WaveConfig) (i : Decode.DecodedInst) : Body :=
  match srcOperandsMeta i, dstOperandsMeta i with
  | s :: _, d :: _ =>
    if !d.isVgpr then .gap "injection needs a VGPR destination 0"
    else if i.words.size != 1 && i.literal.isNone then .gap "injection needs a plain encoding"
    else Body.ofRd do
      let exec ← execMaskP c
      let lanes := if mode == .mask then ~~~exec &&& c.laneMask else exec
      let (vals, errs) ← readLanesP c s lanes
      let out (l : Nat) : BitVec 32 :=
        let v := vals.getD l 0
        match mode with
        | .value => v ^^^ 1
        | .nanflip => if isNaN32 v then v ^^^ 0x80000000#32 else v
        | _ => v
      let ws ← writeLanes32P c d lanes out
      let pc ← match mode with
        | .pc => do
          let lo ← getCell .pcLo
          let hi ← getCell .pcHi
          pure [Operand.Write.word .pcLo lo, Operand.Write.word .pcHi hi]
        | _ => pure []
      let allow := if mode != .nanflip then [] else ws.filterMap fun w => match w with
        | .bits x _ v =>
          let set : RjIsa.Exec.NanSet :=
            { fmt := .f32, reps := #[v], pos := 0, free := fun _ => true }
          some { cell := x, ok := set.ok, wire := some set }
        | _ => none
      let causes : BitVec 32 := if mode == .causes then 1 else 0
      let events : Array Slice.Event := match mode with
        | .event => #[eventRecord (.setSleepCycles 7)]
        | .ub => #[eventRecord (.undefinedBehavior "RJISA_STUB_INJECT ub")]
        | _ => #[]
      return (errs ++ ws ++ pc, { causes, allow, events })
  | _, _ => .gap "injection needs source 0 and destination 0"

/-- The answer of an injection mode for class `cls`. -/
def injectAnswer (mode : Inject) (cls : Nat) : Answer := fun req d =>
  let tag := s!"RJISA_STUB_INJECT {mode.name}"
  match mode with
  | .gap => encodeReply req.classId { status := .modelGap, detail := tag }
  | .wmask =>
    if cls != 551 then
      encodeReply req.classId { status := .modelGap, detail := s!"{tag}: class 551 only" }
    else handlerAnswer (formHandler (Exec.Table.formsWith (some fun _ => BitVec.allOnes 64)) 551)
      tag req d
  | .malformed =>
    let full := handlerAnswer (injected .value) tag req d
    full.extract 0 (full.size - 3)
  | m => handlerAnswer (injected m) tag req d

/-- `RJISA_BATCH_CHECK`: unset, empty or `0` off, `1` on; anything else fails initialization. -/
def readBatchCheck : IO Bool := do
  match ← IO.getEnv "RJISA_BATCH_CHECK" with
  | none | some "" | some "0" => return false
  | some "1" => return true
  | some s => throw (IO.userError s!"RJISA_BATCH_CHECK: cannot parse '{s}'")

/-- The batch check, read once when the module is initialized. -/
initialize batchCheck : Bool ← readBatchCheck

/-- `RJISA_STUB_WIRE_VERSION=<n>`: every reply claims wire version `n`, as a library of another
wire version would; anything but a number below 65536 fails initialization. -/
def readWireVersion : IO (Option UInt16) := do
  match ← IO.getEnv "RJISA_STUB_WIRE_VERSION" with
  | none | some "" => return none
  | some s =>
    match s.toNat? with
    | some n => if n < 65536 then return some n.toUInt16 else
        throw (IO.userError s!"RJISA_STUB_WIRE_VERSION: {n} is not a u16")
    | none => throw (IO.userError s!"RJISA_STUB_WIRE_VERSION: cannot parse '{s}'")

/-- The claimed wire version, read once when the module is initialized. -/
initialize stubWireVersion : Option UInt16 ← readWireVersion

/-- The first byte offset where two byte arrays differ (the shorter size when one is a prefix). -/
def firstDiff (a b : ByteArray) : Nat := Id.run do
  for i in [0:min a.size b.size] do
    if a.get! i != b.get! i then return i
  return min a.size b.size

/-- The production answer of class `cls`, checked byte for byte against the reference reply of
`RjIsaFfi.BatchSpec.specExecute` on the class's handler body (wire version 3's per-read
semantics): equal, the production reply; different, a rejected reply that fails the adapter. -/
def checkedAnswer (cls : Nat) : Answer := fun req d =>
  let fast := formAnswer Exec.Table.forms cls req d
  let ref := encodeReply req.classId <| run req fun c =>
    BatchSpec.specExecute req c (formHandler Exec.Table.forms cls c d)
  if fast.data == ref.data then fast
  else encodeReply req.classId
    { status := .rejected,
      detail := s!"RJISA_BATCH_CHECK: class {cls}: the batch reply ({fast.size} bytes) and the \
        reference reply ({ref.size} bytes) differ at byte {firstDiff fast ref}" }

/-- The production answers, checked under `RJISA_BATCH_CHECK=1`. -/
def production (cls : Nat) : Option Answer :=
  if batchCheck then (Cdna4.answer cls).map fun _ => checkedAnswer cls else Cdna4.answer cls

/-- The test answers: the injected class, then the production handlers. -/
def answer (cls : Nat) : Option Answer :=
  match stubInject with
  | some (c, m) => if c == cls then some (injectAnswer m cls) else production cls
  | none => production cls

/-- The test library's coverage table (the injected class is covered). -/
def coverage : ByteArray := coverageOf answer

/-- Execute one class with the test answers (the reply's wire version patched under
`RJISA_STUB_WIRE_VERSION`). -/
def exec (classId : UInt32) (wordBytes : ByteArray) (literal : UInt64) (slice : ByteArray) :
    ByteArray :=
  let out := execWith answer classId wordBytes literal slice
  match stubWireVersion with
  | some v => if out.size < 6 then out else (out.set! 4 v.toUInt8).set! 5 (v >>> 8).toUInt8
  | none => out

end RjIsaFfiTest
