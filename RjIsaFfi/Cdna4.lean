-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsa.Exec.Cdna4
import RjIsa.Exec.Table
import RjIsaFfi.Exec
import RjIsaFfi.Gen.Cdna4Classes

/-!
# Level B, gfx950 (`cdna4`): the Lean side of the execution backend

`rjisa_lean_exec_cdna4 classId words literal slice` decodes a request (`RjIsaFfi.Slice`), looks
the class up in `handlers` and returns the reply bytes. A class without a handler answers
`notCovered`, and the adapter runs the native callback.

**Covering a class** is one entry in `handlers`: the class name (`Gen.Cdna4Classes.names`, the
order of `G/cdna4/execution_backend_exec.cpp`) and a `RjIsaFfi.Exec.Handler`,
`WaveConfig → Decode.DecodedInst → Body`. The handler gets the wave configuration of the request
and the Lean decode of its words, and returns the instruction's program over the operand slice
model (`Body.ofEff` of an `RjIsa.Operand.Eff`, a native-order `RjIsa.Operand.Prog`, or
`Body.gap why`). `RjIsaFfi.Exec.execute` runs it on the request and builds the reply. `coverage`
(exported to the adapter at start-up) is derived from the same list, so the adapter skips the
gather for every other class in `lean` mode.

**Covered classes.** The pilot forms (`docs/pilot.md`): 127 `SAddU32Sop2`, 265 `VMovB32Vop1`,
551 `VAddF32Vop2`, 805 `VAddF32Vop3`. Each handler is `RjIsa.Exec.Cdna4.Form.callback`, the
definition the O1 executor runs inside `execute_instruction_locked`, converted by `ofExec`: its
gaps stay model gaps, and two results wire version 1 cannot express exactly are model gaps too
(`wireGap?`).

**Request check.** Before any handler runs, the encoding words are decoded with the Lean cdna4
decoder (`RjIsa.Decode.decodeWindow`). The request is rejected (a malformed request, which fails
the adapter) unless the decoded class equals the class id rocjitsu passed, the decoder consumes
exactly the words passed, and the literal agrees.

**Test hook.** `RJISA_STUB_INJECT=<class id>:<mode>` (read once at module initialization) makes
the stub answer that class, so that the adapter's paths can be exercised before any class is
covered. The served modes are bodies over the operand layer (`readLane32P`, `writeLanes32P`):
- `copy`: destination 0 receives source 0 in every lane of EXEC (a correct `v_mov_b32` for plain
  VOP1 encodings, which lean and shadow runs must reproduce bit for bit);
- `value`: as `copy` with bit 0 flipped (wrong values, which shadow mode must detect);
- `mask`: destination 0 receives source 0 in the lanes outside EXEC (a wrong lane mask, which
  shadow mode must detect);
- `gap`: a model gap (the adapter must fall back and count it);
- `malformed`: the `value` reply truncated by 3 bytes (the adapter must fail);
- `wmask`: the class's pilot handler with the seeded wrong VGPR write mask
  (`RjIsa.Exec.Cdna4.formsWith`: every lane published, whatever EXEC and the write mask say;
  class 551 only, other classes answer a model gap), which shadow mode must detect on any
  instruction with a lane outside `EXEC & vgpr_write_mask`. `handlers` never uses it.
The `copy`, `value` and `mask` modes need a VGPR destination 0, a source 0 and a plain encoding
(one word, or a literal); otherwise they answer a model gap.
-/

namespace RjIsaFfi.Cdna4

open RjIsa RjIsa.Operand RjIsaFfi.Slice RjIsaFfi.Exec

/-- A NaN other than `v`. -/
def otherNaN (v : BitVec 32) : BitVec 32 := if v == 0x7fc00000#32 then 0x7fc00001#32 else 0x7fc00000#32

/-- Why a result of a class callback cannot be served over wire version 1, given MODE:
* a written word whose allowance admits a second value (`Exec.Allow`: a free NaN of a loose-mode
  arithmetic output; the probe `otherNaN` is a NaN other than the written one, so it is allowed
  exactly when the lane is free and the written word is a NaN): the reply carries one value,
  rocjitsu's payload may be another;
* ALU causes under the MODE trap enables (`raise_alu_causes`; the reply cannot raise pending
  causes, and the issue loop delivers enabled ones to the ALU exception handler). Causes without
  an enabled bit change nothing after the callback: the issue loop clears them before the next
  instruction.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/alu_exceptions.h:13-27 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4149-4156 @ e74d2436 -/
def wireGap? (r : RjIsa.Exec.Result) (mode : BitVec 32) : Option String :=
  let free := r.writes.any fun w => match w with
    | .bits x _ v => r.allow.any fun a => a.cell == x && a.ok (otherNaN v)
    | _ => false
  let enabled := (mode &&& (0x7f#32 <<< 12)) >>> 12
  if free then some "a NaN payload rocjitsu may choose (loose semantics) is not one value"
  else if r.causes &&& 0x7f#32 &&& enabled != 0 then
    some "ALU causes under the MODE trap enables cannot be raised over wire version 1"
  else none

/-- A body of the execution layer (`RjIsa.Exec.Body`, reads then a result or a gap) as a
handler body: the same reads in the same order, then MODE, then the result's writes, or the gap's
reason. -/
def ofExec (b : RjIsa.Exec.Body) : Body := go (ExceptT.run b)
where
  go : Rd (Except RjIsa.Exec.Gap RjIsa.Exec.Result) → Body
    | .pure (.error g) => Body.gap g.reason
    | .pure (.ok r) => .get (.cell .mode) fun m =>
      match wireGap? r (m.setWidth 32) with
      | some why => Body.gap why
      | none => Body.ofEff (.pure r.writes)
    | .get x k => .get x fun v => go (k v)

/-- The handler of a class of a form table: its class callback (`Form.callback`). -/
def formHandler (table : Nat → Option Exec.Cdna4.Form) (cls : Nat) : Handler := fun c i =>
  match table cls with
  | some f => ofExec (f.callback c i)
  | none => Body.gap s!"class {cls} has no Lean form"

/-- Lean-covered cdna4 classes, by class name: every class of `RjIsa.Exec.Table.coveredClasses`
(the pilot forms and the Phase 2 family tables), each running `Exec.Table.forms`. -/
def handlers : List (String × Handler) :=
  Exec.Table.coveredClasses.filterMap fun cls =>
    (Gen.Cdna4Classes.names[cls]?).map fun n => (n, formHandler Exec.Table.forms cls)

/-- The class id of a class name. -/
def classId? (name : String) : Option Nat := Gen.Cdna4Classes.names.findIdx? (· == name)

/-- The handler of each class id. -/
def handlerTable : Array (Option Handler) := Id.run do
  let mut t := Array.replicate Gen.Cdna4Classes.names.size none
  for (n, h) in handlers do
    if let some i := classId? n then t := t.set! i (some h)
  return t

-- Every handler names a class of the table.
#guard handlers.all fun (n, _) => (classId? n).isSome

-- The handlers are the covered forms, each under its own class id.
#guard handlers.map (classId? ·.1) == Exec.Table.coveredClasses.map some

/-- Injection modes of the test hook. -/
inductive Inject where
  | copy | value | mask | gap | malformed | wmask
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
    | "wmask" => some Inject.wmask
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

/-- The injected body: source 0 into destination 0 (`copy`), or wrong on purpose. -/
def injected (mode : Inject) (c : WaveConfig) (i : Decode.DecodedInst) : Body :=
  match srcOperandsMeta i, dstOperandsMeta i with
  | s :: _, d :: _ =>
    if !d.isVgpr then .gap "injection needs a VGPR destination 0"
    else if i.words.size != 1 && i.literal.isNone then .gap "injection needs a plain encoding"
    else Body.ofEff do
      let exec ← execMaskP c
      let lanes := if mode == .mask then ~~~exec &&& c.laneMask else exec
      let flip : BitVec 32 := if mode == .value then 1 else 0
      let (vals, errs) ← readLanesP c s lanes
      let ws ← writeLanes32P c d lanes fun l => vals.getD l 0 ^^^ flip
      return errs ++ ws
  | _, _ => .gap "injection needs source 0 and destination 0"

/-- What answers a class: a handler, an injection mode of the test hook, or nothing. -/
def handler? (cls : Nat) : Option (Sum Handler Inject) :=
  match stubInject with
  | some (c, m) => if c == cls then some (.inr m) else (handlerTable[cls]?.join).map .inl
  | none => (handlerTable[cls]?.join).map .inl

/-- One byte per class: 1 when Lean answers it (a handler or the test hook), else 0. -/
def coverage : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity Gen.Cdna4Classes.names.size
  for i in [0:Gen.Cdna4Classes.names.size] do
    b := b.push (if (handler? i).isSome then 1 else 0)
  return b

/-- The Lean decode of the request's words, or why it disagrees with the request: the decoded
class, the consumed word count and the literal must all match. -/
def checkDecode (r : Request) : Except String Decode.DecodedInst :=
  match RjIsa.Decode.decodeWindow (r.words.map fun w => BitVec.ofNat 32 w.toNat) with
  | .error e => .error s!"Lean decode of the words failed: {e}"
  | .ok (d, n) =>
    if d.cls != r.classId.toNat then
      .error s!"class mismatch: rocjitsu passes {r.classId} \
        ({Gen.Cdna4Classes.names[r.classId.toNat]!}), Lean decodes {d.cls} \
        ({Gen.Cdna4Classes.names[d.cls]?.getD "?"})"
    else if n != r.words.size then
      .error s!"word count mismatch: rocjitsu passes {r.words.size}, Lean decodes {n}"
    else if d.literal.map (·.toNat) != r.literal.map (·.toNat) then
      .error s!"literal mismatch: rocjitsu passes {r.literal}, Lean decodes \
        {d.literal.map (·.toNat)}"
    else .ok d

/-- Run a body on a request whose wave configuration Lean can express. -/
def run (req : Request) (body : WaveConfig → Reply) : Reply :=
  match config req with
  | .ok c => body c
  | .error e => { status := .modelGap, detail := s!"wave configuration: {e}" }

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
        | .error why => rejected why
        | .ok d => match handler? classId.toNat with
          | none => encodeReply classId
              { status := .notCovered, detail := Gen.Cdna4Classes.names[classId.toNat]! }
          | some (.inl h) => encodeReply classId (run req fun c => execute req c (h c d))
          | some (.inr .gap) => encodeReply classId
              { status := .modelGap, detail := "RJISA_STUB_INJECT gap" }
          | some (.inr .wmask) => encodeReply classId <|
              if classId.toNat != 551 then
                { status := .modelGap, detail := "RJISA_STUB_INJECT wmask: class 551 only" }
              else run req fun c => execute req c
                (formHandler (Exec.Table.formsWith (some fun _ => BitVec.allOnes 64)) 551 c d)
                "RJISA_STUB_INJECT wmask"
          | some (.inr .malformed) =>
            let full := encodeReply classId
              (run req fun c => execute req c (injected .value c d) "RJISA_STUB_INJECT malformed")
            full.extract 0 (full.size - 3)
          | some (.inr m) => encodeReply classId
              (run req fun c => execute req c (injected m c d) s!"RJISA_STUB_INJECT {repr m}")

end RjIsaFfi.Cdna4
