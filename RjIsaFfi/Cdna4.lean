-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsa.Exec.Cdna4
import RjIsa.Exec.Table
import RjIsaFfi.Exec
import RjIsaFfi.Mem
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

**Covered classes.** `servedClasses`: every class of `RjIsa.Exec.Table.coveredClasses` (the
pilot forms of `docs/pilot.md` and the Phase 2 family tables) and of `RjIsa.Exec.Table.memClasses`
(the memory forms of the Phase 3 sub-family tables, docs/memory.md), so a memory class is served
as soon as its family table has a form. Each handler is `RjIsa.Exec.Cdna4.Form.callback`, the
definition the O1 executor runs inside `execute_instruction_locked`, converted by `ofExec`: its
writes, pending ALU causes, NaN allowances, memory request (`RjIsaFfi.Mem.records`) and events
(`RjIsa.Exec.Event`, as `eventRecord`s) go into the reply (wire version 4), its gaps stay model
gaps. The request carries every location a body reads (`RjIsaFfi.Exec.loc?`), the HWREG view
and the clocks included; a register outside the batch is a batch miss. The production answers run
a callback's read program on the batch directly (`execExec`, equal to `execute` on `ofExec`). The request is the callback's, before
`qualify_cdna4_memory_destination`, which rocjitsu's compute unit applies after the callback.

**Request check.** Before any handler runs, the encoding words are decoded with the Lean cdna4
decoder (`RjIsa.Decode.decodeWindow`). The request is rejected (a malformed request, which fails
the adapter) unless the decoded class equals the class id rocjitsu passed, the decoder consumes
exactly the words passed, and the literal agrees.

**No test hook.** This library has no fault injection. The test library `RjIsaFfiTest`
(docs/ffi.md, "The test library") builds on `execWith` and `coverageOf` with its own answers.
-/

namespace RjIsaFfi.Cdna4

open RjIsa RjIsa.Operand RjIsaFfi.Slice RjIsaFfi.Exec

/-- A body of the execution layer (`RjIsa.Exec.Body`, reads then a result or a gap) as a
handler body: the same reads in the same order, then the result's writes, ending in its pending
ALU causes, NaN allowances, memory request record and event records (`eventRecord`, in the
result's order), or the gap's reason. A request the record cannot carry (`RjIsaFfi.Mem.records`)
is a model gap, and so is a result with more events than a reply carries. -/
def ofExec (b : RjIsa.Exec.Body) : Body := go (ExceptT.run b)
where
  go : Rd (Except RjIsa.Exec.Gap RjIsa.Exec.Result) → Body
    | .pure (.error g) => Body.gap g.reason
    | .pure (.ok r) =>
      if r.events.length > maxEvents then Body.gap s!"{r.events.length} events" else
      match Mem.records r.mem with
      | .ok mem =>
        Body.ofEffWith { causes := r.causes, allow := r.allow, mem,
                         events := (r.events.map eventRecord).toArray } (.pure r.writes)
      | .error why => Body.gap why
    | .get x k => .get x fun v => go (k v)

/-- The handler of a class of a form table: its class callback (`Form.callback`). -/
def formHandler (table : Nat → Option Exec.Cdna4.Form) (cls : Nat) : Handler := fun c i =>
  match table cls with
  | some f => ofExec (f.callback c i)
  | none => Body.gap s!"class {cls} has no Lean form"

/-- The classes the backend serves: the ALU classes of `RjIsa.Exec.Table.coveredClasses` and the
memory classes of `RjIsa.Exec.Table.memClasses` (both derived from the family tables). -/
def servedClasses : List Nat := Exec.Table.coveredClasses ++ Exec.Table.memClasses

/-- Lean-covered cdna4 classes, by class name: every class of `servedClasses`, each running
`Exec.Table.forms`. -/
def handlers : List (String × Handler) :=
  servedClasses.filterMap fun cls =>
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

-- The handlers are the served forms, each under its own class id.
#guard handlers.map (classId? ·.1) == servedClasses.map some

-- The pilot memory classes are served (docs/memory.md).
#guard [180, 1241, 1374, 1448, 1456].all (Exec.Table.memClasses.contains ·)

/-- How Lean answers a class: the reply bytes for a checked request and its Lean decode. -/
abbrev Answer := Request → Decode.DecodedInst → ByteArray

/-- Run a body on a request whose wave configuration Lean can express. -/
def run (req : Request) (body : WaveConfig → Reply) : Reply :=
  match config req with
  | .ok c => body c
  | .error e => { status := .modelGap, detail := s!"wave configuration: {e}" }

/-- The answer of a handler: run it on the request and encode the reply. -/
def handlerAnswer (h : Handler) (detail : String := "") : Answer := fun req d =>
  encodeReply req.classId (run req fun c => execute req c (h c d) detail)

/-! ## The production path

A form callback is a read program that ends in a result (`RjIsa.Exec.Body`): every read sees the
pre-state and the writes come last. `execExec` runs it on the batch directly (`walk`, no
conversion of the read tree into a `Body`), folds the result's writes (`putAll`) and builds the
reply; `RjIsaFfi.BatchSpec.execExec_eq` proves it equal to `execute` on `ofExec`. -/

/-- Run a read program on a batch (every read sees the request): its value, or the location
the batch does not answer. -/
def walk {α : Type} (b : Batch) (r : Request) (c : WaveConfig) : Rd α → Except Loc α
  | .pure a => .ok a
  | .get x k =>
    match b.read r c x with
    | some v => walk b r c (k v)
    | none => .error x

/-- Fold writes into a batch in native order. -/
def putAll : Batch → List Operand.Write → Except String Batch
  | b, [] => .ok b
  | b, .bits y mask v :: ws =>
    match b.put y mask v with
    | .ok b => putAll b ws
    | .error why => .error why
  | b, .error e :: ws => putAll { b with error := some e } ws
  | b, .clearError :: ws => putAll { b with error := none } ws

/-- The other effects of a result, or why the reply cannot carry them (`ofExec`'s checks). -/
def fxOf (r : RjIsa.Exec.Result) : Except String Fx :=
  if r.events.length > maxEvents then .error s!"{r.events.length} events" else
  match Mem.records r.mem with
  | .ok mem => .ok { causes := r.causes, allow := r.allow, mem,
                     events := (r.events.map eventRecord).toArray }
  | .error why => .error why

/-- A form callback's run on a batch: reads, then the result's writes. -/
def runExec (r : Request) (c : WaveConfig) (body : RjIsa.Exec.Body) (b : Batch) :
    Except Stop (Batch × Fx) :=
  match walk b r c (ExceptT.run body) with
  | .error x => .error (.miss (readMiss x))
  | .ok (.error g) => .error (.gap g.reason)
  | .ok (.ok res) =>
    match fxOf res with
    | .error why => .error (.gap why)
    | .ok fx =>
      match putAll b res.writes with
      | .ok b => .ok (b, fx)
      | .error why => .error (.miss why)

/-- Execute a form callback on a request (the production path of `execute` on `ofExec`). -/
def execExec (r : Request) (c : WaveConfig) (body : RjIsa.Exec.Body) (detail : String := "") :
    Reply :=
  if r.WF then replyOf detail (runExec r c body (Batch.ofRequest r c)) else malformedBatch

/-- The answer of a form table's class through the production path. -/
def formAnswer (table : Nat → Option Exec.Cdna4.Form) (cls : Nat) : Answer := fun req d =>
  encodeReply req.classId <| run req fun c =>
    match table cls with
    | some f => execExec req c (f.callback c d)
    | none => execute req c (Body.gap s!"class {cls} has no Lean form")

/-- The production answers: each covered class's form callback (`formAnswer`, equal to
`handlerAnswer (formHandler Exec.Table.forms cls)`). -/
def answer (cls : Nat) : Option Answer :=
  match handlerTable[cls]?.join with
  | some _ => some (formAnswer Exec.Table.forms cls)
  | none => none

/-- One byte per class: 1 when `answers` answers it, else 0. -/
def coverageOf (answers : Nat → Option Answer) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity Gen.Cdna4Classes.names.size
  for i in [0:Gen.Cdna4Classes.names.size] do
    b := b.push (if (answers i).isSome then 1 else 0)
  return b

/-- The coverage table the adapter reads at start-up. -/
def coverage : ByteArray := coverageOf answer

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

/-- Execute one class on a request with the given answers: decode and check the request, then
answer it, or answer "not covered".
Spec: docs/ffi.md, "Level B" -/
def execWith (answers : Nat → Option Answer) (classId : UInt32) (wordBytes : ByteArray)
    (literal : UInt64) (slice : ByteArray) : ByteArray :=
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
        | .ok d => match answers classId.toNat with
          | none => encodeReply classId
              { status := .notCovered, detail := Gen.Cdna4Classes.names[classId.toNat]! }
          | some f => f req d

/-- Execute one class on a request (the production answers). -/
def exec (classId : UInt32) (wordBytes : ByteArray) (literal : UInt64) (slice : ByteArray) :
    ByteArray :=
  execWith answer classId wordBytes literal slice

end RjIsaFfi.Cdna4
