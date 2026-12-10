-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Arch
import RjIsa.Exec.Table
import RjIsa.Exec.Families.Cdna5Step
import RjIsaFfi.Cdna4
import RjIsaFfi.Cdna5Wire
import RjIsaFfi.Gen.Cdna5Classes

/-!
# Level B, gfx1250 (`cdna5`): the Lean side of the execution backend

`rjisa_lean_exec_cdna5 classId words literal slice` decodes a wire version 5 request
(`RjIsaFfi.Cdna5Wire`), checks it against the Lean cdna5 decoder, looks the class up in the cdna5
form table (`RjIsa.Exec.Table.forms5`) and returns the reply bytes. A class Lean does not serve
answers `notCovered`, and the adapter (`ffi/rocjitsu/cdna5/lean_backend_cdna5.cpp`) runs the
native callback.

**Served classes** (`servedClasses5`): every class of `forms5` whose form has a body kernel
(`Exec.Cdna5.Kernel.body`), is not a memory form (`Form.mem`) and reads no CU input the request
lacks (`cuInputClasses`), so a class a cdna5 family unit adds is served without an FFI change.
The handler is the kernel itself, the definition `RjIsa.Step.Cdna5.executeLocked` runs inside
`execute_instruction_locked` (without the TTMP SCC rule, which rocjitsu applies around the
callback), on the instruction carrier of the Lean decode (`Step.Cdna5.instOfDecoded`). Its
production path is cdna4's (`RjIsaFfi.Cdna4.execExec`: the read program on the request's batch,
then its writes, causes, NaN allowances, events and memory request), so the batch semantics and
the theorems of `RjIsaFfi.BatchSpec` hold unchanged. The adapter answers the class callback, which
runs after rocjitsu's static ISA diagnostics, so the reply leaves out the static diagnostics the
cdna5 bodies report (`callbackBody`). A full-state kernel (`Exec.Cdna5.Kernel.full`) is not served
(`notCovered`).

**Request check.** Before any handler runs, the encoding words are decoded with the Lean cdna5
decoder of the request's target (`RjIsa.Decode.Cdna5.decodeWindow` with the target's feature mask,
`RjIsa.Decode.cdna5Features`). The request is rejected
(a malformed request, which fails the adapter) unless the decoded class equals the class id
rocjitsu passed and the decoder consumes exactly the words passed.
-/

namespace RjIsaFfi.Cdna5

open RjIsa RjIsa.Operand RjIsaFfi.Slice RjIsaFfi.Exec RjIsaFfi.Cdna5Wire

/-- The wave configuration of a cdna5 request, if `WaveConfig` can express it and it is valid:
the request's target (`Cdna5Wire.arch5`), wave32, no AccVGPR split, the SGPR block
`sgprs_per_wf`, the semantics and host CPU bits of the arithmetic flags (as cdna4's
`RjIsaFfi.Exec.config`). -/
def config5 (r : Request) : Except String WaveConfig := do
  unless r.waveSize == 32 do throw s!"wave size {r.waveSize}"
  let f := r.arithmeticFlags
  unless f >>> 19 == 0 do throw s!"arithmetic flags {f} have bits above 18"
  let some semantics := semanticsOf ((f >>> 16) &&& 7).toNat
    | throw s!"arithmetic flags {f}: reserved semantics {(f >>> 16) &&& 7}"
  let some arch := arch5 r.target | throw s!"target {r.target}"
  let c : WaveConfig := {
    arch, waveSize := .w32, numSgprs := r.numSgprs, numVgprs := r.numVgprs,
    accumOffset := 0, semantics, hostFlags := BitVec.ofNat 16 (f &&& 0xffff).toNat,
    sgprsPerWf := some r.sgprsPerWf }
  match c.validate with
  | .ok _ => pure c
  | .error e => throw e

/-- The number of cdna5 classes (rocjitsu's cdna5 dispatch table). -/
def classCount5 : Nat := Gen.Cdna5Classes.names.size

#guard classCount5 == Exec.Table.classCount5

/-- The cdna5 form of each class id, computed once. -/
def formTable : Array (Option Exec.Cdna5.Form) := Array.ofFn fun (i : Fin classCount5) =>
  Exec.Table.forms5 i.val

/-- How Lean answers a class: the reply bytes for a checked request and its Lean decode. -/
abbrev Answer := Request → Decode.Cdna5.DecodedInst → ByteArray

/-- Run a body on a request whose wave configuration Lean can express. -/
def run (req : Request) (body : WaveConfig → Reply) : Reply :=
  match config5 req with
  | .ok c => body c
  | .error e => { status := .modelGap, detail := s!"wave configuration: {e}" }

/-- The reasons `report_static_isa_diagnostics` gives. No `execute_impl` reports any of them: rocjitsu
reports them in `execute_instruction_locked` before the class callback.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2050-2083 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1688 @ e74d2436 -/
def staticReasons : List String :=
  ["invalid MFMA CBSZ/ABID broadcast controls", "invalid VOPD operand combination",
   "undefined IU DOT/WMMA modifiers", "misaligned scalar data tuple",
   "reserved FP8/BF8 packed scale selector", "packed scale destination overlaps a source VGPR"]

/-- A static ISA diagnostic: an undefined-behaviour event with a `staticReasons` reason. -/
def isStaticDiag : RjIsa.Exec.Event → Bool
  | .undefinedBehavior r => staticReasons.contains r
  | _ => false

/-- A NaN allowance's data form narrowed to what the wire carries. The group of `nanSetOfV` is the
whole lane of the output (16 words for the 32-row WMMA results), wider than a reply allows
(`Slice.maxAllowWords`, `maxAllowElems`). Such a group becomes its block of whole words around the
written word: `lcm width 32 / 32` words (one for 32-, 16-, 8- and 4-bit elements, two for f64,
three for fp6), which hold whole elements. The set is the same: an element outside the block
keeps its representative in both, and `RjArith.elemAllowed` admits a value equal to the
representative. A group the wire carries is left as it is. -/
def narrowNanSet (s : RjIsa.Exec.NanSet) : RjIsa.Exec.NanSet :=
  if s.reps.size ≤ Slice.maxAllowWords && s.count ≤ Slice.maxAllowElems then s else
  let block := Nat.lcm s.fmt.width 32 / 32
  let a := s.pos / block * block
  let off := a * 32 / s.fmt.width
  { s with reps := s.reps.extract a (min (a + block) s.reps.size), pos := s.pos - a,
           free := fun e => s.free (off + e) }

/-- Sixteen f32 words, word 5 a free NaN: narrowed to word 5 alone, with the same allowed set. -/
private def wideF32 : RjIsa.Exec.NanSet :=
  { fmt := .f32, pos := 5, free := fun _ => true,
    reps := (Array.range 16).map fun i => if i == 5 then 0x7fc00000#32 else 0x3f800000#32 }

#guard (narrowNanSet wideF32).reps.size == 1 && (narrowNanSet wideF32).pos == 0 &&
  [0x7fc00000#32, 0xffc00001#32, 0x7f800001#32, 0x7f800000#32, 0x3f800000#32, 0#32].all fun w =>
    (narrowNanSet wideF32).ok w == wideF32.ok w

/-- The class callback's part of a cdna5 body. The cdna5 bodies report the static ISA diagnostics
of their class first (`Glue.Cdna5.Vopd.pair`, `Glue.Cdna5.Wmma.staticUbP`,
`Glue.Cdna5.VfpConv.staticUbP`), because the cdna5 step does not; the adapter answers the class
callback, which runs after `check_static_isa_diagnostics` has reported them, so the reply drops
them. NaN allowance groups wider than the wire are narrowed (`narrowNanSet`). -/
def callbackBody (b : RjIsa.Exec.Body) : RjIsa.Exec.Body := do
  let r ← b
  return { r with events := r.events.filter fun e => !isStaticDiag e,
                  allow := r.allow.map fun a => { a with wire := a.wire.map narrowNanSet } }

/-- The answer of a body kernel: its read program on the batch (`Cdna4.execExec`), on the carrier
of the Lean decode, without the static ISA diagnostics (`callbackBody`). -/
def bodyAnswer (b : WaveConfig → Exec.Cdna5.Inst → RjIsa.Exec.Body) : Answer := fun req d =>
  encodeReply5 req.classId <| run req fun c =>
    Cdna4.execExec req c (callbackBody (b c (Step.Cdna5.instOfDecoded d)))

/-- Classes whose form reads CU inputs the request does not carry (`Exec.Cdna5.CuInputs`, which
the SCTRL table fixes at its defaults): `s_get_shader_cycles_u64` (7, the engine's global time).
The backend does not serve them. -/
def cuInputClasses : List Nat := [7]

/-- The answer of a form, when the backend serves its kernel. A memory form (`Form.mem`) is not
served by its register-level kernel, whose result carries only the cdna4 projection of the request
(`RjIsa.Mem.Cdna5.Res.toResult`). -/
def answerOf (f : Exec.Cdna5.Form) : Option Answer :=
  if f.mem.isSome then none else
  match f.kernel with
  | .body b => some (bodyAnswer b)
  | .full _ => none

/-- The production answers, by class id. -/
def answerTable : Array (Option Answer) := Array.ofFn fun (i : Fin classCount5) =>
  if cuInputClasses.contains i.val then none else formTable[i.val]!.bind answerOf

/-- The production answer of a class. -/
def answer (cls : Nat) : Option Answer := answerTable[cls]?.join

/-- The classes the backend serves. -/
def servedClasses5 : List Nat :=
  (List.range classCount5).filter fun c => (answer c).isSome

/-- One byte per class: 1 when `answers` answers it, else 0. -/
def coverageOf (answers : Nat → Option Answer) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity classCount5
  for i in [0:classCount5] do
    b := b.push (if (answers i).isSome then 1 else 0)
  return b

/-- The coverage table the cdna5 adapter reads at start-up. -/
def coverage : ByteArray := coverageOf answer

/-- The Lean cdna5 decode of the request's words for its target, or why it disagrees with the
request: the decoded class and the consumed word count must match. -/
def checkDecode (r : Request) : Except String Decode.Cdna5.DecodedInst :=
  let features := ((arch5 r.target).bind Decode.cdna5Features).getD Decode.Cdna5.gfx1250Features
  match Decode.Cdna5.decodeWindow features
      (r.words.map fun w => BitVec.ofNat 32 w.toNat) with
  | .error e => .error s!"Lean cdna5 decode of the words failed: {e}"
  | .ok (d, n) =>
    if d.cls != r.classId.toNat then
      .error s!"class mismatch: rocjitsu passes {r.classId} \
        ({Gen.Cdna5Classes.names[r.classId.toNat]!}), Lean decodes {d.cls} \
        ({Gen.Cdna5Classes.names[d.cls]?.getD "?"})"
    else if n != r.words.size then
      .error s!"word count mismatch: rocjitsu passes {r.words.size}, Lean decodes {n}"
    else .ok d

/-- Execute one cdna5 class on a version 5 request with the given answers: decode and check the
request, then answer it, or answer "not covered".
Spec: docs/ffi.md, "Wire version 5" -/
def execWith (answers : Nat → Option Answer) (classId : UInt32) (wordBytes : ByteArray)
    (literal : UInt64) (slice : ByteArray) : ByteArray :=
  let rejected (why : String) := encodeReply5 classId { status := .rejected, detail := why }
  match wordsOf wordBytes with
  | .error e => rejected e
  | .ok ws =>
    if classId.toNat ≥ classCount5 then
      rejected s!"class {classId} is outside the cdna5 table of {classCount5}"
    else match Reader.run (decodeRequest5 classId ws literal) slice with
      | .error e => rejected e
      | .ok req =>
        match checkDecode req with
        | .error why => rejected why
        | .ok d => match answers classId.toNat with
          | none => encodeReply5 classId
              { status := .notCovered, detail := Gen.Cdna5Classes.names[classId.toNat]! }
          | some f => f req d

/-- Execute one cdna5 class on a request (the production answers). -/
def exec (classId : UInt32) (wordBytes : ByteArray) (literal : UInt64) (slice : ByteArray) :
    ByteArray :=
  execWith answer classId wordBytes literal slice

end RjIsaFfi.Cdna5
