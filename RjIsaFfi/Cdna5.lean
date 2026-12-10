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
(`Exec.Cdna5.Kernel.body`) or a memory body (`Form.mem`, or `Form.memAt` on the request's scratch
lane size, `memStateOf`) and reads no CU input the request lacks (`cuInputClasses`), except the
tensor DMA, cluster multicast and async store from LDS classes (`nativeMemClasses`), so a class
a cdna5 family unit adds is served without an FFI change.
The handler is the kernel itself, the definition `RjIsa.Step.Cdna5.executeLocked` runs inside
`execute_instruction_locked` (without the TTMP SCC rule, which rocjitsu applies around the
callback), on the instruction carrier of the Lean decode (`Step.Cdna5.instOfDecoded`). Its
production path is cdna4's (`RjIsaFfi.Cdna4.execExec`: the read program on the request's batch,
then its writes, causes, NaN allowances, events and memory request), so the batch semantics and
the theorems of `RjIsaFfi.BatchSpec` hold unchanged. A memory form runs its memory body the same
way (`runMemRd`), and its reply carries the gfx1250 request as a cdna4 record with the
gfx1250-only fields (`records5`). The adapter answers the class callback, which runs after
rocjitsu's static ISA diagnostics, so the reply leaves out the static diagnostics the cdna5 bodies
report (`callbackBody`). A full-state kernel (`Exec.Cdna5.Kernel.full`) is not served
(`notCovered`), except `S_SETREG_IMM32_B32` writing MODE (`setregAnswer`: the kernel on the
request's wave, the MODE write and the hazard latch event of wire version 5).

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

/-! ## Memory forms

A memory form's body ends in a `Mem.Cdna5.Res`: the register part and the gfx1250 request
(`Mem.Cdna5.MemRequest`). The reply carries the request as cdna4's record (wire version 2 and
later, schema 1; `RjIsaFfi.Mem`), which already names every `VectorMemState` field: the record
of the request's cdna4 projection (`MemRequest.toCdna4`) plus the fields only gfx1250 bodies set
(`vectorExtFields`). The adapter builds the native request state from it, as cdna4's does. -/

/-- The fields of a gfx1250 vector request that cdna4's record (`Mem.vectorFields`) leaves out,
in schema order: the block transfer mask, the cluster loads' L1 bypass, the async stores' LDS
source and the cluster multicast.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:301-303 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:440-441 @ e74d2436 -/
def vectorExtFields (r : RjIsa.Mem.Cdna5.VectorReq) : Except String (Array MemField) := do
  let f := RjIsaFfi.Mem.field RjIsaFfi.Mem.vectorSchema
  return #[
    ← f 1 "block_dword_mask" (RjIsaFfi.Mem.le32 r.blockDwordMask.toNat),
    ← f 2 "is_block_transfer" (RjIsaFfi.Mem.flag r.isBlockTransfer),
    ← f 29 "request_force_l1_bypass" (RjIsaFfi.Mem.flag r.requestForceL1Bypass),
    ← f 60 "lds_src" (RjIsaFfi.Mem.flag r.ldsSrc),
    ← f 62 "cluster_multicast" (RjIsaFfi.Mem.flag r.clusterMulticast),
    ← f 63 "cluster_mcast_mask" (RjIsaFfi.Mem.le32 r.clusterMcastMask.toNat),
    ← f 80 "per_lane_lds_src_bytes" (RjIsaFfi.Mem.bytesOf r.perLaneLdsSrcBytes.toArray)]

#guard (vectorExtFields {
    toVectorReq := RjIsa.Mem.VectorReq.init .global }).toOption.map (·.map (·.field)) ==
  some #[1, 2, 29, 60, 62, 63, 80]

/-- The record of a gfx1250 vector request: cdna4's fields and `vectorExtFields`, in schema
order. -/
def vectorRecord5 (kind : UInt16) (r : RjIsa.Mem.Cdna5.VectorReq) : Except String MemRecord := do
  let fs := (← RjIsaFfi.Mem.vectorFields r.toVectorReq) ++ (← vectorExtFields r)
  return { kind, fields := fs.qsort (·.field < ·.field) }

/-- The reply's memory request records of a gfx1250 request: none or one. A tensor DMA request
has no request state the adapter builds (the tensor data mover runs inside the native body), so
it is a model gap; the backend does not serve those classes (`nativeMemClasses`). -/
def records5 : Option RjIsa.Mem.Cdna5.MemRequest → Except String (Array MemRecord)
  | none => pure #[]
  | some (.scalar r) => RjIsaFfi.Mem.records (some (.scalar r))
  | some (.global r) => return #[← vectorRecord5 memGlobal r]
  | some (.local r) => return #[← vectorRecord5 memLocal r]
  | some (.tensor _) => throw "a tensor DMA request has no request state the adapter builds"

/-- The other effects of a memory body's result, as `Cdna4.fxOf` with the records of the gfx1250
request (`records5`). -/
def fxOf5 (res : RjIsa.Mem.Cdna5.Res) : Except String Fx := do
  let fx ← RjIsaFfi.Cdna4.fxOf { res.result with mem := none }
  return { fx with mem := ← records5 res.req }

/-- A memory body's read program on a batch (as `Cdna4.runExecRd`): its reads, then the result's
writes and effects (`fxOf5`). -/
def runMemRd (r : Request) (c : WaveConfig) :
    Rd (Except RjIsa.Exec.Gap RjIsa.Mem.Cdna5.Res) → Batch → Except Stop (Batch × Fx)
  | .pure (.error g), _ => .error (.gap g.reason)
  | .pure (.ok res), b =>
    match fxOf5 res with
    | .error why => .error (.gap why)
    | .ok fx =>
      match RjIsaFfi.Cdna4.putAll b res.result.writes with
      | .ok b => .ok (b, fx)
      | .error why => .error (.miss why)
  | .get x k, b =>
    match b.read r c x with
    | some v => runMemRd r c (k v) b
    | none => .error (.miss (readMiss x))

/-- The class callback's part of a memory body (`callbackBody` on its register part). -/
def memCallbackBody (b : RjIsa.Mem.Cdna5.Body) : RjIsa.Mem.Cdna5.Body := do
  let r ← b
  return { r with result := { r.result with
    events := r.result.events.filter fun e => !isStaticDiag e } }

/-- The answer of a memory form: its body's read program on the batch (`runMemRd`), on the
carrier of the Lean decode. -/
def memAnswer (b : WaveConfig → Exec.Cdna5.Inst → RjIsa.Mem.Cdna5.Body) : Answer := fun req d =>
  encodeReply5 req.classId <| run req fun c =>
    if req.WF then
      replyOf "" (runMemRd req c (ExceptT.run (memCallbackBody (b c (Step.Cdna5.instOfDecoded d))))
        (Batch.ofRequest req c))
    else malformedBatch

/-! ## Memory bodies on the wave state

A form whose memory body reads wave state outside the read locations has a `memAt` body on the
state (`Mem.Cdna5.memFormAt`). The only such forms are VFLAT's (`Mem.Cdna5.Flat.Spec.form`),
which read the scratch lane size to translate private addresses. The request carries the lane
size (`Cdna5Wire`, header offset 156), so the answer runs the body on `memStateOf`: the dispatch
state with that lane size. `memVflat_memAt_laneSize` proves that a VFLAT body on it is the body on
any state with the same lane size, so on the state the semantics runs it on. The guard below
checks that every `memAt` form is a VFLAT class. -/

/-- The state a `memAt` body runs on: `WaveState.dispatchRaw` with the request's scratch lane
size. -/
def memStateOf (r : Request) (c : WaveConfig) : WaveState c :=
  let s := WaveState.dispatchRaw c {} (ofU64 r.pc)
  { s with scratch := { s.scratch with laneSize := r.scratchLaneSize.toBitVec } }

/-- A VFLAT form's `memAt` body depends on the state only through its scratch lane size. -/
theorem flat_memAt_laneSize (s : Mem.Cdna5.Flat.Spec) (c : WaveConfig) (i : Exec.Cdna5.Inst)
    (st st' : WaveState c) (h : st.scratch.laneSize = st'.scratch.laneSize) :
    (s.form.memAt.map fun b => b c i st) = (s.form.memAt.map fun b => b c i st') := by
  unfold Mem.Cdna5.Flat.Spec.form
  split <;> simp [Mem.Cdna5.memFormAt, Mem.Cdna5.memForm, h]

/-- The same for every form of the VFLAT table (`MemVflat.table`, `Flat.Spec.form` of each
class), so `memStateOf` gives such a body the semantics on any state with the request's lane
size. -/
theorem memVflat_memAt_laneSize (cls : Nat) (f : Exec.Cdna5.Form)
    (hf : Exec.Families.Cdna5.MemVflat.table cls = some f) (c : WaveConfig)
    (i : Exec.Cdna5.Inst) (st st' : WaveState c) (h : st.scratch.laneSize = st'.scratch.laneSize) :
    (f.memAt.map fun b => b c i st) = (f.memAt.map fun b => b c i st') := by
  unfold Exec.Families.Cdna5.MemVflat.table at hf
  cases hv : Mem.Cdna5.Flat.vflat cls with
  | none => simp [hv] at hf
  | some s =>
    simp only [hv, Option.map_some, Option.some.injEq] at hf
    subst hf
    exact flat_memAt_laneSize s c i st st' h

/-- The classes whose form has a `memAt` body. -/
def memAtClasses : List Nat :=
  (List.range classCount5).filter fun i => (formTable[i]!).any (·.memAt.isSome)

#guard !memAtClasses.isEmpty &&
  memAtClasses.all Exec.Families.Cdna5.MemVflat.classes.contains &&
  memAtClasses.all fun i => (Exec.Families.Cdna5.MemVflat.table i).any (·.memAt.isSome)

/-! ## The HWREG write to MODE

`S_SETREG_IMM32_B32` has a full-state kernel (`Kernel.full`): on gfx1250 its MODE write also arms
the `S_SET_VGPR_MSB` hazard latch (`ArchExtState.setregVgprMsbHazard`), which is not a storage
word. When the HWREG is MODE, `Hwreg.writeField` reads only MODE (`readRaw .mode`; MODE is
user-writable) and the source, which is the literal, and it changes only MODE and the latch. So
the answer runs the form's own kernel on the request's wave (`waveOf`) and replies with the MODE
write and, when the kernel armed the latch, the version 5 event `setreg_vgpr_msb_hazard`
(`evSetregVgprMsbHazard`). Any other HWREG is a model gap, and so is a post-state that differs
from the request's wave anywhere else the check looks (`setregOthersKept`). -/

/-- The version 5 event that arms the hazard latch (`Wavefront::arm_setreg_vgpr_msb_hazard`); no
payload. Version 4 has no event of this kind.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:242 @ e74d2436 -/
def evSetregVgprMsbHazard : UInt16 := 24

/-- The request's wave as a state: `WaveState.dispatchRaw` with the header's PC, EXEC, VCC, M0,
STATUS, MODE, TRAPSTS and trap-handler flag. -/
def waveOf (r : Request) (c : WaveConfig) : WaveState c :=
  let s := WaveState.dispatchRaw c {} (ofU64 r.pc)
  { s with exec := ofU64 r.exec, vcc := ofU64 r.vcc, m0 := r.m0.toBitVec,
           status := r.status.toBitVec, mode := r.mode.toBitVec, trapsts := r.trapsts.toBitVec,
           trap := { s.trap with inTrapHandler := r.inTrapHandler } }

/-- The classes `setregAnswer` serves: `S_SETREG_IMM32_B32`. -/
def setregClasses : List Nat := [187]

#guard setregClasses.map (Gen.Cdna5Classes.names[·]?) == [some "SSetregImm32B32Sopk"]

/-- The post-state `t` of a HWREG write to MODE on `s` keeps every other word and flag the check
compares: the wave words, the execution error, run, trap, sleep and barrier state, the wait
counters and the extension words other than the hazard latch. -/
def setregOthersKept {c : WaveConfig} (s t : WaveState c) : Bool :=
  t.pc == s.pc && t.exec == s.exec && t.vcc == s.vcc && t.m0 == s.m0 && t.status == s.status &&
    t.trapsts == s.trapsts && t.execError == s.execError && t.run == s.run && t.trap == s.trap &&
    t.sleep == s.sleep && t.barrier == s.barrier && t.wait == s.wait &&
    t.ext == { s.ext with setregVgprMsbHazard := t.ext.setregVgprMsbHazard }

/-- The answer of `S_SETREG_IMM32_B32` with kernel `k` (see the section doc): a MODE HWREG,
the kernel on `waveOf`, then the MODE write when MODE changed and the latch event when the latch
is armed. -/
def setregAnswer
    (k : (c : WaveConfig) → Exec.Cdna5.Inst → WaveState c →
      Except RjIsa.Exec.Gap (WaveState c × RjIsa.Exec.Result)) : Answer := fun req d =>
  encodeReply5 req.classId <| run req fun c =>
    let i := Step.Cdna5.instOfDecoded d
    let h : BitVec 16 := BitVec.ofNat 16 (Exec.Cdna5.opnd i.dsts 0).ev
    let gap (why : String) : Reply := { status := .modelGap, detail := why }
    let hwreg := (Hwreg.table c.family).bind fun tbl => Hwreg.find tbl (Hwreg.decode h).id
    if !hwreg.any (·.state == .mode) then
      gap s!"HWREG {Hwreg.hwregId h} is not MODE: its state is outside the request"
    else
      let s := waveOf req c
      match k c i s with
      | .error g => gap g.reason
      | .ok (t, res) =>
        if !(res.writes.isEmpty && res.allow.isEmpty && res.mem.isNone && res.causes == 0 &&
            setregOthersKept s t) then
          gap "the HWREG write changed state besides MODE and the hazard latch"
        else
          { status := .served,
            writes := if t.mode == s.mode then #[] else #[Batch.one kMode 0 t.mode],
            events := (res.events.map eventRecord).toArray ++
              (if t.ext.setregVgprMsbHazard then
                #[{ kind := evSetregVgprMsbHazard, payload := #[] }] else #[]) }

/-- Classes whose form reads CU inputs the request does not carry (`Exec.Cdna5.CuInputs`, which
the SCTRL table fixes at its defaults): `s_get_shader_cycles_u64` (7, the engine's global time).
The backend does not serve them. -/
def cuInputClasses : List Nat := [7]

/-- Memory classes rocjitsu runs natively (docs/campaign5.md, "Unserved paths"): the tensor DMA
(`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`: the tensor data mover copies a tile inside the
native body, outside a request state), the cluster multicast loads (`CLUSTER_LOAD_*`: one load
delivered to the waves of several workgroups) and the async stores from LDS
(`GLOBAL_STORE_ASYNC_FROM_LDS_*`: the native callback copies the LDS source bytes into the
request's store data, and the request does not carry LDS contents; the Lean body leaves a zero
payload that the issue boundary fills; P174).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vglobal_exec.cpp:2025-2035 @ e74d2436 -/
def nativeMemNames : List String :=
  ["TensorLoadToLdsVimage", "TensorStoreFromLdsVimage", "ClusterLoadB32Vglobal",
   "ClusterLoadB64Vglobal", "ClusterLoadB128Vglobal", "ClusterLoadAsyncToLdsB8Vglobal",
   "ClusterLoadAsyncToLdsB32Vglobal", "ClusterLoadAsyncToLdsB64Vglobal",
   "ClusterLoadAsyncToLdsB128Vglobal", "GlobalStoreAsyncFromLdsB8Vglobal",
   "GlobalStoreAsyncFromLdsB32Vglobal", "GlobalStoreAsyncFromLdsB64Vglobal",
   "GlobalStoreAsyncFromLdsB128Vglobal"]

/-- The class ids of `nativeMemNames`. -/
def nativeMemClasses : List Nat :=
  nativeMemNames.filterMap fun n => Gen.Cdna5Classes.names.findIdx? (· == n)

#guard nativeMemClasses.length == nativeMemNames.length

/-- The answer of a form, when the backend serves it: a memory form by its body with the gfx1250
request (`memAnswer`), its `memAt` body on `memStateOf` when it has one, else its `mem` body; any
other body kernel by itself (`bodyAnswer`). -/
def answerOf (f : Exec.Cdna5.Form) : Option Answer :=
  match f.memAt, f.mem with
  | some b, _ => some fun req => memAnswer (fun c i => b c i (memStateOf req c)) req
  | none, some b => some (memAnswer b)
  | none, none =>
    match f.kernel with
    | .body b => some (bodyAnswer b)
    | .full _ => none

/-- The production answers, by class id. -/
def answerTable : Array (Option Answer) := Array.ofFn fun (i : Fin classCount5) =>
  if cuInputClasses.contains i.val || nativeMemClasses.contains i.val then none
  else if setregClasses.contains i.val then
    formTable[i.val]!.bind fun f => match f.kernel with
      | .full k => some (setregAnswer k)
      | .body _ => none
  else formTable[i.val]!.bind answerOf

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
