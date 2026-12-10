-- SPDX-License-Identifier: MIT
import RjIsaFfi.Bytes
import RjIsaFfi.Version

/-!
# Level B wire format: the request batch and the reply

`docs/ffi.md` ("Level B request", "Wire v4" and "Level B reply") specifies the bytes. These types
are the FFI's own and deliberately minimal: they carry what the C++ adapter gathered (the wave
configuration, the implicit wave registers, the apertures, LDS window and wave identity, the run
state, wait counters, trap fields and register block bases, the CU view with the clocks, and the
register batch: the values of the registers the decoded operands name, VGPRs as whole lane
arrays, SGPR and TTMP words) and what it applies (register writes with lane masks in the order
the body first wrote each register, an instruction execution error, pending ALU causes, NaN
allowances of written words, events and prepared memory requests). `RjIsaFfi.Exec` reads a
request as the operand layer's locations (`RjIsa.Operand.Loc`) and turns the operand layer's
writes (`RjIsa.Operand.Write`) into a reply; the byte format does not depend on Lean types.
-/

namespace RjIsaFfi.Slice

/-- Operand and write kinds (`rjisa_kind` in `ffi/include/rjisa_ffi.h`). -/
def kNone : UInt8 := 0
def kSgpr : UInt8 := 1
def kVgpr : UInt8 := 2
def kAccVgpr : UInt8 := 3
def kExec : UInt8 := 4
def kVcc : UInt8 := 5
def kScc : UInt8 := 6
def kM0 : UInt8 := 7
def kFlatScratch : UInt8 := 8
def kTtmp : UInt8 := 9
def kPc : UInt8 := 10
def kConst : UInt8 := 11
def kMode : UInt8 := 12
def kTrapsts : UInt8 := 13
def kStatus : UInt8 := 14

/-- Whether a kind holds per-lane values. -/
def isVector (k : UInt8) : Bool := k == kVgpr || k == kAccVgpr

/-- Bytes of the fixed request header. -/
def requestHeaderBytes : Nat := 256
/-- Bytes of the fixed reply header. -/
def replyHeaderBytes : Nat := 40
/-- Bytes of a write header, before its values. -/
def recordHeaderBytes : Nat := 24

/-- Most registers of each class a request's batch carries (`wire::kMaxBatchRegs`). -/
def maxBatchRegs : Nat := 512

/-- Bound on unified VGPR keys: `v[n]` is `n`, `a[n]` is `256 + n` (`Cell.vgpr`'s index). -/
def vgprKeyBound : Nat := 512

/-- The scalar key of SGPR `i` (`2 i`) and of TTMP `i` (`2 i + 1`). -/
def sgprKey (i : Nat) : Nat := 2 * i
def ttmpKey (i : Nat) : Nat := 2 * i + 1

/-- A Level B request (wire version 4): the encoding, the wave configuration, the implicit wave
state and the register batch, the values of every register the decoded instruction names (its
sources and destinations, deduplicated): whole VGPRs and AccVGPRs as lane arrays, SGPR and TTMP
words. -/
structure Request where
  target : UInt32
  classId : UInt32
  flags : UInt32
  waveSize : Nat
  /-- `Wavefront::in_trap_handler()`. -/
  inTrapHandler : Bool
  /-- `exec_raw()`. -/
  exec : UInt64
  /-- `vcc()`. -/
  vcc : UInt64
  /-- `vgpr_write_mask()`. -/
  vgprWriteMask : UInt64
  /-- The compute unit's `arithmetic_flags()`. -/
  arithmeticFlags : UInt64
  pc : UInt64
  /-- `scratch_base()` (FLAT_SCRATCH). -/
  flatScratch : UInt64
  m0 : UInt32
  status : UInt32
  mode : UInt32
  trapsts : UInt32
  /-- `num_sgprs()`, `num_vgprs()`, `accum_vgpr_base()`. -/
  numSgprs : Nat
  numVgprs : Nat
  accumOffset : Nat
  /-- The compute unit's `sgprs_per_wf()`: the wave's SGPR block (wire version 4: a required
  field, never 0). -/
  sgprsPerWf : Nat
  /-- `shared_aperture_base()`, `shared_aperture_limit()`, `private_aperture_base()`,
  `private_aperture_limit()`. -/
  sharedApertureBase : UInt64
  sharedApertureLimit : UInt64
  privateApertureBase : UInt64
  privateApertureLimit : UInt64
  /-- `code_load_bias()`. -/
  codeLoadBias : UInt64
  /-- `lds_base()`, `lds_size()`. -/
  ldsBase : UInt32
  ldsSize : UInt32
  /-- `process_id()`, `wg_id()`, `wf_id()` (the wave slot). -/
  processId : UInt32
  wgId : UInt32
  waveSlot : UInt32
  /-- `scratch_lane_size()` (wire version 5; a version 4 request reserves the word as 0). -/
  scratchLaneSize : UInt32 := 0
  /-- `state()`, as `RunState.code` (the `WfState` order). -/
  run : Nat := 1
  /-- `wait_counters()`: vmcnt, lgkmcnt, expcnt, vscnt, dscnt, kmcnt, tensorcnt, asynccnt,
  samplecnt, bvhcnt (`WaitCounters.get` order). -/
  waitCounters : Array UInt8 := Array.replicate 10 0
  /-- `trap_saved_status()`, `trap_saved_exec()`, `trap_resume_exec_edited_`, `self_halted()`,
  `debug_halted()`, `trap_interrupt_sent()`. -/
  trapSavedStatus : UInt32 := 0
  trapSavedExec : UInt64 := 0
  trapResumeExecEdited : Bool := false
  selfHalted : Bool := false
  debugHalted : Bool := false
  interruptSent : Bool := false
  /-- `sgpr_alloc().base`, `vgpr_alloc().base`. -/
  sgprBase : UInt32 := 0
  vgprBase : UInt32 := 0
  /-- The CU view (`CuView`): `shader_engine_id()`, `shader_array_cu_id()`,
  `cus_per_shader_array()`, `shader_engine_cu_count()`, `xcc_id()`, the trap handler
  (`trap_handler_config(wf)`: TBA, TMA, debug enable), `in_multiwave_workgroup()`, and the clocks
  the instruction reads (`shader_cycles()`, `realtime_clock()`, sampled at the call). -/
  shaderEngineId : UInt32 := 0
  shaderArrayCuId : UInt32 := 0
  cusPerShaderArray : UInt32 := 0
  shaderEngineCuCount : UInt32 := 0
  xccId : Option UInt32 := none
  tba : UInt64 := 0
  tma : UInt64 := 0
  multiwaveWorkgroup : Bool := false
  trapDebugEnabled : Bool := false
  shaderCycles : UInt64 := 0
  realtime : UInt64 := 0
  /-- Encoding words, including any literal word. -/
  words : Array UInt32
  /-- The literal, if the encoding has one. -/
  literal : Option UInt32
  /-- The batch's vector registers: unified VGPR index of each (`v[n]` is `n`, `a[n]` is
  `256 + n`), in batch order. -/
  vkeys : Array Nat := #[]
  /-- `vkeys.size * waveSize` lane values, register-major: register `e` lane `l` is
  `vdata[e * waveSize + l]`. -/
  vdata : Array (BitVec 32) := #[]
  /-- The batch's scalar words: `sgprKey i` for SGPR `i`, `ttmpKey i` for TTMP `i`. -/
  skeys : Array Nat := #[]
  /-- One value per scalar key. -/
  sdata : Array (BitVec 32) := #[]
  deriving Inhabited

/-- The batch's arrays have the sizes their keys give (`decodeRequest` builds only such
requests). -/
def Request.WF (r : Request) : Prop :=
  r.vdata.size = r.vkeys.size * r.waveSize ∧ r.sdata.size = r.skeys.size

instance (r : Request) : Decidable r.WF := by unfold Request.WF; infer_instance

open Reader in
/-- `n` little-endian u16 keys, then zero padding to a multiple of 4 bytes. -/
def keys16 (n : Nat) (ok : Nat → Bool) (what : String) : ReadM (Array Nat) := do
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    let k ← u16
    unless ok k.toNat do fail s!"{what} key {k}"
    out := out.push k.toNat
  if n % 2 == 1 then
    let pad ← u16
    unless pad == 0 do fail s!"{what} key padding {pad}"
  return out

open Reader in
/-- `n` little-endian 32-bit words as bit vectors. -/
def bitWords (n : Nat) : ReadM (Array (BitVec 32)) := do
  let r ← get
  if r.pos + 4 * n ≤ r.data.size then
    let mut out := Array.mkEmpty n
    for i in [0:n] do
      out := out.push (le32 r.data (r.pos + 4 * i)).toBitVec
    set { r with pos := r.pos + 4 * n }
    return out
  else
    fail s!"truncated: {n} words requested, {r.data.size - r.pos} bytes left"

open Reader in
/-- Decode a request; `words` and `literal` are the separate arguments of the export. -/
def decodeRequest (classId : UInt32) (encWords : Array UInt32) (literal : UInt64) :
    ReadM Request := do
  let magic ← u32
  unless magic == sliceMagic do fail s!"bad request magic {magic}"
  let ver ← u16
  unless ver == execWireVersion do fail s!"request wire version {ver}, expected {execWireVersion}"
  let hdr ← u16
  unless hdr.toNat == requestHeaderBytes do fail s!"request header of {hdr} bytes"
  let target ← u32
  let cls ← u32
  unless cls == classId do fail s!"request names class {cls}, call names {classId}"
  let flags ← u32
  let waveSize ← u8
  unless waveSize == 32 || waveSize == 64 do fail s!"wave size {waveSize}"
  let reserved0 ← u8
  let nwords ← u8
  unless nwords.toNat == encWords.size do
    fail s!"request names {nwords} encoding words, call passes {encWords.size}"
  let waveFlags ← u8
  unless waveFlags ≤ 1 do fail s!"wave flags {waveFlags}"
  let exec ← u64
  let vcc ← u64
  let vgprWriteMask ← u64
  let arithmeticFlags ← u64
  let pc ← u64
  let flatScratch ← u64
  let m0 ← u32
  let status ← u32
  let mode ← u32
  let trapsts ← u32
  let numSgprs ← u16
  let numVgprs ← u16
  let accumOffset ← u16
  let sgprsPerWf ← u16
  unless sgprsPerWf != 0 do fail "SGPR block (sgprs_per_wf) 0"
  let sharedApertureBase ← u64
  let sharedApertureLimit ← u64
  let privateApertureBase ← u64
  let privateApertureLimit ← u64
  let codeLoadBias ← u64
  let ldsBase ← u32
  let ldsSize ← u32
  let processId ← u32
  let wgId ← u32
  let waveSlot ← u32
  let reserved1 ← u32
  let run ← u8
  unless run ≤ 9 do fail s!"run state {run}"
  let trapFlags ← u8
  unless trapFlags ≤ 15 do fail s!"trap flags {trapFlags}"
  let cuFlags ← u8
  unless cuFlags ≤ 7 do fail s!"CU flags {cuFlags}"
  let reserved2 ← u8
  let mut waitCounters := #[]
  for _ in [0:10] do
    waitCounters := waitCounters.push (← u8)
  let reserved3 ← u16
  let trapSavedStatus ← u32
  let sgprBase ← u32
  let vgprBase ← u32
  let shaderEngineId ← u32
  let shaderArrayCuId ← u32
  let cusPerShaderArray ← u32
  let shaderEngineCuCount ← u32
  let xccId ← u32
  let trapSavedExec ← u64
  let tba ← u64
  let tma ← u64
  let shaderCycles ← u64
  let realtime ← u64
  let nv ← u16
  let ns ← u16
  let reserved4 ← u32
  unless reserved0 == 0 && reserved1 == 0 && reserved2 == 0 && reserved3 == 0 && reserved4 == 0 do
    fail "reserved request header fields are not 0"
  unless cuFlags &&& 1 == 1 || xccId == 0 do fail s!"XCC id {xccId} without the XCC flag"
  unless nv.toNat ≤ maxBatchRegs && ns.toNat ≤ maxBatchRegs do
    fail s!"batch of {nv} vector and {ns} scalar registers"
  let flag (b : UInt8) (i : UInt8) : Bool := (b >>> i) &&& 1 == 1
  let vkeys ← keys16 nv.toNat (· < vgprKeyBound) "vector"
  let skeys ← keys16 ns.toNat (fun k => k % 2 == 0 || k < ttmpKey 16) "scalar"
  let vdata ← bitWords (nv.toNat * waveSize.toNat)
  let sdata ← bitWords ns.toNat
  expectEnd
  let lit := if literal >>> 32 &&& 1 == 1 then some literal.toUInt32 else none
  unless literal >>> 33 == 0 do fail s!"literal argument {literal} has bits above 32"
  return { target, classId, flags, waveSize := waveSize.toNat, inTrapHandler := waveFlags == 1,
           exec, vcc, vgprWriteMask, arithmeticFlags, pc, flatScratch, m0, status, mode, trapsts,
           numSgprs := numSgprs.toNat, numVgprs := numVgprs.toNat,
           accumOffset := accumOffset.toNat, sgprsPerWf := sgprsPerWf.toNat, sharedApertureBase,
           sharedApertureLimit, privateApertureBase, privateApertureLimit, codeLoadBias, ldsBase,
           ldsSize, processId, wgId, waveSlot, run := run.toNat, waitCounters, trapSavedStatus,
           trapSavedExec, trapResumeExecEdited := flag trapFlags 0,
           selfHalted := flag trapFlags 1, debugHalted := flag trapFlags 2,
           interruptSent := flag trapFlags 3, sgprBase, vgprBase, shaderEngineId,
           shaderArrayCuId, cusPerShaderArray, shaderEngineCuCount,
           xccId := if flag cuFlags 0 then some xccId else none, tba, tma,
           multiwaveWorkgroup := flag cuFlags 1, trapDebugEnabled := flag cuFlags 2, shaderCycles,
           realtime, words := encWords, literal := lit, vkeys, vdata, skeys, sdata }

/-- Little-endian words of a byte string (its length must be a multiple of 4). -/
def wordsOf (b : ByteArray) : Except String (Array UInt32) :=
  if b.size % 4 != 0 then .error s!"encoding of {b.size} bytes is not whole words"
  else Reader.run (Reader.words (b.size / 4)) b

/-! ## Replies -/

/-- Reply status byte. -/
inductive Status where
  /-- Lean executed the instruction; apply the effects. -/
  | served
  /-- Lean does not translate this class; run the native callback. -/
  | notCovered
  /-- Lean translates the class but not this input (e.g. an arithmetic entry that is not
  translated in this mode); run the native callback. -/
  | modelGap
  /-- The request is malformed or names another target or table. The adapter fails. -/
  | rejected
  deriving DecidableEq, Repr

def Status.code : Status → UInt8
  | .served => 0
  | .notCovered => 1
  | .modelGap => 2
  | .rejected => 3

/-- Reply flag bit 0: the model gap is a batch miss. -/
def replyBatchMiss : UInt8 := 1

/-- One register write. Vector kinds carry `width * waveSize` words and apply only the lanes of
`laneMask`; scalar kinds carry `width` words and `laneMask = 0`. -/
structure Write where
  kind : UInt8
  index : UInt16
  width : UInt16
  laneMask : UInt64
  values : Array UInt32
  deriving Inhabited

/-- Allowance descriptor kind 1: the word is one of a group of words holding elements of a
format, some of them free to be any NaN (`RjIsa.Exec.NanSet`). -/
def allowNanElems : UInt8 := 1

/-- Most words in an allowance group, and most elements a group may hold. -/
def maxAllowWords : Nat := 8
def maxAllowElems : Nat := 64

/-- The NaN allowance of one written word (`docs/ffi.md`, "Allowances"): the word `kind`
`index` (lane `lane` of vector kinds) of the reply's writes is word `pos` of a group of
`reps.size` words holding elements of format `format`; bit `e` of `free` frees element `e`. -/
structure Allowance where
  kind : UInt8
  index : UInt16
  lane : UInt8
  format : UInt8
  pos : UInt8
  free : UInt64
  reps : Array UInt32
  deriving Inhabited

/-- An event record (`docs/ffi.md`, "Events"): a kind code (never 0) and at most 64 payload
words. The kinds are `RjIsa.Exec.Event.wireKind` (docs/control.md, "Wire encoding"). -/
structure Event where
  kind : UInt16
  payload : Array UInt32
  deriving Inhabited

/-- Most event records a reply carries (`kMaxEvents`). -/
def maxEvents : Nat := 64

/-- Memory request record kinds (`docs/ffi.md`, "Memory requests"): the request tags of the O1
memory oracle (`docs/memory_oracle.md`). -/
def memGlobal : UInt16 := 1
def memLocal : UInt16 := 2
def memScalar : UInt16 := 3

/-- Field-list version of a memory request record: 1 is `RjIsaTest.O1.Mem.vectorFields` (89
fields) and `scalarFields` (16) as of main 7d1c989. -/
def memSchema : UInt16 := 1

/-- One field of a memory request record: `field` indexes the schema's field list (0-based, the
`pipeline` fields count but may not appear), `enc` is its value encoding (`docs/ffi.md`,
"Memory requests"), `value` the encoded value. -/
structure MemField where
  field : UInt16
  enc : UInt8
  value : ByteArray
  deriving Inhabited

/-- A prepared memory request (`VectorMemState` for kinds `memGlobal`/`memLocal`,
`ScalarMemState` for `memScalar`): its `exact` fields in schema order; an absent field is at its
member initializer (wire version 2 and later; produced by the Phase 3 memory forms). -/
structure MemRecord where
  kind : UInt16
  schema : UInt16 := memSchema
  fields : Array MemField
  deriving Inhabited

/-- A Level B reply. -/
structure Reply where
  status : Status
  /-- `amdgpu::InstructionExecutionError` value, 0 for none. -/
  execError : UInt8 := 0
  /-- Causes for `raise_alu_causes` (ORed into the wave's pending ALU causes). -/
  causes : UInt32 := 0
  writes : Array Write := #[]
  allowances : Array Allowance := #[]
  events : Array Event := #[]
  mem : Array MemRecord := #[]
  detail : String := ""
  /-- A model gap because the body read (or partially wrote) a register the request's batch does
  not hold (reply flag bit 0; `batch_miss` in the adapter's report). -/
  batchMiss : Bool := false

def encodeWrite (b : ByteArray) (w : Write) : ByteArray :=
  let b := putU16 (putU8 (putU8 b w.kind) 0) w.index
  let b := putU16 (putU16 b w.width) 0
  let b := putU64 b w.laneMask
  let b := putU32 (putU32 b w.values.size.toUInt32) 0
  putWords b w.values

def encodeAllowance (b : ByteArray) (a : Allowance) : ByteArray :=
  let b := putU16 (putU8 (putU8 b a.kind) allowNanElems) a.index
  let b := putU8 (putU8 (putU8 (putU8 b a.lane) a.format) a.reps.size.toUInt8) a.pos
  putWords (putU64 b a.free) a.reps

def encodeEvent (b : ByteArray) (e : Event) : ByteArray :=
  putWords (putU32 (putU16 (putU16 b e.kind) 0) e.payload.size.toUInt32) e.payload

/-- Zero bytes up to a multiple of 4. -/
def pad4 (b : ByteArray) : ByteArray :=
  (List.range ((4 - b.size % 4) % 4)).foldl (fun b _ => putU8 b 0) b

def encodeMemField (b : ByteArray) (f : MemField) : ByteArray :=
  pad4 (putBytes (putU32 (putU8 (putU8 (putU16 b f.field) f.enc) 0) f.value.size.toUInt32) f.value)

def encodeMemRecord (b : ByteArray) (m : MemRecord) : ByteArray :=
  let payload := m.fields.foldl encodeMemField (putU32 ByteArray.empty m.fields.size.toUInt32)
  putBytes (putU32 (putU16 (putU16 b m.kind) m.schema) payload.size.toUInt32) payload

-- A global request holding `is_load` (vector field 8, encoding 4 = bool): record header, field
-- count, field header, the value and three padding bytes.
#guard (encodeMemRecord ByteArray.empty
    { kind := memGlobal, fields := #[{ field := 8, enc := 4, value := ⟨#[1]⟩ }] }).toList ==
  [1, 0, 1, 0, 16, 0, 0, 0, 1, 0, 0, 0, 8, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 0]

def encodeReply (classId : UInt32) (r : Reply) : ByteArray :=
  let detail := r.detail.toUTF8
  let cap := replyHeaderBytes + detail.size +
    r.writes.foldl (fun n w => n + recordHeaderBytes + 4 * w.values.size) 0 + 64
  let b := putU32 (ByteArray.emptyWithCapacity cap) replyMagic
  let b := putU16 b execWireVersion
  let b := putU16 b replyHeaderBytes.toUInt16
  let b := putU32 b classId
  let b := putU8 (putU8 b r.status.code) r.execError
  let b := putU8 (putU8 b (if r.batchMiss then replyBatchMiss else 0)) 0
  let b := putU32 b r.causes
  let b := putU32 b r.writes.size.toUInt32
  let b := putU32 b r.allowances.size.toUInt32
  let b := putU32 b r.events.size.toUInt32
  let b := putU32 b r.mem.size.toUInt32
  let b := putU32 b detail.size.toUInt32
  let b := putBytes b detail
  let b := r.writes.foldl encodeWrite b
  let b := r.allowances.foldl encodeAllowance b
  let b := r.events.foldl encodeEvent b
  r.mem.foldl encodeMemRecord b

end RjIsaFfi.Slice
