-- SPDX-License-Identifier: MIT
import RjIsa.Operand.FromDecoded
import RjIsa.Exec.Types
import RjIsaFfi.Slice

/-!
# Level B execution over the operand slice model

A covered class is a `Handler`: from the wave configuration and the decoded instruction it builds
a `Body`, a native-order program over the operand layer's locations and writes
(`RjIsa.Operand.Prog`; an effect program `RjIsa.Operand.Eff` becomes one with `Body.ofEff`).

**The request as locations** (`loc?`, `cell?`; the semantics a body's reads have). A location's
value is the header's for the implicit registers, the apertures, LDS window, wave identity, run
state, wait counters, trap fields, register block bases and CU view, the batch's for SGPR, TTMP,
VGPR and AccVGPR cells (the first batch register with the cell's key), 0 for a cell outside the
wave's storage (`WaveState.readCell`), and nothing (a model gap) for a register cell the batch
does not hold.

**Running a body** (`runBatch`, wire version 4). The request's batch becomes a `Batch`: a
register file with one slot per batch word (the twelve header cells, then the scalar words) and
one per batch VGPR lane, updated in place. A read of a location returns, in order of preference,
the value the body wrote to that cell earlier (native order), the value the request holds, or 0
outside the wave's storage; a read the batch cannot answer is a batch miss (a model gap the
adapter counts as `batch_miss`, then runs the native callback). Writes fold into the slots
(`Write.bits` is `(old & ~mask) | (v & mask)`); a whole-word write of a register outside the
batch is kept aside (`Batch.over`), a masked one is a batch miss; a write outside the wave's
storage changes nothing (`WaveState.writeCell`). `RjIsaFfi.BatchSpec` proves that `runBatch`
reads, writes and ends exactly as the reference semantics (`runSpec`: the request lookup with the
body's earlier writes as an association list) on every body.

**The reply** (`Batch.reply`): one write per reply unit in the order the body first wrote it (a
VGPR or AccVGPR with the written lanes as its lane mask, an SGPR or TTMP word, M0, STATUS, MODE,
TRAPSTS, and EXEC, VCC, FLAT_SCRATCH and PC as word pairs), each with the unit's final value, the
last reported execution error, the causes, the allowances of the written words and the other
effects (`Fx`).

For an effect program `p` and a request whose locations agree with a wave state `s`, the written
cells are those of `applyWrites s (p.run (readLoc s))` (`RjIsa.Operand.exec`) and every other cell
keeps its value (`readLoc_applyWrites`); shadow mode checks this against rocjitsu on every served
call.
-/

namespace RjIsaFfi.Exec

open RjIsa RjIsa.Operand RjIsaFfi.Slice

/-- The effects of an executed instruction besides its register writes and execution error. -/
structure Fx where
  /-- `raise_alu_causes`: ORed into the wave's pending ALU causes. -/
  causes : BitVec 32 := 0
  /-- NaN allowances of written words (`RjIsa.Exec.Allow`). -/
  allow : List RjIsa.Exec.Allow := []
  /-- The memory request records of the request the body handed over (`RjIsaFfi.Mem.records`):
  none or one. -/
  mem : Array MemRecord := #[]
  /-- The event records (`eventRecord`), in native order. -/
  events : Array Slice.Event := #[]
  deriving Inhabited

/-- The wire record of an event (docs/control.md, "Wire encoding"). -/
def eventRecord (e : RjIsa.Exec.Event) : Slice.Event :=
  { kind := e.wireKind, payload := (e.wirePayload.map (·.toNat.toUInt32)).toArray }

-- `s_endpgm`'s event: kind 1, reason normal.
#guard (eventRecord (.end_ .normal)).kind == 1 && (eventRecord (.end_ .normal)).payload == #[1]
-- A diagnostic: the byte length, then the bytes four per word, little-endian.
#guard (eventRecord (.undefinedBehavior "abcde")).payload == #[5, 0x64636261, 0x65]

/-- What one instruction does: a native-order program over the operand slice model whose result
is `.ok fx` when the instruction executed, with its other effects, or `.error why` when Lean does
not model this input (a model gap: the adapter runs the native callback and applies nothing). -/
abbrev Body := Prog (Except String Fx)

/-- An effect program (every read sees the pre-state; `RjIsa.Operand.exec`) as a body that ends
in `fx`. -/
def Body.ofEffWith (fx : Fx) : Eff → Body
  | .pure ws => ws.foldr (fun w k => .put w k) (.done (.ok fx))
  | .get x k => .get x fun v => Body.ofEffWith fx (k v)

/-- An effect program as a body without other effects. -/
def Body.ofEff : Eff → Body := Body.ofEffWith {}

/-- A read program that ends in writes and effects as a body (every read sees the pre-state). -/
def Body.ofRd : Rd (List Operand.Write × Fx) → Body
  | .pure (ws, fx) => ws.foldr (fun w k => .put w k) (.done (.ok fx))
  | .get x k => .get x fun v => Body.ofRd (k v)

/-- A model gap. -/
def Body.gap (why : String) : Body := .done (.error why)

/-- The Lean semantics of one cdna4 class. It models the class's execution callback
(`inst->execute(inst, &wf)`, the `IsaExecutionBackend` entry the adapter replaces), which runs
inside `ComputeUnitCore::execute_instruction_locked`: the execution error is already cleared,
`discards_valu_result` already decided, and SCC is restored afterwards for a protected TTMP
destination, so a handler does not repeat them.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1680-1723 @ e74d2436 -/
abbrev Handler := WaveConfig → Decode.DecodedInst → Body

/-! ## The wave configuration -/

/-- The semantics field (bits 18:16) of the arithmetic flags.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/arithmetic_policy.cpp:63-66 @ e74d2436 -/
def semanticsOf : Nat → Option RjArith.Semantics
  | 0 => some .loose
  | 1 => some .bitExactBestEffort
  | 2 => some .bitExactStrict
  | 3 => some .bitExactStrictWithFpStatus
  | 7 => some .compatibility
  | _ => none

/-- The wave configuration of a gfx950 request, if `WaveConfig` can express it and it is valid
(`WaveConfig.validate`). `WaveConfig.arithmeticFlags` gives back the request's flags. The SGPR
block is the request's `sgprs_per_wf`. -/
def config (r : Request) : Except String WaveConfig := do
  let waveSize ← match r.waveSize with
    | 32 => pure WaveSize.w32
    | 64 => pure WaveSize.w64
    | n => throw s!"wave size {n}"
  let f := r.arithmeticFlags
  unless f >>> 19 == 0 do throw s!"arithmetic flags {f} have bits above 18"
  let some semantics := semanticsOf ((f >>> 16) &&& 7).toNat
    | throw s!"arithmetic flags {f}: reserved semantics {(f >>> 16) &&& 7}"
  let c : WaveConfig := {
    arch := .gfx950, waveSize, numSgprs := r.numSgprs, numVgprs := r.numVgprs,
    accumOffset := r.accumOffset, semantics, hostFlags := BitVec.ofNat 16 (f &&& 0xffff).toNat,
    sgprsPerWf := some r.sgprsPerWf }
  match c.validate with
  | .ok _ => pure c
  | .error e => throw e

/-! ## Reading the request as locations -/

/-- The low and high words of a 64-bit header register. -/
def lo (v : UInt64) : BitVec 32 := v.toUInt32.toBitVec
def hi (v : UInt64) : BitVec 32 := (v >>> 32).toUInt32.toBitVec

/-- The first position of `k` in `keys`, or `keys.size` when it is not there. -/
def findKey (keys : Array Nat) (k : Nat) : Nat := go 0
where
  go (e : Nat) : Nat :=
    if h : e < keys.size then if keys[e] == k then e else go (e + 1) else keys.size
  termination_by keys.size - e

/-- Lane `l` of unified VGPR `u` (`v[u]` below 256, `a[u - 256]` above): lane `l` of the first
batch register with key `u`. -/
def vcell? (r : Request) (u l : Nat) : Option (BitVec 32) :=
  if l < r.waveSize then
    let e := findKey r.vkeys u
    if e < r.vkeys.size then some (r.vdata.getD (e * r.waveSize + l) 0) else none
  else none

/-- The batch word of scalar key `k` (`sgprKey`, `ttmpKey`). -/
def scell? (r : Request) (k : Nat) : Option (BitVec 32) :=
  let e := findKey r.skeys k
  if e < r.skeys.size then some (r.sdata.getD e 0) else none

/-- The value of a cell in the request: 0 outside the wave's storage (`readCell`), the header for
the implicit registers, the batch for SGPRs, TTMPs, VGPRs and AccVGPRs; `none` when the request
does not hold it. -/
def cell? (r : Request) (c : WaveConfig) (x : Cell) : Option (BitVec 32) :=
  if ¬ x.InBounds c then some 0 else
  match x with
  | .execLo => some (lo r.exec)
  | .execHi => some (hi r.exec)
  | .vccLo => some (lo r.vcc)
  | .vccHi => some (hi r.vcc)
  | .flatScratchLo => some (lo r.flatScratch)
  | .flatScratchHi => some (hi r.flatScratch)
  | .m0 => some r.m0.toBitVec
  | .status => some r.status.toBitVec
  | .mode => some r.mode.toBitVec
  | .trapsts => some r.trapsts.toBitVec
  | .pcLo => some (lo r.pc)
  | .pcHi => some (hi r.pc)
  | .sgpr i => scell? r (sgprKey i)
  | .ttmp i => scell? r (ttmpKey i)
  | .vgpr u l => vcell? r u l

def flag64 (b : Bool) : BitVec 64 := if b then 1 else 0
def ofU64 (v : UInt64) : BitVec 64 := v.toBitVec
def ofU32 (v : UInt32) : BitVec 64 := v.toUInt64.toBitVec

/-- The value of a location in the request (`readLoc`), when the request holds it: every location
but a register cell outside the batch. The header holds the implicit registers, the apertures, LDS
window and wave identity, the run state, wait counters (0 past the tenth, as `WaitCounters.get`),
trap fields and register block bases, and the CU view: topology, trap handler, multiwave flag and
the two clocks as rocjitsu returns them at the call. -/
def loc? (r : Request) (c : WaveConfig) : Loc → Option (BitVec 64)
  | .cell x => (cell? r c x).map (·.setWidth 64)
  | .inTrapHandler => some (flag64 r.inTrapHandler)
  | .vgprWriteMask => some (ofU64 r.vgprWriteMask)
  | .sharedApertureBase => some (ofU64 r.sharedApertureBase)
  | .sharedApertureLimit => some (ofU64 r.sharedApertureLimit)
  | .privateApertureBase => some (ofU64 r.privateApertureBase)
  | .privateApertureLimit => some (ofU64 r.privateApertureLimit)
  | .ldsBase => some (ofU32 r.ldsBase)
  | .ldsSize => some (ofU32 r.ldsSize)
  | .codeLoadBias => some (ofU64 r.codeLoadBias)
  | .processId => some (ofU32 r.processId)
  | .wgId => some (ofU32 r.wgId)
  | .waveSlot => some (ofU32 r.waveSlot)
  | .run => some (BitVec.ofNat 64 r.run)
  | .waitCounter i => some (BitVec.ofNat 64 (r.waitCounters.getD i 0).toNat)
  | .trapField f => some <| match f with
    | .savedStatus => ofU32 r.trapSavedStatus
    | .savedExec => ofU64 r.trapSavedExec
    | .resumeExecEdited => flag64 r.trapResumeExecEdited
    | .selfHalted => flag64 r.selfHalted
    | .debugHalted => flag64 r.debugHalted
    | .interruptSent => flag64 r.interruptSent
  | .cu f => some <| match f with
    | .shaderEngineId => ofU32 r.shaderEngineId
    | .shaderArrayCuId => ofU32 r.shaderArrayCuId
    | .cusPerShaderArray => ofU32 r.cusPerShaderArray
    | .shaderEngineCuCount => ofU32 r.shaderEngineCuCount
    | .xccPresent => flag64 r.xccId.isSome
    | .xccId => ofU32 (r.xccId.getD 0)
    | .tba => ofU64 r.tba
    | .tma => ofU64 r.tma
    | .multiwaveWorkgroup => flag64 r.multiwaveWorkgroup
    | .trapDebugEnabled => flag64 r.trapDebugEnabled
    | .shaderCycles => ofU64 r.shaderCycles
    | .realtime => ofU64 r.realtime
  | .sgprBase => some (ofU32 r.sgprBase)
  | .vgprBase => some (ofU32 r.vgprBase)

/-! ## The batch -/

/-- `(old & ~mask) | (v & mask)`: the value of a cell after `Write.bits`. -/
def merge (old mask v : BitVec 32) : BitVec 32 := (old &&& ~~~mask) ||| (v &&& mask)

/-- Slots of the header cells in the scalar file. -/
def hdrCells : Nat := 12

/-- The scalar-file slot of a header cell (registers have none; their slots follow). -/
def hdrSlot : Cell → Nat
  | .execLo => 0 | .execHi => 1 | .vccLo => 2 | .vccHi => 3 | .flatScratchLo => 4
  | .flatScratchHi => 5 | .m0 => 6 | .status => 7 | .mode => 8 | .trapsts => 9
  | .pcLo => 10 | .pcHi => 11
  | _ => 0

/-- Header reply units: 0 EXEC, 1 VCC, 2 FLAT_SCRATCH (word pairs), 3 M0, 4 STATUS, 5 MODE,
6 TRAPSTS, 7 PC (a word pair). -/
def hdrUnits : Nat := 8

/-- The reply unit of a header slot. -/
def hdrUnit : Nat → Nat
  | 0 | 1 => 0 | 2 | 3 => 1 | 4 | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5 | 9 => 6 | _ => 7

/-- What one reply write carries. -/
inductive WUnit where
  /-- Header unit `k` (`hdrUnit`). -/
  | hdr (k : Nat)
  /-- Scalar batch word `e`. -/
  | sreg (e : Nat)
  /-- Vector batch register `e`. -/
  | vreg (e : Nat)
  /-- A register outside the batch: a VGPR (named by lane 0), an SGPR or a TTMP word. -/
  | over (x : Cell)
  deriving DecidableEq, Inhabited

/-- The reply unit of a register cell outside the batch. -/
def overKey : Cell → Cell
  | .vgpr u _ => .vgpr u 0
  | x => x

/-- Zero bytes, copied for the written-flag arrays. -/
def zeroPage : ByteArray := ⟨Array.replicate 32768 0⟩

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray :=
  if n ≤ zeroPage.size then zeroPage.extract 0 n else ⟨Array.replicate n 0⟩

/-- The request's batch as a register file the body updates in place. The scalar file holds the
twelve header cells (`hdrSlot`), then one slot per scalar batch word; the vector file one slot
per batch VGPR lane (`e * lanes + l`). `vflag`, `sflag` and `uflag` mark written vector slots,
scalar slots and reply units (header units, then the scalar words, then the vector registers);
`log` lists the reply units in the order the body first wrote them. Whole-word writes of
registers outside the batch go to `over` (newest first). -/
structure Batch where
  lanes : Nat
  sgprBlock : Nat
  vgprBlock : Nat
  vgprLanes : Nat
  vkeys : Array Nat
  skeys : Array Nat
  /-- `vgpr_write_mask`, converted once. -/
  wmask : BitVec 64
  vfile : Array (BitVec 32)
  sfile : Array (BitVec 32)
  vflag : ByteArray
  sflag : ByteArray
  uflag : ByteArray
  log : Array WUnit := #[]
  over : List (Cell × BitVec 32) := []
  error : Option ExecError := none

instance : Inhabited Batch :=
  ⟨{ lanes := 0, sgprBlock := 0, vgprBlock := 0, vgprLanes := 0, vkeys := #[], skeys := #[],
     wmask := 0, vfile := #[], sfile := #[], vflag := .empty, sflag := .empty,
     uflag := .empty }⟩

/-- The batch of a request in a configuration. -/
def Batch.ofRequest (r : Request) (c : WaveConfig) : Batch :=
  { lanes := r.waveSize, sgprBlock := c.sgprBlock, vgprBlock := c.vgprBlock,
    vgprLanes := c.vgprLanes, vkeys := r.vkeys, skeys := r.skeys,
    wmask := ofU64 r.vgprWriteMask, vfile := r.vdata,
    sfile := #[lo r.exec, hi r.exec, lo r.vcc, hi r.vcc, lo r.flatScratch, hi r.flatScratch,
               r.m0.toBitVec, r.status.toBitVec, r.mode.toBitVec, r.trapsts.toBitVec, lo r.pc,
               hi r.pc] ++ r.sdata,
    vflag := zeros r.vdata.size, sflag := zeros (hdrCells + r.skeys.size),
    uflag := zeros (hdrUnits + r.skeys.size + r.vkeys.size) }

namespace Batch

variable (b : Batch)

/-- `Cell.InBounds` with the bounds the batch keeps. -/
@[inline] def inB : Cell → Bool
  | .sgpr i => i < b.sgprBlock
  | .vgpr u l => u < b.vgprBlock && l < b.vgprLanes
  | .ttmp i => i < 16
  | _ => true

/-- The value of a cell: 0 outside the wave's storage, else its slot or its write outside the
batch; `none` when neither the request nor an earlier write holds it. -/
@[inline] def get (y : Cell) : Option (BitVec 32) :=
  if b.inB y then
    match y with
    | .vgpr u l =>
      let e := findKey b.vkeys u
      if l < b.lanes ∧ e < b.vkeys.size then some (b.vfile.getD (e * b.lanes + l) 0)
      else b.over.lookup y
    | .sgpr i =>
      let e := findKey b.skeys (sgprKey i)
      if e < b.skeys.size then some (b.sfile.getD (hdrCells + e) 0) else b.over.lookup y
    | .ttmp i =>
      let e := findKey b.skeys (ttmpKey i)
      if e < b.skeys.size then some (b.sfile.getD (hdrCells + e) 0) else b.over.lookup y
    | y => some (b.sfile.getD (hdrSlot y) 0)
  else some 0

/-- The value of a location for a body's read (`get` for cells; the request otherwise). -/
@[inline] def read (r : Request) (c : WaveConfig) : Loc → Option (BitVec 64)
  | .cell y => (b.get y).map (·.setWidth 64)
  | .vgprWriteMask => some b.wmask
  | x => loc? r c x

/-- Mark reply unit `u` (flag `f`) written, logging it on its first write. -/
@[inline] def touch (f : Nat) (u : WUnit) : Batch :=
  if b.uflag.get! f == 0 then { b with uflag := b.uflag.set! f 1, log := b.log.push u } else b

/-- Set vector slot `i` of batch register `e`. -/
@[inline] def setV (i e : Nat) (v : BitVec 32) : Batch :=
  { b with vfile := b.vfile.set! i v, vflag := b.vflag.set! i 1 }.touch
    (hdrUnits + b.skeys.size + e) (.vreg e)

/-- Set scalar slot `s` of reply unit `u` (flag `f`). -/
@[inline] def setS (s f : Nat) (u : WUnit) (v : BitVec 32) : Batch :=
  { b with sfile := b.sfile.set! s v, sflag := b.sflag.set! s 1 }.touch f u

/-- The message of a masked write to a register cell the batch does not hold. -/
def maskedMiss (y : Cell) : String :=
  s!"a masked write of {repr y}, which the request does not hold"

/-- A write of a register cell outside the batch. -/
def putOver (y : Cell) (mask v : BitVec 32) : Except String Batch :=
  match b.over.lookup y with
  | some o => .ok { b with over := (y, merge o mask v) :: b.over }
  | none =>
    if mask == BitVec.allOnes 32 then
      let u := WUnit.over (overKey y)
      .ok { b with over := (y, v) :: b.over,
                   log := if b.log.contains u then b.log else b.log.push u }
    else .error (maskedMiss y)

/-- A write of scalar key `k` (cell `y`). -/
@[inline] def putS (k : Nat) (y : Cell) (mask v : BitVec 32) : Except String Batch :=
  let e := findKey b.skeys k
  if e < b.skeys.size then
    let s := hdrCells + e
    .ok (b.setS s (hdrUnits + e) (.sreg e) (merge (b.sfile.getD s 0) mask v))
  else b.putOver y mask v

/-- `Write.bits y mask v`: the cell's value becomes `merge old mask v`. -/
@[inline] def put (y : Cell) (mask v : BitVec 32) : Except String Batch :=
  if b.inB y then
    match y with
    | .vgpr u l =>
      let e := findKey b.vkeys u
      if l < b.lanes ∧ e < b.vkeys.size then
        let i := e * b.lanes + l
        .ok (b.setV i e (merge (b.vfile.getD i 0) mask v))
      else b.putOver y mask v
    | .sgpr i => b.putS (sgprKey i) y mask v
    | .ttmp i => b.putS (ttmpKey i) y mask v
    | y =>
      let s := hdrSlot y
      .ok (b.setS s (hdrUnit s) (.hdr (hdrUnit s)) (merge (b.sfile.getD s 0) mask v))
  else .ok b

/-- The value of a written cell (`none` for a cell the body did not write). -/
def written (y : Cell) : Option (BitVec 32) :=
  match y with
  | .vgpr u l =>
    let e := findKey b.vkeys u
    if l < b.lanes ∧ e < b.vkeys.size then
      let i := e * b.lanes + l
      if b.vflag.get! i != 0 then some (b.vfile.getD i 0) else none
    else b.over.lookup y
  | .sgpr i =>
    let e := findKey b.skeys (sgprKey i)
    if e < b.skeys.size then
      if b.sflag.get! (hdrCells + e) != 0 then some (b.sfile.getD (hdrCells + e) 0) else none
    else b.over.lookup y
  | .ttmp i =>
    let e := findKey b.skeys (ttmpKey i)
    if e < b.skeys.size then
      if b.sflag.get! (hdrCells + e) != 0 then some (b.sfile.getD (hdrCells + e) 0) else none
    else b.over.lookup y
  | y => if b.sflag.get! (hdrSlot y) != 0 then some (b.sfile.getD (hdrSlot y) 0) else none

end Batch

/-! ## Running a body -/

/-- Why a body was not served: a model gap the body reports, or a batch miss (a read of a
location the request does not hold, or a masked write of a register outside the batch). -/
inductive Stop where
  | gap (why : String)
  | miss (why : String)
  deriving DecidableEq, Repr

/-- The message of a read the request does not answer. -/
def readMiss (x : Loc) : String := s!"the request does not hold {repr x}"

/-- Run a body against a request's batch in native order. -/
def runBatch (r : Request) (c : WaveConfig) : Body → Batch → Except Stop (Batch × Fx)
  | .done (.ok fx), b => .ok (b, fx)
  | .done (.error why), _ => .error (.gap why)
  | .get x k, b =>
    match b.read r c x with
    | some v => runBatch r c (k v) b
    | none => .error (.miss (readMiss x))
  | .put (.bits y mask v) k, b =>
    match b.put y mask v with
    | .ok b => runBatch r c k b
    | .error why => .error (.miss why)
  | .put (.error e) k, b => runBatch r c k { b with error := some e }
  | .put .clearError k, b => runBatch r c k { b with error := none }

/-- `amdgpu::InstructionExecutionError` (`None` is 0).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:80-91 @ e74d2436 -/
def errorCode : ExecError → UInt8
  | .invalidInstructionEncoding => 1
  | .unsupportedOperandValue => 2
  | .missingExecutionBackend => 3
  | .invalidRegisterAccess => 4
  | .unimplementedInstruction => 5
  | .decodeFailure => 6
  | .illegalInstruction => 7
  | .pluginFailure => 8
  | .gwsFailure => 9

/-- `RjArith.ElemFormat` codes of allowance descriptors (constructor order). -/
def formatCode : RjArith.ElemFormat → UInt8
  | .f16 => 0 | .bf16 => 1 | .f32 => 2 | .f64 => 3 | .fp8E4M3 => 4 | .bf8E5M2 => 5
  | .fp8E4M3Fnuz => 6 | .bf8E5M2Fnuz => 7 | .fp6 => 8 | .fp4 => 9 | .int => 10

/-- The reply location of a cell an allowance may name: (kind, register index, lane). Allowances
name SGPR, VGPR, AccVGPR and TTMP words. -/
def allowCell? : Cell → Option (UInt8 × Nat × Nat)
  | .sgpr i => some (kSgpr, i, 0)
  | .ttmp i => some (kTtmp, i, 0)
  | .vgpr u l =>
    if u < IsaFamily.accVgprOffset then some (kVgpr, u, l)
    else some (kAccVgpr, u - IsaFamily.accVgprOffset, l)
  | _ => none

/-- Bit positions whose single flips probe an allowed set for another value: the sign bit of
every 8-, 16- and 32-bit element and the two lowest bits (a NaN stays a NaN under a sign flip;
the low word of an f64 NaN keeps one of the two). -/
def probeBits : List Nat := [0, 1, 7, 15, 23, 31]

/-- The allowance records of a served reply, or why they cannot be carried. `written` gives the
value of each written cell. Only allowances of written words with another allowed value are sent
(`NanSet.nontrivial`). An allowance without a data form (`Allow.wire = none`) that admits another
value on the probes, a nontrivial one on a word the wire cannot name, a group wider than the wire
allows, or a data form that disagrees with `Allow.ok` on the probes is a model gap. -/
def allowances (written : Cell → Option (BitVec 32)) (allow : List RjIsa.Exec.Allow) :
    Except String (Array Allowance) := do
  let mut out : Array Allowance := #[]
  for a in allow do
    let some v := written a.cell | continue
    let probes := v :: probeBits.map fun b => v ^^^ (1#32 <<< b)
    match a.wire with
    | none =>
      if probeBits.any fun b => a.ok (v ^^^ (1#32 <<< b)) then
        throw s!"a NaN allowance of {repr a.cell} without a data form (Allow.wire)"
    | some s =>
      unless s.nontrivial do continue
      for w in probes do
        unless a.ok w == s.ok w do
          throw s!"the data form of the allowance of {repr a.cell} disagrees with Allow.ok at {w}"
      let some (kind, index, lane) := allowCell? a.cell
        | throw s!"a NaN allowance of {repr a.cell}, which the wire cannot name"
      unless 0 < s.reps.size && s.reps.size ≤ maxAllowWords && s.pos < s.reps.size &&
          s.count ≤ maxAllowElems do
        throw s!"the allowance of {repr a.cell} has {s.reps.size} words and {s.count} elements"
      let free := (List.range s.count).foldl
        (fun m e => if s.free e then m ||| ((1 : UInt64) <<< e.toUInt64) else m) 0
      out := out.push { kind, index := index.toUInt16, lane := lane.toUInt8,
                        format := formatCode s.fmt, pos := s.pos.toUInt8, free,
                        reps := s.reps.map (·.toNat.toUInt32) }
  return out

/-- Why a reply cannot carry a VGPR write: a lane at or above the wave size (wave32 lanes 32-63,
inside `vgprLanes`). -/
def laneMiss (lanes : Nat) : String := s!"a write of a lane outside a wave{lanes}"

/-- A wire word of a bit vector. -/
@[inline] def w32 (v : BitVec 32) : UInt32 := v.toNat.toUInt32

/-- The wire kind and register index of a unified VGPR. -/
def vgprKind (u : Nat) : UInt8 × Nat :=
  if u < IsaFamily.accVgprOffset then (kVgpr, u) else (kAccVgpr, u - IsaFamily.accVgprOffset)

namespace Batch

variable (b : Batch)

/-- A scalar write of one word. -/
def one (kind : UInt8) (i : Nat) (v : BitVec 32) : Slice.Write :=
  { kind, index := i.toUInt16, width := 1, laneMask := 0, values := #[w32 v] }

/-- A word pair write (EXEC, VCC, FLAT_SCRATCH, PC): both words, as their slots hold them. -/
def pair (kind : UInt8) (s : Nat) : Slice.Write :=
  { kind, index := 0, width := 2, laneMask := 0,
    values := #[w32 (b.sfile.getD s 0), w32 (b.sfile.getD (s + 1) 0)] }

/-- The write of header unit `k`. -/
def hdrWrite : Nat → Slice.Write
  | 0 => b.pair kExec 0
  | 1 => b.pair kVcc 2
  | 2 => b.pair kFlatScratch 4
  | 3 => one kM0 0 (b.sfile.getD 6 0)
  | 4 => one kStatus 0 (b.sfile.getD 7 0)
  | 5 => one kMode 0 (b.sfile.getD 8 0)
  | 6 => one kTrapsts 0 (b.sfile.getD 9 0)
  | _ => b.pair kPc 10

/-- The write of scalar batch word `e`. -/
def sregWrite (e : Nat) : Slice.Write :=
  let k := b.skeys.getD e 0
  one (if k % 2 == 1 then kTtmp else kSgpr) (k / 2) (b.sfile.getD (hdrCells + e) 0)

/-- The write of vector batch register `e`: its lanes (the request's value where the body did
not write) and the written lanes as the lane mask. -/
def vregWrite (e : Nat) : Slice.Write := Id.run do
  let base := e * b.lanes
  let mut mask : UInt64 := 0
  let mut vals : Array UInt32 := Array.mkEmpty b.lanes
  for l in [0:b.lanes] do
    if b.vflag.get! (base + l) != 0 then mask := mask ||| ((1 : UInt64) <<< l.toUInt64)
    vals := vals.push (w32 (b.vfile.getD (base + l) 0))
  let (kind, n) := vgprKind (b.vkeys.getD e 0)
  return { kind, index := n.toUInt16, width := 1, laneMask := mask, values := vals }

/-- The write of a register outside the batch: a VGPR's written lanes (0 elsewhere), or a word. -/
def overWrite : Cell → Except String Slice.Write
  | .vgpr u _ => do
    let mut mask : UInt64 := 0
    let mut vals : Array UInt32 := Array.replicate b.lanes 0
    for (x, _) in b.over do
      if let .vgpr u' l := x then
        if u' == u && l ≥ b.lanes then throw (laneMiss b.lanes)
    for l in [0:b.lanes] do
      if let some v := b.over.lookup (.vgpr u l) then
        mask := mask ||| ((1 : UInt64) <<< l.toUInt64)
        vals := vals.set! l (w32 v)
    let (kind, n) := vgprKind u
    return { kind, index := n.toUInt16, width := 1, laneMask := mask, values := vals }
  | .sgpr i => return one kSgpr i ((b.over.lookup (.sgpr i)).getD 0)
  | .ttmp i => return one kTtmp i ((b.over.lookup (.ttmp i)).getD 0)
  | x => throw s!"a write of {repr x} outside the batch"

/-- The reply of an executed body: one write per reply unit in the order the body first wrote it
(`log`), the final execution error, the pending ALU causes, the allowances of written words, the
memory request records and the event records. -/
def reply (fx : Fx) (detail : String) : Except String Reply := do
  let mut ws : Array Slice.Write := Array.mkEmpty b.log.size
  for u in b.log do
    match u with
    | .hdr k => ws := ws.push (b.hdrWrite k)
    | .sreg e => ws := ws.push (b.sregWrite e)
    | .vreg e => ws := ws.push (b.vregWrite e)
    | .over x => ws := ws.push (← b.overWrite x)
  let allowances ← allowances b.written fx.allow
  return { status := .served, execError := (b.error.map errorCode).getD 0,
           causes := fx.causes.toNat.toUInt32, writes := ws, allowances, events := fx.events,
           mem := fx.mem, detail }

end Batch

/-- The reply of a run: served, a model gap, or a batch miss (a model gap flagged for the
adapter's `batch_miss` count). -/
def replyOf (detail : String) : Except Stop (Batch × Fx) → Reply
  | .ok (b, fx) => match b.reply fx detail with
    | .ok reply => reply
    | .error why => { status := .modelGap, detail := why }
  | .error (.gap why) => { status := .modelGap, detail := why }
  | .error (.miss why) => { status := .modelGap, detail := why, batchMiss := true }

/-- The reply of a request whose batch arrays are not the sizes its keys give (`decodeRequest`
never builds one). -/
def malformedBatch : Reply := { status := .modelGap, detail := "malformed batch" }

/-- Execute a body on a request: the served reply, or a model gap with its reason. -/
def execute (r : Request) (c : WaveConfig) (b : Body) (detail : String := "") : Reply :=
  if r.WF then replyOf detail (runBatch r c b (Batch.ofRequest r c)) else malformedBatch

end RjIsaFfi.Exec
