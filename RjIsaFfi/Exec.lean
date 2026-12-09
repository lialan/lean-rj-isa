-- SPDX-License-Identifier: MIT
import RjIsa.Operand.FromDecoded
import RjIsa.Exec.Types
import RjIsaFfi.Slice
import Std.Data.HashMap

/-!
# Level B execution over the operand slice model

A covered class is a `Handler`: from the wave configuration and the decoded instruction it builds
a `Body`, a native-order program over the operand layer's locations and writes
(`RjIsa.Operand.Prog`; an effect program `RjIsa.Operand.Eff` becomes one with `Body.ofEff`).

`runBody` runs a body against a request. A read of a location returns, in order of preference,
the value the body wrote to that cell earlier (native order), the value the request holds
(`Request.loc?`: the header registers, apertures, LDS window, wave identity, run state, wait
counters, trap fields, register block bases and CU view, and the cells of the gathered operand
records), or 0 for a cell outside the wave's storage (`WaveState.readCell`).
A read of a register cell the request does not hold is a model gap: the request does not hold the
slice the body needs, and the adapter runs the native callback. Writes are folded into final cell
values (`Write.bits` is `(old & ~mask) | (v & mask)`); a write outside the wave's storage changes
nothing (`WaveState.writeCell`). A body ends in its other effects (`Fx`: pending ALU causes, NaN
allowances, memory request records and event records). `toReply` turns the written cells, the final execution
error and the effects into the reply.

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
block is the request's `sgprs_per_wf` (the family's when the request gives 0). -/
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
    sgprsPerWf := if r.sgprsPerWf == 0 then none else some r.sgprsPerWf }
  match c.validate with
  | .ok _ => pure c
  | .error e => throw e

/-! ## Reading the request as locations -/

def lo (v : UInt64) : BitVec 32 := BitVec.ofNat 32 (v &&& 0xffffffff).toNat
def hi (v : UInt64) : BitVec 32 := BitVec.ofNat 32 (v >>> 32).toNat

/-- Word `i` of the resolved scalar record of `kind` that covers register `i`. -/
def scalarCell? (r : Request) (kind : UInt8) (i : Nat) : Option (BitVec 32) :=
  r.operands.findSome? fun o =>
    if o.kind == kind && o.flags &&& 4 != 0 && o.index.toNat ≤ i && i < o.index.toNat + o.width.toNat
    then o.values[i - o.index.toNat]?.map fun w => BitVec.ofNat 32 w.toNat
    else none

/-- Lane `l` of unified VGPR `u` (`v[u]` below 256, `a[u - 256]` above) from a resolved vector
record. -/
def vgprCell? (r : Request) (u l : Nat) : Option (BitVec 32) :=
  let (kind, n) := if u < IsaFamily.accVgprOffset then (kVgpr, u)
    else (kAccVgpr, u - IsaFamily.accVgprOffset)
  if l ≥ r.waveSize then none else
  r.operands.findSome? fun o =>
    if o.kind == kind && o.flags &&& 4 != 0 && o.index.toNat ≤ n && n < o.index.toNat + o.width.toNat
    then o.values[(n - o.index.toNat) * r.waveSize + l]?.map fun w => BitVec.ofNat 32 w.toNat
    else none

/-- The value of a cell in the request: 0 outside the wave's storage (`readCell`), the header for
the implicit registers, the operand records for SGPRs, VGPRs, AccVGPRs and TTMPs; `none` when the
request does not hold it. -/
def cell? (r : Request) (c : WaveConfig) (x : Cell) : Option (BitVec 32) :=
  if ¬ x.InBounds c then some 0 else
  match x with
  | .execLo => some (lo r.exec)
  | .execHi => some (hi r.exec)
  | .vccLo => some (lo r.vcc)
  | .vccHi => some (hi r.vcc)
  | .flatScratchLo => some (lo r.flatScratch)
  | .flatScratchHi => some (hi r.flatScratch)
  | .m0 => some (BitVec.ofNat 32 r.m0.toNat)
  | .status => some (BitVec.ofNat 32 r.status.toNat)
  | .mode => some (BitVec.ofNat 32 r.mode.toNat)
  | .trapsts => some (BitVec.ofNat 32 r.trapsts.toNat)
  | .pcLo => some (lo r.pc)
  | .pcHi => some (hi r.pc)
  | .sgpr i => scalarCell? r kSgpr i
  | .ttmp i => scalarCell? r kTtmp i
  | .vgpr u l => vgprCell? r u l

def flag64 (b : Bool) : BitVec 64 := if b then 1 else 0
def ofU64 (v : UInt64) : BitVec 64 := BitVec.ofNat 64 v.toNat
def ofU32 (v : UInt32) : BitVec 64 := BitVec.ofNat 64 v.toNat

/-- The value of a location in the request (`readLoc`), when the request holds it: every location
but a register cell outside the gathered records. The header holds the implicit registers, the
apertures, LDS window and wave identity, the run state, wait counters (0 past the tenth, as
`WaitCounters.get`), trap fields and register block bases, and the CU view: topology, trap
handler, multiwave flag and the two clocks as rocjitsu returns them at the call. -/
def loc? (r : Request) (c : WaveConfig) : Loc → Option (BitVec 64)
  | .cell x => (cell? r c x).map (·.setWidth 64)
  | .inTrapHandler => some (if r.inTrapHandler then 1 else 0)
  | .vgprWriteMask => some (BitVec.ofNat 64 r.vgprWriteMask.toNat)
  | .sharedApertureBase => some (BitVec.ofNat 64 r.sharedApertureBase.toNat)
  | .sharedApertureLimit => some (BitVec.ofNat 64 r.sharedApertureLimit.toNat)
  | .privateApertureBase => some (BitVec.ofNat 64 r.privateApertureBase.toNat)
  | .privateApertureLimit => some (BitVec.ofNat 64 r.privateApertureLimit.toNat)
  | .ldsBase => some (BitVec.ofNat 64 r.ldsBase.toNat)
  | .ldsSize => some (BitVec.ofNat 64 r.ldsSize.toNat)
  | .codeLoadBias => some (BitVec.ofNat 64 r.codeLoadBias.toNat)
  | .processId => some (BitVec.ofNat 64 r.processId.toNat)
  | .wgId => some (BitVec.ofNat 64 r.wgId.toNat)
  | .waveSlot => some (BitVec.ofNat 64 r.waveSlot.toNat)
  | .run => some (BitVec.ofNat 64 r.run)
  | .waitCounter i => some (BitVec.ofNat 64 (r.waitCounters[i]?.getD 0).toNat)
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

/-! ## Running a body -/

/-- A hash of a cell for `Out.slots` (equal cells, equal hashes; the map compares cells). -/
def cellHash : Cell → UInt64
  | .sgpr i => mixHash 1 (hash i)
  | .vgpr r l => mixHash (mixHash 2 (hash r)) (hash l)
  | .ttmp i => mixHash 3 (hash i)
  | .execLo => 4 | .execHi => 5 | .vccLo => 6 | .vccHi => 7 | .flatScratchLo => 8
  | .flatScratchHi => 9 | .m0 => 10 | .status => 11 | .mode => 12 | .trapsts => 13
  | .pcLo => 14 | .pcHi => 15

instance : Hashable Cell := ⟨cellHash⟩

/-- The effect of a body so far: the cells it wrote with their current values (in first-write
order) and the execution error it reported (`none` when cleared or never reported). `slots`
holds the position in `cells` of every written cell. -/
structure Out where
  cells : Array (Cell × BitVec 32) := #[]
  error : Option ExecError := none
  slots : Std.HashMap Cell Nat := {}

instance : Inhabited Out := ⟨{}⟩

def Out.get? (o : Out) (x : Cell) : Option (BitVec 32) :=
  match o.slots[x]? with
  | some i => o.cells[i]?.map (·.2)
  | none => none

def Out.set (o : Out) (x : Cell) (v : BitVec 32) : Out :=
  match o.slots[x]? with
  | some i => { o with cells := o.cells.set! i (x, v) }
  | none => { o with cells := o.cells.push (x, v), slots := o.slots.insert x o.cells.size }

/-- Run a body against a request in native order. `.error why` is a model gap. -/
def runBody (r : Request) (c : WaveConfig) : Body → Out → Except String (Out × Fx)
  | .done (.ok fx), o => .ok (o, fx)
  | .done (.error why), _ => .error why
  | .get x k, o =>
    let v? := match x with
      | .cell y => match o.get? y with
        | some v => some (v.setWidth 64)
        | none => loc? r c x
      | _ => loc? r c x
    match v? with
    | some v => runBody r c (k v) o
    | none => .error s!"the request does not hold {repr x}"
  | .put (.bits x mask v) k, o =>
    if ¬ x.InBounds c then runBody r c k o
    else
      let old := match o.get? x with
        | some w => some w
        | none => cell? r c x
      match old with
      | some w => runBody r c k (o.set x ((w &&& ~~~mask) ||| (v &&& mask)))
      | none =>
        if mask == BitVec.allOnes 32 then runBody r c k (o.set x v)
        else .error s!"a masked write of {repr x}, which the request does not hold"
  | .put (.error e) k, o => runBody r c k { o with error := some e }
  | .put .clearError k, o => runBody r c k { o with error := none }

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

/-- The allowance records of a served reply, or why they cannot be carried. Only allowances of
written words with another allowed value are sent (`NanSet.nontrivial`). An allowance without a
data form (`Allow.wire = none`) that admits another value on the probes, a nontrivial one on a
word the wire cannot name, a group wider than the wire allows, or a data form that disagrees with
`Allow.ok` on the probes is a model gap. -/
def allowances (o : Out) (allow : List RjIsa.Exec.Allow) : Except String (Array Allowance) := do
  let mut out : Array Allowance := #[]
  for a in allow do
    let some v := o.get? a.cell | continue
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

/-- The reply of an executed body: one write per written scalar cell (EXEC, VCC, FLAT_SCRATCH and
PC as both words), one vector write per written VGPR or AccVGPR with the written lanes as its lane
mask, the final execution error, the pending ALU causes, the allowances of written words, the
memory request records and the event records. -/
def toReply (r : Request) (c : WaveConfig) (o : Out) (fx : Fx) (detail : String) :
    Except String Reply := do
  let word (x : Cell) : UInt32 :=
    ((match o.get? x with | some v => some v | none => cell? r c x).getD 0).toNat.toUInt32
  let pair (kind : UInt8) (l h : Cell) : Slice.Write :=
    { kind, index := 0, width := 2, laneMask := 0, values := #[word l, word h] }
  let one (kind : UInt8) (i : Nat) (v : BitVec 32) : Slice.Write :=
    { kind, index := i.toUInt16, width := 1, laneMask := 0, values := #[v.toNat.toUInt32] }
  let mut ws : Array Slice.Write := #[]
  let mut pairs : Array (UInt8 × Cell × Cell) := #[]
  -- per unified VGPR: (lane mask, lane values)
  let mut vec : Array (Nat × UInt64 × Array UInt32) := #[]
  for (x, v) in o.cells do
    match x with
    | .sgpr i => ws := ws.push (one kSgpr i v)
    | .ttmp i => ws := ws.push (one kTtmp i v)
    | .m0 => ws := ws.push (one kM0 0 v)
    | .status => ws := ws.push (one kStatus 0 v)
    | .mode => ws := ws.push (one kMode 0 v)
    | .trapsts => ws := ws.push (one kTrapsts 0 v)
    | .execLo | .execHi => pairs := pairs.push (kExec, .execLo, .execHi)
    | .vccLo | .vccHi => pairs := pairs.push (kVcc, .vccLo, .vccHi)
    | .flatScratchLo | .flatScratchHi =>
      pairs := pairs.push (kFlatScratch, .flatScratchLo, .flatScratchHi)
    | .pcLo | .pcHi => pairs := pairs.push (kPc, .pcLo, .pcHi)
    | .vgpr u l =>
      if l ≥ r.waveSize then throw s!"a write of lane {l} in a wave{r.waveSize}"
      let bit : UInt64 := 1 <<< l.toUInt64
      match vec.findIdx? (·.1 == u) with
      | some j =>
        let (_, m, vals) := vec[j]!
        vec := vec.set! j (u, m ||| bit, vals.set! l v.toNat.toUInt32)
      | none =>
        vec := vec.push (u, bit, (Array.replicate r.waveSize 0).set! l v.toNat.toUInt32)
  for (kind, l, h) in pairs do
    unless ws.any (·.kind == kind) do ws := ws.push (pair kind l h)
  for (u, m, vals) in vec do
    let (kind, n) := if u < IsaFamily.accVgprOffset then (kVgpr, u)
      else (kAccVgpr, u - IsaFamily.accVgprOffset)
    ws := ws.push { kind, index := n.toUInt16, width := 1, laneMask := m, values := vals }
  let allowances ← allowances o fx.allow
  return { status := .served, execError := (o.error.map errorCode).getD 0,
           causes := fx.causes.toNat.toUInt32, writes := ws, allowances, events := fx.events,
           mem := fx.mem, detail }

/-- Execute a body on a request: the served reply, or a model gap with its reason. -/
def execute (r : Request) (c : WaveConfig) (b : Body) (detail : String := "") : Reply :=
  match runBody r c b {} >>= fun (o, fx) => toReply r c o fx detail with
  | .ok reply => reply
  | .error why => { status := .modelGap, detail := why }

end RjIsaFfi.Exec
