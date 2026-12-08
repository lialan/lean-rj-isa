-- SPDX-License-Identifier: MIT
import RjIsa.Operand.FromDecoded
import RjIsaFfi.Slice

/-!
# Level B execution over the operand slice model

A covered class is a `Handler`: from the wave configuration and the decoded instruction it builds
a `Body`, a native-order program over the operand layer's locations and writes
(`RjIsa.Operand.Prog`; an effect program `RjIsa.Operand.Eff` becomes one with `Body.ofEff`).

`runBody` runs a body against a request. A read of a location returns, in order of preference,
the value the body wrote to that cell earlier (native order), the value the request holds
(`Request.loc?`: the header registers and the cells of the gathered operand records), or 0 for a
cell outside the wave's storage (`WaveState.readCell`). A read of any other location is a model
gap: the request does not hold the slice the body needs, and the adapter runs the native callback.
Writes are folded into final cell values (`Write.bits` is `(old & ~mask) | (v & mask)`); a write
outside the wave's storage changes nothing (`WaveState.writeCell`). `toReply` turns the written
cells and the final execution error into the reply's register writes.

For an effect program `p` and a request whose locations agree with a wave state `s`, the written
cells are those of `applyWrites s (p.run (readLoc s))` (`RjIsa.Operand.exec`) and every other cell
keeps its value (`readLoc_applyWrites`); shadow mode checks this against rocjitsu on every served
call.
-/

namespace RjIsaFfi.Exec

open RjIsa RjIsa.Operand RjIsaFfi.Slice

/-- What one instruction does: a native-order program over the operand slice model whose result
is `none` when the instruction executed, or `some why` when Lean does not model this input (a
model gap: the adapter runs the native callback and applies nothing). -/
abbrev Body := Prog (Option String)

/-- An effect program (every read sees the pre-state; `RjIsa.Operand.exec`) as a body. -/
def Body.ofEff : Eff → Body
  | .pure ws => ws.foldr (fun w k => .put w k) (.done none)
  | .get x k => .get x fun v => Body.ofEff (k v)

/-- A model gap. -/
def Body.gap (why : String) : Body := .done (some why)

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
(`WaveConfig.validate`). `WaveConfig.arithmeticFlags` gives back the request's flags. -/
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
    accumOffset := r.accumOffset, semantics, hostFlags := BitVec.ofNat 16 (f &&& 0xffff).toNat }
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

/-- The value of a location in the request (`readLoc`), when the request holds it. -/
def loc? (r : Request) (c : WaveConfig) : Loc → Option (BitVec 64)
  | .cell x => (cell? r c x).map (·.setWidth 64)
  | .inTrapHandler => some (if r.inTrapHandler then 1 else 0)
  | .vgprWriteMask => some (BitVec.ofNat 64 r.vgprWriteMask.toNat)
  | _ => none

/-! ## Running a body -/

/-- The effect of a body so far: the cells it wrote with their current values (in first-write
order) and the execution error it reported (`none` when cleared or never reported). -/
structure Out where
  cells : Array (Cell × BitVec 32) := #[]
  error : Option ExecError := none
  deriving Inhabited

def Out.get? (o : Out) (x : Cell) : Option (BitVec 32) := (o.cells.find? (·.1 == x)).map (·.2)

def Out.set (o : Out) (x : Cell) (v : BitVec 32) : Out :=
  match o.cells.findIdx? (·.1 == x) with
  | some i => { o with cells := o.cells.set! i (x, v) }
  | none => { o with cells := o.cells.push (x, v) }

/-- Run a body against a request in native order. `.error why` is a model gap. -/
def runBody (r : Request) (c : WaveConfig) : Body → Out → Except String Out
  | .done none, o => .ok o
  | .done (some why), _ => .error why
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

/-- The reply of an executed body: one write per written scalar cell (EXEC, VCC, FLAT_SCRATCH and
PC as both words), one vector write per written VGPR or AccVGPR with the written lanes as its lane
mask, and the final execution error. -/
def toReply (r : Request) (c : WaveConfig) (o : Out) (detail : String) : Except String Reply := do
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
  return { status := .served, execError := (o.error.map errorCode).getD 0, writes := ws,
           detail }

/-- Execute a body on a request: the served reply, or a model gap with its reason. -/
def execute (r : Request) (c : WaveConfig) (b : Body) (detail : String := "") : Reply :=
  match runBody r c b {} >>= (toReply r c · detail) with
  | .ok reply => reply
  | .error why => { status := .modelGap, detail := why }

end RjIsaFfi.Exec
