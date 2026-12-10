-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Issue

/-!
# The wave machine: state

The standalone machine (plan §2.8 Level C, Phase 4) runs code from a memory image the way one
wave advances under rocjitsu's `ComputeUnitCore::step()` (`step_impl`) with one wave resident
(`docs/machine.md`). Its state is split the way a compute unit holds it, so that a workgroup is a
list of wave slots over one shared CU (`docs/machine.md`, "Workgroups"):

* `Slot c`, one resident wave: its `WaveState`, the memory request its pipeline retained after an
  `unavailable` attempt (`Retained`, the pipeline entry of `MemoryPipeline::issued_`), whether its
  dispatch was cancelled, and what the CU's handlers observed for it (`Obs`).
* `Cu`, what the CU owns and every resident wave shares: the memory system (`Mem.MemSys`: the
  address space and the LDS), the instruction cache (`ICache`), the cycle counter
  (`cycle_counter_`), the clock-stream cursor (`EnvCursor`) and the number of `step()` calls.
* `Inputs`, what comes from outside the CU: the clock streams (`Env`), wait-counter completions of
  operations the machine does not own (`Wavefront::release_wait_counter` before a step) and the
  workgroup barrier (whether a wave waiting at a barrier is released at a step).

The instruction cache keeps only line tags (`ICache`): the window bytes are read from the backing
at every fetch. That is exact under the self-modifying-code assumption (`docs/machine.md`): the
code pages are mapped without write permission, so no data access changes a cached line's bytes
after it was filled; the native cache is not coherent with data writes either.
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Mem

variable {c : WaveConfig}

/-- The instruction cache's tags: 64 direct-mapped lines of 64 bytes (`InstructionCache`); line
slot `i` holds the address of the line filled there last, `none` when invalid.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/instruction_cache.h:58-64 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/instruction_cache.h:304-310 @ e74d2436 -/
structure ICache where
  tags : Nat → Option Nat := fun _ => none

namespace ICache

def lineBytes : Nat := 64
def numLines : Nat := 64

/-- The slot of a line: `(line / 64) & 63`. -/
def slotOf (line : Nat) : Nat := line / lineBytes % numLines

/-- The line is resident. -/
def resident (ic : ICache) (line : Nat) : Bool := ic.tags (slotOf line) == some line

/-- Fill a line (`line_for` on a miss). -/
def fill (ic : ICache) (line : Nat) : ICache :=
  { tags := fun i => if i = slotOf line then some line else ic.tags i }

end ICache

/-- A memory request retained after an `unavailable` attempt (`PipelineEntry`): the request with
its progress (`P`, the in-flight request of the ISA: `Pending` on cdna4), its wait-counter tokens
and the issue PC (the memory-violation offer's PC). -/
structure RetainedOf (P : Type) where
  pending : P
  tokens : List WaitCounterType
  issuePc : BitVec 64
  deriving Repr

/-- The cdna4 retained request. -/
abbrev Retained := RetainedOf Pending

/-- What the CU's handlers observed for a wave, in order (the O2 recorder's handlers all record
and decline): instructions reaching execution (`onAmdgpuBeforeExecuteInstruction`: step, PC,
mnemonic), trap entries, messages, ALU exception offers (the pending causes), memory-violation
offers (address, write, issue PC), execution-failure offers, the cycle counter at each
`S_MEMTIME` read, and aperture-violation offers (a pending unmaskable memory trap delivered with
no trap handler; gfx1250 only, `RjIsa.Machine.Cdna5.preIssue`). -/
structure Obs where
  executed : Array (Nat × BitVec 64 × String) := #[]
  trapEntries : Nat := 0
  sendmsg : Array (Nat × Nat) := #[]
  aluExceptions : Array Nat := #[]
  memviol : Array (Nat × Bool × Nat) := #[]
  executionFailures : Nat := 0
  cycleReads : Array Nat := #[]
  apertureViolations : Nat := 0
  deriving Repr, Inhabited

/-- One resident wave (`P`: the ISA's in-flight memory request, `RjIsa.Machine.Isa.Pend`). -/
structure SlotOf (P : Type) (c : WaveConfig) where
  wave : WaveState c
  retained : Option (RetainedOf P) := none
  /-- The dispatch was cancelled (`abort_dispatch`, `handle_terminal_vm_fault`): the wave halted
  without ending normally. -/
  cancelled : Bool := false
  obs : Obs := {}

/-- A cdna4 wave slot. -/
abbrev Slot (c : WaveConfig) := SlotOf Pending c

/-- What the CU owns and its waves share. -/
structure Cu where
  mem : MemSys
  icache : ICache := {}
  /-- `cycle_counter_`: one per `update_wf_states`, i.e. per `step()`. -/
  cycle : Nat := 0
  cursor : EnvCursor := {}
  /-- `step()` calls so far (the index of `Inputs.releases` and `Inputs.barrier`). -/
  steps : Nat := 0

/-- The single-wave machine (`P`: the ISA's in-flight memory request). -/
structure StateOf (P : Type) (c : WaveConfig) where
  slot : SlotOf P c
  cu : Cu

/-- The cdna4 single-wave machine. -/
abbrev State (c : WaveConfig) := StateOf Pending c

/-- Inputs from outside the CU. -/
structure Inputs where
  /-- The clock streams (`shaderCycles`, `realtime`); the VM and schedule streams are unused (the
  address space scripts its own outcomes, one wave is always the one issued). -/
  env : Env := Env.default
  /-- Wait-counter completions of operations outside the machine, before step `n`. -/
  releases : Nat → List WaitCounterType := fun _ => []
  /-- The workgroup barrier completes at step `n`'s `update_wf_states` (a one-wave workgroup:
  always). -/
  barrier : Nat → Bool := fun _ => true
  /-- The CU values a gfx1250 instruction issued at step `n` by the wave `ident` reads outside
  `CuView` (`Exec.Cdna5.CuInputs`: the engine's global time, the doorbell resolver's answer, the
  real-time timestamp); `none` keeps the family table's defaults (a CU without an engine or a
  doorbell resolver at model time 0, the O1 and O2 recorders' CU). gfx950 reads none. -/
  cuValues : Nat → WaveIdent → Option Exec.Cdna5.CuInputs := fun _ _ => none

/-- The record of one `step()`: its return value (`has_runnable_wfs`), the wave's run state, PC,
wait counters and sleep cycles after it; a step that halted or cancelled the wave reports only
that (`docs/machine.md`, "O2 records"). -/
structure StepRec where
  ret : Bool
  run : Issue.StepRun
  pc : BitVec 64 := 0
  wait : WaitCounters := {}
  sleep : BitVec 32 := 0
  deriving DecidableEq, Repr

/-- How a step left the machine. -/
inductive Status where
  /-- The wave is resident and was not halted by this step. -/
  | live
  /-- The wave halted normally (`s_endpgm`, the end of an `ENDING` drain, a null indirect PC). -/
  | halted
  /-- The dispatch was cancelled: an execution error, a decode failure, a memory or fetch
  fault. `fault` tells a fault (a VM outcome other than complete) from an execution error. -/
  | cancelled (fault : Bool)
  /-- The model does not cover this step. -/
  | gap (g : Gap)
  deriving Repr

def Status.isLive : Status → Bool
  | .live => true
  | _ => false

end RjIsa.Machine
