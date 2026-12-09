-- SPDX-License-Identifier: MIT
import RjIsa.State.Config

/-!
# Wave state components

The parts of `WaveState` other than the register file: run state, the recorded execution error,
wait counters, scratch, the LDS window, trap and debug state, sleep, barrier bookkeeping, the
gfx11/gfx12 registers that are wave-owned there, and the wave's identity. Each type mirrors one
group of `amdgpu::Wavefront` members; `docs/state.md` maps every member.
-/

namespace RjIsa

/-- Execution state of a wave slot (`WfState`), all ten values.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:66-77 @ e74d2436 -/
inductive RunState where
  /-- Slot unused and available for dispatch. -/
  | halted
  /-- Can be considered for scheduling. -/
  | running
  /-- Stalled at a wait instruction. -/
  | waitcnt
  /-- A prepared memory operation waits for backing availability. -/
  | vmRetry
  /-- Stalled at a barrier. -/
  | barrier
  /-- Parked at a Global Wave Sync rendezvous. -/
  | gwsWait
  /-- `s_endpgm` executed; outstanding memory operations drain. -/
  | ending
  /-- Waiting for export-buffer allocation. -/
  | exportWait
  /-- Waiting for pixel parameters in LDS. -/
  | paramWait
  /-- An enabled address violation completed; trap before the next issue. -/
  | memoryTrap
  deriving DecidableEq, Repr, Inhabited

/-- Run states a family can enter. On CDNA1-4 the six below are the only ones: GWS waits come from
the RDNA `ds_gws_*` bodies, export and parameter waits from RDNA graphics exports and GFX11 pixel
loads, and the MEMORY_TRAP state from the RDNA2 memory-violation path. Other families are not yet
audited and admit all ten.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1425,3452,3475 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:215,279 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/gws_device.cpp:159 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:790,1115,1348 @ e74d2436 -/
def RunState.reachableOn (f : IsaFamily) : RunState → Bool
  | .halted | .running | .waitcnt | .vmRetry | .barrier | .ending => true
  | .gwsWait | .exportWait | .paramWait | .memoryTrap => !f.isCdna4OrLower

/-- Kinds of fail-closed execution error a callback reports (`InstructionExecutionError` without
`None`, which is `Option.none` here). A wave flag, not a hardware trap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:80-91 @ e74d2436 -/
inductive ExecError where
  | invalidInstructionEncoding
  | unsupportedOperandValue
  | missingExecutionBackend
  | invalidRegisterAccess
  | unimplementedInstruction
  | decodeFailure
  | illegalInstruction
  | pluginFailure
  | gwsFailure
  deriving DecidableEq, Repr, Inhabited

/-- Wait-counter kinds (`WaitCounterType`); `increment`/`decrement` map the GFX11 subtype names
onto the GFX9/10 counters.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/wait_counter.h:20-33 @ e74d2436 -/
inductive WaitCounterType where
  | vmcnt | loadcnt | lgkmcnt | expcnt | vscnt | storecnt | dscnt | kmcnt
  | tensorcnt | asynccnt | bvhcnt | samplecnt
  deriving DecidableEq, Repr

/-- Outstanding memory-operation counters (`WaitCounters`), one byte each as upstream. CDNA1-4 use
`vmcnt`, `lgkmcnt` and `expcnt`; the rest serve RDNA and gfx12 (`dscnt` and `kmcnt` are also summed
into `lgkmcnt`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:29-43 @ e74d2436 -/
structure WaitCounters where
  vmcnt : BitVec 8 := 0
  lgkmcnt : BitVec 8 := 0
  expcnt : BitVec 8 := 0
  vscnt : BitVec 8 := 0
  dscnt : BitVec 8 := 0
  kmcnt : BitVec 8 := 0
  tensorcnt : BitVec 8 := 0
  asynccnt : BitVec 8 := 0
  samplecnt : BitVec 8 := 0
  bvhcnt : BitVec 8 := 0
  deriving DecidableEq, Repr, Inhabited

namespace WaitCounters

/-- Storage maxima (`VMCNT_MAX` ...): increments saturate here, and a `WaitTarget` field at its
maximum means "do not wait".

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:53-62 @ e74d2436 -/
def vmcntMax : Nat := 63
def lgkmcntMax : Nat := 63
def expcntMax : Nat := 7
def vscntMax : Nat := 63
def dscntMax : Nat := 63
def kmcntMax : Nat := 31
def tensorcntMax : Nat := 63
def asynccntMax : Nat := 63
def samplecntMax : Nat := 63
def bvhcntMax : Nat := 7

/-- `WaitCounters::empty()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:46-49 @ e74d2436 -/
def empty (w : WaitCounters) : Bool :=
  w.vmcnt == 0 && w.lgkmcnt == 0 && w.expcnt == 0 && w.vscnt == 0 && w.dscnt == 0 &&
    w.kmcnt == 0 && w.tensorcnt == 0 && w.asynccnt == 0 && w.samplecnt == 0 && w.bvhcnt == 0

/-- `std::min<uint8_t>(x + 1, MAX)`. -/
def satInc (x : BitVec 8) (max : Nat) : BitVec 8 := BitVec.ofNat 8 (min (x.toNat + 1) max)

/-- `WaitCounters::increment`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:64-101 @ e74d2436 -/
def increment (w : WaitCounters) : WaitCounterType → WaitCounters
  | .vmcnt | .loadcnt => { w with vmcnt := satInc w.vmcnt vmcntMax }
  | .lgkmcnt => { w with lgkmcnt := satInc w.lgkmcnt lgkmcntMax }
  | .expcnt => { w with expcnt := satInc w.expcnt expcntMax }
  | .vscnt | .storecnt => { w with vscnt := satInc w.vscnt vscntMax }
  | .dscnt => { w with dscnt := satInc w.dscnt dscntMax, lgkmcnt := satInc w.lgkmcnt lgkmcntMax }
  | .kmcnt => { w with kmcnt := satInc w.kmcnt kmcntMax, lgkmcnt := satInc w.lgkmcnt lgkmcntMax }
  | .tensorcnt => { w with tensorcnt := satInc w.tensorcnt tensorcntMax }
  | .asynccnt => { w with asynccnt := satInc w.asynccnt asynccntMax }
  | .bvhcnt => { w with bvhcnt := satInc w.bvhcnt bvhcntMax }
  | .samplecnt => { w with samplecnt := satInc w.samplecnt samplecntMax }

/-- `WaitCounters::decrement`. Upstream asserts the counter is nonzero; in a release build (the
pinned oracle build) a decrement at zero wraps the byte to 255, which is what this does.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:103-152 @ e74d2436 -/
def decrement (w : WaitCounters) : WaitCounterType → WaitCounters
  | .vmcnt | .loadcnt => { w with vmcnt := w.vmcnt - 1 }
  | .lgkmcnt => { w with lgkmcnt := w.lgkmcnt - 1 }
  | .expcnt => { w with expcnt := w.expcnt - 1 }
  | .vscnt | .storecnt => { w with vscnt := w.vscnt - 1 }
  | .dscnt => { w with dscnt := w.dscnt - 1, lgkmcnt := w.lgkmcnt - 1 }
  | .kmcnt => { w with kmcnt := w.kmcnt - 1, lgkmcnt := w.lgkmcnt - 1 }
  | .tensorcnt => { w with tensorcnt := w.tensorcnt - 1 }
  | .asynccnt => { w with asynccnt := w.asynccnt - 1 }
  | .bvhcnt => { w with bvhcnt := w.bvhcnt - 1 }
  | .samplecnt => { w with samplecnt := w.samplecnt - 1 }

/-- Every counter is at most its storage maximum (holds while no decrement hits zero). -/
def Valid (w : WaitCounters) : Prop :=
  w.vmcnt.toNat ≤ vmcntMax ∧ w.lgkmcnt.toNat ≤ lgkmcntMax ∧ w.expcnt.toNat ≤ expcntMax ∧
  w.vscnt.toNat ≤ vscntMax ∧ w.dscnt.toNat ≤ dscntMax ∧ w.kmcnt.toNat ≤ kmcntMax ∧
  w.tensorcnt.toNat ≤ tensorcntMax ∧ w.asynccnt.toNat ≤ asynccntMax ∧
  w.samplecnt.toNat ≤ samplecntMax ∧ w.bvhcnt.toNat ≤ bvhcntMax

instance (w : WaitCounters) : Decidable w.Valid := by unfold Valid; infer_instance

end WaitCounters

/-- Thresholds of the current wait instruction (`WaitTarget`); the defaults are the storage maxima,
"do not wait".

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:159-169 @ e74d2436 -/
structure WaitTarget where
  vmcnt : BitVec 8 := 63
  lgkmcnt : BitVec 8 := 63
  expcnt : BitVec 8 := 7
  vscnt : BitVec 8 := 63
  dscnt : BitVec 8 := 63
  kmcnt : BitVec 8 := 31
  tensorcnt : BitVec 8 := 63
  asynccnt : BitVec 8 := 63
  samplecnt : BitVec 8 := 63
  bvhcnt : BitVec 8 := 7
  deriving DecidableEq, Repr, Inhabited

/-- `WaitTarget::satisfied`: every counter at or below its threshold.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:190-194 @ e74d2436 -/
def WaitTarget.satisfied (t : WaitTarget) (c : WaitCounters) : Bool :=
  c.vmcnt ≤ t.vmcnt && c.lgkmcnt ≤ t.lgkmcnt && c.expcnt ≤ t.expcnt && c.vscnt ≤ t.vscnt &&
    c.dscnt ≤ t.dscnt && c.kmcnt ≤ t.kmcnt && c.tensorcnt ≤ t.tensorcnt &&
    c.asynccnt ≤ t.asynccnt && c.samplecnt ≤ t.samplecnt && c.bvhcnt ≤ t.bvhcnt

/-- Private-segment (scratch) and flat-aperture state of the wave. `flatScratch` is the wave-owned
FLAT_SCRATCH pair (`scratch_base_` storage when not SGPR-aliased); read it through
`WaveState.flatScratch`, which follows the gfx942 SGPR alias.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1581-1591 @ e74d2436 -/
structure ScratchState where
  flatScratch : BitVec 64 := 0
  laneSize : BitVec 32 := 0
  scoreboardId : BitVec 32 := 0
  shaderEngineId : BitVec 32 := 0
  sharedApertureBase : BitVec 64 := 0
  sharedApertureLimit : BitVec 64 := 0
  privateApertureBase : BitVec 64 := 0
  privateApertureLimit : BitVec 64 := 0
  flatPointer32 : Bool := false
  apertureOverride : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The workgroup's byte range in its CU's LDS (`lds_base_`, `lds_size_`); the bytes live with the
CU, not the wave.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1516-1517 @ e74d2436 -/
structure LdsWindow where
  base : BitVec 32 := 0
  size : BitVec 32 := 0
  deriving DecidableEq, Repr, Inhabited

/-- `Wavefront::contains_lds_range`: a complete access lies inside the window.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:480-483 @ e74d2436 -/
def LdsWindow.containsRange (w : LdsWindow) (address : Nat) (bytes : Nat) : Bool :=
  let stop := w.base.toNat + w.size.toNat
  w.base.toNat ≤ address && address ≤ stop && bytes ≤ stop - address

/-- How an enabled memory violation will be delivered (`MemoryTrapDelivery`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1622 @ e74d2436 -/
inductive MemoryTrapDelivery where
  | none | trapShaderOnly | unmaskable
  deriving DecidableEq, Repr, Inhabited

/-- A memory pipeline's rejection of the wave's access before any VM fault reporter saw it
(`Wavefront::MemoryRejection`); `memviol` distinguishes an architectural MEMVIOL from an
unsupported access. The cause text is diagnostic.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1202-1206 @ e74d2436 -/
structure MemoryRejection where
  cause : String
  memviol : Bool
  deriving DecidableEq, Repr

/-- Trap-handler, exception and debugger state of the wave.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1620-1641 @ e74d2436 -/
structure TrapState where
  /-- Executing the configured trap handler (`in_trap_handler_`). -/
  inTrapHandler : Bool := false
  /-- STATUS of the interrupted program, restored when the handler completes. -/
  savedStatus : BitVec 32 := 0
  /-- Application EXEC published while the handler runs. -/
  savedExec : BitVec 64 := 0
  /-- The debugger supplied a new application EXEC. -/
  resumeExecEdited : Bool := false
  /-- EXCP causes raised by the current instruction (`pending_alu_causes_`). -/
  pendingAluCauses : BitVec 32 := 0
  /-- Pending memory-trap delivery. -/
  pendingMemoryTrap : MemoryTrapDelivery := .none
  /-- Trap id of the last `s_trap`. -/
  trapId : BitVec 32 := 0
  /-- The handler issued MSG_INTERRUPT for this entry. -/
  interruptSent : Bool := false
  /-- Queue-exception bits reported by the handler. -/
  queueExceptionStatus : BitVec 64 := 0
  /-- Bits already forwarded to the runtime. -/
  runtimeExceptionStatus : BitVec 64 := 0
  /-- STATUS.HALT came from this wave's `s_sendmsghalt`. -/
  selfHalted : Bool := false
  debugHalted : Bool := false
  debugSuspended : Bool := false
  runtimeSuspended : Bool := false
  fatalExceptionPending : Bool := false
  fatalExceptionCwsrValid : Bool := false
  singleStep : Bool := false
  /-- Memory-pipeline rejection awaiting the CU's failure handler. -/
  memoryRejection : Option MemoryRejection := none
  deriving DecidableEq, Repr, Inhabited

/-- `S_SLEEP` state: remaining cycles (`kSleepForever` = all ones) and the GFX12 one-shot wakeup
credit.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1621,1624 @ e74d2436 -/
structure SleepState where
  cycles : BitVec 32 := 0
  wakeup : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Why the program ended (`Wavefront::EndReason`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1337 @ e74d2436 -/
inductive EndReason where
  | none | normal | saved | orderedPsDone
  deriving DecidableEq, Repr, Inhabited

/-- A parked Global Wave Sync wait (`gws_wait_*`; absent when `gws_wait_rid_` is `kNoGwsWait`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1600-1612 @ e74d2436 -/
structure GwsWait where
  rid : BitVec 32
  isBarrier : Bool
  generation : BitVec 64
  pc : BitVec 64
  seq : BitVec 64
  progress : BitVec 64
  steps : BitVec 32
  deriving DecidableEq, Repr

/-- Barrier bookkeeping kept on the wave: the joined named barrier, the completion bits (named,
workgroup, workgroup trap, cluster, cluster trap) with their round generations, the bit a split
wait awaits (`kNoBarrierWait` = none), and a parked GWS wait.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1592-1612 @ e74d2436 -/
structure BarrierState where
  namedBarrierId : BitVec 32 := 0
  complete : Vector Bool 5 := Vector.replicate 5 false
  completeGeneration : Vector (BitVec 64) 5 := Vector.replicate 5 0
  waitingBit : Option (BitVec 8) := none
  gws : Option GwsWait := none
  deriving DecidableEq, Repr, Inhabited

/-- Wave-owned registers of later targets, kept so gfx11/gfx12 waves fit without changing the
state shape: WAVE_SCHED_MODE, GFX11 IB_STS2 bits, the GFX12 exception and trap-control words, the
gfx1250 XNACK registers and the gfx1250 `S_SETREG`/`S_SET_VGPR_MSB` hazard flag. All are 0/false on
gfx950.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1567,1575-1580 @ e74d2436 -/
structure ArchExtState where
  waveSchedMode : BitVec 32 := 0
  ibSts2Gfx11 : BitVec 32 := 0
  gfx12ExcpFlagUserExtra : BitVec 32 := 0
  gfx12TrapCtrl : BitVec 32 := 0
  gfx1250XnackStatePriv : BitVec 32 := 0
  gfx1250XnackMask : BitVec 32 := 0
  setregVgprMsbHazard : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Identity and placement of one wave incarnation: the permanent slot, the generation of its
current occupant, dispatch and workgroup identity, physical register-block placement (feeds
GPR_ALLOC) and cluster placement.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1490-1520,1531-1533 @ e74d2436 -/
structure WaveIdent where
  /-- Slot index within the CU (`wf_id_`). -/
  slot : Nat := 0
  /-- Incremented on every dispatch into the slot, never 0 for a dispatched wave. -/
  generation : BitVec 64 := 0
  wgId : BitVec 32 := 0
  wgCoord : Vector (BitVec 32) 3 := Vector.replicate 3 0
  dispatchId : BitVec 32 := 0
  queuePacketId : BitVec 32 := 0
  codeLoadBias : BitVec 64 := 0
  waveInGroup : BitVec 32 := 0
  processId : BitVec 32 := 0
  queueId : BitVec 32 := 0
  clusterRank : BitVec 32 := 0
  clusterSize : BitVec 32 := 1
  /-- Physical base of the wave's SGPR block in the CU file (`sgpr_alloc_.base`). -/
  sgprBase : Nat := 0
  /-- Physical base of the wave's VGPR block in the CU file (`vgpr_alloc_.base`). -/
  vgprBase : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The slot is one of the target's simulated wave slots and the register blocks start at block
boundaries of their files (`RegisterFile::allocate` returns `block * regs_per_block`): the SGPR
blocks are the CU configuration's `sgprs_per_wf` words (`WaveConfig.sgprBlock`, 104 on mi350x),
the VGPR blocks the family's.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:465-466 @ e74d2436 -/
def WaveIdent.Placed (c : WaveConfig) (i : WaveIdent) : Prop :=
  i.slot < c.arch.maxWaveSlots ∧ i.sgprBase % c.sgprBlock = 0 ∧ i.vgprBase % c.arch.vgprBlock = 0

instance (c : WaveConfig) (i : WaveIdent) : Decidable (i.Placed c) := by
  unfold WaveIdent.Placed; infer_instance

/-- A placed identity of a dispatched occupant (generation never 0). -/
def WaveIdent.Valid (c : WaveConfig) (i : WaveIdent) : Prop := i.Placed c ∧ i.generation ≠ 0

instance (c : WaveConfig) (i : WaveIdent) : Decidable (i.Valid c) := by
  unfold WaveIdent.Valid; infer_instance

/-- Facts the CU supplies about a wave that are not wave state: CU topology, the trap handler
addresses its resolver returns for the wave's process (TBA, TMA), and whether the wave's workgroup
is registered as multiwave for barriers. Inputs to the computed hardware registers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:889-901,2305-2339 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:111,118-121 @ e74d2436 -/
structure CuView where
  shaderEngineId : Nat := 0
  shaderArrayCuId : Nat := 0
  cusPerShaderArray : Nat := 0
  shaderEngineCuCount : Nat := 0
  xccId : Option Nat := none
  tba : BitVec 64 := 0
  tma : BitVec 64 := 0
  multiwaveWorkgroup : Bool := false
  /-- The resolver's `debug_enabled` for the wave's process (TTMP13 bit 23 at trap entry). -/
  trapDebugEnabled : Bool := false
  /-- The CU cycle counter an instruction issued now reads (`shader_cycles()`, `S_MEMTIME`); an
  `RjIsa.Env` input (`RjIsa.Step.issueEnv`). -/
  shaderCycles : BitVec 64 := 0
  /-- The real-time clock in GPU clock units an instruction issued now reads
  (`realtime_clock()`, `S_MEMREALTIME`); an `RjIsa.Env` input. -/
  realtime : BitVec 64 := 0
  deriving DecidableEq, Repr, Inhabited

end RjIsa
