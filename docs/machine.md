# The wave machine and the O2 region oracle (Phase 4, unit p4-wave)

`RjIsa.Machine` is the standalone Lean machine of plan §2.8 Level C for one wave: it runs code
from a memory image the way one resident wave advances under rocjitsu's `ComputeUnitCore::step()`
(`step_impl`, `compute_unit.cpp:4204-4356` @ e74d2436). The O2 region oracle runs regions of
gfx950 code natively, one `step()` at a time, and replays every record on the machine.

| File | Contents |
|---|---|
| `RjIsa/Machine/State.lean` | `ICache`, `Retained`, `Obs`, `Slot`, `Cu`, `State`, `Inputs`, `StepRec`, `Status` |
| `RjIsa/Machine/Fetch.lean` | `chunks`, `fetchChunk`, `window`, `fetch`, `invalidatesICache` |
| `RjIsa/Machine/Issue.lean` | `finishD`, `aluIssue`, `reachesExecute`, `isMemClass`, `memIssue`, `retryStep` |
| `RjIsa/Machine/Step.lean` | `releaseCounter`, `updateWave`, `tickSleep`, `tick`, `issue`, `step`, `run` |
| `RjIsa/Verify/Machine.lean` | agreement with `Mem.Issue` and `Step.issueEnv`, fetch transparency, step lemmas |
| `RjIsa/Logic/MachineWave.lean` | the `RjIsa.Logic.Machine` instance and its step lemmas |
| `RjIsa/Machine/Workgroup.lean` | `CuState`, `stepCu`, `runCu`: a CU with several resident waves (p4-wg) |
| `RjIsa/Machine/Dispatch.lean` | `DState`, schedules, `runDispatch`, `initWaveAt`, `runLaunch` (p4-wg) |
| `RjIsa/Verify/Workgroup.lean` | barrier and slot lemmas, legacy fetch, the CU's `RjIsa.Logic.Machine` instance (p4-wg) |
| `RjIsaTest/O3/Run.lean` | the O3 machine: a recorded launch on the dispatch machine (`docs/o3.md`) |
| `oracle/region/**` | the native region recorder (`build_rec.sh`, `rec/`), fixtures |
| `tools/region/{regions,gen}.py` | the region corpus and the generator (assemble, record, check) |
| `RjIsaTest/O2/**`, `isatest_o2` | the Lean replay |
| `scripts/ci_o2.sh`, `scripts/o2_full.sh` | fixture replay (CI); full record and replay |
| `inventory/isa/cdna4/o2_regions.json`, `o2_manifest.json` | assembled regions; full-corpus manifest |
| `RjIsa/Machine/Isa.lean` | `Isa` (the ISA bundle), `Isa.tick`, `issue`, `step`, `run`; `Isa.cdna4` = gfx950 (p8-mach5) |
| `RjIsa/Machine/Cdna5/Isa.lean` | `Isa.cdna5` and its parts (`Machine.Cdna5.preIssue`, `withCuInputs`, ...) (p8-mach5) |
| `RjIsa/Machine/Cdna5/Mem.lean` | `Machine.Cdna5.memIssueAll` (`memIssue`, `tensorIssue`), `retryStep`, `Pend`: `Mem.Cdna5.Issue` and `TensorIssue` taken apart by step (p8-mach5) |
| `RjIsa/Machine/IsaWorkgroup.lean`, `IsaDispatch.lean` | `Isa.stepCu`, `runCu`, `runDispatch` over the bundle (p8-mach5) |
| `RjIsa/Verify/MachineCdna5.lean`, `MachineCdna5Step.lean`, `MachineCdna5Mem.lean` | gfx1250 machine checks; the one-slot step is `Step.Cdna5.issue` / `Mem.Cdna5.Issue` (p8-mach5) |

## State

The state is split the way a compute unit holds it, so that a workgroup is a list of wave slots
over one shared CU (see "Workgroups"):

* `Slot c`: one resident wave. Its `WaveState`; the memory request its pipeline kept after an
  `unavailable` attempt (`Retained`: the pending request with its progress, its wait-counter
  tokens and the issue PC; `MemoryPipeline`'s entry for the wave); whether its dispatch was
  cancelled; and `Obs`, what the CU offered to its handlers for this wave (executed PCs,
  trap entries, sendmsg, ALU-exception offers, memory-violation offers, execution failures,
  clock reads, aperture-violation offers (gfx1250's pending memory trap)).
* `Cu`: what the CU owns and every resident wave shares. The memory system `Mem.MemSys` (the
  address space `Vm` with its layout, backing, injected outcomes and logs, and the LDS), the
  instruction cache's tags (`ICache`), the cycle counter (`cycle_counter_`), the clock-stream
  cursor (`EnvCursor`) and the number of `step()` calls.
* `Inputs`: what comes from outside the CU. The clock streams (`Env`), wait-counter completions
  of operations the machine does not own (`Wavefront::release_wait_counter`, applied before a
  step), the workgroup barrier (whether a wave in `BARRIER` is released at a step; the CU
  machine computes it, "Workgroups") and the CU values gfx1250 reads outside `CuView`
  (`cuValues`, "The machine for gfx1250").

p4-launch produces the initial `WaveState`s and the memory image in `RjIsa.Mem` types; a machine
state is `{ slot := { wave }, cu := { mem } }` with everything else at its default.

## One step

`step table inp st` is one `step()` with the machine's wave resident, in native order:

0. the inputs' completions for this step (`release_wait_counter`, `wavefront.cpp:397-405`): a
   satisfied `WAITCNT` runs again, a drained `ENDING` halts;
1. `tick_pipelines` (`compute_unit.cpp:1682-1697`, `retry_entries`, `memory_pipeline.cpp:419-479`):
   a retained request is re-initiated first (`retryStep`); a completion completes the access,
   releases the counters and sets the wave RUNNING (it issues in this same step), a failure
   releases them, offers the fault to the memory-violation handler and cancels the dispatch;
2. `update_wf_states` (`compute_unit.cpp:2883-2994`): the cycle counter advances; a satisfied
   `WAITCNT` runs, a drained `ENDING` halts, a `BARRIER` is released when the inputs say so;
3. the slot loop: a RUNNING wave that is not paused for the debugger (`debugPaused`) burns one
   sleep cycle when it sleeps (`tick_sleep`, `wavefront.h:1003-1007`; `0xFFFFFFFF` never counts
   down), else issues (`issue`, `compute_unit.cpp:3254-3366`):
   * fetch through the instruction cache (below); a fault is offered to the memory-violation
     handler (address = PC, read, issue PC = PC) and `handle_terminal_vm_fault` cancels the
     dispatch with the PC at the instruction;
   * decode (`Decode.decodeWindow`); a failure reports `DecodeFailure`, is offered to the
     execution-failure handler and cancels the dispatch;
   * a memory class (`isMemClass`, the 350 classes of `Mem.Gen.Cdna4Meta`) issues through the
     memory issue path (`memIssue`), every other class through `Step.issue` with the clocks the
     inputs stream (`aluIssue`; the same clocks and cursor as `Step.issueEnv`);
   * events are applied by the issue (`Step.issue`, `Event.apply`): `s_endpgm` ends the wave
     (HALTED at once when its counters are empty, else `ENDING` until they drain), `s_waitcnt`
     waits, `s_sleep` sleeps, `s_trap` enters the trap handler (TBA/TMA, TTMPs, TRAPSTS), an
     execution error cancels the dispatch with the PC at the instruction;
   * `s_icache_inv` clears the instruction cache (`invalidatesICache`).

The step's status: `live`, `halted`, `cancelled fault` (`fault` = a memory or fetch fault the VM
reported) or `gap` (a case the model does not cover; the state is the one that could not be
stepped; the CU machine does not keep it, "Workgroups"). `run table inp n st` takes at most `n`
steps and stops on a status that is not `live`, on a gap, or when the step returns false
(`has_runnable_wfs`: no runnable wave, e.g. paused by `s_sethalt`); it keeps one `StepRec`
(return value, run state, PC, counters, sleep) per step.

### Handlers

The machine models the CU with handlers that decline, as the O2 recorder installs them: the
memory-violation, execution-failure, ALU-exception and aperture-violation handlers record the
offer and return false, so execution continues as rocjitsu does without a handler (the PC
advances past an ALU exception, `compute_unit.cpp:4136-4164`; a fault cancels the dispatch). The
offers are in `Obs`. `Step.issue` stops at a model gap when pending ALU causes meet the trap
enables; `aluIssue` continues there with the declining handler (`finishD`, `aluFallback`) and is
`Step.issue` everywhere else (`aluIssue_of_done`). A trap handler is code in the memory image at
TBA, fetched and executed like any other code.

### Fetch and the instruction cache

`fetch` follows `issue_instruction_impl` for a wave with a VM address space
(`compute_unit.cpp:3254-3340`, `InstructionCache::fetch_miss`, `instruction_cache.h:100-212`,
`326-352`): the 16-byte window at PC is split at the 64-byte line boundary; a resident line serves
its chunk; a missing line is queried for execute (`query_access`, which counts a translation
fault without reporting it) and, when it translates, filled by one 64-byte backing read (a code
fetch, `Vm.fetches`); a line that does not translate is read directly, which faults again and
reports. The cache is direct-mapped, 64 lines of 64 bytes (`instruction_cache.h:58-64`), so code
at 0x100000 and a handler at 0x200000 evict each other, which the O2 trap regions observe.

Only `s_icache_inv` invalidates it: `buffer_wbl2` and `buffer_inv sc1` maintain the L2 under the
L2's own lock and do not publish the device instruction epoch (`l2_cache.cpp:196-215`,
`1730-1764`); the O2 `cache_ops` region checks this.

**Self-modifying code is out of scope.** The cache keeps tags only; the window is read from the
backing at every fetch (`window`). This equals the native cache's bytes as long as no data write
changes a code line after it was filled, which holds when code pages are not writable (every O2
layout maps code `rx`; a launch layout has to keep that). The native cache is not coherent with data writes either, so a
kernel that rewrites its code would see stale native bytes and fresh Lean bytes. The machine has
no decoded-instruction cache: every issue decodes the fetched window, so nothing has to be shown
transparent beyond the fetch itself (`fetch_window`: the window is what `Vm.fetch`, the O1 issue
boundary's fetch, reads at the same PC; a fetch writes no backing byte, `fetch_mem`).

### Clocks

`s_memtime`/`s_getreg SHADER_CYCLES` read `shader_cycles()`, which is the CU's cycle counter;
the machine reads the clock streams of `Inputs.env` at the cursor (`withClocks`) and advances the
cursor by the reads the instruction reports (`Step.clockReads`). The O2 recorder records the
stream values the instruction read (`env.shader_cycles`, `env.realtime`) and the replay feeds
them back; it also checks that every shader-cycles value read equals the machine's cycle counter
at that step (`Obs.cycleReads`), so the stream is the counter, not a free input.

## Lemmas (`RjIsa/Verify/Machine.lean`, `RjIsa/Logic/MachineWave.lean`)

| Lemma | Statement |
|---|---|
| `fetch_mem`, `fetch_window` | a fetch writes no backing byte; its window is `Vm.fetch`'s at the same PC |
| `issueRequest_eq` | `Mem.Issue.issueRequest` = `issueRequest1`, then `Mem.Issue.retry` of a retained request |
| `issue_eq` | `Mem.Issue.issue` = `Vm.fetch`, `memIssue` on the window, then the retry (`MemStep.finish`) |
| `retry_succ` | one more step of `Mem.Issue.retry` = `retryStep`, then the rest, the next issue or the fault |
| `aluIssue_of_done` | where `Step.issue` is done, `aluIssue` is the same |
| `aluIssue_of_issueEnv` | where `Step.issueEnv` is done, `aluIssue` with `withClocks` is the same and the cursor moves alike |
| `step_halted`, `step_issue` | a halted wave stays halted; a wave that can issue issues at the step |
| `step_alu`, `step_mem_done`, `step_mem_retained`, `step_retry_waiting` | the step's wave, status, retained request and memory per path |
| `machine_step` | the logic step is `toLogic` of `Machine.step` |
| `machine_step_issue` | `WavePilot.issueStep … = .next t` of a non-memory class is a machine `next` with wave `t` |
| `machine_step_branch`, `_scc0`, `_scc1` | `s_branch`, `s_cbranch_scc0/1` (taken and not taken) as machine steps |
| `machine_step_mem`, `machine_step_retained` | a finished / retained memory issue as a machine `next` |
| `machine_step_halted` | a halted wave's step is `halt` |

`Mem.Issue.issue` drives a whole memory instruction including its retries; the machine splits it
into `step()`s. `issue_eq` and `retry_succ` say that composing the machine's pieces gives
`Mem.Issue` back, so the O1 memory results carry over to the first step of every memory issue.

## Logic link

`RjIsa.Logic.MachineWave.machine c table inp : Logic.Machine Unit (State c) (BitVec 64)`: the PC
is the wave's, the code argument is `Unit` (the code is the memory image), and one logic step is
one `step()` classified by `toLogic`: a gap is `gap` (the unstepped state), a halted wave `halt`,
a fault cancel `fault`, an error or decode cancel `error`, a live step that entered the trap
handler `fault` (as `WavePilot.issueStep`), any other live step `next` while the wave is runnable
and `stall` otherwise. A wave that waits for a counter, a retained request or sleeps is still
`next`: its step is a CU cycle, and the step that ends the wait follows. Regions are
`Logic.Region Unit (State c) (BitVec 64)` with entry and exit PCs; the step lemmas above lift the
pilot and SCTRL issue equations, so a region proof over `WavePilot.machine` carries to the machine
step by step once the fetch and the step's preconditions (no completions due, no retained
request, RUNNING, not sleeping) are discharged. `Logic/Wave.lean` is unchanged.

## O2 region oracle

**Recorder** (`oracle/region/rec`, built by `oracle/region/build_rec.sh` against `$RJB` into
`$O2REC_BUILD`, required; the shared `~/rjisa-builds/o2rec` is refused unless
`O2REC_ALLOW_SHARED=1`). One record = one run of a region on a fresh
one-wave gfx950 CU (`ComputeUnitCore`, one L2, `GpuVm` VMID 9) modelled on the O1 memory recorder:
code at 0x100000, an optional trap handler at TBA 0x200000 (TMA 0x300000), global pages at
0x1_0000_0000 (page 9 unmapped, page 13 read-only), scratch at 0x2_0000_0000, LDS 64 KiB. The
pre-state is the seed's background plus the case's overrides; the recorder calls `step()` until
the wave halts, the dispatch is cancelled, `step()` returns false (`idle`) or the budget runs out,
applying the case's counter releases before the listed steps and injected VM outcomes (`script`).
Handlers decline and record their offers. A record holds the pre/post `WaveState` JSON (the O1
format; the misc fields include `debug_halted`, `trap_interrupt_sent`, `debug_single_step`), the
outcome, one step record per step, the executed PCs (before-execute hook), the clock values read,
the routed accesses, VM faults, memory-violation offers, fetch and translation-fault counts,
execution failures, touched pages, final page contents and LDS.

**Corpus** (`tools/region/regions.py`; `gen.py assemble` runs llvm-mc and stores the words in
`inventory/isa/cdna4/o2_regions.json`). 36 regions, 63 cases, 6 seeds (the full corpus: 378
records); the fixtures are the first seed (63 records in `oracle/region/fixtures`).

| Area | Regions (cases) |
|---|---|
| straight-line ALU | `alu_straight` (base, exec_half, exec_zero), `lane_ops` (base, exec_sparse) |
| branches | `branch_scc` (taken, not_taken), `branch_vcc_exec` (some, none, all), `pc_ops` (getpc, swappc, setpc to 0) |
| loops | `loop_count` (n1, n5, n17), `nested_loop` (3x4), `loop_mem` (n3), `kernel_saxpy` (n4, n4_retry) |
| memory | `global_rw`, `global_atomic`, `flat_rw` (global and LDS apertures), `lds`, `smem`, `scratch` |
| faults | `mem_fault`, `store_fault` (read-only, page straddle), `smem_fault`, `atomic_fault`, `fetch_fault` (unmapped, data page, page tail) |
| retries | `vm_retry` (once, thrice, then fault), `smem_retry` (load, store), `store_retry` |
| waits | `waitcnt_stall` (released, both counters, never: budget), `endpgm_drain` (drains, never: budget), `sleep` (base, preset) |
| traps | `trap` (rfe, end in handler, no handler, waits for counters first), `trap_loop` (rfe, nested `s_trap` in the handler) |
| errors | `decode_failure`, `exec_error` (strict-mode `v_rcp_f32`), `alu_exception` (overflow enabled / disabled) |
| other | `clocks_msgs` (`s_memtime`, `s_memrealtime`, `s_sendmsg`), `vskip`, `barrier_icache`, `cache_ops`, `halt` (`s_sethalt`) |

**Replay** (`isatest_o2 --manifest M [--results R] SHARD...`): per record, the case's pre-state
and memory become a machine state (`RjIsaTest.O2.Replay`), the inputs carry the releases and the
recorded clock values, and `run` takes at most the budget of steps. The replay compares the
outcome, every step record, the executed PCs, the final `WaveState` (exactly), the effects, every
routed access, the VM faults, the memory-violation offers, the fetch / translation-fault /
execution-failure / aperture counts, the touched pages and their final bytes, the LDS, and that
every shader-cycles read equals the cycle counter. It refuses records of another corpus identity
(regions, generator, recorder sources, rocjitsu build id, target).

`scripts/ci_o2.sh` (run by `scripts/ci.sh`) checks the fixtures against the tree and replays them;
`scripts/o2_full.sh [--fixtures] [--assemble]` builds the recorder, records the full corpus into
`oracle/region/records` (git-ignored; manifest `inventory/isa/cdna4/o2_manifest.json`) and
replays it.

**Results.** Full corpus: 378 records (halted 294, cancelled 66, budget 12, idle 6), all pass;
fixtures: 63 records (halted 49, cancelled 11, budget 2, idle 1), all pass. Recording and
replaying the full corpus takes about 10 s on nod.

## Gaps

* Self-modifying code (above).
* The single-wave machine takes the barrier, the counter completions of operations it does not
  own, and the clock streams as inputs; the CU machine ("Workgroups") computes the barrier from
  every resident wave and still takes the other two as inputs.
* Handlers decline. An accepting handler (a debugger, a runtime trap service) is not modeled: the
  ALU-exception, memory-violation and execution-failure paths take the decline branch.
* `Step.issue` gaps stay gaps (`Status.gap`): what it does not model (ALU-exception delivery
  apart from the declining handler, classes without a form) stops the run with the state that
  could not be stepped (on the CU machine with an empty CU, "Workgroups"). `Mem.Issue` gaps
  likewise (a completion not modeled, an execution error on retry).
* Asynchronous (`EnableAsync`) stepping, GWS, debugger single-step and the PM4 paths are not
  modeled.
* Aperture violations are not raised by the model; the replay requires the recorded count to be
  0 (it is, in every O2 record).

## Workgroups (p4-wg)

`RjIsa/Machine/Workgroup.lean`: `CuState c` is one CU with its wave slots (`slots[i]`, `none`
for a slot never dispatched) over the shared `Cu` (memory system and LDS, instruction cache,
cycle counter, clock cursor), plus the queues of the scalar and global memory pipelines (slot ids
of retained requests, in queue order). Every wave of a `CuState` has one configuration (one
kernel). `stepCu` is one `step()` (`step_impl`, `compute_unit.cpp:4204-4356`) with every resident
wave, in native order:

0. the inputs' wait-counter completions for the step, per slot (`WgInputs.releases n i`);
1. `tick_pipelines`: the scalar, then the global pipeline re-initiate their retained requests in
   queue order (`retry_entries`, `memory_pipeline.cpp:419-479`): still `unavailable` goes to the
   back, a completion resumes the wave, a failure cancels the dispatch and ends that pipeline's
   pass;
2. `update_wf_states`: the cycle counter advances; per slot a satisfied `WAITCNT` runs and a
   drained `ENDING` halts; then the barrier pass: a wave in `BARRIER` (no split-barrier bit
   awaited) whose workgroup's live waves (same dispatch id and workgroup id, not halted) all wait
   at the barrier releases them all (`compute_unit.cpp:2931-2981`);
3. the slot loop in slot order: a `RUNNING`, unpaused wave burns a sleep cycle or issues
   (`Machine.issue`, the single-wave issue, threading the `Cu`); a cancel (`abort_dispatch`)
   cancels every live wave of the same dispatch on the CU, which then issues nothing.

The step returns `has_runnable_wfs` and the slots whose wave ended (halted or cancelled) in order.
`runCu` steps a CU until a stop condition, every wave halted, no runnable wave (`idle`), a gap, or
the fuel. LDS is the CU's `Cu.mem.lds`, shared by the waves of a workgroup through their LDS
window (`WaveState.lds`: base and size from the placement); a workgroup placed into slots freed
by retired waves reuses the CU's LDS as native does. The issue moves the slot and the memory
system out of the CU state while it runs (`issueSlots`, `retryPass`, `Machine.issue`), so the
memory system, the access log and the LDS are updated in place.

For the same reason a gap ends `runCu` with an empty CU (`default`) in place of the CU that
stopped: the state at the gap is the slot and memory system the issue took out, which the gap
does not return, and keeping the state before each step would make every step copy the register
files, the LDS and the memory system it updates. The result keeps the gap's slot and reason and
the slots that ended in earlier steps; a dispatch (`runAt`) keeps its other CUs, but its global
address space, which the run moves into the CU, is the empty CU's. Unlike the single-wave `run`,
the CU machine therefore does not keep the stopped wave's registers and PC; the machine is a
function, so a diagnostic can run the same start again with a `stop` that ends it before the
gap. The generic machine (`Isa.runCu`, "The machine for gfx1250") does the same:
`cdna4_runCu` states that at `Isa.cdna4` it is this `runCu`.

## Dispatch (p4-wg)

`RjIsa/Machine/Dispatch.lean`: `DState` is the CUs that receive workgroups over one global
address space (`Vm`), which seed occupies each `(CU, slot)`, the number of waves dispatched and
the retired waves in retirement order, each with its slot state at retirement (the wave right
before its registers are freed: what `onAmdgpuWavefrontHalted` and `onAmdgpuWavefrontCancelled`
observe). A `Seed` is a wave to dispatch: CU, slot and the state `init_wavefront_regs` leaves
(`initWaveAt`: p4-launch's `initWave` with the slot, generation, global workgroup id for the
identity, system SGPRs and scratch slot, and relative workgroup id for the coordinates and the
initial EXEC, as `dispatch_to_placement` uses them).

A schedule is a list of `place w` (dispatch seed `w` into its slot, which must be empty or hold a
retired wave) and `finish w` (run `w`'s CU until `w` retired). Cross-CU interleaving is the
parameter: rocjitsu interleaves CUs by host threads and functional quanta (`kFunctionalQuantum` =
1024 steps per turn). `Sched.ofSequence` follows an O3 recording's dispatch and end sequence
numbers (place at the dispatch number, finish at the end number); `roundRobin`, the default, runs
every CU with a live wave for one quantum in index order, round after round. Within a CU the
order is always `stepCu`'s. CUs share only the global memory, so for kernels whose work items
write disjoint words and read no other CU's results every order gives the same final state.
`runDispatch` follows a schedule, then the default order; `runLaunch` runs a p4-launch `Launch`
(every workgroup placed first) to the end of the dispatch: `DEnd.completed` when every wave
retired, else a gap, an idle CU, the fuel, or a schedule step that cannot be taken.

A cancel on one CU aborts the dispatch on every CU of the state at once; rocjitsu does it when
the CU's notifications are flushed (`notify_dispatch_failure`, `command_processor.cpp:3214-3240`).
No O3 fixture faults, so this is not checked against native.

**O3.** `RjIsaTest/O3/Run.lean` plugs the dispatch machine into `isatest_o3` (`docs/o3.md`,
"The machine"): 16 of the 18 recorded fixtures pass, including the multiwave barrier and
shared-LDS fixture `virtual_lds_smoke@lean-rj-isa/barrier_lds` (40 workgroups of 4 waves, 4 of
them placed into slots freed by retired workgroups); 2 are not runnable (a KFD queue; stale
per-XCD L2 lines).

**Lemmas** (`RjIsa/Verify/Workgroup.lean`): the barrier pass leaves a wave that does not wait at a
barrier untouched (`barrierPass_not_at`), releases no wave of a workgroup while one of its live
waves has not reached the barrier (`barrierPass_waits`), and releases a wave alone at the barrier
(`barrierPass_one`, the single-wave machine's barrier input `true`); slot updates
(`CuState.slot?_setSlot_self`, `slot?_setSlot_ne`, `setSlot_setSlot`); on a launch's legacy
address space every address translates for every access kind (`legacy_translate`), so the fetch
path's translation-fault branch is unreachable there, as in rocjitsu's legacy fetch.

**Logic link.** `machineCu c k table inp` is the CU machine as an `RjIsa.Logic.Machine`, focused
on slot `k` (`Focused c k`: CU states whose slot `k` holds a wave): the PC is the focused wave's,
one logic step is one `stepCu` (every resident wave advances), classified for the focused wave as
`MachineWave.toLogic` classifies the single-wave machine (`focusStep`).

**Gaps.** Everything listed under "Gaps" above for one wave, plus: memory classes stop at a gap
when pending ALU-exception causes meet the trap enables (`RjIsa/Mem/Issue.lean`, the ALU classes
continue after the declining handler as native does, `compute_unit.cpp:4136-4164`); the cancel
of a dispatch reaches other CUs at once; no step lemma relates `stepCu` to `Machine.step` beyond
the barrier pass (`barrierPass_one`); the fetch path is the translated one, valid on the legacy
address space by `legacy_translate` (fetch and translation-fault counts are not in the O3
recordings).

## The machine for gfx1250 (p8-mach5)

**The ISA bundle.** The machine above was written for gfx950, but most of it is the compute unit
(`ComputeUnitCore`), which rocjitsu shares between the ISA families: the slot, the instruction cache
and the fetch, the pipelines' retry, `update_wf_states`, the sleep, the step records, the workgroup
barrier pass and the dispatch. `RjIsa.Machine.Isa` collects what depends on the ISA: the decoder
(`decode`, `cls`, `mnemonic`), the class table type `Form` and its table, the locked step
(`locked`), the issue paths (`aluIssue`, `memIssue`, `retryStep`, `reachesExecute`, `isMemClass`),
the retained request type `Pend` and its pipeline (`pendScalar`, `pendTensor`; `tensorPipe`: the CU
ticks a tensor DMA pipeline, `CuStateOf.tensorQ`, after the global one; gfx950 has none, so its
`tickCu` is unchanged), the step before the fetch (`preIssue`) and the table an ALU class issues
with (`issueTable`); `waveSize` and `laneMaskBits` are informational (the machine reads both from
the wave's `WaveConfig`). `Isa.tick`, `issue`, `step`, `run`, `stepCu`, `runCu` and `runDispatch`
are the gfx950 functions with the bundle's paths. The state types are generic in the retained
request (`SlotOf`, `StateOf`, `RetainedOf`, `MemStepOf`, `RetryStepOf`, `CuStateOf`, `RetiredOf`,
`DStateOf`); the gfx950 names (`Slot`, `State`, `Retained`, `MemStep`, `RetryStep`, `CuState`,
`Retired`, `DState`) are abbreviations at `Mem.Pending`, so the gfx950 definitions,
`RjIsa/Logic/**`, V5 and the O2/O3/launch replays are unchanged. `Isa.cdna4` is gfx950, and its
machine is the gfx950 machine as functions (`cdna4_tick`, `cdna4_issue`, `cdna4_step`, `cdna4_run`,
`cdna4_stepCu`, `cdna4_runCu`, `cdna4_runDispatch`), so every gfx950 lemma applies to it.

**Running gfx1250 code.** `Isa.cdna5.run Isa.cdna5.table inp n { slot := { wave := s }, cu :=
{ mem := m } } #[]` for a wave `s : WaveState WaveConfig.gfx1250Full` (wave32, 1,024 VGPRs) and
a memory `m`; several waves on a CU: `Isa.cdna5.runCu`; a dispatch over CUs:
`Isa.cdna5.runDispatch`, or with the barrier groups and the cluster state `runDispatchB` ("Barriers
and clusters, gfx1250" below). A launched wave starts from `initWaveGfx1250At` (`docs/launch.md`,
the gfx1250 launch path); `initWaveAt`, `launchSeeds` and `runLaunch` are gfx950's.

**The gfx1250 step** (`Isa.cdna5`, `RjIsa/Machine/Cdna5/Isa.lean`):

* Decode with the gfx1250 features (`Decode.Cdna5.decodeWindow`), the table `Exec.Table.forms5`,
  and the ALU and control issue `Step.Cdna5.issueWords`, which is `Step.Cdna5.issue` on the
  decoded instruction: the trap entry and `s_code_end` after their counter wait, the indirect PC
  check, the setreg / `S_SET_VGPR_MSB` latch, and the ALU exception offered to the declining
  handler at the issue boundary (P149, as gfx950's machine path does). The before-execute hook
  (`reachesExecute`) is not reached by an `s_trap` that enters a handler or an `s_code_end` until
  every counter has drained; no gfx1250 class is VSKIP-affected.
* Memory classes (those with issue metadata, `Mem.Cdna5.Gen.Meta.classMeta`, as on gfx950, and the
  tensor DMA classes) issue through `Mem.Cdna5.Issue` taken apart by step
  (`RjIsa/Machine/Cdna5/Mem.lean`): `memIssue` is the first `step()`, which keeps an `unavailable`
  request on its pipeline (`Pend.pipe`: `Mem.Cdna5.Pipe.Inflight` with its tokens and issue PC), and
  `retryStep` re-initiates it at each later `step()` (`tick_pipelines`). An instruction that hands a
  tensor DMA request over (`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`) issues through
  `Mem.Cdna5.TensorIssue` instead (`tensorIssue`, chosen by `memIssueAll` as the O1 boundary
  chooses): the transfer runs at issue, and an `unavailable` one stays in the tensor DMA pipeline
  (`Pend.tensor`, `CuStateOf.tensorQ`, ticked after the global pipeline,
  `compute_unit.cpp:1682-1697`) with TENSORcnt held and the wave in VM_RETRY; `retryStep` resumes it
  from the element it stopped at and releases TENSORcnt on completion. The request comes from the
  wave's state: a VFLAT body (`memFormAt`) reads the scratch lane size from it, and an async store
  from the LDS (`GLOBAL_STORE_ASYNC_FROM_LDS_*`, classes 1607-1610) gets its payload from the CU's
  LDS at issue (`Pipe.ldsSourceData`). The memory classes are exactly the classes with a memory body
  in `Exec.Table.forms5` (372, checked). The VINT DS lane operations (`ds_swizzle_b32`,
  `ds_*permute*_b32`) and the SCTRL memory encodings hand over no request and issue as ALU classes.
  A multicast load in a cluster of several workgroups and a tensor transfer `Tensor.Desc.modeled`
  rejects (gather, iterate, LDS padding, atomic barrier, rank > 2) are gaps.
* Wave32 lane masks and the VGPR-MSB banks are wave state (`WaveConfig`, MODE[19:12]), so a bank
  selected by one instruction is the bank of the next.
* A pending memory trap (P167: `pendingMemoryTrap`, left by a memory violation at the cdna5 issue
  boundary, `RjIsa/Mem/Cdna5/Issue.lean`) is delivered before the next fetch
  (`Machine.Cdna5.preIssue`, `compute_unit.cpp:3163-3195`): with a handler (TBA set, not in the
  handler) or an unmaskable trap the wave first waits for every counter; then the trap is no
  longer pending and with a handler the wave enters it (trap id 0, the instruction's PC); an
  unmaskable trap without one is offered to the aperture-violation handler and, unclaimed by a
  queue, to the execution-failure handler, both decline and the dispatch is cancelled
  (`Obs.apertureViolations`, `executionFailures`); a maskable one without a handler is dropped.
* Static ISA diagnostics (P153, `compute_unit.cpp:2050-2083`, checked at issue,
  `compute_unit.h:1688`): `MISALIGNED_SCALAR_DATA` (`S_MOV_B64` and the 15 `S_LOAD_*` /
  `S_BUFFER_LOAD_*` classes, `sop1.cpp:73-75`, `smem.cpp`) is the shared step `Step.Cdna5.staticUb`,
  reported before the body's events by `Step.Cdna5.issue` and, for the SMEM loads, by the memory
  boundary (`Mem.Cdna5.Issue.bodyEvents`, `issueWithEvents`). The machine's memory step leaves the
  class body's events out, as on gfx950 (`Mem.Issue.issue`). The other gfx1250 flags stay with the
  family bodies that report them: `INVALID_IU_MODIFIERS` (VFP's `V_DOT4_I32_IU8`, WMMA IU8),
  `INVALID_VOPD_OPERANDS` (VOPD), `RESERVED_CVT_SCALE_SELECTOR` and `CHECK_CVT_SCALE_OVERLAP` (VFP);
  `INVALID_MFMA_BROADCAST` is gfx950-only. No class reports one twice: `staticUb_classes` bounds the
  shared step to its 16 classes, and `Verify/MachineCdna5.lean` checks that none of them is a VFP,
  WMMA or VOPD class.
* The counters gfx1250 adds are released from outside through `Inputs.releases` like gfx950's:
  ASYNCcnt, TENSORcnt and KMcnt (`WaitCounters.decrement`; KMcnt also releases LGKMcnt).
* No async instruction window: the machine is `step()` (`step_impl<false>`), and at the pin
  `async_mma_policy::supported` is false for every family (`async_mma_policy.h:25`), so no window
  is created; its drain is a no-op, and the setreg-latch clear and the static diagnostic of an
  async submit (`compute_unit.cpp:3562-3570`) are unreachable.
* CU inputs: `Inputs.cuValues n ident` gives the CU values a gfx1250 instruction issued at step
  `n` by the wave `ident` reads outside `CuView` (`Exec.Cdna5.CuInputs`: the engine's global time
  for `s_get_shader_cycles_u64`, the doorbell resolver's answer for `GET_DOORBELL`, the real-time
  timestamp for `GET_REALTIME`); `Machine.Cdna5.withCuInputs` puts them into those three forms.
  The default `none` is the table as it is, a CU without an engine or a doorbell resolver at model
  time 0 (the O1 and O2 recorders' CU: `S_GET_SHADER_CYCLES_U64` reads 0, `GET_DOORBELL` 0xbad).
* Cache operations: `global_inv` with a scope invalidates the vector L1, and at system scope (or
  device scope on a device with several L2s) flushes the L2 (`invalidate_for_scope` ->
  `flush_all`, `l2_cache.cpp:1723-1728`); `global_wbinv` flushes the vector L1; `s_dcache_inv`
  invalidates the scalar L1. The model keeps no cache contents and every access reads the same
  memory, so none of these changes a value; none touches the instruction cache (only
  `s_icache_inv` does, "Fetch and the instruction cache"). The bodies report the L1 invalidations
  as events, and the machine changes nothing for them.
* U107: the machine runs the family bodies O1 checks; the O1 and O2 gfx1250 recorders cap rj-arith
  at the baseline tier, so WMMA NaN payloads are the baseline tier's.
* U108: a jump to address 0 (`s_set_pc_i64` / `s_swap_pc_i64`) ends the wave like `s_endpgm`,
  the PC not advanced (`Step.Cdna5.indirect`; `Verify/MachineCdna5.lean`, `nullPcCode`).

**Lemmas** (`RjIsa/Verify/MachineCdna5Step.lean`): `Isa.step_issue` (on any ISA, the step of a slot
that can issue is its issue); for gfx1250, a wave with no pending memory trap at a fetched window of
a class that is not a memory class steps to the wave `Step.Cdna5.issue` returns on the decoded
instruction, with the inputs' clocks and the table with the inputs' CU values (`step_alu`, live, no
request kept, its trap entries counted), a gap of that issue is a gap of the step (`step_alu_gap`),
and with no CU values on `Exec.Table.forms5` it is `Step.Cdna5.issue` on the cdna5 table
(`step_alu_forms5`). `RjIsa/Verify/MachineCdna5Mem.lean`: `Mem.Cdna5.Issue.issue` (without its
gfx1250 observation fields) is the fetch, the machine's first memory step on the fetched window and
the retry of a kept request (`issue_eq`, from `issueRouted_eq` and `issueRequest_eq`), and a wave
that can issue at a memory class steps to that first step's result (`step_mem_done`,
`step_mem_retained`). `tensor_issue_eq`: `Mem.Cdna5.TensorIssue.issue` is the fetch, `tensorIssue`
and the resumption of a kept transfer; `boundary_eq`: the O1 issue boundary of a memory instruction
(`TensorIssue.issue` for a tensor DMA hand-over, else `Issue.issue`, as `issueVerdict` chooses) is
the fetch, `memIssueAll` and the retries (`memIssueAll_of_tensor`, `memIssueAll_of_not_tensor`).

**Checks** (`RjIsa/Verify/MachineCdna5.lean`, gfx1250 words from `llvm-mc -mcpu=gfx1250`): a counted
loop with a VGPR-MSB bank switch and the setreg latch; an ALU exception under the TRAP_CTRL enables
(P149); `s_trap` with and without a handler; a jump to 0 (U108); `s_code_end` without a handler; a
pending memory trap with a handler, unmaskable without one, maskable without one, and behind
outstanding counters; ASYNCcnt, TENSORcnt and KMcnt released from outside; `MISALIGNED_SCALAR_DATA`
once (`S_MOV_B64`, `S_LOAD_B64`, `S_BUFFER_LOAD_B32` SBASE, a tuple reaching VCC unchecked) and
`V_DOT4_I32_IU8`'s IU-modifier report once; two waves on one CU (`runCu`) and a dispatch over two
CUs (`runDispatch`); CU values reaching `s_get_shader_cycles_u64` and `s_sendmsg_rtn_b64`; an SMEM
load, the same load after an `unavailable` access (VM_RETRY, then the retry in the next step), an
LDS store and load, and a misaligned DS atomic whose pending memory trap is delivered at the next
issue (cancel without a handler, trap entry with one); a global load, store, async store from the
LDS and FLAT load; `tensor_load_to_lds` of a dense 2D tile (completed at issue, and resumed after an
`unavailable` access with TENSORcnt held), and a NULL descriptor. The P149 records (8 VFP, 1 VOPD)
pass the O1 issue boundary (`tools/o1_cdna5/o1.py family VFP`, `VOPD`).

**Gaps.** Everything listed for gfx950 (a gap ends `runCu` and `runDispatch` with an empty CU,
"Workgroups"), plus: the machine's memory step drops what `Mem.Cdna5.Issue`
returns besides the step (`Ext`: the routed accesses' DDS lane masks and forced L1 bypass), which
changes no state (decided); memory classes on `memIssue` stop at a gap when pending ALU-exception
causes meet the trap enables (as on gfx950); the workgroup, named and cluster barriers and a
multicast load in a cluster of several workgroups need the CU's barrier groups and the command
processor's cluster state, so on `Isa.cdna5` alone they are gaps and they run on `runDispatchB`
("Barriers and clusters, gfx1250" below); the CP's per-dispatch initialisation (user SGPRs,
work-item VGPRs, descriptor MODE, IN_TG, LDS window, `docs/state.md`, "Deferred") is
`initWaveGfx1250At` (`docs/launch.md`, the gfx1250 launch path).

## Barriers and clusters, gfx1250 (p8-cluster)

`RjIsa/Machine/Cdna5/{Cluster,Barrier,BarrierCu,ClusterMem,ClusterDispatch}.lean` add to the
gfx1250 machine the state that is not the wave's:

* **CU barrier groups** (`CuBarriers`, rocjitsu `barrier_wgs_`, `active_wgs_`): per workgroup the
  two workgroup barriers (-1, -2: members, signals, generation), the named barriers (the
  descriptor's `min(4 · blocks, 16)`), the live wave count; `begin_workgroup` creates them,
  `release_wf` (a halted wave) and `abort_dispatch` remove members.
* **Cluster state** (`Clusters`, the command processor's): per workgroup of a clustered dispatch
  its placement (cluster key, peers in rank order, CU, LDS base), per cluster the barriers -3 and
  -4 counted in workgroups; `register_cluster_workgroup`, `mark_cluster_workgroup_complete`,
  `erase_cluster_workgroups`.
* **The CU step** (`BCu`, `stepCuB`): `Isa.cdna5.stepCu` with the barrier work in native order:
  the releases, `tick_pipelines`, `update_wf_states`, then the slot loop. Before a wave issues,
  its next instruction is found (`peek`); a barrier instruction (`opOf`: `S_BARRIER_SIGNAL`,
  `_ISFIRST`, `S_BARRIER_WAIT`, `S_BARRIER_INIT`, `_JOIN`, `_LEAVE`, `S_GET_BARRIER_STATE`,
  `S_WAKEUP_BARRIER`, `S_WAKEUP`) is performed on the CU (`commit`), and the class body takes
  the CU's answer in place of its `machineGap` (`withOut`, `RjIsa.Glue.Cdna5.ScalarBarrier`).
  The rounds it completes set the members' completion bits (`completeSlots`), a wake-up reaches
  the peers (`wakeSlots`), and at the end of the step every workgroup whose last wave halted
  completes for the command processor.
* **Multicast** (`cdna5B`, `ClusterMem`): the bundle whose memory issue on CU `k` issues a
  `CLUSTER_LOAD_ASYNC_TO_LDS_*` (1614-1617) in a cluster of several workgroups on the cluster
  state, and every other instruction with `Isa.cdna5.memIssue` (`memIssueAll`, the tensor DMA
  included). The request is routed and initiated as a global one, then resolves its targets
  (`ldsTargets`, `cluster_lds_targets`) and is submitted to the CU's engine,
  `ImmediateClusterLdsMulticastEngine` (the default of every CU). That engine writes the issuing
  workgroup's own LDS when the mask is 0 or selects its rank, and nothing else: a peer's LDS
  receives only its own loads (`Txn.deliver`). The access completes at issue, so ASYNCcnt is
  released with the delivery. A rejected transaction fails the instruction with
  `UnsupportedOperandValue`.
* **DS barrier arrive** (`DS_ATOMIC_ASYNC_BARRIER_ARRIVE_B64` 1333 on ASYNCcnt,
  `DS_ATOMIC_BARRIER_ARRIVE_RTN_B64` 1354): memory classes on the CU's LDS through `memIssue`
  (`Atomic.barrierArrive`).
* **The dispatch** (`runDispatchB`): every workgroup is dispatched first (`WgPlan`: CU, dispatch,
  workgroup, waves, named barriers, LDS base, cluster base and peers), then the seeds run as in
  `Isa.runDispatch`. A cluster round completed on one CU reaches another CU's waves before that
  CU next steps (`BDState.inbox`), which is what native serial mode observes. A cancelled
  dispatch is aborted on every CU and erased from the cluster state.

**Evidence.** Native whole-device witnesses (`tools/barrier5/gen.py`, recorder `oracle/barrier5`,
`configs/gfx1250_mi455x.json`, AQL or clustered dispatch packets) replayed by `isatest_barrier5`
(`scripts/ci_barrier5.sh`): 25 cases, 79 waves on up to 4 CUs. Every wave's end, execution
error and end state, and the observed memory, are compared. Every BARRIER class (68, 69, 70, 71,
72, 74, 149, 150, 1333, 1354) executes in a passing case. The gfx1250 O3 runner
(`RjIsaTest/O3/Cdna5.lean`, `plans5`) runs on `runDispatchB`: 122 of 122 recordings pass.

**Gaps.** A multicast access that is `unavailable` (it would be kept and retried as an ordinary
LDS-destination load). A wave that halts or is cancelled in `tick_pipelines` is released after
the pass, not during it. `Isa.barrierPass` (the single-instruction barrier of gfx950) leaves
every gfx1250 wave alone. A peer placement missing from the cluster state is skipped where
rocjitsu asserts.

## O2 region oracle, cdna5

The gfx1250 counterpart of the O2 region oracle above (p8-o2; `oracle/region/rec/cdna5/README.md`):
recorder `oracle/region/rec/cdna5`, corpus `tools/region/gen_cdna5_regions.py`, generator
`tools/region/gen.py --arch cdna5` (`tools/region/gen_cdna5.py`).

**Recorder** (built by `oracle/region/build_rec_cdna5.sh` against `$RJB` into `$O2REC5_BUILD`,
required; the shared `~/rjisa-builds/o2rec-cdna5` is refused unless `O2REC_ALLOW_SHARED=1`,
P171). It shares no sources with the gfx950 recorder and is
modelled on the gfx1250 O1 memory recorder: one wave32 wave on a fresh Cdna5/GFX1250 CU (one slot,
128-SGPR block, 1,024 VGPRs, 64 KiB LDS, FUNCTIONAL, memory-wait diagnostics off, rj-arith capped
at the baseline tier) with the gfx950 recorder's address space, handlers and run loop.

**Record format.** The gfx950 region record, with:

* `"arch":"cdna5"` after `"v":1`; `cfg` is `{sgprs 106, vgprs 1024, accum 0}`; VGPRs are 32 lanes
  for v0..v1023 (four 256-register VGPR-MSB banks; `diff.v` names the physical register,
  256 x bank + encoded register);
* the frame adds `trap_ctrl`, `excp_flag_user_extra`, `xnack_state_priv`, `xnack_mask`,
  `sched_mode`; misc adds `setreg_msb_hazard` (the latch; a case may arm it at entry); the wait
  arrays are the ten counters vmcnt (LOADcnt), lgkmcnt, expcnt, vscnt (STOREcnt), dscnt, kmcnt,
  tensorcnt, asynccnt, samplecnt, bvhcnt;
* every step record adds `hazard` (the latch) and `mode` (MODE; the banks are MODE[19:12]);
* `env` is always empty: no gfx1250 instruction reads a clock through the wave
  (`S_GET_SHADER_CYCLES_U64` reads the engine's global time, 0 on a standalone CU; the machine's
  `Inputs.cuValues` default);
* a case with `cluster {rank, size, deliver}` runs with `ClusterOperations` and the deferring
  multicast engine of the O1 memory recorder; before each step listed in `deliver` the held
  transactions are delivered and completed. The record carries `cluster` and
  `multicast {targets_calls, submits, deliveries, held_at_end}`.

**Corpus.** 48 regions, 84 cases, 6 seeds: 504 records (halted 420, cancelled 60, budget 12,
idle 12), manifest `inventory/isa/cdna5/o2_manifest.json`, records in `oracle/region/records/cdna5`
(git-ignored). Fixtures: the first seed, 84 records (halted 70, cancelled 10, budget 2, idle 2) in
`inventory/isa/cdna5/o2_fixtures`. Every cdna5 family is executed by at least one region
(`inventory/isa/cdna5/o2_witnesses.json`, `families`).

| Area | Regions |
|---|---|
| ALU, lanes | `alu_straight`, `wave32_lanes`, `vopd`, `wmma`, `mode_ops`, `setreg_mode_bank0` |
| branches, loops | `branch_scc`, `branch_vcc_exec`, `pc_ops` (call/return, null-PC end), `loop_count`, `nested_loop`, `loop_mem`, `kernel_saxpy` |
| VGPR banks, setreg | `vgpr_bank`, `setreg_banks`, `setreg_hazard`, `setreg_hazard_entry` |
| memory | `global_rw`, `global_atomic`, `flat_rw`, `flat_global`, `lds`, `smem`, `scratch`, `buffer` |
| async, deferred | `async_lds` (ASYNCcnt), `cluster_deferred` (multicast), `tensor` (TENSORcnt) |
| faults, retries | `mem_fault`, `store_fault`, `smem_fault`, `atomic_fault`, `fetch_fault`, `vm_retry`, `smem_retry`, `store_retry` |
| waits | `waits` (LOADcnt, KMcnt, ASYNCcnt released from outside; never), `endpgm_drain` |
| traps, errors | `trap`, `trap_loop`, `alu_exception`, `exec_error`, `decode_failure` |
| other | `msgs_clock`, `cache_ops`, `sctrl_misc`, `sleep_halt`, `barrier` |

**Native witnesses** (`gen.py --arch cdna5 witnesses`): VGPR banking (`vgpr_bank`: 174 bank-1..3
register writes over 12 records; `setreg_banks`, `mode_ops/banks`), the setreg latch
(`setreg_hazard`: set on 24 steps, 6 dropped `S_SET_VGPR_MSB`; `setreg_hazard_entry`: 6 dropped),
deferred multicast (`cluster_deferred`: 18 submits, 12 delivered, 6 held at the end).

**Cross-check policy** (`gen.py --arch cdna5 crosscheck [--fixtures]`,
`inventory/isa/cdna5/o2_crosscheck{,_fixtures}.json`). Each record's pre-state becomes an
`rj_region_run` case (gfx1250, v0..v255, touched pages and LDS preset, `RJ_FORCE_SCALAR=1` for
the baseline tier); a compared record must agree on every register, the frame and the final
memory and LDS bytes. A region or case naming an `xcheck` reason (a feature the executor does not
model: banks, trap entry, VM, LDS-DMA, external releases, sleep/halt, apertures, PC writes,
non-Compatibility semantics, undecodable words) is not compared; its executor status is listed.
Full corpus: 252 compared, 252 agree, 0 mismatches, 252 not compared; fixtures: 42 / 42 / 0 / 42.

**cdna4 unchanged.** `tools/region/gen.py` routes `--arch` (default cdna4); `gen_cdna4.py` is the
former `gen.py` byte for byte (the committed cdna4 manifests' `generator`), and
`gen.py same-cdna4 [--fixtures]` re-records every cdna4 shard against the committed sha256.

**Scripts.** `scripts/ci_o2_cdna5.sh` (cdna4 identity and re-record, cdna5 fixture check,
re-record and cross-check); `scripts/o2_full_cdna5.sh [--fixtures] [--assemble]` (build, record,
check, cross-check, witnesses; about 25 s on nod). The Lean replay of these records on
`Isa.cdna5` (p8-o2, `isatest_o2 --arch cdna5`): 504 records, 486 pass / 18 pending (cluster
multicast) / 0 fail; fixtures 81 pass / 3 pending / 0 fail.
