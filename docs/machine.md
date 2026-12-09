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

## State

The state is split the way a compute unit holds it, so that a workgroup is a list of wave slots
over one shared CU (see "Workgroups"):

* `Slot c`: one resident wave. Its `WaveState`; the memory request its pipeline kept after an
  `unavailable` attempt (`Retained`: the pending request with its progress, its wait-counter
  tokens and the issue PC; `MemoryPipeline`'s entry for the wave); whether its dispatch was
  cancelled; and `Obs`, what the CU offered to its handlers for this wave (executed PCs,
  trap entries, sendmsg, ALU-exception offers, memory-violation offers, execution failures,
  clock reads).
* `Cu`: what the CU owns and every resident wave shares. The memory system `Mem.MemSys` (the
  address space `Vm` with its layout, backing, injected outcomes and logs, and the LDS), the
  instruction cache's tags (`ICache`), the cycle counter (`cycle_counter_`), the clock-stream
  cursor (`EnvCursor`) and the number of `step()` calls.
* `Inputs`: what comes from outside the CU. The clock streams (`Env`), wait-counter completions
  of operations the machine does not own (`Wavefront::release_wait_counter`, applied before a
  step) and the workgroup barrier (whether a wave in `BARRIER` is released at a step; the CU
  machine computes it, "Workgroups").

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
stepped). `run table inp n st` takes at most `n` steps and stops on a status that is not `live`,
on a gap, or when the step returns false (`has_runnable_wfs`: no runnable wave, e.g. paused by
`s_sethalt`); it keeps one `StepRec` (return value, run state, PC, counters, sleep) per step.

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
`$O2REC_BUILD`, default `~/rjisa-builds/o2rec`). One record = one run of a region on a fresh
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
  could not be stepped. `Mem.Issue` gaps likewise (a completion not modeled, an execution error
  on retry).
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
