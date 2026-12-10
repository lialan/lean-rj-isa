# Wave state (unit p1-state)

The Lean machine-state layer: what a wave is, how its registers are read and written, and how
`S_GETREG`/`S_SETREG` behave. gfx950 (`cdna4`) is the target; every type is indexed so gfx1250
(`cdna5`) fits without a reshape. All behaviour is ported from rocjitsu @ e74d2436 and every
ported definition cites its source.

| File | Contents |
| --- | --- |
| `RjIsa/Arch.lean` | `IsaFamily`, `Arch`, `WaveSize`, per-family limits and layout facts |
| `RjIsa/State/Config.lean` | `RegAllocation`, `WaveConfig`, `WaveConfig.Valid`, `ValidConfig`, `WaveConfig.validate` |
| `RjIsa/State/Types.lean` | `RunState`, `ExecError`, `WaitCounters`, `WaitTarget`, `ScratchState`, `LdsWindow`, `TrapState`, `SleepState`, `EndReason`, `BarrierState`, `ArchExtState`, `WaveIdent`, `CuView` |
| `RjIsa/State/Word.lean` | 64-bit pair helpers (`lo32`, `hi32`, `pack`, `setLo`, `setHi`, `maskedUpdate`), `vget`, `fieldMask32` |
| `RjIsa/State/Wave.lean` | `WaveState c`, `Cell`, `readCell`/`writeCell`, gfx942 alias cells, `dispatchRaw`, `WaveState.Valid` |
| `RjIsa/State/Access.lean` | accessors with upstream semantics, `WaveState.dispatch` (smart constructor) |
| `RjIsa/State/Cdna5.lean` | gfx1250: `WaveConfig.gfx1250Full`, `Arch.setregVgprMsbFixup`, VGPR-MSB banks (`vgprMsbForRole`), the setreg hazard latch, `WaveIdent.setClusterInfo` |
| `RjIsa/State/Hwreg.lean` | HWREG tables, decoding, computed registers, `readField`/`writeField`, `getreg`/`setreg` |
| `RjIsa/Env.lean` | `VmOutcome`, `Env` (clock, VM and schedule streams), `EnvCursor` |
| `RjIsa/Verify/State.lean` | read-after-write, frame, wave32 and validity lemmas |
| `RjIsa/Verify/StateHwreg.lean` | HWREG outcome lemmas |
| `RjIsa/Verify/StateSmoke.lean` | `#guard` checks evaluated at build time |

## Shape

```
WaveConfig  = arch, waveSize, numSgprs, numVgprs, accumOffset, semantics, hostFlags
WaveState c = pc exec vcc m0 status mode trapsts ttmp[16]
              sgpr : Vector (BitVec 32) c.sgprBlock               -- 112 (gfx950), 128 (gfx1250)
              vgpr : Vector (Vgpr c.vgprLanes) c.vgprBlock         -- 512 x 64 (gfx950), 1024 x 32 (gfx1250)
              vgprWriteMask scratch lds wait waitTarget run endReason sleep execError
              trap barrier ext ident
```

* **Physical register blocks.** `sgpr`/`vgpr` are the wave's whole blocks of the CU register files,
  indexed wave-relative. rocjitsu's storage accessors bounds-check against the block
  (`owns_sgpr_range`, `read_vgpr_storage_bounded`), gfx942 aliases VCC and FLAT_SCRATCH into it up
  to s107, and the operand layer applies the logical allocation separately
  (`WaveConfig.sgprRangeAddressable`, `WaveConfig.unifiedVgprRangeIsAllocated`). This deviates
  from plan §2.3 (`Vector _ numSgprs`, `Vgpr 64`): a `numSgprs`-sized SGPR vector cannot hold the
  gfx942 aliases or the rounded-up allocation, and the VGPR lane count is `Isa::WF_SIZE_MAX`
  (`compute_unit.h:2527`), 32 on gfx1250.
* **Total accessors.** A read outside the block or past the stored lanes returns 0, a write there
  is a no-op, as upstream.
* **Cells.** Every 32-bit storage word is a `Cell`; `readCell`/`writeCell` are the only storage
  primitives, so all frame lemmas follow from `readCell_writeCell_self` and
  `readCell_writeCell_ne`. On gfx942 `WaveConfig.vccCell` and `WaveConfig.flatScratchCell` map VCC
  and FLAT_SCRATCH to SGPR `alias_end - 2` / `alias_end - 6`; elsewhere to the wave-owned words.
* **CU configuration** is the per-family default (`sgprs_per_wf`, `vgpr_allocation_block_size`,
  `num_wf_slots`; `config_loader.cpp`). Synthetic CUs whose blocks end inside a gfx942 alias
  (`SgprPair::backed_words < 2`) are not modelled.
* **Diagnostics off.** The model is rocjitsu with memory-wait diagnostics disabled (the default):
  with them on, a detected hazard can fail an instruction (`compute_unit.cpp:3806-3812`).

## Validity

* `WaveConfig.Valid`: the target supports the wave width; `0 < numSgprs ≤ sgprBlock`;
  `0 < numVgprs ≤ vgprBlock`; `accumOffset` is 0 or a descriptor value `4..256` in steps of 4 on
  CDNA2-4. Decidable; `WaveConfig.validate` explains the first violation.
* `WaveState.Valid`: the stored VGPR write mask has no non-lane bits, every wait counter is within
  its maximum, the run state is reachable on the family (the RDNA-only states are excluded on
  CDNA1-4), the slot is a target slot, register blocks are block-aligned, and the generation is
  nonzero. Decidable.
* `WaveState.dispatch` takes a `ValidConfig`; `dispatch_valid` proves the result valid for a placed
  identity. Every writer preserves `Valid` (`Valid.writeSgpr` ... `Valid.setVgprWriteMask`,
  `Hwreg.writeField_valid`); `setRunState` needs the new state to be reachable.

EXEC and VCC upper words are deliberately unconstrained: in wave32 they are scalar scratch.

## Field mapping: `amdgpu::Wavefront`

Members in declaration order (`wavefront.h:1486-1693`), with their reset value
(`wavefront.h:1360-1471`) or dispatch value (`compute_unit.cpp:696-735`) where it matters.

| Upstream member | Lean | Notes |
| --- | --- | --- |
| `activity_tracked_` | omitted | CU activity accounting, no architectural effect |
| `cu_`, `cu_view_` | `CuView` (argument) | topology, trap handler addresses, multiwave flag |
| `wf_id_` | `ident.slot` | permanent slot |
| `dispatch_generation_` | `ident.generation` | not reset; `++` at dispatch, skipping 0 (`nextGeneration`) |
| `wg_id_`, `wg_coord_`, `dispatch_id_`, `queue_packet_id_`, `code_load_bias_`, `wave_in_group_` | `ident.*` | |
| `address_space_`, `vm_access_`, `execution_root_access_`, `execution_effect_possible_`, `execution_effect_marked_` | omitted | VM layer (Phase 3); access outcomes come from `Env.vm` |
| `process_id_`, `queue_id_` | `ident.processId`, `ident.queueId` | |
| `use_system_clock_` | `Env` | clocks are explicit streams |
| `drm_shader_addresses_`, `pm4_failure_`, `scratch_lease_` | omitted | host-frontend bookkeeping |
| `instruction_execution_error_` | `execError` | `None` is `Option.none` |
| `exec_written_words_` | omitted | per-instruction EXEC write log read only by memory-wait diagnostics and the race plugin |
| `instruction_execution_error_detail_`, `_mnemonic_` | omitted | diagnostic text |
| `lds_base_`, `lds_size_` | `lds` | |
| `lds_` | omitted | LDS bytes belong to the CU (machine state, later unit) |
| `cluster_rank_`, `cluster_size_` | `ident.clusterRank`, `ident.clusterSize` | |
| `wf_size_` | `WaveConfig.waveSize` | |
| `default_wf_size_`, `max_wf_size_`, `max_sgprs_`, `max_vgprs_`, `mode_has_gpr_idx_en_` | `IsaFamily.*` | per-target constants |
| `num_sgprs_`, `num_vgprs_`, `accum_vgpr_base_` | `WaveConfig.numSgprs`, `numVgprs`, `accumOffset` | |
| `sgpr_alloc_`, `vgpr_alloc_` | `ident.sgprBase`/`vgprBase` + `numSgprs`/`numVgprs` | feed GPR_ALLOC |
| `shared_vgprs_` | omitted | GFX10 wave64 shared VGPRs (RDNA1/2 only, never set on CDNA) |
| `exec_` | `exec` | raw pair |
| `vgpr_write_mask_` | `vgprWriteMask` | |
| `vcc_` (`SgprPair`) | `vcc`, or SGPR cells on gfx942 | `local`/`physical_base`/`backed_words` become `vccCell` |
| `m0_` | `m0` | |
| `ib_sts2_gfx11_` | `ext.ibSts2Gfx11` | includes the prefetch bits |
| `status_raw_` | `status` | not reset by `reset()`; set at dispatch |
| `mode_raw_` | `mode` | |
| `memory_wait_checks_enabled_` | omitted | diagnostics configuration (assumed off) |
| `vgpr_msb_mode_` | derived: `vgprMsbMode` | upstream keeps it equal to a function of MODE in both setters |
| `setreg_vgpr_msb_hazard_`, `wave_sched_mode_raw_`, `gfx12_excp_flag_user_extra_raw_`, `gfx12_trap_ctrl_raw_`, `gfx1250_xnack_state_priv_raw_`, `gfx1250_xnack_mask_raw_` | `ext.*` | 0/false on gfx950 |
| `scratch_base_` (`SgprPair`) | `scratch.flatScratch`, or SGPR cells on gfx942 | read through `flatScratch` |
| `scratch_lane_size_`, `scratch_scoreboard_id_`, `shader_engine_id_`, aperture fields, `flat_pointer32_`, `aperture_override_` | `scratch.*` | |
| `named_barrier_id_`, `barrier_complete_`, `barrier_complete_generation_`, `waiting_barrier_bit_` | `barrier.*` | `kNoBarrierWait` is `none` |
| `gws_wait_*` | `barrier.gws` | `kNoGwsWait` is `none` |
| `state_` | `run` | all ten `WfState` values |
| `memory_wait_shadow_`, `memory_wait_scoreboard_` | omitted | memory-wait diagnostics |
| `wait_counters_`, `wait_target_` | `wait`, `waitTarget` | |
| `ttmp_`, `trapsts_` | `ttmp`, `trapsts` | |
| `pending_alu_causes_`, `pending_memory_trap_` | `trap.*` | |
| `sleep_cycles_`, `sleep_wakeup_` | `sleep` | |
| `shader_exports_` | omitted | RDNA graphics export rows; no CDNA compute path produces them |
| `in_trap_handler_` ... `trap_id_` (trap, debugger, fatal exception, single step) | `trap.*` | `memory_rejection_` is `trap.memoryRejection` (`none` when `cause` is null) |
| `debug_wave_id_` | omitted | identifier assigned and read only by the simulated KFD |
| `trace_inst_count_` | omitted | trace counter |
| `plugin_states_`, `hot_hook_*`, `observing_lds_direct_read_` | omitted | plugin observation |
| `ready_cycle_`, `nop_ready_cycle_`, `last_prefetch_line_`, `prefetch_lines_`, `clause_*` | omitted | issue timing (Phase 4 scheduler) |
| `end_reason_` | `endReason` | |
| `lds_source_read_` | omitted | per-instruction diagnostic record |
| `pc` (`ThreadContext`) | `pc` | |

## Field mapping: `checkpoint.fbs` `WavefrontState`

`checkpoint.fbs:104-173`. Every field has a Lean home; nothing serialized is dropped except the
non-CDNA graphics/address-space fields listed.

| Field | Lean |
| --- | --- |
| `wf_id`, `wg_id`, `wg_coord`, `dispatch_id`, `process_id`, `queue_id`, `wave_in_group` | `ident.*` |
| `pc`, `exec`, `m0`, `status`, `mode`, `ttmps`, `sgprs`, `vgprs` | same-named fields (`sgprs`/`vgprs` = physical blocks) |
| `vcc` | `vccRaw` (wave-owned `vcc`, or SGPRs on gfx942) |
| `halted` | `isHalted` |
| `wave_sched_mode`, `setreg_vgpr_msb_hazard`, `ib_sts2_gfx11` | `ext.*` |
| `kernel_wave_size`, `vgpr_lane_count` | `WaveConfig.waveSize` (both are `wf_size_`; storage keeps `vgprLanes` ≥ that) |
| `requested_sgprs`, `num_sgprs`, `num_vgprs`, `accum_vgpr_base` | `WaveConfig.numSgprs`, `numVgprs`, `accumOffset` |
| `flat_scratch` | `flatScratch` |
| `lds_window` | `lds` |
| `exceptions` (`trapsts`, `gfx12_user_extra`, `gfx12_trap_ctrl`) | `trapsts`, `ext.gfx12ExcpFlagUserExtra`, `ext.gfx12TrapCtrl` |
| `sleep_cycles`, `sleep_wakeup` | `sleep` |
| `barrier_complete_mask`, `waiting_barrier` | `barrier.complete[1]` (workgroup), `[2]` (trap), `barrier.waitingBit` |
| `graphics_wait` | `run = .exportWait`/`.paramWait` (not written on CDNA, `checkpoint.cpp:44-55`) |
| `gfx10_resources` (RDNA1/2) | `scratch`, `waitTarget`, `trapsts`, `lds`, `ident`, `numVgprs`, `trap.selfHalted`; `shared_vgpr_count` omitted (see `shared_vgprs_`) |
| `gfx10_scheduling` (RDNA1/2) | `sleep.cycles`, `run = .barrier`, `CuView.multiwaveWorkgroup`; ready/clause/prefetch timing omitted; `system_clock` is `Env` |
| `rdna2_process_id` | `ident.processId` |
| `rdna2_internal_address_space`, `uses_internal_address_space` | omitted (VM layer) |
| `shader_exports` | omitted (RDNA graphics) |

## Accessors

Wave-relative indices; `Access.lean` cites each upstream body.

* SGPR: `readSgpr`, `writeSgpr`, `readSgpr64`, `writeSgpr64` (both words or nothing).
* VGPR: `readVgprLane`, `readVgpr`, `writeVgpr r lanes v` (commits `lanes & vgpr_write_mask & lane_mask`),
  `writeVgprLane`, `setVgprLaneRaw` (VM storage write), `vgprCommitMask`.
* AccVGPR: `readAgprLane`, `readAgpr`, `writeAgpr`, `writeAgprLane` = VGPR `256 + n`; `WaveConfig.vgprBank`
  is the ACCUM_OFFSET split.
* EXEC: `execRaw` (`exec_raw`), `execMask` (`exec`), `setExec` (lane bits only), `writeExec`,
  `writeExecLo`, `writeExecHi`, `setExecRaw`.
* VCC: `vccRaw`, `vccMask`, `setVccRaw`, `setVcc` (wave32 keeps VCC_HI). FLAT_SCRATCH: `flatScratch`,
  `setFlatScratch`.
* STATUS: `statusRaw`, `setStatusRaw`, `readScc`/`writeScc` (bit 0), `statusHalt`/`setStatusHalt`.
* MODE: `modeRaw`, `setModeRaw`, `dx10Clamp`, `ieeeMode`, `gprIdxEn`, `fp16Ovfl`, `vskip`,
  `condStackPtr`/`setCondStackPtr`, `setFpRoundMode`, `setFpDenormMode`, `fpRoundModeF32` ...,
  `vgprMsbMode`/`setVgprMsbMode`, `aluExceptionTrapEnables`.
* GPR indexing: `gprIdxOffset`, `gprIdxMode`, `VgprMsbRole`, `gprIdxRoleEnabled`, `applyGprIdx`.
* Trap: `trapstsRaw`, `setTrapsts`, `latchMemoryViolation`, `readTtmp`/`setTtmp`,
  `shaderCanWriteTtmp`, `shaderCanAccessTtmp`, `setInTrapHandler`, `returnFromTrap`.
* Run: `setRunState`, `isHalted`, `debugStopped`, `debugPaused`, `reportExecError`,
  `clearExecError`, `vgprWriteMaskView`, `setVgprWriteMask`.

## HWREG

`Hwreg.table` ports `CDNA1_2_HWREGS<false/true>` and `CDNA3_4_HWREGS` (`table_for_arch`); `readRaw` the computed
registers they reference (STATUS live bits, HW_ID SIMD/wave/CU/SE, GPR_ALLOC, LDS_ALLOC, IB_STS,
TBA/TMA, XCC_ID); `readField`/`writeField` the policy checks, the gfx950 TBA/TMA path, the
field-level refusals and the read-modify-write. A failed read yields `(result, 0)`, which
`S_GETREG_B32` writes; a failed write leaves the wave unchanged and `S_SETREG*` only logs. The
gfx1250 table (`GFX1250_HWREGS`) is ported too (section gfx1250 below). For RDNA1-4 every entry
point returns `none` (not modelled).

## Environment

`Env` holds four streams indexed by consumption count: shader cycles, real-time clock, VM access
outcomes (`VmOutcome`) and the scheduled slot. `Env.replay` replays recordings over a
fallback; `EnvCursor` counts consumption. Nothing in the state layer reads the environment yet;
the executor will.

## Lemmas

`Verify/State.lean`: word identities; `readCell_writeCell_self`/`_ne`, out-of-bounds read 0 and
write no-op; RAW and frame for SGPR (32/64-bit), VGPR (general RAW, other register, masked lane,
wave32 lanes ≥ 32), single-lane and raw VGPR writes, AccVGPR/VGPR separation; EXEC (lane bits,
non-lane bits kept, wave32 EXEC_HI kept, wave64 full write, EXEC_LO/HI writes, EXEC_HI write
leaves wave32 active lanes); VCC (raw round trip, lane mask, wave32 VCC_HI kept, non-lane bits,
gfx942 = SGPR pair `alias_end - 2`, wave-owned elsewhere); FLAT_SCRATCH (same, plus
VCC/FLAT_SCRATCH independence); M0, PC; STATUS (SCC round trip, other bits kept, HALT); MODE (raw,
FP_ROUND/FP_DENORM field and frame, CSP, VGPR_MSB round trip and frame); TRAPSTS, MEM_VIOL latch;
TTMP (RAW, frame, ≥ 16); trap entry/exit (handler flag, PRIV, EXEC restore, TTMP write
permission); run state, errors, write mask; `Valid` preservation for every writer; dispatch
validity, EXEC, zeroed registers.

`Verify/StateHwreg.lean`: `none` exactly for unported tables; failed read value 0; failed write
leaves the wave unchanged (`writeField_cases`); writes never touch register files, EXEC, VCC, M0,
PC, TTMPs or scratch; validity preserved; unknown, read-only and privileged outcomes; operand
decoding bounds and mask; MODE `S_SETREG` then `S_GETREG` returns the written field on
gfx942/gfx950; read-only list and STATUS privilege on gfx942/gfx950.

## gfx1250 (cdna5)

The gfx1250 wave uses the same `WaveState` shape; `RjIsa/State/Cdna5.lean` and the gfx1250
cases of `Hwreg.lean` add what differs. Sources are rocjitsu @ e74d2436 (paths under
`lib/rocjitsu/src/rocjitsu/`).

| Topic | Model | Upstream |
| --- | --- | --- |
| Configuration | `WaveConfig.gfx1250Full`: `.gfx1250`, wave32 only, 106 SGPRs in the 128-word `sgprs_per_wf` block, 1,024 VGPRs (`vgprBlock` 1,024 x 32 lanes), no AccVGPRs, `accumOffset` 0; `gfx1250Full_valid` | `isa/arch/amdgpu/cdna5/isa.h:74-79`, `config/config_loader.cpp:253-265` |
| EXEC, VCC | 64-bit pairs as on gfx950; `laneMask` = `0xFFFFFFFF`, so `execMask`/`vccMask` see the low word, `setExec`/`setVcc` keep the high word (wave32 scalar scratch) | `vm/amdgpu/wavefront.h` `lane_mask()`, `exec()`, `set_vcc` |
| VGPRs | 32 lanes per register (`vgprLanes` = `WF_SIZE_MAX` 32); lanes 32-63 do not exist (read 0, write dropped) | `compute_unit.h:2527` |
| VGPR-MSB banks | MODE[19:12] holds the selectors in MODE layout; `vgprMsbMode` is the `S_SET_VGPR_MSB` byte (src0 1:0, src1 3:2, src2 5:4, dst 7:6); `vgprMsbForRole` the two-bit bank of a role (0 for `None`); physical VGPR = selector + 256 x bank | `vm/amdgpu/wavefront.h:223-238`, `:293-301` |
| `S_SET_VGPR_MSB` | `setVgprMsbMode` writes MODE[19:12] in MODE layout | `wavefront.h:233-238`, `cdna5/sopp_exec.cpp:41-43` |
| MODE fixup | `Arch.setregVgprMsbFixup` (gfx1250 only, not gfx1251): an `S_SETREG*` to MODE recomputes MODE[19:12] from the unshifted source (`modeVgprMsbFixup`); `hwreg(MODE,0,4)` with 0x9003 gives dst 1 / src0 2, `hwreg(MODE,12,8)` with 0x9 gives 0 | `cdna5/target_descriptor.h:16-28`, `vm/amdgpu/hwreg.cpp:1071-1141` |
| setreg hazard | `ext.setregVgprMsbHazard`: armed by an `S_SETREG_IMM32_B32` MODE write with the fixup (`writeField` kind `setregImm32`), consumed by every instruction at `execute_instruction_locked` (`consumeSetregVgprMsbHazard`); armed, an `S_SET_VGPR_MSB` is dropped (`Step.Cdna5.executeLocked`) | `hwreg.cpp:1126-1136`, `wavefront.h:240-257`, `compute_unit.h:1683-1687` |
| Hazard clears | dispatch/reset (`dispatchRaw`: `false`), trap entry and `s_code_end` (`compute_unit.cpp:3668-3680`), async submit (`:3562-3570`): the last two are not in the skeleton | `wavefront.h:1399` |
| HWREG table | `gfx1250Table` (`GFX1250_HWREGS`): MODE, STATUS (GFX12 layout, read-only), STATE_PRIV, IB_STS/IB_STS2 (gfx1250 layouts), EXCP_FLAG_PRIV/USER, TRAP_CTRL, HW_ID1 (WGP_ID only), SCHED_MODE, XNACK_STATE_PRIV/MASK; others `unsupported` | `hwreg.cpp:396-424` |
| STATUS / STATE_PRIV | `gfx12StatusRaw` (external bits, PRIV, live bits); SCC is STATE_PRIV[9]; a STATE_PRIV write updates STATUS, sleep wakeup and the workgroup barrier bit | `hwreg.cpp:486-497`, `:590-612`, `:887-912` |
| TRAP_CTRL | `ext.gfx12TrapCtrl`, privileged; `aluExceptionTrapEnables` = TRAP_CTRL[6:0] on gfx12 layouts (MODE[18:12] on legacy) | `alu_exceptions.h:13-27`, `wavefront.cpp:193-195` |
| EXCP_FLAG_* | PRIV maps to/from TRAPSTS (`excpFlagPrivFromTrapsts`), USER keeps `ext.gfx12ExcpFlagUserExtra` | `hwreg.cpp:914-947` |
| IB_STS2 | KMCNT, in-cluster flag (cluster size > 1), ASYNCCNT, TENSORCNT (saturated at 3) | `hwreg.cpp:162-168` |
| Cluster ids | `ident.clusterRank`, `ident.clusterSize`; `WaveIdent.setClusterInfo` stores a size of 0 as 1 | `wavefront.h:526-536`, `command_processor.cpp:2913` |
| VSKIP | MODE.VSKIP exists but no cdna5 class is VSKIP-affected (only cdna1-4 `encodings.cpp` set the flag), so it skips nothing | `isa/instruction.h:79-80`, `cdna4/encodings.cpp:417` |
| VALU discard | `discards_valu_result` is false on cdna5 | `vm/amdgpu/wavefront.cpp:197-213` |

Lemmas (`Verify/StateHwreg.lean`): `writeField_hwFrame` (an HWREG write leaves the register
files, EXEC, VCC, M0, PC, TTMPs, scratch, identity and the CU view unchanged, gfx1250 included),
`writeField_valid`, `writeField_state_of_ne_success`; `writeField_cases` (failure leaves the
wave unchanged) on every family but cdna5, where a MODE write may arm the latch. Checks
(`Verify/StateSmoke.lean`): the MODE fixup and hazard arming, STATUS read-only, SCC at
STATE_PRIV[9], TRAP_CTRL privilege and trap enables, EXCP_FLAG_USER/PRIV, IB_STS2 cluster bits,
WGP_ID.

## Deferred

* HWREG tables of RDNA1-4 (`RDNA*_HWREGS`): not needed; `none` marks the gap.
* gfx1250 HWREG entries backed by `unsupported` upstream (GPR_ALLOC, LDS_ALLOC, HW_ID2, scratch
  base, perf snapshots) read as rocjitsu does (an unsupported result).
* The CP's per-dispatch initialisation (user SGPRs, work-item VGPRs, descriptor MODE, IN_TG, LDS
  window): `RjIsa/Launch/Dispatch.lean` `initWaveGfx1250At` (gfx1250), `initWave` (cdna4);
  docs/launch.md "gfx1250".
* LDS bytes, VM state and caches: machine state of later units.
* Instruction-level operand resolution (scalar selectors, rounded-allocation and register-class
  checks): the operand layer uses `sgprRangeAddressable` and `unifiedVgprRangeIsAllocated`.
