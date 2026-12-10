# O2 region oracle, cdna5 (gfx1250)

The gfx1250 counterpart of the gfx950 O2 region oracle (docs/machine.md, "O2 region oracle"):
recorder `oracle/region/rec/cdna5`, corpus `tools/region/gen_cdna5_regions.py`, generator
`tools/region/gen.py --arch cdna5` (`tools/region/gen_cdna5.py`).

**Recorder** (built by `oracle/region/build_rec_cdna5.sh` against `$RJB` into `$O2REC5_BUILD`,
which must be set; the shared `~/rjisa-builds/o2rec-cdna5`, the generator's default, is refused
unless `O2REC_ALLOW_SHARED=1`, the integrator's setting). Self-contained (shares no sources with the gfx950 recorder)
and modelled on the gfx1250 O1 memory recorder (`oracle/isarec/mem/cdna5/harness.cpp`): one wave32
wave on a fresh Cdna5/GFX1250 CU (one slot, 128-SGPR block, 1024 VGPRs, 64 KiB LDS, FUNCTIONAL,
memory-wait diagnostics off, rj-arith capped at the baseline tier), the gfx950 recorder's address
space, handlers and run loop. Differences in the record (otherwise the gfx950 region record):

- `"arch":"cdna5"` after `"v":1`; `cfg` is `{sgprs 106, vgprs 1024, accum 0}`; VGPRs are 32 lanes
  (256 hex digits) for v0..v1023 (four 256-register VGPR-MSB banks; `diff.v` names the physical
  register, 256 x bank + encoded register);
- frame adds `trap_ctrl`, `excp_flag_user_extra`, `xnack_state_priv`, `xnack_mask`, `sched_mode`;
  misc adds `setreg_msb_hazard` (the S_SETREG_IMM32_B32 latch that drops a following
  S_SET_VGPR_MSB; a case may arm it at entry); wait arrays are the ten counters vmcnt (LOADcnt),
  lgkmcnt, expcnt, vscnt (STOREcnt), dscnt, kmcnt, tensorcnt, asynccnt, samplecnt, bvhcnt;
- every step record adds `hazard` (the latch) and `mode` (MODE; the banks are MODE[19:12]);
- `env` is always empty: no gfx1250 instruction reads a clock through the wave
  (S_GET_SHADER_CYCLES_U64 reads the engine's global time, 0 on a standalone CU);
- a case with `cluster {rank, size, deliver}` runs with `ClusterOperations` and the deferring
  multicast engine of the O1 memory recorder; before each step listed in `deliver` the held
  transactions are delivered as the immediate engine writes them and completed. The record carries
  `cluster` and `multicast {targets_calls, submits, deliveries, held_at_end}`.

**Corpus.** 48 regions, 84 cases, 6 seeds: 504 records (halted 420, cancelled 60, budget 12,
idle 12), manifest `inventory/isa/cdna5/o2_manifest.json`, records in
`oracle/region/records/cdna5` (git-ignored). Fixtures: the first seed, 84 records (halted 70,
cancelled 10, budget 2, idle 2) in `inventory/isa/cdna5/o2_fixtures`.

| Area | Regions |
|---|---|
| ALU, lanes | `alu_straight` (exec upper half, zero, RTZ), `wave32_lanes` (readlane 21, writelane 27, permlane16/x16, DPP, upper/sparse EXEC), `vopd`, `wmma`, `mode_ops`, `setreg_mode_bank0` |
| branches, loops | `branch_scc`, `branch_vcc_exec`, `pc_ops` (call/return, null-PC end), `loop_count`, `nested_loop`, `loop_mem`, `kernel_saxpy` |
| VGPR banks, setreg | `vgpr_bank` (S_SET_VGPR_MSB to banks 1-3, a b128 tuple v[254:257] crossing bank 0 to 1, banks preset at entry), `setreg_banks` (MODE setreg: banks from source bits 19:12 whatever the field), `setreg_hazard` (back-to-back setregs, a dropped S_SET_VGPR_MSB), `setreg_hazard_entry` (latch armed at entry) |
| memory | `global_rw`, `global_atomic`, `flat_rw` (LDS aperture), `flat_global`, `lds`, `smem`, `scratch`, `buffer` |
| async, deferred | `async_lds` (global_load_async_to_lds + ASYNCcnt), `cluster_deferred` (multicast delivered at step 4, source rank not selected, never delivered, cluster of one), `tensor` (tensor_load_to_lds + TENSORcnt) |
| faults, retries | `mem_fault`, `store_fault`, `smem_fault`, `atomic_fault`, `fetch_fault`, `vm_retry`, `smem_retry`, `store_retry` |
| waits | `waits` (LOADcnt, KMcnt, ASYNCcnt released from outside; never), `endpgm_drain` |
| traps, errors | `trap` (rfe, end in handler, no handler, waits first), `trap_loop`, `alu_exception`, `exec_error`, `decode_failure` |
| other | `msgs_clock`, `cache_ops`, `sctrl_misc`, `sleep_halt`, `barrier` |

Every cdna5 family (`inventory/isa/cdna5/families.json`) is executed by at least one region
(`o2_witnesses.json`, `families`).

**Native witnesses** (`gen.py --arch cdna5 witnesses` -> `inventory/isa/cdna5/o2_witnesses.json`):
banking `vgpr_bank` (bank selectors 0x02, 0x05, 0x10, 0x55, 0x93, 0xc9; 174 bank-1..3 register
writes over 12 records), `setreg_banks`, `mode_ops/banks`; setreg latch `setreg_hazard` (latch set
on 24 steps, 6 dropped S_SET_VGPR_MSB) and `setreg_hazard_entry` (6 dropped); deferred
`cluster_deferred` (18 multicast submits, 12 delivered, 6 still held at the end).

**Cross-check against rj_region_run** (`gen.py --arch cdna5 crosscheck [--fixtures]`;
`inventory/isa/cdna5/o2_crosscheck{,_fixtures}.json`). Each record's pre-state becomes an
`rj_region_run` case (gfx1250, v0..v255, touched pages and LDS preset, `RJ_FORCE_SCALAR=1` for the
recorder's baseline rj-arith tier); a compared record must agree on every register, the frame and
the final memory and LDS bytes (`gen_cdna5.py` docstring). A region or case that names an `xcheck`
reason (a feature the executor does not model: banks, trap entry, VM, LDS-DMA, external
releases, sleep/halt, apertures, PC writes, non-Compatibility semantics, undecodable words) is not
compared; its executor status and an informational comparison are listed. Full corpus: 252
compared, 252 agree, 0 mismatches, 0 policy failures, 252 not compared; fixtures: 42 / 42 / 0 / 0 /
42.

**Lean replay** (`isatest_o2 --arch cdna5`, `RjIsaTest/O2/Cdna5{Record,Policy,Replay}.lean`;
`gen.py --arch cdna5 check-results`). Each record is bound to its manifest (`RjIsaTest/O2/Manifest.lean`:
target architecture, corpus identity, shards, results identity), parsed with exact key sets and
round-tripped through the cdna5 `WaveState` (configuration and arithmetic flags, pre/post sides,
full-state diff, execution error, memory setup, steps, releases, cluster, multicast), then run on
the gfx1250 machine (`Isa.cdna5`) from the pre-state with the case's memory, process id and
cluster placement. Every record key has one role in `Cdna5Policy.lean` (identity, input,
compared, unused with a reason); the comparison is exact: outcome, every step record with the
latch and MODE (`runExt`, proved equal to `Isa.run` without them), executed instructions, all
registers v0..v1023 and the wave fields, effects, access log, faults, memory-violation offers,
counts, touched pages and bytes, LDS bytes, no clock read, and an engine-less multicast section
(the machine has no cluster engine). A machine gap is a failure unless decided (`decidedGaps`,
none) or pending (`pendingOf`: a FLAT/GLOBAL/SCRATCH class whose memory body is p8-mem2's, a
tensor DMA class, p8-mem2/p8-cluster, the tensor DMA issue and multicast in a cluster of several
workgroups, p8-cluster); a pending run is compared up to the gap.
Full corpus: 348 pass, 0 decided gaps, 156 pending (150 steps before the gap agree), 0 fail;
fixtures: 58 / 0 / 26 (25 steps) / 0. Passing regions (32): `alu_exception`, `alu_straight`,
`barrier`, `branch_scc`, `branch_vcc_exec`, `buffer`, `cache_ops`, `decode_failure`,
`endpgm_drain`, `exec_error`, `fetch_fault`, `lds`, `loop_count`, `mode_ops`, `msgs_clock`,
`nested_loop`, `pc_ops`, `sctrl_misc`, `setreg_banks`, `setreg_hazard`, `setreg_hazard_entry`,
`setreg_mode_bank0`, `sleep_halt`, `smem`, `smem_fault`, `smem_retry`, `trap`, `trap_loop`,
`vopd`, `waits`, `wave32_lanes`, `wmma`. Pending (16 regions): GLOBAL bodies (132 records:
`async_lds`, `atomic_fault`, `cluster_deferred`, `global_atomic`, `global_rw`, `kernel_saxpy`,
`loop_mem`, `mem_fault`, `store_fault`, `store_retry`, `vgpr_bank`, `vm_retry`), FLAT (12:
`flat_global`, `flat_rw`), SCRATCH (6: `scratch`), tensor DMA (6: `tensor`).
`tools/region/gen_cdna5_probes.py` alters one fixture record per probe (35 probes: identity,
shape, round trip, steps, latch, MODE, executed, outcome, state, effects, counts, accesses, pages,
LDS, multicast, the run before a pending gap); the replay must fail exactly that record.

**cdna4 unchanged.** `tools/region/gen.py` routes `--arch` (default cdna4) and is in neither
identity; `tools/region/gen_cdna4.py` is the former `gen.py` byte for byte (sha256 d2b25076...,
the committed cdna4 manifests' `generator`). `gen.py same-cdna4 [--fixtures]` re-records every
cdna4 shard and requires the committed sha256.

**Scripts.** `scripts/ci_o2.sh`: the cdna4 and cdna5 fixture replays (`isatest_o2`,
`check-results`). `scripts/ci_o2_cdna5.sh`: cdna4 identity and byte-for-byte re-record (fixtures
and full corpus), cdna5 fixture check and byte-for-byte re-record, fixture cross-check, the probes,
the shared-build refusal; it needs private `O2REC_BUILD` and `O2REC5_BUILD` (or
`O2REC_ALLOW_SHARED=1`). `scripts/o2_full_cdna5.sh [--fixtures] [--assemble]`: build, record the
full corpus, check, cross-check, witnesses, replay (about 32 s on nod).
