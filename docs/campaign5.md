# Campaign 5: rocjitsu's gfx1250 suites in the native, shadow and lean backends

Phase 8 unit p8-ffi5 runs rocjitsu's gfx1250 programs with the Lean backend serving the cdna5
classes (docs/ffi.md, "Level B, gfx1250 (wire version 5)"), as the Phase 5 campaign did for
gfx950 (docs/campaign.md). Each suite runs in `shadow`, `native` and `lean` mode against a
patched rocjitsu build. `RJ_EXECUTION_BACKEND_CDNA5` switches only the cdna5 decoders; every
other decoder of the process stays native. The campaign counts what the adapter did with every
callback and checks the "done when" items.

| Piece | Where |
|---|---|
| full run (contract test, build, every suite, summary) | `scripts/run_ffi_rocjitsu5.sh` |
| suites, runs, verdicts, summary, v6 | `tools/ffi/campaign5.py` |
| class kinds (body, cuinput, setreg, full, mem, noform) | `tools/ffi/cdna5_kinds.lean` |
| unserved paths: decided and open | `tools/ffi/campaign5_approved.json` |
| results | `inventory/isa/cdna5/campaign5.json` |
| per-class shadow counters | `inventory/isa/cdna5/v6_shadow.json` (schema of the cdna4 file) |
| run outputs | `~/rjisa-builds/p8-ffi5-campaign/<suite>/<mode>/<unit>/` on nod |

## Running

```
scripts/run_ffi_rocjitsu5.sh                                   # everything
RJISA_FFI_SKIP_BUILD=1 RJISA_CAMPAIGN5_SUITES=fuzz scripts/run_ffi_rocjitsu5.sh
```

For each suite the steps are:
1. `campaign5.py prepare` writes `units.json`.
2. `run --mode shadow` runs every unit.
3. `run --mode native` and `run --mode lean` run the units whose shadow run made a cdna5
   callback.
4. `verdicts` compares each unit with native.

Then `v6` and `summary --gate` run. The gate's exit status is 0 only when every "done when" item
holds. Runs use at most 6 jobs. `run --only UNIT` reruns single units and merges them into the
mode's `runs.json`.

Every run has its own directory. It holds:
- the program's `log`;
- `result.json`: argv, exit status, seconds, time-out and environment;
- in shadow and lean mode, the adapter report (`report.json`, from
  `RJISA_FFI_REPORT_CDNA5`) and the shadow log (`shadow.log`, the first 16 mismatch records,
  from `RJISA_SHADOW_LOG_CDNA5`).

The runner removes inherited `RJ_EXECUTION_BACKEND*`, `RJ_LEAN_*`, `RJISA_*` and
`RJ_FORCE_SCALAR` and sets them per mode.

## CPU tier and NaN policy

Every run sets `RJ_FORCE_SCALAR=1`, the baseline arithmetic tier, as the cdna4 campaign does.
Fuzz inputs have the CPU selector of byte 1 (bits 7:6) rewritten to 1 (`RJ_CPU_BASELINE`). The
adapter sends `arithmetic_flags()` in every request, so Lean and native use the same flags.

This answers the gfx1250 tier note: `v_wmma_f32_16x16x32_f16` gives different NaN payloads at the
native tier than at the baseline tier. The O2 recorder pins the baseline tier, and so does this
campaign.

Shadow mode uses cdna4's comparison policy:
- Every word is compared exactly.
- A native word inside a Lean NaN allowance (`Allow.wire`, the reply's data form) is an allowed
  difference. It is counted in `shadow_allowed` and `shadow_allowed_words`.
- A clock read after the request's sample is a clock allowance.
- A difference in undefined-behaviour reports is a mismatch.

## Suites

| Suite | Selection | Output check |
|---|---|---|
| `gtest` | every gtest case of `rocjitsu_tests` defined in `$RJ/tests/cdna5_*_test.cpp` and `gfx1251_*_test.cpp` (11 files, 618 cases) | the gtest verdict; lean and shadow equal to native |
| `simd` | every gtest case defined in `$RJ/tests/simd_correctness/*.cpp` (461 cases), except `SimdCoverage.DISABLED_InstructionTimings` (an opt-in host-timing benchmark with no assertion; its cases run in `DecodedTargetPathsMatchScalar`) | the gtest verdict; equal to native |
| `fuzz` | `rj_execution_fuzz --emit-seeds --target gfx1250` corpora of the base seeds 0, 1000, ..., 15000 (128 inputs each, 2,048 inputs), each replayed with `--input --target gfx1250` | exit 0; the replay summary (executed, halted, rounds, budget, inputs, semantics, CPU) equal to native |
| `semantics` | the 36 programs of rocjitsu-test-corpus `corpus/semantics/gfx1250` (`SEMANTIC_TESTS`), built for gfx1250 with the TheRock ROCm SDK 7.13 hipcc, each run by the rocjitsu CLI with `$RJ/configs/gfx1250_mi455x.json` | the program's own oracle (exit 0); its `CORPUS_RESULT` lines equal to native |

A unit is a cdna5 unit when its shadow run makes a cdna5 callback; only those units count. Not
in the binary: one gfx1251 case (`DeviceKernelFixturesUnavailable`) and nine cdna4 MFMA cases of
`mfma_simd_exact_test.cpp`, which are compiled out.

**The semantics suite and ROCm.** The system ROCm 7.2.3 cannot run gfx1250 programs: its ROCr
has no gfx1250 agent (`libhsa-runtime64.so` has no `gfx1250` string), so a HIP program under the
CLI enumerates 0 GPU agents and fails `hipMalloc`. Its hipcc also cannot build the two
`cluster_load` programs (no `hipLaunchAttributeValue::clusterDim`).

The suite therefore uses the TheRock SDK of `~/venv-torch7` (`rocm-sdk-devel 7.13.0a20260511`,
`RJISA_CAMPAIGN5_ROCM`) for both steps:
- `build-semantics` compiles with its hipcc;
- each run sets `LD_LIBRARY_PATH` to its lib directory.

With the SDK, all 36 programs build and run.

## Results

`scripts/run_ffi_rocjitsu5.sh` at d3c8485 (main 76ce914 with p8-mem2's VGLOBAL, VFLAT, VSCRATCH
and VIMAGE forms; rocjitsu e74d2436; `RJ_FORCE_SCALAR=1`; 6 jobs). The results are in
`inventory/isa/cdna5/campaign5.json`.

| Suite | cdna5 units | Calls | Shadow compared | Mismatches | Fallbacks by reason | Lean share |
|---|---|---|---|---|---|---|
| `gtest` | 191 of 618 | 3,370 | 2,956 | 0 | model_gap 9, not_covered 405 | 87.72% |
| `simd` | 143 of 461 | 39,883 | 39,883 | 0 | none | 100.00% |
| `fuzz` | 1,888 of 2,048 | 24,291 | 24,088 | 0 | model_gap 13, not_covered 190 | 99.16% |
| `semantics` | 36 of 36 | 164,359 | 164,223 | 0 | not_covered 136 | 99.92% |
| total | | 231,903 | 231,150 | 0 | model_gap 22, not_covered 731 | 99.68% |

- Every unit passes in all three modes, except the five semantics programs that fail natively
  ("Native failures"), and every lean and shadow run agrees with native.
- No shadow word needed a NaN or clock allowance; no undefined-behaviour report differed.
- Served replies carried 14,019 events (gtest 409, fuzz 2,999, semantics 10,611), and 380 served
  replies carried a NaN allowance (simd 4, fuzz 376).
- Shadow and lean mode have the same unserved paths.

The gtest share is the lowest, because the cdna5 gtests target exactly the classes that stay
native. Its 414 unserved calls (12.28%) are:

| Calls | Classes |
|---|---|
| 160 | tensor DMA (W8) |
| 143 | S_GETREG_B32 (W1) |
| 72 | named barriers (W4) |
| 19 | cluster multicast (W9) |
| 8 | the gfx1251 V_PK_*_F64/U64 (W13) |
| 7 | async stores from LDS (W10) |
| 2 | S_SENDMSG_RTN* (W6) |
| 1 each | S_SETREG_B32 (W2), S_SETREG_IMM32_B32 to a non-MODE HWREG (W3), class 7 (W7) |

## Unserved paths

Every call Lean does not serve, per class, from `unserved_paths` (lean mode; shadow mode has
the same paths). Every path is decided in `tools/ffi/campaign5_approved.json`, whose `why`
cites the native code.

| Class | Kind | Reason | Calls per suite | Calls | Why |
|---|---|---|---|---|---|
| `SGetregB32Sopk` | full | not_covered | gtest 143, fuzz 8, semantics 44 | 195 | W1 |
| `SSetregB32Sopk` | full | not_covered | gtest 1, fuzz 4 | 5 | W2 |
| `SSetregImm32B32Sopk` | setreg | model_gap | gtest 1 | 1 | W3 |
| `SBarrierWaitSopp` | full | not_covered | gtest 25, fuzz 1, semantics 27 | 53 | W4 |
| `SBarrierSignalSop1` | full | not_covered | gtest 11, fuzz 7, semantics 25 | 43 | W4 |
| `SBarrierJoinSop1` | full | not_covered | gtest 9, fuzz 13 | 22 | W4 |
| `SBarrierSignalIsfirstSop1` | full | not_covered | gtest 11, fuzz 8, semantics 2 | 21 | W4 |
| `SGetBarrierStateSop1` | full | not_covered | gtest 12, fuzz 3, semantics 5 | 20 | W4 |
| `SBarrierInitSop1` | full | not_covered | gtest 3, fuzz 7 | 10 | W4 |
| `SBarrierLeaveSopp` | full | not_covered | fuzz 2 | 2 | W4 |
| `SWakeupBarrierSop1` | full | not_covered | gtest 1 | 1 | W4 |
| `SSleepSopp` | full | not_covered | fuzz 10 | 10 | W5 |
| `SSleepVarSop1` | full | not_covered | fuzz 3 | 3 | W5 |
| `SSendmsgRtnB64Sop1` | full | not_covered | gtest 1, fuzz 8 | 9 | W6 |
| `SSendmsgRtnB32Sop1` | full | not_covered | gtest 1, fuzz 7 | 8 | W6 |
| `SGetShaderCyclesU64Sop1` | cuinput | not_covered | gtest 1, fuzz 4 | 5 | W7 |
| `TensorLoadToLdsVimage` | mem | not_covered | gtest 96, fuzz 9, semantics 3 | 108 | W8 |
| `TensorStoreFromLdsVimage` | mem | not_covered | gtest 64, fuzz 6 | 70 | W8 |
| `ClusterLoadAsyncToLdsB32Vglobal` | mem | not_covered | gtest 13, fuzz 10, semantics 4 | 27 | W9 |
| `ClusterLoadAsyncToLdsB64Vglobal` | mem | not_covered | gtest 1, fuzz 12, semantics 4 | 17 | W9 |
| `ClusterLoadB32Vglobal` | mem | not_covered | gtest 1, fuzz 9, semantics 6 | 16 | W9 |
| `ClusterLoadB64Vglobal` | mem | not_covered | gtest 1, fuzz 10, semantics 4 | 15 | W9 |
| `ClusterLoadB128Vglobal` | mem | not_covered | gtest 1, fuzz 9, semantics 4 | 14 | W9 |
| `ClusterLoadAsyncToLdsB128Vglobal` | mem | not_covered | gtest 1, fuzz 7, semantics 4 | 12 | W9 |
| `ClusterLoadAsyncToLdsB8Vglobal` | mem | not_covered | gtest 1, fuzz 2, semantics 4 | 7 | W9 |
| `GlobalStoreAsyncFromLdsB128Vglobal` | mem | not_covered | gtest 2, fuzz 12 | 14 | W10 |
| `GlobalStoreAsyncFromLdsB32Vglobal` | mem | not_covered | gtest 5, fuzz 7 | 12 | W10 |
| `GlobalStoreAsyncFromLdsB8Vglobal` | mem | not_covered | fuzz 8 | 8 | W10 |
| `GlobalStoreAsyncFromLdsB64Vglobal` | mem | not_covered | fuzz 4 | 4 | W10 |
| `VTanhBf16Vop1`, `VTanhBf16Vop3`, `VTanhF16Vop3` | body | model_gap | fuzz 2 each | 6 | W11 |
| `VTanhF32Vop1`, `VTanhF32Vop3` | body | model_gap | fuzz 1 each | 2 | W11 |
| `VExpF16Vop1` | body | model_gap | fuzz 3 | 3 | W12 |
| `VExpF16Vop3`, `VExpF32Vop3` | body | model_gap | fuzz 1 each | 2 | W12 |
| the eight gfx1251 `VPk*F64Vop3p` / `VPk*U64Vop3p` classes | body | model_gap | gtest 1 each | 8 | W13 |

The unserved full-state kernels (W1, W2, W4-W6) make up 402 calls and the native memory classes
(W8-W10) 324.

- **W1**, S_GETREG_B32: `read_hwreg_field` reads HWREG state that the request does not carry
  for most HWREGs: STATE_PRIV with the barrier and sleep flags, IB_STS/IB_STS2, TRAP_CTRL, the
  XNACK and scheduling words, HW_ID1 (sopk_exec.cpp:102-111, hwreg.cpp:974-1059).
- **W2**, S_SETREG_B32: the HWREG write of an SGPR source on the full state
  (sopk_exec.cpp:113-121). Only S_SETREG_IMM32_B32 to MODE is served.
- **W3**, S_SETREG_IMM32_B32 to an HWREG other than MODE: its state (TRAP_CTRL, STATE_PRIV, the
  exception, XNACK and scheduling words) is not in the request (hwreg.cpp:757-951, 1071-1141).
- **W4**, named barriers: the body reads and changes the barrier state that the workgroup's
  waves share (`Wavefront::barrier_*`, `ComputeUnit::wake_sleeping_workgroup`), outside one
  wave's request (sop1_exec.cpp:1232-1281, sopp_exec.cpp:89-93, execute_shared.h:264-330).
- **W5**, S_SLEEP*: `Wavefront::issue_sleep_with_credit` reads and changes the wave's sleep
  credit, which the request does not carry; the wire's `sleep_cycles` event has no credit
  (sopp_exec.cpp:30-35, execute_shared.h:725-730).
- **W6**, S_SENDMSG_RTN*: the returned value comes from the CU (`ComputeUnit::return_message`:
  the doorbell, realtime and the other message returns) (execute_shared.h:604-634).
- **W7**, class 7: the body writes the engine's global time (sop1_exec.cpp:132-136); the Lean
  form reads `CuInputs`, which the SCTRL table fixes at its defaults (Triage).
- **W8**, tensor DMA, native by design: the tensor data mover copies a tile between memory and
  LDS asynchronously, outside the per-instruction request (vimage_exec.cpp:22, :32).
- **W9**, cluster multicast, native by design: one load is delivered to the waves of several
  workgroups of a cluster (vglobal_exec.cpp:2111-2258).
- **W10**, async stores from LDS: the native request's store data holds the LDS source bytes
  (vglobal_exec.cpp:2025-2035), which the request does not carry (Triage, P174).
- **W11**, V_TANH: declared lean-rj-arith gap G1 (P148): native calls glibc `tanhf`
  (tanh_gfx1250.cpp:25, bf16_gfx1250.cpp:44).
- **W12**, loose V_EXP/V_LOG: declared lean-rj-arith gap G3 (P148): native calls glibc
  `exp2f`/`log2f` (unary_impl.h:71-87); the fuzz harness picks loose semantics for some inputs.
- **W13**, gfx1251 V_PK_*_F64/U64: not modeled by the VFP unit (`VfpConv.lean:285-303`); gfx1250
  cannot record them, so there are no O1 records. Only the gfx1251 gtests reach them.

All upstream lines are at e74d2436.

## Done when

`campaign5.py summary --gate` checks the brief's items, and all hold:

| Item | Result |
|---|---|
| shadow mismatches are 0 | 0 of 231,150 compared |
| Lean serves at least 99% of the callbacks | 231,150 of 231,903 (99.68%) |
| every unserved path is classified | 0 unclassified; every path decided (Unserved paths) |
| every run is clean and agrees with native | 0 unclean runs; 2,258 units agree in shadow and lean mode |
| `inventory/isa/cdna5/v6_shadow.json` | 2,787 reports, 1,464 classes |
| cdna4 unchanged | see below |

## cdna4 unchanged

The cdna4 path keeps wire version 4 byte for byte. The adapter only moved `LeanBackendAccess`
into a header, and the version 4 codec only gained defaulted parameters (bounds, the version that
`check_event` checks). Checks at d3c8485, on CPUs 14-19:

| Check | Command | Result |
|---|---|---|
| FFI CI | `scripts/ci_ffi.sh` | PASSED: the generated tables match their generators, and every contract-test section passes, on the production and the test library and with each stub injection (the last section: 177 checks, 0 failed) |
| cdna5 FFI CI | `scripts/ci_ffi5.sh` | PASSED: both generators reproduce the cdna4 tables byte for byte (`--check`, also with `--arch cdna5`); 1,864 checks, 0 failed, among them "a version 4 request is served and a version 5 request is rejected" on the cdna4 entry |
| Phase 5 fixtures | `scripts/ci_campaign.sh` (`RJISA_CAMPAIGN_CI=require`, on a private `scripts/campaign_build.sh` build) | `campaign.json` invariants hold; the 81 rj_isa_diff fixtures match ce654d8c9e; the subset (simd 8 cases, fuzz base 0, isadiff, hip 2 tests) passes with 7,696 shadow comparisons, no mismatch and no new unserved path |
| latency | `tools/perf/perf.py profile` + `bench` (CPU 31), the `.ffi_crossing_gather_scatter_ns` target | 1,411.7 ns per served call (gather 209.7 + reply 942.0 + bare 260) against 1,440.5 ns in `inventory/isa/cdna4/perf.json`: -2.00%, inside the 5% bound. This run was on a quiet nod (load 6, CPU 31 idle). Two runs during the integration load were slower: +2.60% at load about 47, and +13.74% at about 16. Both the gather and the reply part were slower in them, although no cdna4 code changed. |

## Triage

Each difference the campaign found has a fixture or a record, and a fix or a decided gap. The
fixtures are in `ffi/test/ffi5_contract_test.cpp` (`test_campaign_fixtures`, run by
`scripts/ci_ffi5.sh`).

| Finding | Where it showed | Fixture | Resolution |
|---|---|---|---|
| A VOPD pair with a src0 bank conflict: Lean reported "invalid VOPD operand combination", native did not | fuzz base 12000, seed 16, `v_dual_max_num_f32 v0, v184, v199 :: v_dual_min_num_f32 v1, v188, v21` | VOPD fixture | Fixed. rocjitsu reports the static ISA diagnostics in `check_static_isa_diagnostics` before the class callback (compute_unit.cpp:2050-2083 @ e74d2436). The cdna5 bodies report them themselves, since the cdna5 step does not: `Vopd.pair`, `Wmma.staticUbP`, `VfpConv.staticUbP`. The adapter answers only the callback, so `RjIsaFfi.Cdna5.callbackBody` drops those events (`staticReasons`). |
| `s_get_shader_cycles_u64`: Lean 0, native 0x12 | gtest `SGetShaderCyclesU64ReadsSimulationTime` | class 7 fixture (not covered) | Decided, not served. The native body reads the engine's global time, which the request does not carry. The Lean form reads `CuInputs`, which the SCTRL table fixes at its defaults (`cuInputClasses`). |
| `v_movrel*`, `v_swaprel_b32` and `s_movrel*`: a batch miss on the M0-relative register | gtest and simd cases | `v_movrels_b32` with M0 = 5 | Fixed. The adapter gathers the M0-relative registers with rocjitsu's own helpers (`gather_relative`). |
| `v_swmmac_bf16f32_16x16x64_bf16`: a batch miss on v68 | simd `SwmmacK64SimdExact` | SWMMAC fixture | Fixed. The body reads the eight tied accumulator registers, but rocjitsu's destination operand names four. The adapter adds the other four (`gather_tied`). |
| `v_wmma_f32_16x16x128_fp8_fp8` (160 calls): a model gap, "no data form" for the NaN allowance | fuzz | WMMA O1 records | Fixed in `RjIsa/Glue/Cdna5/Wmma.lean` (`publish` sets `Allow.wire`). `o1.py family WMMA` gives 4,107 records with 0 failures, and its 400 evidence rows are unchanged. |
| `v_wmma_f32_16x16x128_f4` (160 calls): a model gap, "has 16 words and 16 elements" | fuzz | `#guard` on `narrowNanSet` | Fixed. A NaN allowance group wider than the wire's 8 words or 64 elements is narrowed to the 32-bit block of its own word (`narrowNanSet`); that block is the word the allowance's cell holds. |
| `v_add_nc_u64` with `src_flat_scratch_base_hi` (231) as a 64-bit source: native reports "64-bit scalar source crosses a register region", Lean does not | semantics `flat_scratch_vector_hi_test`, 1 call | shadow log record (class 756, words `040028d5 e7040202`); class 756 fixture | Fixed. The cdna5 VINT 64-bit shapes lacked cdna4's source diagnostics (`RjIsa/Glue/Cdna5/VintSpec.lean:328, 344-351`). `Glue.Cdna5.vin64Ub` reports a crossing scalar pair once per 64-bit source (scalar_operand_resolve.h:221-226), and `withSourceUb` adds it to the cmp, fcmp, binary64, shift64, shiftAdd64, mad64, mad64nc, pairMove, qsad and (after the p8-corpus finding below) packedPerm shapes. `ffi5_contract_test --replay` on the record: Lean 1 report, native 1. |
| The same gap in `v_perm_pk16_b{4,6,8}_u4`: native reports the crossing 64-bit scalar source, Lean did not | p8-corpus `src_special64_cross` records: 15 of 1,145 failed, the 5 controls each of classes 817, 820 and 821 (the 64-bit source is src2, src1 and src0) | classes 817, 820 and 821 with SRC_FLAT_SCRATCH_BASE_HI | Fixed. `execute_packed_permutation` reads A (8-bit selectors), B (6- and 8-bit) and C as `VectorInput64` on `EXEC & vgpr_write_mask` (rj_arith_lane_exec.h:451-479). `VintSpec.packedPerm64` lists those sources and `withSourceUb` wraps the packedPerm shape; the V1 frame (`runShape_frame5`) goes through `withSourceUb_writes`. All 1,145 records now pass with exact NaN; `o1.py family VINT`: 119,599 records, 0 failures, the 9,782 evidence rows unchanged. |
| The same gap in the FP64 sources of the cdna5 VFP bodies (P158) | review of `Glue/Cdna5/Vfp*.lean` after the VINT finding | `v_add_f64 v[4:5], vcc_hi, v[2:3]` (class 725) fixture | Fixed. `VfpFloat` (conversions from FP64, unary, binary, word, ternary, `v_fmac_f64`, literal FMA) and the FP64 `VfpConv.division` add `vin64Ub` for their 64-bit sources. |
| `global_store_async_from_lds_b{8,32,64,128}`: native `store_data` holds the LDS bytes (0xabcdef0112345678), Lean 0 | 4 gtest shadow mismatches and 4 lean-mode gtest failures (`Gfx1250ExecutionTest.GlobalStoreAsyncFromLds*`, `cdna5_cluster_test.cpp`), once p8-mem2's VGLOBAL forms were served | class 1608 fixture (not covered, with tensor DMA and cluster multicast) | Decided, not served (`nativeMemClasses`, P174). The native callback copies each lane's LDS source bytes into the request's store data (vglobal_exec.cpp:2025-2035 @ e74d2436). The request carries no LDS contents, and the Lean body leaves a zero payload that its issue boundary fills (`Mem.Cdna5.Flat.Spec.form`). |

## Native failures

Five semantics programs fail their own oracle natively at the pin. They fail the same way in
lean and shadow mode, and their `CORPUS_RESULT` lines equal native's. `campaign5_approved.json`
lists them under `native_failures`. Such a unit is clean when every mode fails alike and agrees
with native; any other failing unit is in `unclean_runs`.

| Program | Native result at e74d2436 |
|---|---|
| `flat_scratch_scalar_hi_test`, `flat_scratch_scalar_lo_test` | "mismatch at 0: got 28, expected 31" |
| `flat_scratch_vector_hi_test`, `flat_scratch_vector_lo_test` | "mismatch at 0: got 2, expected 7" |
| `permute_pk16_test` | variant 1 (full EXEC): "mismatch at 0: got 2309737967, expected 19088743" (`v_perm_pk16_*` gives 0x89abcdef where the oracle expects 0x01234567) |
