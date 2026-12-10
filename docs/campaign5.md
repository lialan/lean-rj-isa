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
| `v_add_nc_u64` with `src_flat_scratch_base_hi` (231) as a 64-bit source: native reports "64-bit scalar source crosses a register region", Lean does not | semantics `flat_scratch_vector_hi_test`, 1 call | shadow log record (class 756, words `040028d5 e7040202`); class 756 fixture | Fixed. The cdna5 VINT 64-bit shapes lacked cdna4's source diagnostics (`RjIsa/Glue/Cdna5/VintSpec.lean:328, 344-351`). `Glue.Cdna5.vin64Ub` reports a crossing scalar pair once per 64-bit source (scalar_operand_resolve.h:221-226), and `withSourceUb` adds it to the cmp, fcmp, binary64, shift64, shiftAdd64, mad64, mad64nc, pairMove and qsad shapes. `ffi5_contract_test --replay` on the record: Lean 1 report, native 1. |
| The same gap in the FP64 sources of the cdna5 VFP bodies (P158) | review of `Glue/Cdna5/Vfp*.lean` after the VINT finding | `v_add_f64 v[4:5], vcc_hi, v[2:3]` (class 725) fixture | Fixed. `VfpFloat` (conversions from FP64, unary, binary, word, ternary, `v_fmac_f64`, literal FMA) and the FP64 `VfpConv.division` add `vin64Ub` for their 64-bit sources. |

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
