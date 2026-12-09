# Lean backend performance harness (plan §5, Phase 6)

`tools/perf/perf.py` measures the Lean execution backend against native rocjitsu on gfx950 and
writes `inventory/isa/cdna4/perf.json` and its rendering `reports/perf.md`. `tools/isa_status.py`
reads `perf.json` for the Lean/native column of `reports/isa/status.md`. `scripts/perf_run.sh`
runs the whole measurement on nod; `scripts/ci_perf.sh` only checks that `reports/perf.md` is the
rendering of `perf.json`.

## Steps

| Step | Command | Output (under `--out DIR`) |
|---|---|---|
| profile | `perf.py profile --out DIR` | per fixture: a native-only and a lean-mode adapter profile and report (`profile/<fixture>/`), request captures (`capture/<fixture>.bin`), run digests (`profile/runs.json`) |
| e2e | `perf.py e2e --out DIR --reps N` | `e2e.json`: wall time per run, native and lean mode, alternating order, after one warm-up run of each |
| bench | `perf.py bench --out DIR` | `bench_replay.json` (`rjisa_bench replay`), `bench_ffi.json` (`ffi_replay`), `bench_vadd.json` (`rjisa_bench vadd`) |
| report | `perf.py report --out DIR` | `inventory/isa/cdna4/perf.json`, `reports/perf.md` |
| check | `perf.py check` | exit 1 when `reports/perf.md` is not the rendering of `perf.json` |

Environment: `RJ`, `RJB` as in `docs/units.md`; `RJISA_FFI_BUILD` is the rocjitsu build with
`ffi/patches` and this checkout's adapter (default `~/rjisa-builds/ffi-p6-perf`, built by
`ffi/build_rocjitsu.sh ROCM_CHECKOUT BUILD_DIR rocjitsu_tests`); the Lean library is the worktree's
`lake build RjIsaFfi:shared` output; `RJISA_PERF_CPU` (default 6) is the CPU every timed process
is pinned to with `taskset`.

## Fixtures

The gfx950 kernel fixtures are the eligible `$RJ/tests/kernels` launches of `rocjitsu_tests`
(`vector_add`, `matmul_tiled`, `matmul_mfma`, `scratch_spill_probe`; one engine thread each) and
the project's own launches: the baseline harness on `matmul_tiled` (n = 12, 4 waves), the pilot
ALU kernel (`oracle/pilot`) and the FFI memory pair (`ffi/test/mem_pair.s`). Every run's output
has a digest: the gtest verdict, the memory pair's pages, or the harness's final memory image
with the completion signal's timestamps masked. Native and lean runs of a fixture must agree.

## Method

- **Dynamic profile.** The adapter (`ffi/rocjitsu/lean_backend_cdna4.cpp`) counts calls per
  class and times them with `steady_clock`. A native-only run (`RJISA_FFI_NATIVE_ONLY=1`: lean
  mode, every call native) gives the dynamic count and native time per class; the median cost of
  a pair of clock reads is subtracted per call. A lean-mode run times each served call in three
  parts: gather (building the request), call (the C ABI call into Lean, including the request
  and reply copies), reply (parse, check and apply). Fallback calls (classes Lean does not serve
  yet, model gaps, guards) run natively and are counted per class.
- **Ratio.** Lean/native per class is the mean lean-mode callback time of its served calls over
  its mean native callback time. The top-100 list ranks classes by dynamic count over all
  fixtures; when fewer than 100 classes execute, all are listed.
- **Replay.** The native-only run captures the first `--capture-max` requests of every covered
  class (`RJISA_FFI_CAPTURE`). `rjisa_bench replay` runs each record through
  `RjIsaFfi.Cdna4.exec` and through its four stages (parse, decode check, execute, encode);
  `ffi_replay` calls `rjisa_ffi_exec_cdna4` through `ffi/runtime` on the same records. Each
  record is timed `--reps` times one call at a time; a class reports the median over its records
  of the per-record median. The timed Lean expressions depend on the repetition through an opaque
  call (`RjIsaBench.pick`), so the compiler cannot share them with the warm-up or hoist them out
  of the loop. The replies' FNV-1a digests are recorded per class.
- **FFI crossing.** The marshalling cost per served call is the in-situ gather and reply times
  (weighted by dynamic count) plus the bare C ABI round trip (`ffi_replay`: a 1-byte request
  rejected before any Lean decoding, median of 2001 calls). Per class, `crossing_ns` (the C ABI
  replay minus the Lean replay) is also recorded; it is a difference of two separately measured
  medians, so it only means something for the cheap classes.
- **Cold forms.** A form with fewer than 100 dynamic calls has its native mean dominated by
  first-call cost; its ratio is reported but not meaningful.
- **Microbenchmark.** `rjisa_bench vadd` calls `rj_arith_v_add_f32_w64` (the mirror, on a
  complete frame, as the glue calls it) and its typed kernel on 64 active lanes of normal binary32
  inputs, in strict, Compatibility and loose semantics.
- **End to end.** Wall time from process start to exit with profiling and capture off, one
  warm-up run per mode, then `--reps` repetitions alternating which mode runs first; medians and
  spreads are reported.

## Adapter profiling

The adapter reads these variables once:

| Variable | Effect |
|---|---|
| `RJISA_FFI_PROFILE=PATH` | write the per-class profile (`lean-rj-isa/adapter-profile/v1`) at exit |
| `RJISA_FFI_NATIVE_ONLY=1` | in lean mode, run every call natively (gathering and capturing covered requests first) |
| `RJISA_FFI_CAPTURE=PATH` | append the gathered requests of covered classes to `PATH` |
| `RJISA_FFI_CAPTURE_MAX=N` | at most `N` captured requests per class (default 32) |

Without them the adapter does no extra work besides one flag test per call.

## Capture format

A capture file is a sequence of records, all integers little-endian:

| Field | Bytes |
|---|---|
| magic `"RJPC"` (`0x43504a52`) | 4 |
| version (1) | 4 |
| class id | 4 |
| encoding word count `n` | 4 |
| literal | 8 |
| request size `s` | 4 |
| encoding words | `4 n` |
| request (`docs/ffi.md` Level B request) | `s` |

The request is in the wire version of the adapter that captured it (3 since the events wire);
a capture of another wire version is rejected at replay (`rjisa_bench replay` reports
`parse error: byte 6: request wire version 2, expected 3`), so recapture after a wire version
change.
