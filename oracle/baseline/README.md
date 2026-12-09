# Native gfx950 baseline

This directory holds the native control launch (plan §0 "First end-to-end check", Phase 0 item 6)
and the gfx950 launch manifest (Phase 4 item 5). Everything here was produced from rocm-systems
`e74d2436` (`$RJ`) and its Release build (`$RJB`) on nod.

| Path | What it is |
| --- | --- |
| `manifest.json` | frozen record of the baseline launch: pins, code object, kernel descriptor, launch inputs, arithmetic policy, host probe, toolchain, expected outcome, observation boundary and every digest the check compares (`checks`) |
| `gfx950/matmul_tiled/` | frozen artifacts: `code_object.gfx950.elf`, `memory_initial.bin`, `memory_final.bin`, `output_C.bin`, `waves_initial.json`, `waves_final.json`, `instructions.json` |
| `harness/native_launch.cpp` | the native launch driver, built against `$RJB` |
| `gfx950_launches.json` | every gfx950 fixture and every launch of one, eligible or not |

Scripts: `scripts/run_native_baseline.sh` (check or `--freeze`),
`tools/baseline/build_harness.py`, `tools/baseline/native_baseline.py`,
`tools/baseline/gen_launch_manifest.py`.

## Reproduce

```sh
export RJ=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu
export RJB=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436
scripts/run_native_baseline.sh            # rebuild the harness, run, compare; exit 1 on any difference
python3 -I tools/baseline/gen_launch_manifest.py --root . --check   # launch manifest is current
```

`run_native_baseline.sh --freeze` rewrites `manifest.json` and the artifacts. It refuses to freeze
when a hard expectation fails (output, guard words, signal, wave count, traps, CPU-flag
violations). `gen_launch_manifest.py --root .` (without `--check`) regenerates
`gfx950_launches.json`. Neither script writes to `$RJ` or `$RJB`. The harness is built in
`$RJISA_BASELINE_BUILD`, which defaults to `~/rjisa-builds/p0-baseline/harness`.

## The launch

The kernel is `matmul_tiled` from `$RJ/tests/kernels/matmul_tiled.hip`, built as
`$RJB/kernels/matmul_tiled.o` (`amdclang++ --offload-arch=gfx950 -O2`). It covers the three
classes the first check needs:

- VALU FP: `v_fmac_f32`, `v_mul_f32`, `v_rcp_iflag_f32` and `v_cvt_f32_u32`/`v_cvt_u32_f32`
- SALU: a `s_cmp_eq_u32` / `s_cbranch_scc0` loop, `s_mul_i32`, `s_and_saveexec_b64` and
  `s_cbranch_execz`
- memory: `s_load_*` for the kernarg, `global_load_dword` and `global_store_dword`

Upstream already launches it natively (`MatmulStressTest.TiledAllCUs`). The baseline uses a
smaller shape:

- N = 12 and grid 256 / workgroup 64, so there are 4 waves.
- Workgroups 0 and 1 are fully in bounds. Workgroup 2 has 16 lanes in bounds, so EXEC is
  partial. Workgroup 3 leaves through `s_cbranch_execz`.
- The run executes 584 dynamic instructions (32 mnemonics).

`harness/native_launch.cpp` drives the VM in process, in the same way as
`tests/vector_add_test.cpp`:

1. `config::load_config($RJ/configs/gfx950_mi350x.json)` and `SimulationEngine::create`. The
   engine, the dispatcher and the config loader each use one host thread.
2. CPU tier: `ComputeUnitCore::limit_arithmetic_cpu_level(RJ_CPU_BASELINE)` on all 288 CUs. This
   is the only entry point (see "Arithmetic policy").
3. `Executable($RJB/kernels/matmul_tiled.o)` → gfx950 code object, loaded at `0x10000`. The
   kernel object (descriptor) is at `0x10640`.
4. Memory and kernarg:
   - A is at `0x100000` and B is at `0x200000`. They hold `(i % 17) * 0.1f` and `(i % 13) * 0.1f`,
     the upstream inputs.
   - C is at `0x300000`. It is followed by 64 guard words, and all of it is filled with
     `0xa5a5a5a5`.
   - The kernarg is at `0x400000`: `{A, B, C, u32 N, 4 zero bytes}`.
   - The completion signal is at `0x500000` and starts at 1.
5. One AQL `KERNEL_DISPATCH` packet goes to XCD 0's queue (ring at `0xf0000000`). It uses
   system-scope acquire/release. The initial memory image is captured once the packet is in the
   ring.
6. `engine->run()`, then `soc->flush_all()`. The final memory image is captured after that.

`native_baseline.py` runs the harness three times for each check:

| Run | Flags | Purpose |
| --- | --- | --- |
| `baseline` | `--cpu-limit baseline --observers on` | the acceptance launch; produces every artifact |
| `baseline_unobserved` | `--cpu-limit baseline --observers off` | its final memory must equal the observed run's, so the observer does not perturb the launch |
| `detected` | `--cpu-limit detected --observers on` | separately labelled run at the host's detected tier (`0x70003` on nod); its output and wave live-outs must equal the baseline's |

## Captured

All of these are recorded in `manifest.json`; `checks` lists the compared values.

- **Identity:** the rocm-systems commit, and `rocjitsu_build_id`, the sha256 over every `$RJB`
  object and library linked into the harness (gtest/gmock excluded). Also the sha256 of the harness source and binary,
  the config, the kernel source and host object, and the extracted device ELF.
- **Launch state:**
  - the kernel descriptor bytes, decoded (rsrc1/2/3, kernarg size, entry offset, `accum_offset`)
  - the kernarg bytes and the full 64-byte AQL packet
  - grid and workgroup sizes, the queue, the signal and region addresses
  - `memory_initial.bin`, every resident page (format: per page, a u64 little-endian address and
    then 4096 bytes), with a digest for each page
  - `waves_initial.json`, each wave's registers when it is dispatched
- **Arithmetic policy:**
  - Effective CU flags `0x70000` on all 288 CUs: semantics mode 7 (compatibility), CPU level 0
    and `force_scalar` set.
  - A per-instruction check that every executed instruction saw CPU bits 0.
  - The host's detected flags (`0x3`).
- **Host probe:**
  - glibc 2.35 and `GLIBC_TUNABLES`
  - cpuid fma/fma4/avx2/avx512f
  - the glibc `fma`/`fmaf` probe from lean-rj-arith's `upstream.lock.json`, which matches the lock
  - MXCSR `0x1fa1`, the rounding mode, `rj_cpu_name`, and `RJ_FORCE_SCALAR` (unset)
- **Toolchain:**
  - the host compiler (g++-13.4), with the exact compile and link flags the harness used
  - amdclang++ (ROCm 7.2.3) and the fixture compile line
  - the rocjitsu version string
  - the relevant `$RJB` CMake cache entries
- **Outcome:**
  - `output_C.bin`; its sha256 is the output digest
  - `memory_final.bin`, with per-page digests and the list of changed pages
  - guard words intact, A and B unchanged
  - signal 1 → 0, and no CU still active
  - 4 waves dispatched and 4 halted, 0 cancelled, 0 traps, 0 instruction execution errors
- **Final observable state:**
  - `waves_final.json`, each wave's live-outs at the halt hook
  - `instructions.json`: per-PC encoding, mnemonic, disassembly and execution count
  - instruction counts per wave, and the halt order
- **References:**
  - The output equals a sequential `fmaf` reference, computed exactly in Python, bit for bit.
  - It also passes the upstream tolerance check (`matmul_test.cpp:339-351`).

## Observation boundary

- **Memory:** every resident page after `engine->run()` and `flush_all()`. The completion
  signal's `start_ts`/`end_ts` (signal + `0x20`, 16 bytes) are zeroed in the digests and in
  `memory_final.bin`.
  - The command processor writes them from the host steady clock, so they differ on every run
    (`hsa_clock.h:20-47`, `completion_tracker.cpp:511-555`).
  - The check verifies only that `start_ts <= end_ts`.
- **Wave live-outs:** captured in `onAmdgpuWavefrontHalted`, which `Wavefront::halt()` calls after
  `s_endpgm` and before the wave's resources are freed.
  - Keyed by (dispatch, workgroup, wave).
  - Fields: PC offset, EXEC, VCC, M0, STATUS, MODE, TRAPSTS, TTMP0-15, SGPRs below `num_sgprs`,
    and `num_vgprs` VGPRs for all 64 lanes in unified allocation order: entries below
    `accum_vgpr_base` are v0.., the entries from `accum_vgpr_base` are the AccVGPRs a0.. (rocjitsu
    VGPR 256 + n, `wavefront.h:181-187`).
- **Launch state:** the same fields, captured in `onAmdgpuWavefrontDispatched` after the dispatcher
  initializes the registers and before the first instruction.
- **Instructions:** `onAmdgpuBeforeExecuteInstruction` for every executed instruction.
- **Not observed:**
  - caches, CP internal state and timing
  - LDS and scratch, which this kernel does not allocate
- **Recorded but excluded from the semantic digests:** placement (CU, SE, slot), the halt order
  and the per-wave arithmetic flags. These are scheduler or harness artifacts.
  - Placement has its own digest, `placement_sha256`.
  - The flags are checked as `wave_arithmetic_flags`.
  - The halt order is recorded but not compared.

Only the C page (`0x300000`) is written by the waves. The other changed pages are command
processor effects:

- the signal page `0x500000`
- the ring `0xf0000000`
- the read/write-pointer page `0xf0010000`

## What later phases compare against

- **Standalone Lean machine (Level C, Phase 4).** Inputs:
  - `code_object.gfx950.elf` and the kernel descriptor
  - the kernarg, grid and workgroup sizes
  - `memory_initial.bin`, restricted to the pages the waves can read: code, kernarg, A, B, C

  It must match the native run in four places:
  - the launch state in `waves_initial.json`, before the first instruction
  - each wave's live-outs in `waves_final.json`
  - `output_C.bin` and the C page of `memory_final.bin`
  - the declared exit: all waves reach `s_endpgm`, with no trap

  The per-PC counts in `instructions.json` check that the machine took the same path. The command
  processor pages are outside Level C's scope.
- **Shadow mode (Level B, Phase 1f onward).** Both backends run inside rocjitsu at this tier,
  and each instruction is compared at the callback.
  - A shadow run of this launch must report zero mismatches and a nonzero comparison count for
    each executed form.
  - It must reproduce `output_C_sha256`, `final_waves_sha256` and the masked `memory_final_sha256`.
  - The same harness provides the native side for the Phase 1 pilot. Of the pilot forms, this
    kernel executes `v_mov_b32` and `v_add_u32`; `s_add_u32` and `v_add_f32` need a dedicated
    pilot fixture.

## Launch manifest (`gfx950_launches.json`)

`tools/baseline/gen_launch_manifest.py` produces the manifest. Its launch table is curated from
the tests that use the fixtures, and the script checks it against the pinned tree:

- **Anchors:** every launch, fixture rule and build gate cites a file and line. The text on that
  line must match.
- **Test registration:**
  - Every ctest name must be registered in `$RJB` (`ctest -N`) and must not be disabled, unless it
    is listed as disabled.
  - Host-GPU tests must be unregistered.
- **Fixtures:** each artifact is hashed and its device code object is extracted
  (`llvm-objcopy` + `clang-offload-bundler` for host objects). It must be gfx950, and the script
  lists its `.kd` kernels.
- **Completeness:**
  - Every gfx950 code object in `$RJB/kernels` must be listed.
  - The 31-entry `$RJ/tests/kernels` directory must match the recorded entries.
- **Baseline:** this baseline's frozen code object must equal the fixture build.

A launch is **eligible** when all of these hold:

- gfx950 code from the fixture executes on a simulated gfx950 agent (`native`, or `native-patched`
  after DBI)
- the launch is registered (or driven by this repo)
- its test binary exists

Every other launch is listed with its reason and counts in the denominator:

- `translated`: DBT to gfx942, so no gfx950 instruction executes
- `host-gpu`: needs a physical GPU, and nod has none

Uses that never execute a fixture are listed under `other_uses`: decode, descriptor and CFG
inspection, translate-only, and disabled tests. Test binaries that are missing from `$RJB` are
listed with the evidence the build tree holds.
