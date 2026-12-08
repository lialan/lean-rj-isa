# oracle/region: the RegionExecutor on e74d2436 (oracle O2)

The RegionExecutor (`rj_kernel_equiv`, fork branch `users/lialan/rj/isa-diff-executor`, local commit
`9734ccdef79` on develop `9d4bb68ae82`) ported onto the lean-rj-isa pin, rocm-systems `e74d2436`. It
runs a recorded instruction sequence (a region) on one standalone wave from a given `MachineState`
through rocjitsu's own `ComputeUnitCore`, and captures the resulting state (plan §3, O2).

| Path | What |
|---|---|
| `src/` | `tools/kernel_equiv` of 9734ccdef79, ported; `region_run.cpp` (new driver); `README.upstream.md` (the original README) |
| `tests/` | `tests/kernel_equiv` of 9734ccdef79 (the 18 tests and their pre-assembled fixtures), ported |
| `patches/0001-tools-add-kernel_equiv.patch` | `add_subdirectory(kernel_equiv)` in `emulation/rocjitsu/tools/CMakeLists.txt` |
| `build.sh` | links `src/` and `tests/` into the pinned tree, applies the patch, configures and builds |
| `validation/` | original-vs-port comparison: regions, cases, recorded results, comparison, manifest |

The first commit of this directory is the verbatim import of 9734ccdef79; `git diff` against it shows
every porting change.

## Build

```sh
oracle/region/build.sh [BUILD_DIR] [TARGET...]   # default ~/rjisa-builds/region, rj_region_run rj_kernel_equiv_tests
```

Idempotent: it creates `~/rjisa-rocm-e74d2436` (a detached worktree of
`~/rj-arith-upstream/rocm-systems` at `e74d2436`) when missing and checks its HEAD, symlinks
`src` -> `emulation/rocjitsu/tools/kernel_equiv` and `tests` -> `emulation/rocjitsu/tests/kernel_equiv`,
applies `patches/*.patch` unless already applied, configures `BUILD_DIR` once
(`CC=gcc-13 CXX=g++-13`, Ninja, Release, `-I$HOME/drmshim`, `BUILD_TESTING=ON`) and runs ninja. Builds
of one tree share `third_party/flatbuffers-build`, so the script holds `flock ~/rjisa-rocm-e74d2436.build.lock`.
Outputs: `BUILD_DIR/tools/kernel_equiv/{rj_region_run,rj_kernel_equiv_tests}`. A clean build dir
(configure plus 1,045 ninja steps, the rocjitsu libraries included) took 107 s on nod (32 cores,
2026-12-08); an up-to-date rerun is a no-op.

Tests: `BUILD_DIR/tools/kernel_equiv/rj_kernel_equiv_tests` or `ctest --test-dir BUILD_DIR -R '^kernel_equiv\.'`
(18 of 18 pass at e74d2436; no test needs LLVM).

## Runner: `rj_region_run`

```sh
rj_region_run CASE.json [-o OUT.json] [--trace]
```

`CASE.json`:

| Key | Meaning |
|---|---|
| `target` | `parse_target()` syntax, default `gfx950` |
| `vgpr_count` | VGPRs v0.. (then AGPRs from location 256) the wave allocates, loads and captures |
| `budget` | instruction budget of `run()`, default 64 (loops get `step_limit(budget)`) |
| `region` | `[{"pc", "words", "text"}...]`; `text` defaults to the decoder's disassembly |
| `pc`, `words` | instead of `region`: consecutive instructions from `pc`, split by the decoder |
| `state` | `MachineState` JSON (`MachineState::from_json`). Absent locations are 0; absent `frame` fields take the executor's post-dispatch values (`baseline_frame()`) |
| `loop_scale`, `nan_choice`, `nan_seed`, `memory_dead_at_exit` | the executor's setters (optional) |

Output: `{"target", "region": [[pc, text]...], "outcome": {status, executed, exit_pc, failed_index,
detail}, "trace": [...] (with --trace: per step the changed locations, VGPRs and frame fields),
"state": MachineState JSON}`. Exit status 0 when the case ran (whatever its `RunStatus`), 1 on bad input
or an executor that cannot be created. The driver uses only API that 9734ccdef79 also has, so the same
source links against the original build (`validation/build_orig_driver.py`).

## Changes relative to 9734ccdef79

| File | Change | Why |
|---|---|---|
| `src/target.h`, `src/target.cpp` | `Target::arch` is `rocjitsu::IsaFamily` (was `rj_code_arch_t`); the family table uses `IsaFamily::*`; registry lookups use `IsaTargetBinding`, `find_target_by_elf_machine()` and `IsaTargetDescriptor::family` | e74d2436 removed the public `rj_code_arch_t`/`ROCJITSU_CODE_ARCH_*` enum and renamed the registry types (below) |
| `src/region_executor.cpp` | `InstructionExecutionError::GwsFailure` maps to `EXECUTION_ERROR` | new enumerator (`-Werror=switch`) |
| `src/region_executor.cpp` | the `try`/`catch` around `ComputeUnitCore::step()` and `execute_instruction()` removed; `#include <exception>` dropped | e74d2436 compiles C++ with `-fno-exceptions` and reports execution failures through results; `RunStatus::HostException` stays in the API but is never produced |
| `src/CMakeLists.txt` | `rj_region_run` executable | the O2 command-line runner |
| `src/region_run.cpp` | new | the runner |
| `tests/region_executor_test.cpp` | `ROCJITSU_CODE_ARCH_*` -> `IsaFamily::*`; gfx908 now expects its concrete binding `ROCJITSU_CODE_TARGET_GFX908`; the "executable family without a concrete binding" check moves to gfx940 | gfx908 has a binding at e74d2436 (`isa/arch/amdgpu/cdna1/target_descriptor.h:14`); gfx940/gfx941 are the CDNA3 processors without one |

Nothing else changed: `effects`, `json`, `location`, `machine_state`, `region.h` and the fixtures are
the original files.

## API differences, develop 9d4bb68 -> e74d2436

Paths are under `S = emulation/rocjitsu/lib/rocjitsu/src/rocjitsu` of each tree.

- **Architecture identity.** `rj_code_arch_t` and `ROCJITSU_CODE_ARCH_*` are gone from the public
  `rocjitsu/code/rj_code.h`; the public API names concrete targets only (`rj_code_target_id_t`,
  `rj_code.h:34`, now including GFX908/GFX1010/GFX1030/GFX1100/GFX1150). The family is the internal
  `rocjitsu::IsaFamily` (`S/isa/isa_family.h:14`, same values). Users: `ComputeUnitCore::Config::arch`
  (`S/vm/amdgpu/compute_unit.h:155`), `arch_for_elf_mach`/`elf_mach_for_arch`
  (`S/code/amdgpu_elf.h:83,115`), `Decoder::create(registry, IsaFamily)`, `isa_traits.h`,
  `scalar_operand_selectors.h`.
- **Target registry.** `IsaGpuTargetDescription` -> `IsaTargetBinding` (`S/isa/target_registry.h:40`),
  `find_gpu_target_by_elf_machine` -> `find_target_by_elf_machine` (`:124`),
  `IsaTargetDescriptor::architecture_id` -> `family` (`:62`). Every named processor except
  gfx940/gfx941 now has a binding.
- **Exceptions.** `emulation/rocjitsu/CMakeLists.txt:26` adds `-fno-exceptions`;
  `ComputeUnitCore::execute_instruction` (`S/vm/amdgpu/compute_unit.h:1673`) no longer translates
  `util::UnimplementedInst` (9d4bb68: `compute_unit.h:1572`) and takes a `WaveStateGuard`.
- **Execution errors.** `InstructionExecutionError::GwsFailure` (`S/vm/amdgpu/wavefront.h:90`).
- **Wait counters.** `WaitCounters` and `Wavefront::wait_counters()` (what the frame records) are
  unchanged. The per-counter target setters (`set_wait_target_vscnt`, `_loadcnt`, ...,
  `set_wait_counter`) are gone: every wait instruction installs a complete `WaitTarget` through
  `wait_for()` (`S/vm/amdgpu/wavefront.h:787`), so counters a wait does not name reset to their
  no-wait value; `set_wait_target()` (`:810`) does the same for monolithic `s_waitcnt`. Targets are not
  part of `MachineState`; in the functional mode the executor uses, counters are 0 after each access,
  so no case observed a difference.
- **Plugins.** `ExecutionPlugin` gains hooks that default to off (`observes_lds_barrier_arrival`,
  barrier-round hooks, memory-cancellation and mixed-FLAT LDS observers, which need a hot-hook
  subscription). `onAmdgpuMemoryAccessRouted` and `MemoryAccessObservation` keep every field the
  memory model reads (new: `operation`, `addressing`, `ordered_count_result_lane_mask`, a `GDS`
  space).
- **Unchanged, used as is:** `util::FailureOr`/`util::Result` (`util/result.h` identical),
  `DiagnosticEmitter`/`StringDiagnostic` (formatting only), `ComputeUnitCore::create`, `dispatch_wf`,
  `step`, `flush_all`, `isa_diagnostic_count`, the SGPR/VGPR storage accessors, `GpuMemory`,
  `L2Cache`, `Lds`, `Wavefront` frame accessors.
- **Behaviour (found by the validation, not an API change):** cdna4 `v_dot2_f32_f16` calls
  `rj_arith_v_dot2_f32_f16_*_gfx942` at 9d4bb68 (`G/cdna4/vop3p_exec.cpp:450`) and
  `rj_arith_v_dot2_f32_f16_*_gfx950` at e74d2436 (`:456`), which propagate a different NaN
  (9d4bb68: `0xffffe000` for every NaN result; e74d2436: input payloads such as `0x7fc00000`).

## Validation (plan Phase 0 item 6)

`scripts/check_region_port.sh` builds the port driver (`build.sh`), links the same `region_run.cpp`
against the original's existing build (`validation/build_orig_driver.py`: the original worktree and
build stay read-only; the driver lands in `~/rjisa-builds/region-orig-driver`), runs every case in
`validation/cases/` on both with `--trace`, and fails unless the two outputs are identical and equal
the recorded `validation/results/{orig,port}/*.json.gz`, and every case input still has the digest in
`validation/manifest.json`. `--update` re-records (only when both agree).

- `validation/regions.s` -> `regions.json` (`gen_cases.py --assemble` with `/opt/rocm/llvm/bin/llvm-mc`,
  AMD LLVM 22.0.0git; words recorded, so checking never assembles) -> `cases/*.json` (`gen_cases.py`; edge-value sweep, then
  seeded random values).
- Regions (gfx950, wave64): `salu_valu` (32 SALU/VALU instructions: integer, f32/f16/f64, packed,
  transcendental, compare/cndmask, `v_mad_u64_u32`, `v_readfirstlane`, `s_and_saveexec`, dot2), `mfma`
  (MFMA f16/f32 into AGPRs, `v_accvgpr_read/write`), `memory` (scalar loads incl. a loaded pointer,
  global load/store/atomic with return, flat load, LDS write/read/atomic, `ds_bpermute`, counter waits),
  `branch` (a loop, `s_cbranch_execz` over a block, a branch out of the region, `s_branch`).
- 13 cases: EXEC all/alternating/partial/single lane, MODE variants (RTZ with denormals, IEEE off), the
  canonical-NaN choice, image-generated and preset memory, loop counts 0/3/5/7, execz taken, exit and
  fallthrough.
- Result: all 13 pass. 10 are bit-identical; the three `salu_valu` cases that run `v_dot2_f32_f16` on
  NaN inputs with hardware NaNs differ only in f32 NaN payloads of v23 (7, 5 and 7 lanes). Those cases
  carry `"port_check": {"allow_nan_payload": true}`: a difference is accepted only when both values
  are f32 NaNs in a lane both runs tag as an f32 result; `comparison.json` lists each one. With
  `nan_choice` 1 (`salu_valu.canonical_nan`) the same region is bit-identical.

## Limits

- The executor's limits apply (`README.upstream.md`): one wave, 256 VGPRs + 256 AGPRs, a 64 KiB LDS
  window, inactive lanes keep their values.
- The post-dispatch frame has `MODE = 0`; `location.h` defines `kDefaultInitialMode` (`0x3c0`, the
  assembler default) but nothing applies it. Cases that want another MODE set `state.frame.mode`.
- `HostException` cannot occur at e74d2436 (no exceptions).
