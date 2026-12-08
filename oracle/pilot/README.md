# Native gfx950 pilot fixture (P9)

This directory holds the native side of the Phase 1 pilot: one small gfx950 kernel that executes
the four pilot forms many times, run through the unchanged baseline harness
(`oracle/baseline/harness/native_launch.cpp`) at the CPU baseline tier. Its outputs and per-form
dynamic counts are frozen with the conventions of `oracle/baseline` (see its README). Everything
was produced from rocm-systems `e74d2436` (`$RJ`) and its Release build (`$RJB`) on nod.

| Path | What it is |
| --- | --- |
| `pilot_alu.hip` | the kernel (HIP, the four forms as inline asm) |
| `pilot_native.py` | driver: `freeze`, `check` and `compare`; imports `tools/baseline/native_baseline.py` |
| `manifest.json` | frozen record: identity, compile line, launch inputs, policy, outcome, `forms`, `checks` |
| `gfx950/pilot_alu/` | `code_object.gfx950.elf`, `memory_initial.bin`, `memory_final.bin`, `output_C.bin`, `waves_initial.json`, `waves_final.json`, `instructions.json` |
| `../../scripts/pilot_native.sh` | builds the harness and the kernel, then runs `check` or `--freeze` |

## The kernel

| cdna4 class | Form | Encoding |
| --- | --- | --- |
| 127 `SAddU32Sop2` | `s_add_u32` | SOP2 op 0 |
| 265 `VMovB32Vop1` | `v_mov_b32_e32` | VOP1 op 1 |
| 551 `VAddF32Vop2` | `v_add_f32_e32` | VOP2 op 1 |
| 805 `VAddF32Vop3` | `v_add_f32_e64` | VOP3 op 0x101 |

The forms are inline asm, so the compiler cannot fold, contract or re-encode them. There are no
DPP or SDWA forms, and the check requires that. The kernarg is the baseline's
`{const float *A, const float *B, float *C, unsigned N}`.

- **Launch:** N = 80, grid 192, workgroup 64, so 3 waves.
  - Wave 0 (gid 0-63) is fully in bounds.
  - Wave 1 (gid 64-127) runs its whole in-bounds region with EXEC = `0x000000000000ffff`.
  - Wave 2 (gid 128-191) runs only the first `s_add_u32` block. It leaves through
    `s_cbranch_execz`.
- **Output:** thread gid < N writes 80 results to `C[gid * 80 + slot]`. This covers C
  (N * N floats) exactly.
- **Inputs:**
  - `a = A[gid]` and `b = B[gid]` come from the harness generator, `(i % 17) * 0.1f` and
    `(i % 13) * 0.1f`. They are normal values or +0.
  - The harness cannot load designed data, so the special operands come from the kernel's
    16-entry `.rodata` table `kSpecial`: ±0, ±denormals, the smallest normal,
    -(2^-126 + 2^-149), ±largest finite, ±inf, a quiet NaN, a negative quiet NaN with payload,
    a signaling NaN, 1.0, -(1 - 2^-24) and 2^-24.
  - `x = kSpecial[gid & 15]` and `yJ = kSpecial[((gid >> 4) + 4J) & 15]` for J = 0..3. In wave 0,
    `x + y0..y3` covers all 256 ordered pairs.
  - `sf = wg + 0x3f800000` comes from `s_add_u32` and is used as an SGPR float operand.

| Slots | Contents |
| --- | --- |
| 0-9 | `v_add_f32_e32`: a+b, x+y0..y3, literal+a, inline -4.0+x, SGPR sf+x, x+a, inline 1/(2π)+y1 |
| 10-28 | `v_add_f32_e64`: neg and abs on either source and on both, `clamp`, `mul:2`, `mul:4`, `div:2`, clamp with omod, an inline constant and an SGPR source, and x+-x with one register |
| 29-33 | f32 round toward zero (`s_setreg_imm32_b32 hwreg(HW_REG_MODE, 0, 2), 3`) |
| 34-36 | f32 round toward +inf (`... 0, 2), 1`) |
| 37-40 | f32 round toward -inf (`... 0, 2), 2`), including x+-x (gives -0) |
| 41-44 | f32 denormals flushed on input and output (`hwreg(HW_REG_MODE, 4, 2), 0`) |
| 45-46 | f32 denormal inputs kept, outputs flushed (`4, 2), 1`) |
| 47-48 | f32 denormal inputs flushed, outputs kept (`4, 2), 2`) |
| 49-50 | DX10_CLAMP off (`8, 1), 0`), with clamp, so NaN is no longer clamped to 0 |
| 51-52 | IEEE off (`9, 1), 0`), so a signaling NaN passes through unquieted |
| 53-55 | f32 round toward zero with denormals flushed (`0, 6), 3`) |
| 56 | MODE[9:0] as dispatched (`s_getreg_b32`, then `v_mov_b32_e32`) |
| 57-62 | `v_mov_b32_e32` of: a computed value (slot 39), the literal `0x7fc0dead`, inline 1/(2π), inline -16, `exec_lo`, `exec_hi` |
| 63-73 | `s_add_u32` results and carries (`s_cselect_b32`), stored through `v_mov_b32_e32` from an SGPR. The sums: wg+0xffffffff (carries in waves 1 and 2), N+0xffffffb0 (wraps to 0 with a carry), N+0x7fffffff (no carry), slot 63 + slot 67 (carries in wave 0 only), N+-16, wg+64 |
| 74 | `v_add_f32_e64` behind `s_cbranch_scc0` on an `s_add_u32` carry. It runs in wave 1 only |
| 75 | divergent if/else on `(gid & 3) == 1`: e64 in one branch, e32 in the other, both under partial EXEC |
| 76-78 | EXEC = 0: `v_add_f32_e32`, `v_add_f32_e64 clamp` and `v_mov_b32_e32` leave their destinations unchanged |
| 79 | e32 x+x with one register |

Each MODE section is a single asm block. It saves MODE[9:0] with `s_getreg_b32`, sets the field
and runs the adds, then restores MODE with `s_setreg_b32`. Each wave halts with its dispatched
MODE `0x3f0`, and the check requires that. Partial EXEC reaches both `v_add_f32` encodings and
`v_mov_b32_e32` in two places: wave 1's in-bounds region and the divergent if/else.

## Reproduce

```sh
export RJ=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu
export RJB=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436
scripts/pilot_native.sh            # rebuild the harness and kernel, run, compare; exit 1 on any difference
scripts/pilot_native.sh --freeze   # rewrite manifest.json and gfx950/pilot_alu/
```

The build directory is `$RJISA_PILOT_BUILD` (default `~/rjisa-builds/p1-pilot`):

- `tools/baseline/build_harness.py` builds the harness into `harness/`. The binary's sha256
  equals the baseline's `harness_binary_sha256`.
- The kernel is built into `kernel/` from the repository root:

```sh
$AMDCXX -x hip --offload-arch=gfx950 --rocm-path=/opt/rocm -fno-exceptions -fPIC -c -O2 \
    -cuid=pilot_alu -o $RJISA_PILOT_BUILD/kernel/pilot_alu.o oracle/pilot/pilot_alu.hip
```

`$AMDCXX` is `/opt/rocm/lib/llvm/bin/amdclang++`, ROCm 7.2.3. The flags are those of
`cmake/rj_add_device_kernel.cmake` plus `-cuid=pilot_alu`. Without it, the CUID symbol hashes the
absolute source path, and the code object would depend on where the repository is checked out.

Like `native_baseline.py`, the driver runs the harness three times:

| Run | Flags | What it checks |
| --- | --- | --- |
| `baseline` | `--cpu-limit baseline --observers on` | produces every artifact |
| `baseline_unobserved` | `--cpu-limit baseline --observers off` | its final memory must equal the observed run's |
| `detected` | `--cpu-limit detected --observers on` | a labelled run at the host tier (`0x70003`); it matches the baseline tier |

The acceptance launch is:

```sh
$RJISA_PILOT_BUILD/harness/native_launch --kernel-object $RJISA_PILOT_BUILD/kernel/pilot_alu.o \
    --kernel pilot_alu --config $RJ/configs/gfx950_mi350x.json --n 80 --grid 192 --block 64 \
    --cpu-limit baseline --observers on --out OUT
```

The driver removes `RJ_FORCE_SCALAR` and `GLIBC_TUNABLES` from the harness environment.

To replay the acceptance launch with another harness binary (for example an FFI or shadow
build), run:

```sh
python3 -I oracle/pilot/pilot_native.py compare --exe HARNESS --out DIR [--env K=V ...] \
    [--kernel-object FILE] [--config FILE] [--repeat N] [--json FILE]
```

It compares every run-derived check (output, memory, waves, instructions, form counts, reference)
with the manifest, as `tools/ffi/check_ffi_launch.py` does for the baseline. The kernel object
defaults to the frozen device ELF, which `rocjitsu::Executable` loads directly and which gives the
same launch.

## What is frozen

`manifest.json` `checks` holds the same identity, launch, policy, host and outcome values as the
baseline, plus the following:

- **`form_counts`:** the per-form dynamic counts.
- **Two hard expectations:** there are no SDWA or DPP pilot forms, and MODE is restored in every
  wave.
- **The Python reference (`reference_*`):** exact checks of 3911 values. They cover the integer,
  move and EXEC slots, and the IEEE-determined adds in all four rounding modes with denormals
  kept, including signed zeros, denormal operands and overflow.
  - Clamp, omod, flushed denormals and NaN results are not checked by the reference. They are
    left to the Lean model.

The memory images, the masked signal timestamps and the observation boundary are as in
`oracle/baseline`.

Outcome:

- 3 waves dispatched and 3 halted, 0 cancelled, 0 traps, 0 instruction execution errors.
- The guard words are intact, and A and B are unchanged.
- The final TRAPSTS is 0 in every wave.
- 532 dynamic instructions: 260, 261 and 11 per wave, 42 mnemonics.
- `output_C_sha256` = `896331b0d5d87cdc1b34688261f5b431344d6549a54f6c312790792428723adc`.

## Per-form dynamic counts

The counts are summed over every wave from `instructions.json`. A PC is assigned to a class by
the encoding of its first dword, never by the mnemonic. rocjitsu prints the VOP3 add as
`v_add_f32`, without `_e64`.

| Class | Form | Mnemonic in `instructions.json` | Static PCs | Dynamic count |
| --- | --- | --- | --- | --- |
| 127 | `s_add_u32` | `s_add_u32` | 9 | 20 |
| 265 | `v_mov_b32_e32` | `v_mov_b32_e32` | 23 | 46 |
| 551 | `v_add_f32_e32` | `v_add_f32_e32` | 26 | 52 |
| 805 | `v_add_f32_e64` | `v_add_f32` | 36 | 71 |

The counts include compiler-generated instances: the `s_getpc_b64` / `s_add_u32` address of
`kSpecial`, and `v_mov_b32_e32` register copies.
