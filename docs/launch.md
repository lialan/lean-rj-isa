# Launch: loader, dispatch and the launch-state oracle

`RjIsa/Launch/**` takes a kernel launch (code object, kernel name, kernarg and buffer images,
grid and workgroup sizes) to the state the pinned rocjitsu (rocm-systems e74d2436) has just
before the first instruction runs: every wave's `WaveState` and the initial memory image in the
types `RjIsa.Mem` uses. It mirrors rocjitsu's loader (`Executable`, `AmdGpuCodeObject`), the
AQL kernel-dispatch admission of the command processor, workgroup placement on the SPIs and
`init_wavefront_regs`, for gfx950 (CDNA4, wave64) on one XCD of the mi350x configuration, with
the user queue the launch exporter (and every rocjitsu test harness) uses: no KFD queue ABI, no
GPU VM bound. A native exporter records the same launches in rocjitsu and `isatest_launch`
compares them field by field.

| Path | What |
| --- | --- |
| `RjIsa/Launch/Bytes.lean` | total little/big-endian readers, bounds checks, Latin-1 strings |
| `RjIsa/Launch/Elf.lean` | ELF64 headers, program headers, sections, symbols, RELA records, offload bundles, `parseExecutable` |
| `RjIsa/Launch/Metadata.lean` | the AMDHSA msgpack metadata note (`MdValue`, `parseMetadata`, `kernelMetadata?`) |
| `RjIsa/Launch/Descriptor.lean` | `KernelDescriptor` (64 bytes), field accessors, register requests, initial MODE |
| `RjIsa/Launch/Inputs.lean` | `LaunchInputs`, `DeviceConfig` (mi350x), kernarg construction and alignment |
| `RjIsa/Launch/Image.lean` | `loadToMemory`, `LaunchImage` (segments, backing store, page layout, `vm`) |
| `RjIsa/Launch/Dispatch.lean` | admission, placement, wave initialisation, `loadLaunch`, `dispatchWaves`, `launch`, `Launch.memSys` |
| `RjIsa/Verify/Launch.lean` | lemmas and smoke tests |
| `oracle/launch/src/launch_export.cpp` | native exporter (built against `$RJB` with `tools/baseline/build_harness.py`) |
| `oracle/launch/src/enables.s` | synthetic gfx950 kernels (descriptor enables, raw descriptors, LDS limits) |
| `oracle/launch/objects/*.gz` | the code objects of the fixtures (gzip, no timestamps) |
| `oracle/launch/fixtures.json` | the launch fixtures (schema `rjisa-launch-inputs/1`) |
| `oracle/launch/records/*.json.gz` | native records, one per fixture (schema `rjisa-launch-record/1`) |
| `inventory/isa/cdna4/launch_manifest.json` | digests: exporter source and build, config, objects, fixture file, records |
| `tools/launch/launch_fixtures.py` | `objects`, `fixtures`, `unpack`, `record`, `manifest`, `check` |
| `tools/launch/tamper.py` | tampered records for the negative controls |
| `RjIsaTest/Launch/*.lean`, exe `isatest_launch` | Lean replay and comparison |
| `scripts/ci_launch.sh` | CI step: manifest, replay of every committed record, tamper controls |
| `scripts/launch_full.sh` | on demand: build the exporter, re-record, compare with the manifest, replay (`--update` regenerates) |

## Accepted formats

`parseExecutable` is `Executable::parse_image`; any failure makes the whole executable invalid.

* **Device code object:** ELF64 (read little-endian; `EI_DATA` is not checked), `EI_OSABI` =
  `ELFOSABI_AMDGPU_HSA` (64). The
  program headers must be 56-byte entries inside the image, every PT_LOAD's file range inside
  the image, `p_filesz ≤ p_memsz` and `p_vaddr + p_memsz` within 64 bits. One code object.
* **Host object with offload bundles:** ELF64 with `EI_OSABI` = `ELFOSABI_NONE`; every section
  named `.hip_fatbin` holds Clang offload bundles (`__CLANG_OFFLOAD_BUNDLE__`, uncompressed). An
  entry id is split on `-`; five parts or fewer is invalid. Kind `hip`/`hipv4` is a code object
  whose target is part 5 (`hipv4-amdgcn-amd-amdhsa--gfx950` → `gfx950`); kind `host` is skipped;
  any other kind is invalid. A bundle target that disagrees with the code object's `e_machine`
  target is invalid.
* **Anything else** (not ELF, ELF32, another OS/ABI, a raw `.bundle`, a truncated or empty file)
  is an invalid executable.

Code-object sections (`load_sections`): 64-byte section headers inside the image, a valid
section-name table, SYMTAB/DYNSYM entries of 24 bytes, REL/RELA entries of 16/24 bytes (unless
the section targets a non-allocated one), the file range of every kept section inside the image.
The target is the `e_machine`/`EF_AMDGPU_MACH` pair (`Arch.ofElfMachine?`); the launch takes the
first gfx950 code object (`Executable::code_object(gfx950, 0)`), else "no gfx950 code object".

Versions. rocjitsu never checks `EI_ABIVERSION`; the fixtures cover code object V5
(`EI_ABIVERSION` 3: the Triton cdna4 objects) and V6 (`EI_ABIVERSION` 4: HIP, HipKittens and the
assembler objects). The metadata reader accepts only the V3+ msgpack note: older YAML metadata,
or no note, is a metadata error, and the launch continues without metadata (the kernarg size is
then the descriptor's `kernarg_size`).

Symbols and relocations. The kernel descriptor is the value of the `<kernel>.kd` symbol of any
SYMTAB or DYNSYM section (the last one wins), used as an offset from the load base as is; 0 means
"kernel descriptor not found". Nothing is relocated: `load_to_memory` copies the PT_LOAD bytes
and applies no relocation, so RELA records are only validated (and kept in `CodeObject.relas`).
For a relocatable (ET_REL) object the `.kd` value is section-relative (0 in every cdna4 object of
the pinned build), so those objects launch nothing.

Memory load (`loadToMemory`, `CodeObject::load_to_memory`): each PT_LOAD's `p_filesz` file
bytes go to `base + p_vaddr` and the segment is mapped for `p_memsz`; without a PT_LOAD the
whole image goes to `base`; a 64-bit overflow loads nothing ("load_to_memory failed").

Metadata (`parseMetadata`, `MetadataDocument::parse`): the single `NT_AMDGPU_METADATA` (32)
note named `AMDGPU` of the SHT_NOTE sections, read with rocjitsu's restricted msgpack reader:
positive integers, strings, arrays and maps (at most 65536 entries), booleans, nil; unique string
keys; depth at most 32, at most 65536 nodes; the root is a map and the payload is consumed
exactly. The kernel's entry is the `amdhsa.kernels` map whose `.name` is the kernel.

## Launch inputs

`LaunchInputs` (`RjIsa/Launch/Inputs.lean`) and its JSON form, `oracle/launch/fixtures.json`
(`"schema": "rjisa-launch-inputs/1"`, `"device": "mi350x"`, `"config"` the rocjitsu config,
`"objects"` the object names and origins, `"fixtures"` the launches). One fixture:

| Field | Lean | Meaning |
| --- | --- | --- |
| `name` | | fixture id (the record is `records/<name>.json.gz`) |
| `code_object` | `codeObject` (bytes) | object name (`oracle/launch/objects/<name>.gz`, the pilot ELF from `oracle/pilot`) |
| `kernel` | `kernel` | kernel name (the `.kd` symbol without `.kd`) |
| `grid`, `workgroup` | `grid`, `workgroup : Dim3` | AQL `grid_size_*` (32-bit) and `workgroup_size_*` (16-bit) |
| `dims` | `dims` | AQL `setup` dimension count; 0 means 1 |
| `code_base` | `codeBase` | load base of the code object (default `0x10000`) |
| `kernarg_address` | `kernargAddress` | kernarg segment address (default `0x400000`) |
| `kernarg` | `kernarg : KernargSpec` | `{"hex": ...}` (`.raw`), or `{"args": [...], "hidden": "clr"\|"zero"}` (`.build`) |
| `buffers` | `buffers` | `[{"address", "hex"}]`, `[{"address", "size", "word"}]` (one u32 repeated) or `[{"address", "size", "ramp32": [start, step]}]` (word i = start + step·i mod 2^32) |
| `group_segment_size`, `private_segment_size` | same | AQL dynamic segment sizes |
| `note` | | what the fixture covers |

An explicit argument is `{"index": i, "u64"|"u32": value}` or `{"index": i, "hex": bytes}`;
`i` counts the non-hidden entries of the metadata `.args` in order. Addresses and 64-bit values
are `"0x"` strings or JSON numbers. `DeviceConfig` is the mi350x XCD 0: 4 shader engines of 9
CUs, 32 wave slots, 104-word SGPR and 512-register VGPR blocks per slot, 160 KiB LDS per CU,
Compatibility arithmetic semantics with the baseline host, queue 1, process 0, packet 0,
dispatch id 1, the default scratch pool.

Kernarg convention (`buildKernarg`, the exporter's): raw bytes are the segment. Otherwise a
zeroed segment of the metadata's `.kernarg_segment_size` (the descriptor's `kernarg_size` without
metadata); explicit argument `i` is copied to its `.offset` (at most `.size` bytes); with
`"hidden": "clr"` the hidden arguments a launch determines are filled as the HIP runtime does:
`hidden_block_count_{x,y,z}` = ⌈grid/workgroup⌉, `hidden_group_size_*` = workgroup,
`hidden_remainder_*` = grid mod workgroup (y and z are 1 below their dimension count),
`hidden_grid_dims` = dims, `hidden_dynamic_lds_size` = `group_segment_size`; every other byte
(global offsets, printf/hostcall/heap pointers, queue pointer, ...) is 0.

Input preconditions (`.inputs` errors: `LaunchInputs.check`, then `loadLaunch`): nonzero 16-bit
workgroup sizes, nonzero 32-bit grid sizes, at most 3 dimensions, 32-bit work-item and wave
counts, 32-bit segment sizes, 64-bit addresses, a gfx950 device, and a kernarg address aligned to
the metadata's `.kernarg_segment_align` (at least 16). rocjitsu checks none of these (the packet
fields are fixed-width and its counts are 32-bit); the alignment is the HSA rule and none of the
fixtures violates it.

## Dispatch

`launch i = loadLaunch i >>= admit >>= dispatchWaves` (`RjIsa/Launch/Dispatch.lean`):

1. **Load** (`loadLaunch`): parse, first gfx950 code object, `.kd` offset, `loadToMemory` at the
   code base, metadata, kernarg (from the descriptor as loaded), then the image: code-object
   segments, the kernarg segment, the buffers, in that write order. The descriptor the command
   processor reads is decoded from that image at `kernel_object = code base + .kd offset`.
2. **Admission** (`admit`, `admit_kernel_dispatch`): wave size 64; VGPRs `(granule + 1) · 8` and
   SGPRs `(granule + 1) · 8`, at least 34 SGPRs (s32/s33), both capped at the CU blocks;
   AccVGPRs from `(rsrc3[5:0] + 1) · 4`; `⌈items / 64⌉` waves per workgroup; workgroup counts
   `⌈grid/workgroup⌉` per dimension, all three multiplied into the total, and with one dimension
   the whole total runs along x (y and z grid sizes forced to 1); private and group segment sizes
   the larger of descriptor and packet; MODE from COMPUTE_PGM_RSRC1; the LDS check
   (`align(group, 1280) > 160 KiB` rejects the packet). A private segment adds the scratch pool
   segment `[0x1_0000_0000, + ⌈priv · 64⌉₁₀₂₄ · workgroups · waves per workgroup)` to the image.
3. **Placement** (`PlacementState.allocate`): workgroups in grid order; the SPIs in shader-engine
   order, each choosing round robin from its cursor the first CU that can take the whole
   workgroup (free slots; LDS bump allocator when it uses LDS); slots and register blocks of a CU
   are taken in order (nothing retires before the first instruction). A workgroup that fits
   nowhere is `.placement wg` (rocjitsu waits for a CU: not modelled).
4. **Waves** (`initWave`): `WaveState.dispatchRaw` (generation 1, zeroed blocks, all lanes, run
   state RUNNING) then, per `dispatch_to_placement` and `init_wavefront_regs`:
   * identity: slot, workgroup id and coordinates, wave index, dispatch id 1, queue 1, process 0,
     cluster 0 of 1, SGPR base `slot · 104`, VGPR base `slot · 512`; the CU view (shader engine,
     CU, 9 CUs per array, XCC 0, multi-wave workgroup flag);
   * STATUS.IN_TG when the workgroup has more than one wave; MODE; EXEC (all 64 lanes when the
     workgroup lies inside the grid and the wave is complete, else the lanes whose work-item is
     inside both); the LDS window (base from the CU's bump allocator, size `align(group, 1280)`);
   * user SGPRs, in KERNEL_CODE_PROPERTIES order: private segment buffer (4, not written without
     the KFD queue ABI), dispatch pointer (2, zero), queue pointer (2, zero), kernarg pointer (2),
     dispatch id (2, zero), FLAT_SCRATCH_INIT (2), private segment size (1); then the kernarg
     preload words (`kernarg_preload` length/offset; malformed when there is no kernarg address,
     the words pass USER_SGPR_COUNT, or they pass `kernarg_size`). With KERNEL_CODE_PROPERTIES 0
     the kernarg pointer goes to s[0:1] when nonzero;
   * system SGPRs from USER_SGPR_COUNT: workgroup id x (the flat workgroup id unless y or z is
     enabled), y, z, workgroup info (`count | (wave == 0) << 31 | wave << 20`);
   * v0 of every lane: the packed work-item id (x, then y in bits 10-19 and z in 20-29 per
     ENABLE_VGPR_WORKITEM_ID);
   * a private segment: wave scratch slot `wg · waves + w` (also its scoreboard id),
     FLAT_SCRATCH = pool + slot · `⌈priv · 64⌉₁₀₂₄`, lane size `priv`, s32 = 32 and s33 = 0 (at
     least 34 SGPRs), FLAT_SCRATCH_INIT = the wave's scratch base. CDNA4 appends no scratch
     wave-offset SGPR. Without a private segment the scoreboard id is `cu · 32 + slot` (`cu`
     within its shader engine).
   A failing wave initialisation is `.init wg w e` and releases its workgroup.

Output: `Launch` with the `DeviceConfig`, the `Loaded` launch (descriptor, metadata, kernarg),
the `DispatchEntry`, the `WaveConfig` and its validity proof, the placements, every
`(WaveSlot, WaveState config)` in dispatch order and the `LaunchImage`. `Launch.memSys` is the
initial `RjIsa.Mem.MemSys`: the image as backing store over the legacy address space (every
address mapped, as for the exporter's queue; `legacy := false` maps only the segments) and the
CU's LDS, zero.

Initial memory map of a launch: the code object at the code base (its PT_LOAD layout), the
kernarg segment, the buffers, the scratch pool (zero, unwritten) at `0x1_0000_0000`. The
exporter's own pages are outside the model: the AQL ring at `0xF0000000`, its read/write
pointers and doorbell at `0xF0010000`, the completion signal at `0x500000`.

## Oracle

The exporter (`oracle/launch/src/launch_export.cpp`) loads the kernel from its original code
object as rocjitsu's tests do, writes the kernarg segment and buffers, submits one AQL dispatch on
XCD 0 (one engine thread, one dispatch thread, baseline host arithmetic) and observes it with an
execution plugin: the admitted dispatch (`onAmdgpuDispatchPacketProcessed`), every wave at
`onAmdgpuWavefrontDispatched` (after `init_wavefront_regs`, before its first instruction, with
the instructions executed so far) and every resident memory page when the first instruction is
about to execute. It stops (`_Exit`) once every expected wave is dispatched and an instruction is
about to run. A load failure writes the load outcome and exits 3.

    launch_export --kernel-object PATH --kernel NAME --config PATH --out DIR [--grid X,Y,Z]
      [--block X,Y,Z] [--dims N] [--code-base A] [--kernarg-addr A] [--arg I:HEX]...
      [--hidden clr|zero] [--kernarg-hex HEX] [--buffer A:HEX]... [--group-segment-size N]
      [--private-segment-size N]

A record holds the fixture name and digest, the object digest, the exit code, `launch` (the
exporter's `launch.json`: inputs, load outcome and fields, descriptor bytes, rocjitsu's metadata
parse, kernarg bytes, queue, stop reason, the dispatch and every wave: identity, CU, registers
(sparse nonzero SGPRs of the 104-word block, VGPRs of the 512-register block, all 64 lanes),
PC, EXEC, VCC, M0, STATUS, MODE, TRAPSTS, TTMPs, scratch, LDS window, wait counters and targets,
run state, trap, barrier and extension state) and `memory` (the nonzero pages outside the
exporter's pages).

`isatest_launch --fixtures FILE --objects DIR --records DIR` replays each fixture with
`loadLaunch`, `Loaded.admit` and `dispatchWaves` and compares (`RjIsaTest/Launch/Compare.lean`):
the record's inputs; the load outcome, gfx950 object count, image and memory sizes, bundle
triple, `.kd` offset, kernel object, descriptor bytes, metadata (version and kernel entry, or the
error message), kernarg address and bytes; every recorded page against the image and every
nonzero image byte against the recorded pages; the dispatch; then every wave, matched by
workgroup id and wave index, field by field, with every SGPR of the 104-word block and every
VGPR lane. A wave dispatched after an instruction ran is
a mismatch, except in the placement case: when Lean stops at a workgroup that does not fit, the
resident waves are compared with the native waves dispatched before the first instruction and
every wave of the grid must have been dispatched natively. A Lean rejection after loading must
match a native run that dispatched no wave ("engine stopped"; no dispatch for an admission
rejection, the dispatch for a wave-initialisation failure).

```
scripts/ci_launch.sh            # manifest, replay of the committed records, tamper controls
scripts/launch_full.sh          # build exporter, re-record, require the manifest, replay
scripts/launch_full.sh --update # rebuild objects and fixtures, re-record, rewrite the manifest
```

Records are deterministic: `launch_full.sh` re-records every fixture and requires the record
digests of the manifest. The tamper controls (`tools/launch/tamper.py`: an SGPR, a VGPR lane,
EXEC, a memory byte, a kernarg byte, a dropped wave, the load outcome) must each be reported.

## Coverage

61 fixtures on 39 objects: 42 launches (518 waves compared), 18 rejected launches, 1 partial
launch; 0 mismatches. The objects: the gfx950 objects of the pinned build (`$RJB/kernels`, built
from `$RJ/tests/kernels`), that is the HIP host objects (`vector_add`, `vector_add_probe_gfx950`,
`virtual_lds_smoke`, `scratch_spill_probe`, the four matmuls, the three multikernel objects,
`cvt_pk_bf16_f32`, `dynamic_copy_loop`), the device objects (`callable_sgpr_probe_gfx950`,
`fault_injection_pc_global`, the two HipKittens and four Triton cdna4 kernels,
`rj_nop_probe_gfx950`) and the relocatable `.asm.o` objects; the kernels
`scripts/run_ffi_rocjitsu.sh` runs (`ffi/test/mem_pair.s`, the pilot `pilot_alu` of
`oracle/pilot`, the `matmul_tiled` baseline); the non-gfx950 objects of the build (gfx90a,
gfx942, gfx1201, gfx1250) as rejections; the synthetic kernels of `enables.s`.

Covered: partial waves and partial workgroups in x, y and z; up to 40 workgroups over all four
shader engines and several slots per CU; 1, 2 and 3 dimensions; every user SGPR (private segment
buffer, dispatch pointer, queue pointer, kernarg pointer, dispatch id, FLAT_SCRATCH_INIT, private
segment size), kernarg preload, legacy KERNEL_CODE_PROPERTIES 0 (with and without a kernarg
address), workgroup ids x/y/z and info, work-item ids 0/1/2; private segments from the
descriptor and the packet; LDS from the descriptor, the packet (dynamic) and the whole 160 KiB;
the MODE round, denorm, DX10_CLAMP, IEEE and FP16_OVFL fields (not DEBUG_MODE).

| Fixture | Object | Kernel | Grid / workgroup (dims) | Result | Covers |
| --- | --- | --- | --- | --- | --- |
| `vector_add_partial` | `vector_add.o` | `vector_add` | 130x1x1 / 64x1x1 (1) | 3 waves | 3 workgroups, the last wave with 2 lanes |
| `vector_add_40wg` | `vector_add.o` | `vector_add` | 10240x1x1 / 256x1x1 (1) | 160 waves | 40 workgroups of 4 waves: shader engine 0, round robin over its CUs, second slots |
| `vector_add_bases` | `vector_add.o` | `vector_add` | 64x1x1 / 64x1x1 (1) | 1 wave | non-default code base and kernarg address |
| `vector_add_probe` | `vector_add_probe_gfx950.o` | `vector_add` | 256x1x1 / 128x1x1 (1) | 4 waves |  |
| `virtual_lds_smoke_30wg` | `virtual_lds_smoke.o` | `virtual_lds_smoke` | 3840x1x1 / 128x1x1 (1) | 60 waves | 108288 bytes of LDS: one workgroup per CU, shader engines 0-3 in order |
| `scratch_spill_probe` | `scratch_spill_probe.o` | `scratch_spill_probe` | 256x1x1 / 128x1x1 (1) | 4 waves | 272-byte private segment |
| `matmul_naive_2d` | `matmul_naive.o` | `matmul_naive` | 50x30x1 / 10x5x1 (2) | 30 waves | 2D, 30 workgroups of one 50-lane wave |
| `matmul_tiled_baseline` | `matmul_tiled.o` | `matmul_tiled` | 256x1x1 / 64x1x1 (1) | 4 waves |  |
| `matmul_mfma` | `matmul_mfma.o` | `matmul_mfma` | 64x1x1 / 64x1x1 (1) | 1 wave |  |
| `matmul_mfma_16x16` | `matmul_mfma_16x16.o` | `matmul_mfma_16x16` | 64x1x1 / 64x1x1 (1) | 1 wave |  |
| `multikernel_a_3d` | `multikernel_indirect_branch.o` | `multikernel_indirect_branch_a` | 130x3x2 / 64x1x2 (3) | 18 waves | 3D hidden block counts, group sizes and remainders |
| `multikernel_b` | `multikernel_indirect_branch.o` | `multikernel_indirect_branch_b` | 128x1x1 / 64x1x1 (1) | 2 waves |  |
| `multikernel_c_zero_hidden` | `multikernel_indirect_branch.o` | `multikernel_indirect_branch_c` | 128x1x1 / 64x1x1 (1) | 2 waves |  |
| `multikernel_d` | `multikernel_indirect_branch.o` | `multikernel_indirect_branch_d` | 192x1x1 / 64x1x1 (1) | 3 waves |  |
| `multikernel_e` | `multikernel_indirect_branch.o` | `multikernel_indirect_branch_e` | 64x1x1 / 32x1x1 (1) | 2 waves |  |
| `multikernel_scall` | `multikernel_indirect_branch.o` | `multikernel_indirect_branch_scall` | 128x1x1 / 128x1x1 (1) | 2 waves |  |
| `multikernel_setpc` | `multikernel_indirect_branch.o` | `multikernel_indirect_branch_setpc` | 128x1x1 / 64x1x1 (1) | 2 waves |  |
| `multikernel_part0_b` | `multikernel_indirect_branch_part0.o` | `multikernel_indirect_branch_b` | 128x1x1 / 64x1x1 (1) | 2 waves |  |
| `multikernel_part1_setpc` | `multikernel_indirect_branch_part1.o` | `multikernel_indirect_branch_setpc` | 128x1x1 / 64x1x1 (1) | 2 waves |  |
| `cvt_pk_bf16_f32` | `cvt_pk_bf16_f32.o` | `cvt_pk_bf16_f32_kernel` | 64x1x1 / 64x1x1 (1) | 1 wave |  |
| `dynamic_copy_loop` | `dynamic_copy_loop.o` | `dynamic_copy_loop` | 1000x1x1 / 100x1x1 (1) | 20 waves | 10 workgroups of a full and a 36-lane wave |
| `triton_matmul_dynamic` | `triton_cdna4_matmul_dynamic_32x32x64.hsaco` | `triton_cdna4_matmul_kernel` | 1024x1x1 / 256x1x1 (1) | 16 waves |  |
| `triton_matmul_async` | `triton_cdna4_matmul_buffer_async_1024.hsaco` | `matmul_async_buffer_load_lds` | 512x1x1 / 256x1x1 (1) | 8 waves |  |
| `triton_fa_async_2d` | `triton_cdna4_flash_attention_buffer_async_1024.hsaco` | `flash_attention_fwd_async_buffer_kernel` | 512x3x1 / 256x1x1 (2) | 24 waves |  |
| `triton_fa_no_async_3d` | `triton_cdna4_flash_attention_no_async_1024.hsaco` | `flash_attention_fwd_no_async_kernel` | 256x2x2 / 256x1x1 (3) | 16 waves |  |
| `hipkittens_16x32` | `hipkittens_bf16fp32_256_256_64_32_with16x32.hsaco` | `_Z8micro_tk13micro_globalsiii` | 1024x1x1 / 512x1x1 (1) | 16 waves | 2 workgroups of 8 waves, 64 KiB dynamic LDS |
| `hipkittens_32x16_2d` | `hipkittens_bf16fp32_256_256_64_32_with32x16.hsaco` | `_Z8micro_tk13micro_globals` | 512x2x1 / 512x1x1 (2) | 16 waves |  |
| `callable_sgpr_probe` | `callable_sgpr_probe_gfx950.hsaco` | `kernel_calls_s40` | 64x1x1 / 64x1x1 (1) | 1 wave |  |
| `fault_injection_selected` | `fault_injection_pc_global.hsaco` | `selected` | 64x1x1 / 64x1x1 (1) | 1 wave |  |
| `fault_injection_sibling` | `fault_injection_pc_global.hsaco` | `sibling` | 128x1x1 / 64x1x1 (1) | 2 waves |  |
| `pilot_alu` | `pilot_alu.elf` | `pilot_alu` | 192x1x1 / 64x1x1 (1) | 3 waves |  |
| `mem_pair` | `mem_pair.co` | `mem_pair` | 64x1x1 / 64x1x1 (1) | 1 wave | no metadata note: the descriptor's kernarg_size |
| `enables_all_3d` | `enables.co` | `enables_all` | 20x6x3 / 8x4x2 (3) | 12 waves | every assembler user SGPR, preload, ids x/y/z, info, 3 TID components, scratch, partial workgroups in x, y and z |
| `enables_all_packet_segments` | `enables.co` | `enables_all` | 128x1x1 / 64x1x1 (1) | 2 waves | packet group and private sizes above the descriptor's |
| `multiwave` | `enables.co` | `multiwave` | 600x1x1 / 200x1x1 (1) | 12 waves | 3 workgroups of 4 waves, the last with 8 lanes |
| `lds_full` | `enables.co` | `lds_full` | 128x1x1 / 64x1x1 (1) | 2 waves | the whole 160 KiB LDS: one workgroup per CU |
| `wgid_x_only_2d` | `enables.co` | `wgid_x_only` | 128x3x1 / 64x1x1 (2) | 6 waves | workgroup id x without y/z: the flat id |
| `wgid_x_only_wg_y2` | `enables.co` | `wgid_x_only` | 256x1x1 / 32x2x1 (1) | 8 waves | 1D grid with a 2D workgroup: packed y ids |
| `dims1_grid_y3` | `enables.co` | `wgid_x_only` | 128x3x1 / 64x1x1 (1) | 6 waves | one dimension with a packet grid y of 3: 6 workgroups along x, the last 4 outside the grid (EXEC 0) |
| `raw_psb_2d` | `enables.co` | `raw_psb` | 64x4x1 / 32x2x1 (2) | 4 waves | private segment buffer, queue ptr, FLAT_SCRATCH_INIT, segment size |
| `raw_legacy` | `enables.co` | `raw_legacy` | 64x1x1 / 64x1x1 (1) | 1 wave | KERNEL_CODE_PROPERTIES 0: kernarg pointer in s[0:1] |
| `raw_legacy_kernarg0` | `enables.co` | `raw_legacy` | 64x1x1 / 64x1x1 (1) | 1 wave | kernarg address 0: s[0:1] stays 0 |
| `lds_over` | `enables.co` | `lds_over` | 64x1x1 / 64x1x1 (1) | rejected at admission (LDS 165120 > 163840) | admission: LDS capacity exceeded |
| `raw_preload_bad` | `enables.co` | `raw_preload_bad` | 64x1x1 / 64x1x1 (1) | rejected by init_wavefront_regs (preload past the user SGPRs) | init_wavefront_regs: preload past the user SGPRs |
| `lds_full_37wg` | `enables.co` | `lds_full` | 2368x1x1 / 64x1x1 (1) | partial, 36 waves | unsupported: workgroup 36 waits for a CU (multi-round residency) |
| `rj_nop_probe` | `rj_nop_probe_gfx950.hsaco` | `rj_nop_probe` | 64x1x1 / 64x1x1 (1) | rejected: kernel descriptor not found | no kernel in the object |
| `missing_kernel` | `vector_add.o` | `no_such_kernel` | 64x1x1 / 64x1x1 (1) | rejected: kernel descriptor not found |  |
| `rel_triton_matmul` | `triton_cdna4_matmul_dynamic_32x32x64.asm.o` | `triton_cdna4_matmul_kernel` | 64x1x1 / 64x1x1 (1) | rejected: kernel descriptor not found | relocatable ELF |
| `rel_triton_matmul_async` | `triton_cdna4_matmul_buffer_async_1024.asm.o` | `matmul_async_buffer_load_lds` | 64x1x1 / 64x1x1 (1) | rejected: kernel descriptor not found | relocatable ELF |
| `rel_triton_fa_async` | `triton_cdna4_flash_attention_buffer_async_1024.asm.o` | `flash_attention_fwd_async_buffer_kernel` | 64x1x1 / 64x1x1 (1) | rejected: kernel descriptor not found | relocatable ELF |
| `rel_triton_fa_no_async` | `triton_cdna4_flash_attention_no_async_1024.asm.o` | `flash_attention_fwd_no_async_kernel` | 64x1x1 / 64x1x1 (1) | rejected: kernel descriptor not found | relocatable ELF |
| `rel_hipkittens_16x32` | `hipkittens_bf16fp32_256_256_64_32_with16x32.asm.o` | `_Z8micro_tk13micro_globalsiii` | 64x1x1 / 64x1x1 (1) | rejected: kernel descriptor not found | relocatable ELF |
| `rel_hipkittens_32x16` | `hipkittens_bf16fp32_256_256_64_32_with32x16.asm.o` | `_Z8micro_tk13micro_globals` | 64x1x1 / 64x1x1 (1) | rejected: kernel descriptor not found | relocatable ELF |
| `gfx90a_fatbin` | `vector_add_gfx90a.o` | `vector_add` | 64x1x1 / 64x1x1 (1) | rejected: no gfx950 code object |  |
| `gfx1201_fatbin` | `vector_add_gfx1201.o` | `vector_add` | 64x1x1 / 64x1x1 (1) | rejected: no gfx950 code object |  |
| `gfx1250_fatbin` | `relocation_function_table_dispatch.o` | `main_kernel` | 64x1x1 / 64x1x1 (1) | rejected: no gfx950 code object |  |
| `gfx1250_device` | `relocation_function_table_dispatch_gfx1250.hsaco` | `main_kernel` | 64x1x1 / 64x1x1 (1) | rejected: no gfx950 code object |  |
| `gfx942_device` | `triton_cdna3_matmul_dynamic_32x32x64.hsaco` | `triton_cdna3_matmul_kernel` | 64x1x1 / 64x1x1 (1) | rejected: no gfx950 code object |  |
| `raw_bundle` | `rj_nop_probe_gfx950.bundle` | `rj_nop_probe` | 64x1x1 / 64x1x1 (1) | rejected: invalid executable | an offload bundle is not an ELF |
| `truncated` | `truncated.co` | `enables_all` | 64x1x1 / 64x1x1 (1) | rejected: invalid executable |  |
| `empty` | `empty.bin` | `enables_all` | 64x1x1 / 64x1x1 (1) | rejected: invalid executable |  |

## Unsupported

* targets other than gfx950 (the loader reports "no gfx950 code object"; `DeviceConfig.arch`
  must be gfx950), wave32, WGP mode, clusters, PM4 and the KFD queue ABI (private segment
  buffer contents, dispatch and queue pointers, the scratch wave offset of the KFD path);
* compressed offload bundles, raw `.bundle` files (not ELF), more than the first gfx950 code
  object of an executable;
* relocation: rocjitsu applies none at launch (function tables in RELATIVE64 data stay
  unrelocated), so neither does the model;
* relocatable (ET_REL) objects: their `.kd` values are section-relative (0 → "kernel descriptor
  not found" in every cdna4 `.asm.o`); `rj_nop_probe_gfx950` has no kernel;
* multi-round residency: a workgroup that does not fit while earlier workgroups are resident
  waits for a CU in rocjitsu; Lean stops there (`.placement`), and `lds_full_37wg` checks the
  resident prefix only;
* the exporter's queue, pointer and signal pages; hidden arguments a launch does not determine
  (left 0); inputs outside `LaunchInputs.check`.

## Issues

* SGPR block size (fixed by p4-wg): the mi350x CU gives each slot a 104-word SGPR block
  (`configs/gfx950_mi350x.json:74`, `sgprs_per_wf`) and rocjitsu places slot k's SGPRs at
  `104 · k`. The wave configuration now carries the CU's `sgprs_per_wf`
  (`WaveConfig.sgprsPerWf`, set by `DispatchEntry.waveConfig`), so a launched wave's SGPR block
  is the native 104 words, `roundedSgprCount` caps at 104 and `WaveIdent.Placed` holds for every
  slot (`waveIdent_placed`, `slot1_mi350x_placed`).
* With one dimension rocjitsu still multiplies the packet's y and z workgroup counts into the
  total and runs it all along x (`command_processor.cpp:4563-4570`, `:4860-4862`): `dims1_grid_y3`
  dispatches 6 workgroups for a 128-item grid, 4 of them with EXEC 0. The AQL rule says the
  unused sizes are 1; the model follows rocjitsu.

## gfx1250

The launch-state oracle for gfx1250 (`configs/gfx1250_mi455x.json`, XCD 0: 2 shader engines of
16 CUs, 64 wave slots, 128-word SGPR and 1024-register VGPR blocks per slot, 320 KiB LDS per CU).
The cdna4 exporter, fixtures, records and manifest above are unchanged.

Exporter: `oracle/launch/src/launch_export5.cpp` is `launch_export.cpp` generalised; the cdna4
manifest pins `launch_export.cpp`, which stays as it is. With its default target (gfx950) it
reproduces every cdna4 record byte for byte (61 of 61, `scripts/ci_launch_cdna5.sh`). With
`--target gfx1250` it loads the gfx1250 code object, expects `⌈items / 32⌉` waves per workgroup
(rocjitsu `kernel_wavefront_size`: gfx1250 is wave32 only), reads lanes up to the wave size, and
adds to the record: the inputs' `target` (and `cluster`), each dispatch's cluster shape and code
target, each wave's GFX12 wait counters and targets (`wait_gfx12`, `wait_target_gfx12`: dscnt,
kmcnt, tensorcnt, asynccnt, samplecnt, bvhcnt) and VGPR-MSB mode. For gfx1250 the device has the
flat apertures SimulatedKfd gives GPU 0 (as kernelrec5's, docs/o3.md "gfx1250"; the gfx950 runs
keep none). `--cluster X,Y,Z` submits the AMD extended kernel dispatch packet (cluster counts =
workgroups / cluster size per dimension, as the HIP runtime's clustered launch).

Fixtures (`oracle/launch/fixtures_cdna5.json`, written by `tools/o3/launch5.py`; objects in
`oracle/launch/objects5`, records in `oracle/launch/records5`, manifest
`inventory/isa/cdna5/launch_manifest.json`): 65 launches.
* 21 synthetic (`oracle/launch/src/enables_gfx1250.s`): every user SGPR the gfx1250 assembler
  accepts with kernarg preload, ids and info, 3 work-item id components, scratch, LDS and MODE
  on a 3-D grid with partial workgroups; packet segment sizes above the descriptor's; a 7-wave
  workgroup; 320 KiB LDS (one and 40 workgroups) and one byte over (rejected); id x only on a
  2-D grid; one dimension with a y size; 3 named barriers; 1024 VGPRs and 106 SGPRs; scratch
  over 12 waves; KERNEL_CODE_PROPERTIES 0; malformed kernarg preload; clusters 2x1x1, 2x2x2
  (3-D) and 16x1x1 and a 17-workgroup cluster (rejected); a gfx950 object, a missing kernel, a
  truncated ELF and an empty file.
* 44 from the O3 corpus (docs/o3.md, "gfx1250"): the first launch of every program and fallback
  build exactly as kernelrec5 submitted it (packet, kernarg, buffers up to 64 KiB: the
  HipKittens buffers are left out), on the device code object its recording carries.

Results: 56 reach the first instruction with every wave resident, 1 (`lds_full_40wg`) places its
last workgroups after execution began, 4 stop at the engine (`lds_over` and `cluster_17` are
not admitted, `raw_preload_bad` fails wave initialisation, `dims1_grid_y3` dispatches 6
workgroups as on cdna4), 4 fail to load; a second recording is identical.

What the records show that the cdna4 launch model does not have: workgroup ids in TTMP7-9
(rocjitsu `uses_ttmp_workgroup_ids`: no workgroup-id SGPRs), TTMP6 cluster fields and TTMP7/9
holding cluster-grid ids under a cluster launch, TTMP8 = packet id, wave id and the
grid-y/z-valid bit, cluster rank and size per wave, scratch slots
`(xcc · SEs + se) · stride + scoreboard id` (`command_processor.cpp:903-947`) with
`⌈priv · 32⌉₁₀₂₄`-byte wave slices, no s32/s33 stack SGPRs, 2048-byte LDS granules,
16-register VGPR granules, the KFD flat apertures.

Lean launch (`RjIsa/Launch`, the device `DeviceConfig.mi455x`, selected by the fixture file's
`target` gfx1250 and `device` mi455x): the cdna4 definitions are unchanged and the gfx1250 path
sits beside them.
* Descriptor: `KernelDescriptor.waveSizeOn`, `vgprsOn` (16-register granule for wave32),
  `sgprsOn` (gfx1250 does not encode SGPRs: 0 means the CU's 128 per wave), `userSgprCountOn`
  (6 bits), `initialModeOn` (no DX10_CLAMP, IEEE or DEBUG), `namedBarrierBlocks`; each has an
  `_cdna4` lemma (`rfl`) equating it with the cdna4 field.
* Admission (`admitGfx1250`): wave32 only; a cluster shape of at most 16 workgroups that tiles
  the workgroup grid (`invalidClusterShape`); at most 16 named barriers; scratch slots
  `(xcc + 1) · SEs · 512`.
* Placement (`dispatchWavesGfx1250`): unclustered workgroups use the cdna4 round-robin
  (`PlacementState.allocateBy`, equal to `allocate` on cdna4 by `allocateBy_cdna4`) with the
  2048-byte LDS granule and, under scratch, 32 slots per CU; a clustered dispatch places one
  cluster at a time on the CP's CU list (`planCluster`, rocjitsu `plan_cluster_workgroups`) and
  backs out a cluster that does not fit.
* Wave state (`initWaveGfx1250At`): TTMP6-9 (cluster-local ids and shape, cluster-grid or
  workgroup ids, packet id, wave id, grid-y/z-valid), workgroup info without the first-wave
  bit, the cluster rank and size, FLAT_SCRATCH_INIT at the wave's scratch slice, the device's
  flat apertures (`DeviceConfig.sharedApertureBase` etc., 0 on the cdna4 device), no
  workgroup-id or stack SGPRs, the gfx1250 MODE. This is the CP's per-dispatch initialisation
  that docs/state.md ("Deferred") leaves to the dispatch unit: user SGPRs and kernarg preload
  (`initUserSgprs`), work-item VGPRs (`initWorkitemIds`), the descriptor MODE
  (`KernelDescriptor.initialModeOn .cdna5`, via `admitGfx1250`), IN_TG for a workgroup of more
  than one wave (`workgroupStatus`) and the LDS window (2048-byte granules); `initWaveGfx1250At`
  gives the `WaveState (e.waveConfigGfx1250 dev)` a gfx1250 machine starts from.

`isatest_launch` compares the cdna4 fields plus each dispatch's cluster shape and code target
and each wave's GFX12 wait counters and targets and VGPR-MSB mode. Result on
`oracle/launch/fixtures_cdna5.json`: 65 fixtures, 57 launched, 7 rejected (`lds_over`
capacity, `cluster_17` cluster shape, `raw_preload_bad` preload past the user SGPRs,
`gfx950_object` no gfx1250 code object, `missing_kernel`, `truncated`, `empty`), 1 partial
(`lds_full_40wg`: workgroup 32 waits), 318 waves compared, 0 mismatches. On
`oracle/launch/fixtures.json` its output is line for line the one before the change (61
fixtures, 42 launched, 18 rejected, 1 partial, 518 waves, 0 mismatches).

Checks (`scripts/ci_launch_cdna5.sh`): the fixture file regenerates identically and the
manifest matches the tree; `isatest_launch` replays every gfx1250 fixture with no mismatch and
reports a mismatch for 15 tampered records (`tools/launch/tamper.py` sgpr, vgpr, exec, memory,
kernarg, wave, outcome; `tools/o3/tamper5.py` TTMP8, TTMP6, cluster rank, FLAT_SCRATCH, lane 31,
GFX12 wait target, dispatch cluster shape, shared aperture); the exporter is rebuilt against the pinned build and
reproduces every cdna4 and every gfx1250 record byte for byte; both manifests accept the fresh
records.
