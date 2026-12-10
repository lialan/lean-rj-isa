# O1 memory oracle: record format and `MemRequest` comparison schema

The O1 memory corpus records how the pinned rocjitsu executes single gfx950 (cdna4) memory
instructions: the 350 classes `inventory/isa/cdna4/families.json` assigns to `MEM` (SMEM, DS,
FLAT/GLOBAL/SCRATCH, the `GLOBAL_LOAD_LDS_*`/`SCRATCH_LOAD_LDS_*` forms, MUBUF, MTBUF). It is
the Phase 3 extension of O1 (docs/plan.md §3, §4 Phase 3): the recorder seeds pages and LDS,
records the prepared request, the routed accesses and the final bytes, and the Lean side compares
its `MemRequest` field by field against the schema below.

| Path | What |
| --- | --- |
| `oracle/isarec/mem/` | memory recorder: case generator (`gen.cpp`), address space (`mem_model.cpp`), harness (`harness.cpp`), request/observation fields (`request.cpp`), record writer (`record.cpp`), CLI (`main.cpp`) |
| `oracle/isarec/build_mem.sh` | builds `$ISAREC_MEM_BUILD/isarec` (default `~/rjisa-builds/isarec-mem`) against the read-only `$RJB` |
| `oracle/isarec/comparator_mem.json` | comparator options (part of the results identity) |
| `oracle/isarec/fixtures/mem/` | committed fixture shards and their manifest (CI replay) |
| `oracle/isarec/records_mem/` | full corpus shards (gitignored) |
| `inventory/isa/cdna4/o1_mem_manifest.json` | committed full-corpus manifest |
| `tools/isarec/gen_mem.py` | plan, parallel recording, shards, manifest, `check`, `check-results`, `fixtures` |
| `tools/isarec/test_identity_mem.py` | identity self-test (four violations) |
| `RjIsaTest/O1/Mem*.lean`, exe `isatest_o1_mem` | Lean replay: identity, decode, register and memory round trip, request schema |
| `scripts/ci_isarec_mem.sh` | CI step (fixtures only) |
| `scripts/isarec_mem_full.sh` | on-demand full check: build, re-record against the manifest, replay every shard |

Regenerate (on nod):

```
oracle/isarec/build_mem.sh                        # only after recorder source changes
python3 -I tools/isarec/gen_mem.py run            # full corpus + manifest
python3 -I tools/isarec/gen_mem.py fixtures       # committed fixtures + their manifest
python3 -I tools/isarec/gen_mem.py check --regen  # re-record, compare with the manifest
scripts/isarec_mem_full.sh                        # all of it plus the full Lean replay
```

## Environment

Every case runs on fresh one-slot `ComputeUnitCore`s (cdna4/gfx950, 112-SGPR block, 64 KiB LDS,
functional mode, CPU tier capped at the baseline), once per boundary. The wave is dispatched with
102 SGPRs, 512 VGPRs and ACCUM_OFFSET 256 (102/32/0 for `dst_unowned`), VMID 9, the trap handler
resolver on (TBA `0x200000`, TMA `0x300000`), and owns:

* **Address space** (`mem.layout`): a translated `GpuVm` (not the legacy VM) over the recorder's
  `MemModel`, the identity translation with 4 KiB pages. Mapped runs: code `0x100000` (rx), TBA
  (rx), TMA (r); global `0x1_0000_0000` + 16 pages (rw) with page 9 unmapped and page 13
  read-only; scratch `0x2_0000_0000` + 32 pages (rw). Everything else faults. A page-crossing
  request reaches the backing as one access per page.
* **Memory background:** byte `a` of memory is byte `a % 4` of
  `low32(splitmix64(seed + 2^62 + a / 4))`; byte `o` of the CU's LDS is byte `o % 4` of
  `low32(splitmix64(seed + 2^63 + o / 4))`. `mem.init` (address → bytes) and `mem.lds_init`
  (offset → bytes) override it. Registers use the ALU scheme (`RjIsaTest/O1/Background.lean`).
* **LDS window** `mem.lds_window` (`Wavefront::set_lds_base/size`), **scratch** lane size
  `mem.scratch_lane_size` with FLAT_SCRATCH in the frame (per-lane swizzled scratch, CDNA4
  `scratch_lane_address`), **FLAT apertures** shared `0x1000_0000_0000..0x1000_ffff_ffff`,
  private `0x2000_0000_0000..0x2000_ffff_ffff` (wave apertures, override on).
* **Injected responses** `mem.script`: data-access index (0-based, code fetches excluded) →
  `unavailable` or `faulted`; every other access completes.

## Boundaries

* `callback`: `ComputeUnitCore::execute_instruction` once on the pre-state. The class body
  prepares the `VectorMemState`/`ScalarMemState` request; no memory is accessed. Recorded: the
  request, the post-state and effects (the register part of the boundary).
* `issue` (the record's top-level boundary): `ComputeUnitCore::step()` fetches through the VM,
  executes, routes (`onAmdgpuRouteMemoryInstruction`, `onAmdgpuMemoryAccessRouted`) and completes
  the access synchronously. While the wave stays in VM_RETRY (an injected `unavailable`), `step()`
  is called again, up to `mem.max_steps` times. VM faults go to the fault reporter and the
  memory-violation handler (which declines); a terminal fault or an execution failure cancels the
  wave. A data fault's memory-violation offer carries address 0 and `is_write` false by design
  (`vm/amdgpu/compute_unit.cpp:994-1000`); the faulting address is in `faults`. A rejected access
  (rejection cause set, e.g. a misaligned FLAT/MUBUF atomic) is not offered at all. The observer snapshots the state at halt or cancellation, before the slot is released
  (`effects.exec_error` is read there, not after the reset).

## Record format (one JSON object per line)

The top level is an ALU record (`oracle/isarec/README.md`) of the **issue** boundary:
`v, corpus, class, mnemonic, family, index, seed, control, boundary ("issue"), mode,
trap_handler, cfg, flags, words, decode, decl, implicit ([]), pre, post, diff, effects`.
`effects` adds `detail` (rocjitsu's execution-error detail), `slot_released`,
`isa_diagnostics` and `load_mismatch` (the recorder's pre-state read-back check; always `""`).
`control` is `<variant>/<k>` (see Coverage).

`mem` (the case's memory setup): `layout {pages [{base, pages, perm}], page_bytes, vmid,
shared_aperture, private_aperture, lds_bytes}`, `lds_window {base, size}`, `scratch_lane_size`,
`max_steps`, `init [{addr, bytes}]`, `lds_init [{off, bytes}]`, `script [{index, outcome}]`.

`callback` and `issue` (the memory part of each boundary):

| Field | Content |
| --- | --- |
| `post`, `diff`, `effects` | callback only: the callback boundary's register part (issue's is the top level) |
| `request_tag` | `scalar` (`ScalarMemState`), `global`/`local` (`VectorMemState`), `none` (no request) |
| `request` | callback: every request field, schema order (below) |
| `request_delta` | issue: the fields that differ from the callback request, captured at the routing hook (all fields when the tag or field count differs) |
| `routed` | `MemoryAccessObservation`s in routing order (observation schema) |
| `accesses` | backing accesses in completion order (access schema) |
| `faults` | fault reporter calls `{addr, kind}` |
| `memviol` | memory-violation handler offers `{addr, is_write, issue_pc}` |
| `steps` | per `step()`: `{ret, run, pc, wait}` (`run` is `released` after a slot reset) |
| `fetches`, `translation_faults`, `execution_failures`, `aperture_violations` | counts |
| `pages_touched` | data pages materialized by the backing (code pages excluded) |
| `pages` | final bytes of the touched pages as maximal runs `{addr, bytes}` that differ from the pre-image, split at page ends |
| `lds` | final CU LDS bytes as maximal runs `{off, bytes}` that differ from the initial LDS |

Encodings: `0x`-prefixed lower-case hex for 32/64-bit values; per-lane arrays and byte strings
are unprefixed hex (lane 0 / byte 0 first); enums are their numeric values; `null` for an empty
`std::optional`.

## `MemRequest` comparison schema

`RjIsaTest.O1.MemCompare` holds the schema as data: `vectorFields`, `scalarFields`,
`observationFields`, `accessFields` (key, kind, rule; kinds in `RjIsaTest.O1.MemField`). The
recorder writes the fields in schema order; the replay requires each object's key set to equal
the schema's (a `request_delta` holds a subset) and `isatest_o1_mem` parses every value by its
kind into typed Lean values and renders it back (round trip).

**Comparison.** A Lean `MemRequest` is rendered to the schema's field list (fields the Lean type
does not model render their member initializers: `ScalarMemoryFields`,
`vm/amdgpu/mem_state.h:183-206`; `VectorMemoryFields`, `:297-487`; the `VectorMemState`
members, `:491-517`) and compared field by field with the record's callback `request`
(`MemCompare.compareFields`). Rules:

* `exact`: the value prepared by the class body (`execute_impl`); must be equal, all 64 lanes of
  per-lane arrays included. Inactive lanes are deterministic: 0, except `per_lane_lds_addr`
  (`0xffffffff` for lanes without an LDS write in GLOBAL/SCRATCH_LOAD_LDS and MUBUF `lds`
  loads) and `DS_CONDXCHG32_RTN_B64`'s `per_lane_addr`, which the body rewrites for every lane
  (`generated/cdna4/ds_exec.cpp:3552-3554`).
* `pipeline`: set by the CU or memory pipeline after the body, so not part of the Lean
  `MemRequest`: at the callback boundary it must equal its reset value; at the issue boundary it is
  compared through `request_delta`. `issue_pc` (`compute_unit.cpp:4101`), `routed_issue_info`
  (`compute_unit.cpp:1985-1990`), `translated` (`compute_unit.cpp:3935`,
  `memory_pipeline.cpp:1007`), `buffer_residency_checked`/`buffer_missing_lanes`
  (`memory_pipeline.cpp:2199,2233`), `response_data`/`ds2_response_data` (completion data).

Vector request (`VectorMemState`, tags `global`/`local`), in record order:

| Kind | Fields |
| --- | --- |
| hex64 | `lane_mask`, `exec_mask`, `flat_local_lane_mask`, `flat_dds_lane_mask`, `flat_local_oob_lane_mask`, `ds_oob_lane_mask`, `ds2_oob_lane_mask`, `buffer_missing_lanes`ᵖ, `scratch_lane_mask`, `issue_pc`ᵖ, `address_range_violation_lanes` |
| hex32 | `block_dword_mask`, `buffer_format`, `buffer_selectors`, `image_store_component_mask`, `lds_base`, `cluster_mcast_mask` |
| nat | `wf_size`, `dst_reg_base`, `elem_size`, `num_elems`, `mtype`, `wait_counter_type`, `buffer_format_encoding`, `buffer_components`, `scratch_addr_stride`, `scratch_swizzle_unit`, `scratch_addr_base_offset`, `packed_denorm_mode`, `atomic_denorm_mode`, `atomic_lds_denorm_mode`, `wg_id`, `wf_id`, `transpose`, `lds_stack_inputs`, `lds_stack_size`, `lds_stack_flags`, `ds2_dst_reg_base` |
| int | `flat_aperture_offset` |
| bool | `is_block_transfer`, `is_load`, `flat_memory_violation`, `gds`, `gds_addresses_normalized`, `ds_memviol`, `buffer_residency_checked`ᵖ, `buffer_tfe`, `non_temporal`, `request_force_l1_bypass`, `sign_extend`, `buffer_d16`, `check_texel_residency`, `image_srgb`, `image_bc_format`, `image_sampling`, `scratch_swizzle`, `requires_scratch_backing`, `d16_hi`, `d16_lo`, `atomic_legacy_minmax`, `atomic_minmax_snan_wins`, `atomic_source_nan_first`, `lds_dword_extend`, `lds_dst`, `lds_src`, `lds_per_lane_addr`, `cluster_multicast`, `ds_src2`, `ds2_active` |
| atomic op name | `atomic_op` (`atomic_op.h` order: `NONE SWAP CONDXCHG32 CMPSWAP MSKOR ADD SUB SUB_CLAMP COND_SUB WRAP RSUB SMIN UMIN SMAX UMAX AND OR XOR INC DEC FCMPSWAP FADD PK_ADD_F16 PK_ADD_BF16 FMIN FMAX APPEND CONSUME BARRIER_ARRIVE ORDERED_ADD`) |
| optional hex64 / hex32 | `flat_local_allocation_end` / `gds_m0` |
| object or null | `routed_issue_info`ᵖ `{obligations [[counter, class, increment]], exec_masked, counts_with_empty_exec}`, `lds_allocation {begin (hex32), end (hex64)}`, `gds_register {operand, logical_wave, index, flags, crawler_increment, ordered, subtract}`, `ordered_count {result_lanes, address, value, exchange, release}` |
| object | `decoded_buffer_format {widths [4 nats], number}`, `translated`ᵖ `{initialized, requests, access}` |
| 64 lanes | `per_lane_addr` (16 digits), `ds2_per_lane_addr` (16), `per_lane_lds_addr` (8), `per_lane_lds_src_bytes` (2), `image_bc_texels` (2) |
| hex64 list | `element_lane_masks` |
| name list | `aux_state` (which image/BVH side states are attached) |
| bytes | `store_data`, `ds2_store_data`, `response_data`ᵖ, `ds2_response_data`ᵖ |

ᵖ = rule `pipeline`; every other vector field is `exact`.

Scalar request (`ScalarMemState`, tag `scalar`): `addr` (hex64), `request_force_l1_bypass`,
`translation_probe`, `memviol` (bool), `dst_register {storage, index, width}`, `num_dwords`,
`elem_size` (nat), `sign_extend`, `is_load` (bool), `atomic_op`, `mtype`, `wait_counter_type`
(nat), `load_dword_mask` (hex32), `response_data`ᵖ, `store_data` (16 words of 8 digits),
`translated`ᵖ.

Routed observation (`MemoryAccessObservation`, all `exact` against the Lean memory system):
`mnemonic`, `operation`, `addressing`, `pc`, `process_id`, `wavefront_id`, `route`,
`decoded_space`, `normalized_to_local`, `is_load`, `atomic_op`, `mtype`, `wait_counter`,
`wavefront_size`, `element_size_bytes`, `elements_per_lane`, `active_lane_mask`,
`architectural_exec_lane_mask`, `valid_lane_mask`, `request_lane_mask`,
`ordered_count_result_lane_mask`, `scratch_lane_mask`, `flat_local_lane_mask`,
`flat_dds_lane_mask`, `flat_local_oob_lane_mask`, `flat_local_allocation_end`,
`scratch_element_stride_bytes`, `non_temporal`, `force_l1_bypass`, `lds_destination`,
`addresses`, `pre_routing_addresses`, `element_lane_masks`, `secondary_addresses`,
`image_sample_footprints`, `lds_allocation`, `lds_source_addresses`, `ds_suppressed_lanes`,
`ds2_suppressed_lanes`.

Backing access (completion order, all `exact`): `op` (`read write atomic_load atomic_store
cmpxchg atomic_modify`), `kind` (`read execute atomic`, or `""`), `addr`, `size`, `outcome`
(`complete unavailable faulted malformed revoked`), `injected`, `data` (read: bytes returned;
write: bytes written; atomics: old value), `data2` (atomics: new/desired), `expected`,
`exchanged`, `vmcnt`, `lgkmcnt` (the wave's counters at the access).

What a full comparison of a memory record covers (`oracle/isarec/comparator_mem.json`): the
callback request (`exact` fields); the callback and issue register parts as in O1 (post-state,
effects, execution error); at the issue boundary the request delta, the routed observations, the
access sequence with its data and counters, faults, memory-violation offers, steps, counts, the
final page runs and the final LDS runs. Exact in modes 2 and 3; in modes 0, 1 and 7 a NaN
allowance hook may admit differing NaN payloads of the class's declared format (off until a unit
enables it per class). Until a Phase 3 unit gives memory classes a Lean form, every memory
record's verdict is `not-started` (`isatest_o1_mem` fails if a memory class gains an `ExecFn`
form before the memory comparison is wired).

## Coverage

`control` variants per family (each class gets every variant that applies to it; `/k` numbers
seeds of one variant):

* DS: `basic full exec_zero single same_addr pairs contig misaligned window oob wrap acc alias
  gds`, `ds2_same` (two-address forms), `exec_partial` (transposes), `fp`/`mode_reg` (FP forms:
  semantics modes 0/1/2/3/7, MODE denormal/round bits).
* FLAT/GLOBAL/SCRATCH: `flat_global flat_lds flat_private flat_mixed flat_null global
  global_saddr global_neg scratch_vaddr scratch_saddr scratch_both scratch_oob` (FLAT encodings
  per segment), `full exec_zero single page_cross misaligned fault_hole fault_ro fault_unmapped
  retry retry2 inject_fault acc alias dst_unowned contig cache_bits`, atomics `same_addr pairs
  noret`, `fp`/`mode_reg`.
* GLOBAL/SCRATCH_LOAD_LDS: `basic full exec_zero single saddr page_cross misaligned fault_hole
  fault_unmapped retry inject_fault scratch_saddr scratch_both scratch_oob window lds_oob
  cache_bits`.
* MUBUF/MTBUF: `basic full raw offen idxen both soffset_inline oob oob_index swizzle add_tid
  dfmt0 lds` plus the FLAT global edge set; formats `fmt fmt_float` (valid and invalid
  dfmt/nfmt pairs), `fp`/`mode_reg`.
* SMEM: `imm soffset both sgpr_offset neg misaligned alias retry inject_fault cache_bits
  page_cross fault_hole fault_ro oob` (S_BUFFER), `noret` (atomics).

Native rejections recorded as such: GDS DS forms (callback `unimplementedInstruction`, no request,
issue cancelled), 64-bit FLAT atomics to private memory (`unsupportedOperandValue`,
`memory_pipeline.cpp:2255-2261`), invalid buffer formats (`unsupportedOperandValue`).

## cdna5 (gfx1250)

The gfx1250 memory corpus is the same oracle for the cdna5 inventory (Phase 8): the 370 classes
of `inventory/isa/cdna5/forms.jsonl` whose `memory` is set (SMEM 20, VDS 123, VGLOBAL 84 of which
12 async/cluster LDS forms, VFLAT 61, VBUFFER 58, VSCRATCH 24) plus the two VIMAGE tensor-DMA
classes 1447 `TENSOR_LOAD_TO_LDS` / 1448 `TENSOR_STORE_FROM_LDS`, whose forms carry no `memory`
record although they move data between global memory and LDS (372 classes). The class list comes
from forms.jsonl alone (no `families.json` dependency). cdna4 is untouched: its recorder,
generator, manifests and fixtures are byte for byte those above.

| Path | What |
| --- | --- |
| `oracle/isarec/mem/cdna5/` | gfx1250 memory recorder, self-contained (no includes from `oracle/isarec/mem/`): same file split as cdna4 |
| `oracle/isarec/build_mem_cdna5.sh` | builds `$ISAREC_MEM_CDNA5_BUILD/isarec`; `ISAREC_MEM_CDNA5_BUILD` is required and must be a private directory: the shared `~/rjisa-builds/isarec-mem-cdna5` (which `gen_mem.py --arch cdna5` reads when the variable is unset) is refused unless `ISAREC_ALLOW_SHARED=1` (the integrator) |
| `tools/isarec/gen_mem_cdna5.py` | the generator (`gen_mem.py --arch cdna5 run/check/fixtures/check-results/plan/digest`) |
| `oracle/isarec/comparator_mem_cdna5.json` | comparator options (cdna4's plus the `deferred.*` fields) |
| `oracle/isarec/fixtures/cdna5/mem/`, `oracle/isarec/records_mem_cdna5/` | fixtures (committed), full corpus (gitignored) |
| `inventory/isa/cdna5/o1_mem_manifest.json` | committed full-corpus manifest |
| `tools/isarec/test_identity_mem_cdna5.py` | identity self-test (six violations: input, record, shard, comparator, tensor form, recorder source) |
| `scripts/ci_isarec_mem_cdna5.sh` | CI: manifest, fixtures, identity self-test, structural validation of every fixture record (no Lean replay yet) |
| `scripts/isarec_mem_cdna5_full.sh` | on demand: build (in the required private `$ISAREC_MEM_CDNA5_BUILD`), re-record, compare with the manifest (`--update` rewrites it) |

```
oracle/isarec/build_mem_cdna5.sh
python3 -I tools/isarec/gen_mem.py --arch cdna5 run --jobs 8
python3 -I tools/isarec/gen_mem.py --arch cdna5 fixtures --jobs 8
scripts/ci_isarec_mem_cdna5.sh
```

**Environment.** A fresh one-slot `ComputeUnitCore` per boundary: `IsaFamily::Cdna5`,
`ROCJITSU_CODE_TARGET_GFX1250` (decoder GFX1250), 128-SGPR block, 1024 VGPRs per wave, 64 KiB
LDS, functional mode, CPU baseline, every semantics mode. The wave is wave32, dispatched with 106
SGPRs and 1024 VGPRs, no AGPRs (`cfg.accum` 0; `dst_unowned` uses 106/32/0). Address space,
memory background, injected responses and boundaries are the cdna4 ones; scratch is swizzled by
dword for 32 lanes (`base + (offset / 4) * 128 + lane * 4 + offset % 4`, 4 KiB per lane,
`scratch_lane_size` 2048), FLAT private addresses are lane-encoded (`scratch_base + offset`,
lane in address bits 56:52), and the shared aperture's upper half (offset bit 31) is the DDS
window. Class id = index in `cdna5::execution_backend()`; a case is kept only if its words decode
to the intended class.

**Record.** The cdna4 record with `"arch":"cdna5"` right after `"v":1`. Registers: VGPRs have 32
lanes (256 hex digits); locations run `v0..v1023` (bank `b` register `r` is `v(256 b + r)`);
SGPRs are declared `s0..s105` only; no AGPRs. Register background key of VGPR `r` lane `l` is
`0x10000 + 32 r + l` (SGPR `i`: `i`, TTMP `i`: `0x100 + i`). `exec` and `vcc` are the raw 64
bits; their upper halves are random in every case and must be preserved. `frame` appends
`trap_ctrl`, `excp_flag_user_extra`, `xnack_state_priv`, `xnack_mask`, `sched_mode`; `misc`
appends `setreg_msb_hazard`. The request, observation and access schema is unchanged (per-lane
arrays keep 64 entries; lanes 32..63 are inactive). `callback.request` is `{}` for the tensor
classes (they issue no `MemRequest`; their accesses happen inside the instruction body under
TENSORCNT, recorded at the issue boundary like every other access).

**VGPR MSBs.** MODE[19:12] holds a 2-bit bank per operand role (dst@12, src0@14, src1@16,
src2@18); a VGPR operand is `number + 256 * bank`, continuing linearly for tuples. Roles
(rocjitsu, matching LLVM's `getVGPRLoweringOperandTables`): VDS `addr` src0, `data0` src1,
`data1` src2, `vdst` dst; VGLOBAL/VFLAT/VSCRATCH `vaddr` src0, `vsrc` src1, `vdst` dst (the
async LDS-address operand: `vdst` for loads, `vsrc` for stores); VBUFFER `vaddr` src0, `vdata`
dst for loads, stores and atomics. Variants: `msb/0..2` put every role in bank 1..3, `msb/3`
draws random banks (not all 0); `msb_span` encodes a multi-dword destination (else store data)
at 255 so the tuple crosses into the next bank, the address sharing that bank. MODE's low bits
start at 0x0f0 (RNE, denormals kept); FP variants use 0x0f0, 0x000, 0x0c0, 0x0ff.

**Deferred gate** (`control` `gate_deferred/k`, every `CLUSTER_LOAD_ASYNC_TO_LDS_*` class). The
wave gets cluster info (`Wavefront::set_cluster_info(rank, size)`); the CU gets
`ClusterOperations` whose `lds_targets` returns one target per selected rank below the size (the
issuing rank is this CU's workgroup; the others have no CU) and a recorder-owned
`ClusterLdsMulticastEngine` that holds every submitted transaction and returns `Deferred`. M0[15:0]
is the multicast mask, M0[31:16] random; the code is the instruction then `S_WAIT_ASYNCCNT 0`.
k = 0: rank 1 of 4, mask selects rank 1 (and random peers); 1: rank 0 of 2, mask 0b11; 2: rank 2
of 4, mask 0b1011 (does not select the issuing rank); 3: cluster size 1 (downgrade to a direct
LDS write, no transaction). After the issue boundary the recorder steps twice (the wave reaches
the wait), delivers every held transaction as the immediate engine would (only the issuing
workgroup's LDS, only if the mask selects the source rank or is 0) and runs its completion, then
steps until the wave runs past the wait (at most 3 steps). The record gains `deferred`:

| Field | Content |
| --- | --- |
| `cluster` | `{rank, size}` |
| `tail` | code words after the instruction |
| `targets_calls` | `lds_targets` calls `{dispatch_id, wg_id, mask, returned}` |
| `submits` | held transactions: `dispatch_id, source_wg_id, source_cluster_rank, source_lds_base, mcast_mask, source_rank_selected, wait_counter_type, bytes_per_lane, wf_size, lane_mask, per_lane_addr, per_lane_global_addr` (64 × 16 digits), `per_lane_lds_addr` (64 × 8), `payload`, `targets [{cu (self/none/other), wg_id, lds_base, cluster_rank}]`, `completion` |
| `wait_steps` | the two steps after issue `{ret, run, pc, wait}` |
| `at_wait`, `at_wait_diff`, `lds_at_wait` | state at the wait, its diff against the issue post-state, LDS runs against the initial LDS |
| `delivered`, `bytes_written` | transactions delivered, LDS bytes the delivery wrote |
| `after_steps`, `after`, `after_diff`, `lds_after` | steps after delivery, state, diff against `at_wait`, LDS runs against the LDS at the wait |

Native results: with a multicast (k 0..2) the issue leaves ASYNCCNT at 1 and the wave in
`waitcnt` at the wait; delivery writes the active lanes' bytes into the issuing workgroup's LDS
when its rank is selected and nothing when it is not (k 2), and in both cases completion drops
ASYNCCNT to 0 and the next step runs again (executing the instruction after the wait). k 3
writes the LDS at issue, leaves ASYNCCNT at 0, calls neither `lds_targets` nor the engine, and
the wait passes immediately.

**Coverage.** `control` variants (every class gets the ones that apply):

* VDS: `basic full exec_zero single same_addr pairs contig misaligned window oob wrap alias`,
  `ds2_same`, `exec_partial` (transposes), `msb msb_span`, `fp mode_reg`.
* VGLOBAL: `global global_saddr global_neg global_bigoff scale_offset full`, the FLAT global edge
  set (`exec_zero single page_cross misaligned fault_hole fault_ro fault_unmapped retry retry2
  inject_fault alias dst_unowned contig cache_bits`, atomics `same_addr pairs noret`),
  `block_m0` (BLOCK), `exec_partial` (transposes), `msb msb_span fp mode_reg`; ADDTID: `addtid
  full exec_zero single fault_hole retry inject_fault cache_bits global_neg msb`.
* VGLOBAL_LDS (async/cluster LDS): `async full saddr exec_zero single window lds_oob lds_wrap
  page_cross misaligned fault_hole fault_unmapped fault_ro retry inject_fault cache_bits msb`
  (no multi-dword VGPR operand, so no `msb_span`), cluster `mcast` and `gate_deferred`.
* VFLAT: `flat_global flat_saddr global_neg flat_lds flat_dds flat_private flat_mixed flat_null
  full`, the FLAT global edge set, `msb msb_span fp mode_reg`.
* VSCRATCH: `scratch_vaddr scratch_saddr scratch_both scratch_neg scratch_oob scale_offset full
  exec_zero single misaligned retry retry2 inject_fault alias dst_unowned same_addr cache_bits
  block_m0 msb msb_span`.
* VBUFFER (CDNA5 descriptor: 57-bit base, 45-bit NUM_RECORDS, stride, stride scale, swizzle,
  OOB_SELECT, TYPE): `basic full raw offen idxen both soffset_null soffset_m0 oob oob_index
  oob_select stride_scale swizzle type_nonbuffer neg_ioffset raw_cross tfe`, the FLAT global
  edge set, `msb msb_span fp mode_reg`.
* SMEM (loads only on gfx1250): `imm soffset both soffset_m0 neg scale_offset misaligned alias
  retry inject_fault cache_bits page_cross fault_hole fault_unmapped`, S_BUFFER `oob
  buffer_stride`; last (so the earlier cases keep their indices) the misaligned register tuples
  that set `MISALIGNED_SCALAR_DATA` (`smem.cpp:74,112`; a static ISA diagnostic, P153):
  `sdata_misaligned/0..1` (data at s17 / s19, multi-dword loads) and, for S_BUFFER,
  `sbase_misaligned` (the descriptor at s[34:37], sbase field 17).
* VIMAGE_TENSOR: 2D dense tiles, D0 in s[40:43], D1 in s[48:55], D2/D3 NULL: `tensor/0..3`
  (data sizes 1/2/4/8 bytes), `tensor_oob tensor_null tensor_fault tensor_lds_oob tensor_window
  tensor_retry`.

Not driven, and why: FLAT DDS (`flat_dds`) reaches rocjitsu's "CDNA5 FLAT DDS backing is not
implemented" (`memory_pipeline.cpp:2188-2189`), so every such case records the native
cancellation; other cluster workgroups' LDS (targets without a CU: one CU per harness) and the
cluster barrier/signal operations; tensor gather mode, 3D-5D tiles (D2/D3), padding and
iteration (the 2D D0/D1 subset only); monitor state of `*_LOAD_MONITOR_*` (recorded as loads);
GDS (no gfx1250 forms).
