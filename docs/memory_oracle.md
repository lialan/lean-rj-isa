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
