# Memory requests and memory forms (Phase 3, unit p3-req)

Plan §2.4 splits a memory instruction in two. The class body prepares a request: per-lane
addresses, element size and count, `dst_reg_base`, store data, atomic op, mtype and counter.
`Memory.complete` performs it. This document covers the request half: the Lean request type, how a
memory body returns it, where memory forms are registered, how a U-ADDR unit adds a class, how O1
compares requests at the callback boundary, and a proposed `Memory.complete` interface for
U-MEMSYS. The O1 corpus and the comparison schema are in `docs/memory_oracle.md`.

## Request model (`RjIsa/Mem/Request.lean`)

`MemRequest` mirrors the O1 recorder's `request_tag`:

| constructor | C++ | pipeline |
|---|---|---|
| `scalar (r : ScalarReq)` | `ScalarMemState` | SMEM |
| `global (r : VectorReq)` | `VectorMemState(GLOBAL_MEM)` | FLAT/GLOBAL/SCRATCH, MUBUF, MTBUF |
| `local (r : VectorReq)` | `VectorMemState(LOCAL_MEM)` | DS |

A body that returns before `set_data` hands over no request (tag `none`). `MemRequest.vector p r`
builds the vector request on a `Pipeline` and `VectorReq.init p` is the member initializers with
`LGKMCNT` on the local pipeline.

**Fields.** `ScalarReq` and `VectorReq` have one typed field for every schema `exact` field
(`RjIsaTest.O1.Mem` `scalarFields`/`vectorFields`) that a cdna4 body can set, in schema order.
Defaults are the C++ member initializers (`Upstream:` lines for `mem_state.h`). The atomic op is
the shared `RjIsa.Mem.AtomicOp` (U-ATOM), and `decoded_buffer_format` /
`buffer_format_encoding` are U-BUFFMT's `RjIsa.Mem.BufFmt.Format` / `BufFmt.Encoding`.

**Representations.**
- Lane masks are `BitVec 64`, one bit per lane, like the C++ `uint64_t`.
- Per-lane arrays are `Vector _ 64`, element `l` for lane `l` (`std::array<_, 64>`).
- Byte data (`store_data`, `ds2_store_data`) is `Array (BitVec 8)`, byte 0 first, sized by the
  body (`std::vector<uint8_t>`). The scalar `uint32_t[16]` is `Vector (BitVec 32) 16`.
- `dst_reg_base` and `ds2_dst_reg_base` are `Option Nat`: `some` unified VGPR index (AccVGPR `n`
  is `256 + n`) relative to the wave's VGPR allocation when the body sets them, `none` when it
  does not (the C++ initializer 0). The renderer and a wire encoder add `vgpr_alloc().base`.
- Enums are inductives in C++ declaration order; `value` is the enumerator value.

**Fields not in the Lean type.** No cdna4 body sets them, and every callback record of the full
memory corpus (8374 records) holds their initializer, so the O1 renderer writes the initializer
(`RjIsaTest.O1.MemCompare.vectorFieldVals`, `scalarFieldVals`):
- vector: `block_dword_mask`, `is_block_transfer`, `flat_local_lane_mask`,
  `flat_dds_lane_mask`, `flat_local_oob_lane_mask`, `ds_oob_lane_mask`, `ds2_oob_lane_mask`,
  `flat_memory_violation`, `flat_aperture_offset`, `flat_local_allocation_end`, `lds_allocation`,
  `gds`, `gds_addresses_normalized`, `ds_memviol`, `gds_register`, `buffer_tfe`,
  `request_force_l1_bypass`, `check_texel_residency`, `image_store_component_mask`, `image_srgb`,
  `image_bc_format`, `image_sampling`, `scratch_swizzle_unit`, `lds_src`, `cluster_multicast`,
  `cluster_mcast_mask`, `lds_stack_inputs`, `lds_stack_size`, `lds_stack_flags`, `gds_m0`,
  `ordered_count`, `ds_src2`, `address_range_violation_lanes`, `image_bc_texels`,
  `per_lane_lds_src_bytes`, `aux_state`;
- scalar: `request_force_l1_bypass`, `translation_probe`, `memviol`.

A unit whose class sets one of them adds the field to the type, in schema order, and to the
renderer. The `pipeline` fields (`issue_pc`, routing, translation, residency, response data) are
set after the body and are never part of the request.

**How a body returns it.** `Result.mem : Option MemRequest` carries the request. At the callback
boundary `Step.executeInstruction` passes it to `Effects.mem`. A memory body writes no register
at the callback (loads write their results at completion), so its `writes` are `[]` or an
execution error. Two C++ steps around the class callback, both inside the callback boundary
(`ComputeUnitCore::execute_instruction`), so the recorded callback request already shows them:
- `qualifyCdna4MemoryDestination` (`execute_instruction_locked`, `compute_unit.h:1716-1718`,
  after the callback): on cdna4 a vector load into VGPRs whose result registers the wave does
  not own and allocate is nullified (`exec_mask`, `lane_mask` and `element_lane_masks` cleared).
  This is a compute-unit step, not part of the body: `Step.executeInstruction` applies
  `qualifyMemRequest c` to `Result.mem`, so bodies must not apply it. `route_memory_inst`
  repeats it at issue (`compute_unit.cpp:1828-1829`), which is idempotent.
- `emptyMaskIfOutOfRange c dsts body` (`execute_with_backend`, inside the callback): on cdna2-4,
  when a destination
  VGPR operand lies outside the allocated bank, the body runs with EXEC 0
  (`execute_with_empty_memory_mask`). `dsts` lists each destination operand as (unified index,
  `max 1 (bits / 32)` registers), from the generated constructor's `dst_operands_`.

## Registry layout

`tools/inventory/families.py` splits the memory classes by encoding. `families.json` and
`RjIsa/Exec/FamilyAssign.lean` are generated from it:

| family | encodings | letter | classes | file |
|---|---|---|---|---|
| `MEM_SMEM` | SMEM | K | 74 | `RjIsa/Exec/Families/MemSmem.lean` |
| `MEM_DS` | DS | D | 122 | `RjIsa/Exec/Families/MemDs.lean` |
| `MEM_FLAT` | FLAT (flat/global/scratch by `seg`, `*_LOAD_LDS`) | G | 66 | `RjIsa/Exec/Families/MemFlat.lean` |
| `MEM_BUF` | MUBUF, MTBUF | B | 88 | `RjIsa/Exec/Families/MemBuf.lean` |

`DS_NOP`, `BUFFER_WBL2` and `BUFFER_INV` are not memory classes; they stay in SCTRL.

- Each family file has the Phase 2 shape: `table : Nat → Option Cdna4.Form` and `classes`. A
  memory form has `isValu := false`, `isSalu := false`, and `vskip` = the encoding's
  `VSKIP_AFFECTED` (DS, MUBUF, MTBUF, FLAT; not SMEM).
- `RjIsa.Exec.Table`:
  - `memFamilies` and `memFamilyNames` list the four tables;
  - `forms` covers ALU and memory classes;
  - `coveredClasses` stays the ALU list;
  - `memClasses` lists the memory classes with a form;
  - the FFI backend serves both (`RjIsaFfi.Cdna4.servedClasses`), a memory class with its
    request as a wire record (docs/ffi.md, "Memory requests").
  - The guards check family assignment, that no class is listed twice, and that exactly the
    listed classes have a form.
- Address glue (`RjIsa/Glue/Mem*.lean`, `Upstream:` provenance), in two phases: a read program
  (`*InputsP`) and a pure address function. Lemmas and the O1 comparison work on the pure part.
  - `MemVector`: Mtype, VGPR regions, store payloads, `rejectVectorMemoryAccess`,
    `prepareLdsDestination`, `qualifyCdna4MemoryDestination`, `emptyMaskIfOutOfRange`.
  - `MemScalar`: scalar selectors and ranges.
  - `MemSmem`: `smemCalculateAddressP`.
  - `MemFlat`: `flatAddresses`.
  - `MemDs`: `dsAddresses`.
  - `MemBuf`: `mubufAddresses`, `mtbufAddresses` (MUBUF's for a format opcode), and the
    buffer-format request fields (`prepareBufferFormatP`, `withPrep`, `formatStoreDataP`).
- Bodies are hand-written in `RjIsa/Exec/Hand/Cdna4/Mem/{Common,Smem,Flat,Ds,Buf}.lean`.
  `Common` reads the encoding fields (`smemFields`, `flatFields`, `dsFields`, `mubufFields`).
  Each file has shape-level bodies (`smemLoad n`, `flatLoad n`, `flatStore n`, `dsStore n`,
  `mubufLoad n payload stride`) and one-line class bodies on top of them.

**Why the bodies are hand-written.** `execspec.jsonl` has 8 memory shapes, but the shape only
names the address call. The rest of each body varies class by class: guards (GDS, `return_if`,
the format `reject`), data-register reads, d16/sign extension, buffer formats, LDS destinations,
dual DS addresses, and atomics. The mechanical part, the address calculation, is shared glue
already. A generator would have to model every `parts` statement of every body. Shape-level hand
bodies keep each class at one line and let the four U-ADDR units work independently.

## Adding a class (U-ADDR template)

Take `flat_load_dwordx2` as the example; the steps are the same for every group.

1. **Read upstream.** Read the class's `execspec.jsonl` row (shape, guards, `parts`), its body in
   `generated/cdna4/<enc>_exec.cpp`, and its constructor in `generated/cdna4/<enc>.cpp`. The
   constructor gives the destination operands and their widths, and the memory issue info.
2. **Body.** Add it in `RjIsa/Exec/Hand/Cdna4/Mem/<Group>.lean`, on a shape-level body when one
   fits:

   ```lean
   /-- `FlatLoadDwordx2Flat::execute_impl`. -/
   def flatLoadDwordx2 (c : WaveConfig) (i : FlatFields) : Body := flatLoad c 2 i
   ```

   - New behaviour goes into the shape body or the glue, with `Upstream:` lines.
   - A load with VGPR destinations runs under
     `emptyMaskIfOutOfRange c [(unifiedVgpr i.acc i.vdst, n)]`. The width is the operand's
     declared bits / 32 (no TFE dword).
   - Hand the request over with `vectorResult p d`, or `.scalar` for SMEM. Do not qualify the
     destination in the body: `Step.executeInstruction` does it after the body.
   - Native rejections report the same execution error and hand over no request: the GDS DS
     forms report `.unimplementedInstruction`, and invalid buffer formats report
     `.unsupportedOperandValue`.
3. **Register.** Add a `table` arm and the id to `classes` in the family file. The `Table`
   guards check both.
4. **Lemmas** (`RjIsa/Verify/MemPilot.lean`, `MemAddr.lean`):
   - an `*_noRegWrites` lemma for the class body (`no_reg_writes` closes it), and an arm in
     `memForm_of_mem<Family>`;
   - a `ReqMasks` lemma for a new shape body;
   - a per-lane address theorem for a new addressing mode.
5. **Replay.** Run `scripts/isarec_mem_full.sh`. It replays the full corpus and rewrites
   `inventory/isa/cdna4/o1_mem_verdicts.json`.
   - Every record of the class must pass at the callback boundary.
   - Then run `python3 -I tools/isa_status.py`.
   - Run `python3 -I tools/check_lean_citations.py "$RJ" --update`.
   - Run `scripts/ci.sh`.
   - The CI fixture replay (`scripts/ci_isarec_mem.sh`) refuses a form that the committed verdict
     file was not written for.

**Split of the remaining 345 classes.** The counts come from `forms.jsonl` `memory`:

| unit | remaining | loads | stores | atomics | shapes and pieces to add |
|---|---|---|---|---|---|
| SMEM | 73 | 12 | 9 | 52 | `smem_calculate_address` (all). To add: multi-dword destinations, `s_buffer_*` through `scalarBufferAddressP` (ported, not yet exercised), `s_scratch_*` (offset × 64), store data from SDATA, atomics (`AtomicOp`, all-or-nothing `load_dword_mask`). |
| DS | 121 | 23 | 12 | 86 | `ds_calculate_addresses` (106). To add: `vdst` loads (B64/B96/B128, d16 hi/lo, sign extension), returning atomics, the cdna4 LDS transposes. `mem:vector:inline` (12): `write2`/`write2st64`, `wrxchg2*`, `*_addtid` (M0), `consume`/`append`. `calculate_addresses` (4): `read2`/`read2st64`, the dual-address request (`ds2_*`). Every DS body has the GDS guard. |
| FLAT | 64 | 25 (12 `*_LOAD_LDS`) | 7 | 32 | `flat_calculate_addresses` (all). The three segments and SADDR/VADDR are ported. To add: byte/short/x2-x4 sizes, d16, sign extension, atomics, and `*_LOAD_LDS` through `prepareLdsDestination` (M0). |
| BUF | 87 | 30 | 25 | 32 | `mubuf_calculate_addresses` (54): raw loads/stores/atomics and LDS loads; the address path, swizzle, ADD_TID and bounds are ported. `mubuf_calculate_addresses:format` (18) and `mtbuf_calculate_addresses:format` (16) need buffer formats (`buffer_format`, `decoded_buffer_format` from `BufFmt.decode`, selectors, components, d16) and the 34 `reject` guards (`unsupportedOperandValue`), shared with U-BUFFMT. |

Atomic classes also need U-ATOM's `AtomicOp` fields (denorm modes, min/max NaN rules).

## O1 callback comparison

`isatest_o1_mem` replays every record:
- identity, Lean decode, and the register round trip at both boundaries;
- the memory round trip (`docs/memory_oracle.md`);
- the verdicts.

At the **callback** boundary, a class with a form in `Table.memClasses` gets
`MemCompare.verdictMemCallback`:
1. The pre-state takes the record's memory setup (`withMem`: LDS window, scratch lane size,
   apertures). `Step.executeInstruction` runs on it through the full table.
2. The register part is compared as in the ALU replay (`RjIsaTest.O1.Compare`): full post-state,
   execution error and effects.
3. The Lean request is rendered in the schema (`renderRequest`: tag, then every `exact` field in
   schema order, all 64 lanes, VGPR bases made absolute). It is compared with the record's
   callback `request` (`compareRequest`).

Inactive lanes are deterministic: the bodies leave their initializers. A body that ends in a model
gap is counted as `gap`. Classes without a form are `not-started`. The **issue** boundary is
`not-started` for every class until U-MEMSYS.

`--results` writes the verdicts per boundary, per class (`classes`) and per control variant
(`controls`, `<class>/<variant>`), plus `mem_classes`. `tools/isarec/mem_verdicts.py` checks
them:
- no failures;
- every record of a class with a form passes at the callback boundary;
- every other class is `not-started`;
- issue is `not-started`.

`scripts/isarec_mem_full.sh` runs the check over the full corpus (`--all-forms`) and writes
`inventory/isa/cdna4/o1_mem_verdicts.json`. `tools/isa_status.py` reports from that file: each
memory class gets `memory.callback`, `memory.issue` (`pass | gap | fail | not-started`) and
`memory.records`, and `reports/isa/status.md` gets a per-encoding table. `scripts/ci_isarec_mem.sh`
checks the fixture replay against the committed file (`--expect`).

Pilot (full corpus, 8374 records):

| class | form | records | callback pass |
|---|---|---|---|
| 180 | `s_load_dword` | 13 | 13 |
| 1241 | `ds_write_b32` (including GDS: `unimplementedInstruction`, no request) | 16 | 16 |
| 1374 | `buffer_load_dword` (offen/idxen, swizzle, ADD_TID, bounds, LDS, `dst_unowned`) | 33 | 33 |
| 1448 | `flat_load_dword` (every `seg`, SADDR/VADDR, private aperture) | 33 | 33 |
| 1456 | `flat_store_dword` | 33 | 33 |

The other 345 classes (8246 records) are `not-started`, and the issue boundary is `not-started`
for all 8374 records.

**Lemmas** (`RjIsa/Verify/MemPilot.lean`, `MemAddr.lean`):
- Every memory form writes no register at the callback (`memFamilies_memForm`). The ExecSpec write
  set of a memory class is empty, so this is the "writes ⊆ write set" property.
- At the callback boundary no register cell changes (`executeInstruction_memForm_regs`).
- A vector request's `lane_mask` is within its `exec_mask`, which is the wave's EXEC, or 0 when
  the destination is out of range or not owned (`MasksOk`; `flatLoad_masks`, `flatStore_masks`,
  `dsStore_masks`, `mubufLoad_masks`).
- One per-lane address formula per encoding group: `smemCalculateAddress_imm` and `_soe`,
  `flatAddresses_global_saddr` and `_global_vaddr`, `dsAddresses_lane`, `mubufAddresses_lane` and
  `_offen`.

## Proposed `Memory.complete` interface (U-MEMSYS)

The issue boundary runs the class callback, then completes the request. In rocjitsu the completion
is the routing hook, the memory pipeline and the backing; the injected VM script decides
translation outcomes. A first interface, for U-MEMSYS to refine:

```lean
/-- The memory a wave sees: sparse pages, the CU's LDS and the scratch backing. -/
structure MemState where
  /-- Page-granular sparse memory: page base → bytes, with permissions (`mem.layout.pages`). -/
  pages : Std.HashMap Nat (PagePerm × ByteArray)
  pageBytes : Nat
  lds : ByteArray
  /-- `scratch_lane_size`, apertures and the scratch backing base. -/
  scratch : ScratchLayout

/-- The injected VM responses (`mem.script`): translation outcome per access index. -/
structure VmScript where
  outcomes : List (Nat × VmOutcome)     -- ok | unavailable (retry) | fault kind
  maxSteps : Nat

/-- What completing one request produces, in O1 order. -/
structure Completion where
  routed : List RoutedObservation       -- `MemoryAccessObservation`s, routing order
  accesses : List BackingAccess         -- kind, address, size, data, mtype; completion order
  faults : List Fault                   -- `{addr, kind}`
  memviol : List MemViolOffer           -- `{addr, isWrite, issuePc}`
  steps : List StepRecord               -- one per `step()`, VM_RETRY included
  counters : List (WaitCounterType × Int)
  writes : List Write                   -- register writeback (loads, returning atomics)
  mem : MemState                        -- final bytes (pages touched, LDS)

def Memory.complete (c : WaveConfig) (m : MemState) (s : WaveState c) (r : MemRequest)
    (vm : VmScript) : Except Gap Completion
```

- Inputs: the memory state (sparse pages, LDS, scratch), the wave state after the callback, the
  request, and the VM script.
- Outputs: routed observations, the backing access sequence with data and counters, faults,
  register writeback and the final bytes. These are the issue record's `routed`, `accesses`,
  `faults`, `memviol`, `steps`, `pages` and `lds` (`docs/memory_oracle.md`).
- The issue verdict would compare them with the O1 observation and access schemas
  (`observationFields`, `accessFields`) and replace `not-started` in `verdictMem*`.
- Register writeback stays a `Write` list, so the frame lemmas compose:
  - the callback writes nothing (`executeInstruction_memForm_regs`);
  - completion writes only the request's result registers (`dst_reg_base`, `dst_register`) on
    the request's lanes.
