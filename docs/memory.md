# Memory requests and memory forms (Phase 3, unit p3-req)

Plan §2.4 splits a memory instruction in two. The class body prepares a request: per-lane
addresses, element size and count, `dst_reg_base`, store data, atomic op, mtype and counter.
`Memory.complete` performs it. This document covers the request half: the Lean request type, how a
memory body returns it, where memory forms are registered, how a U-ADDR unit adds a class, how O1
compares requests at the callback boundary, and (U-MEMSYS, "Completion") how the request is
performed and compared at the issue boundary. The O1 corpus and the comparison schema are in
`docs/memory_oracle.md`.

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
gap is counted as `gap`. Classes without a form are `not-started`. The **issue** boundary
compares the same classes end to end ("Completion" below).

`--results` writes the verdicts per boundary, per class (`classes`), per control variant
(`controls`, `<class>/<variant>`) and per issue outcome (`outcomes`,
`<class>/<variant>/<outcome>`), the gap reasons per class (`gaps`), plus `mem_classes`.
`tools/isarec/mem_verdicts.py` checks them:
- no failures;
- every record of a class with a form passes at the callback and at the issue boundary, except
  decided issue gaps (`DECIDED_GAPS`, "Completion");
- every other class is `not-started` at both.

`scripts/isarec_mem_full.sh` runs the check over the full corpus (`--all-forms`) and writes
`inventory/isa/cdna4/o1_mem_verdicts.json` (per class: both statuses, the counts, the issue
outcomes per variant and any decided gaps). `tools/isa_status.py` reports from that file: each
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

At the pilot the other 345 classes (8246 records) were `not-started`, and the issue boundary was
`not-started` for all 8374 records; "Completion" has the issue counts.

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

## Completion (U-MEMSYS)

The class body prepares the request; the compute unit and its memory pipelines perform it. The
Lean model of that second half is `RjIsa/Mem`:

| module | what it models |
|---|---|
| `Meta.lean`, `Gen/Cdna4Meta.lean` | per class: the operation, the addressing family and the counter obligations (`set_memory_issue_info`), selected by `seg` (FLAT) or `gds` (DS); generated by `tools/mem/gen_mem_meta.py` |
| `Vm.lean` | the wave's address space: page runs with permissions, identity translation per page, the backing (pre-image plus written bytes), the injected outcome per data access, the access log, fault reports, touched pages, instruction fetches through a 64-byte line cache |
| `Lanes.lean` | per-lane access splitting: coalesced runs, gather/scatter, swizzled spans, and the swizzled texel byte layout (`texelByteAddr`, shared with `RjIsaTest/BufFmt/Mem.lean`) |
| `Transpose.lean` | the CU-level LDS transposes |
| `Pipeline.lean` | the scalar, global and local pipelines: `initiate_access` on the translated path (resumable `Progress`), atomics through `Atomic`, formats through `BufFmt`, and `complete_access` (register and LDS writeback) |
| `Route.lean` | the routing hook: FLAT segment routing, shared-aperture lanes normalized to LDS (`normalized_to_local`), `routed_issue_info`, the routed-access observation |
| `Issue.lean` | the issue boundary: fetch, decode, the locked body, qualification, routing, counters, initiate, completion, `VM_RETRY` steps, failures |

### Interface

```lean
/-- The memory of one wave's issue: its address space, the CU's LDS bytes and the VMID. -/
structure MemSys where
  vm : Vm
  lds : Array (BitVec 8)
  vmid : Nat := 0

/-- One issue: at most `maxSteps` `step()` calls from `s` (`.error` is a model gap). -/
def Issue.issue (c : WaveConfig) (table : Nat → Option Form) (maxSteps : Nat)
    (s : WaveState c) (m : MemSys) : Except Gap (Issue.Done c)

structure Issue.Done (c : WaveConfig) where
  post : WaveState c      -- registers, PC, run state, wait counters, execution error
  fx : Effects
  allow : List Allow
  mem : MemSys            -- final bytes (`vm.mem`, `lds`), access log, faults, touched pages
  trace : Issue.Trace     -- request tag, issue PC, routed observations, memviol offers, steps

/-- The pieces, for proofs over one request in flight. -/
def Issue.initiate (s : WaveState c) (p : Pending) (m : MemSys) : Attempt Pending
def Issue.complete (s : WaveState c) (p : Pending) (m : MemSys) : Option (WaveState c × MemSys)
```

Compared with the earlier proposal: the memory state is the `Vm` (pages, permissions and the
injected script together) and the LDS. Scratch needs no state of its own: the request carries
the backing addresses and the swizzle (`scratch_addr_stride`, `scratch_addr_base_offset`). `Memory.complete` is
`initiate` followed by `complete` on the routed request (`Pending`); an `unavailable` attempt
keeps the request and its progress for the next step. The register writeback is a new
`WaveState`, not a `Write` list; its frame lemma is stated on `readCell`.

### Issue boundary

`Issue.issue` follows `ComputeUnitCore::issue_instruction_impl` and
`MemoryPipeline::issue_impl` as the O1 recorder drives them:

1. Fetch the window at PC (counted per uncached 64-byte line) and decode it. A class without a
   form is a gap.
2. Clear the execution error, apply `VSKIP`, run the body locked and raise its ALU causes
   (`RjIsa.Step`). A body execution error fails the instruction (`fail_current_instruction`):
   PC stays at the instruction, the wave halts, the dispatch is cancelled and
   `execution_failures` is 1. The GDS rejections end here.
3. Qualify the request (`qualifyMemRequest`). Without a request, PC advances as in `Step.issue`.
4. Route it (`routeVector`, `observeVector`, `observeScalar`). A global request gets `issue_pc`.
5. Acquire the issue counters: the routed issue info, else the class's, else the request's
   counter. Stamp the counters on the address space; every logged access carries them.
6. Initiate the access:
   - `complete`: complete it (register or LDS writeback), release the counters, advance PC;
   - `unavailable`: keep the request, advance PC, wait in `vmRetry`. Each later step (up to
     `max_steps`) re-initiates first. When the access completes, the counters are released, the
     wave runs again and issues its next instruction (`s_nop 0`) in the same step;
   - an execution error from the pipeline (the 64-bit FLAT atomic to private memory,
     `rejects_private_atomic`, raised at issue for `flat_private` and `flat_mixed`): release the
     counters and fail the instruction as in 2, with the pipeline's detail. The check runs before
     any access and depends only on the request, so the completion-time check of the same
     condition (`memory_pipeline.cpp:2680-2682`) is never reached;
   - any other failure: release the counters, advance PC, offer a reported fault to the
     memory-violation handler (address 0, read, the issue PC; the recorder's handler declines)
     and cancel the dispatch (`handle_terminal_vm_fault`).

SMEM requests: completion writes `min(num_dwords, width)` destination dwords and ignores
`load_dword_mask` bits above `num_dwords` (non-buffer requests keep `0xffff`). Stores
(`dst_register` = DISCARD) write no register. An atomic takes `elem_size` store-data bytes per
operand (two operands for CMPSWAP, the compare value second) and returns `elem_size` bytes.

### O1 issue comparison

`RjIsaTest/O1/MemIssue.lean` (`verdictMemIssue`) runs `Issue.issue` on the record's issue
pre-state and memory (`memSysOf`: page runs, code pages, pre-images and injected outcomes) and
compares every recorded memory field:
- the register post-state and the Lean effects (`compareStates`, `compareEffects`);
- `request_tag` and `request_delta` at the routing hook;
- `routed` (observation schema), `accesses` in order with data and counters (access schema),
  `faults`, `memviol`, `steps` (return value, run state, PC, wait counters);
- the `fetches`, `translation_faults`, `execution_failures` and `aperture_violations` counts;
- `pages_touched`, and the final `pages` and `lds` runs against the pre-images.

The effects keys beyond `Effects`:
- `detail` (`compareExtraEffects`): compared as the issue model determines it (the pipeline's
  detail, empty without an error). After a class body's execution error it is not compared: the
  Lean model drops body details (`reportExecError`);
- `slot_released` (`compareEffects`): compared, always false;
- `isa_diagnostics` (`compareEffects`): the number of undefined-behavior events of the issue
  (`Mem.Issue.issueWithEvents`: the class body's reports, such as the negative SMEM offset and the
  cdna4 LDS transpose EXEC and alignment checks; completion adds none);
- `load_mismatch`: the recorder's own pre-state check, required empty by the memory round trip.

Each record also gets an outcome (`outcomeOf`): `complete`, `retry` (a step waited in
`vmRetry`), `fault` (a fault reported or offered) or `cancel`.

A decided gap (`DECIDED_GAPS` in `tools/isarec/mem_verdicts.py`) leaves a class at `gap` without
failing the check:
- `issue: after the retried access: class 74 is not covered`: the step that completes a
  retried access issues `s_nop 0` (class 74), which has no form until the SCTRL family lands.

### Counts

Full corpus (8374 records), with the forms on main at this merge: 229 classes (SMEM 74, FLAT 66
including the 12 `*_LOAD_LDS`, MUBUF 72, MTBUF 16, `ds_write_b32`), 6261 records. No failures.

| family | classes | issue pass | decided gap | complete | fault | cancel |
|---|---|---|---|---|---|---|
| SMEM | 74 | 1002 | 74 | 776 | 226 | 0 |
| FLAT | 66 | 1759 | 115 | 1321 | 390 | 48 |
| MUBUF | 72 | 2431 | 144 | 1946 | 461 | 24 |
| MTBUF | 16 | 688 | 32 | 602 | 72 | 14 |
| DS | 1 | 16 | 0 | 15 | 0 | 1 |

Every gap is a `retry` record (365). Among the passing records: 4507 vector records with a
partial EXEC and 155 with EXEC zero, 623 sub-dword stores and atomics (neighbour bytes compared
through the page runs), 217 `alias` (a destination or source on the address registers), 64
`same_addr` atomics (two lanes, one address), 83 `page_cross`, 176 `swizzle`, 54 `dfmt0`, 77
`dst_unowned`, 1 GDS rejection, 38 buffer-format body rejections, and 48 64-bit FLAT atomics to
private memory rejected at issue. The issue verdict needs no per-class code: a class's records
compare once its callback form lands.

### Lemmas (`RjIsa/Verify/MemSys.lean`)

- Writeback frame: `Issue.complete` changes only the request's result registers on the
  request's lanes (`complete_readCell`; `writeVgprResult_readCell`, `completeScalar_readCell`,
  `completeVector_readCell`). With `executeInstruction_memForm_regs` this is the register frame of
  a memory instruction. Format writeback and the LDS destination are outside the statement.
- Store then load: a completed backing write followed by a completed read of the same address
  and size returns the written bytes (`read_write`); the backing holds the last write over the
  pre-image (`Backing.get_setN`).
- Accesses stay in the request: a translated transfer of `total` bytes at `addr` logs accesses
  only inside `[addr, addr + total)` (`transfer_log`); an atomic load or compare-exchange of `w`
  bytes at `a`, only inside `[a, a + w)` (`atomicLoadAt_log`, `compareExchangeAt_log`). The
  scalar pipeline as a whole: a scalar request logs accesses only inside its `elem_size` bytes
  (atomics, sub-dword loads) or its `num_dwords` dwords (`initiateScalar_log`). The vector
  pipelines are covered per transfer only.

`scripts/ci_memsys.sh` checks that `Gen/Cdna4Meta.lean` matches the pinned constructors and
builds the model and the lemmas.
