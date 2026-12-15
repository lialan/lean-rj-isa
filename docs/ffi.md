# Running Lean inside rocjitsu (FFI)

Plan §2.8, Phase 1 unit 1f, Phase 2 units p2-wire2, p2-wire-mem and p2-wire-events, Phase 6 unit p6-wire4 and Phase 8 unit p8-ffi5 (gfx1250: "Level B, gfx1250 (wire version 5)"). Two levels share one shared library, `libRjIsaFfi.so`:

- **Level A** (arithmetic substitution): every `rj_arith_*` call that rocjitsu makes is redirected,
  at the link that resolves it, to a shim that runs the entry's lean-rj-arith mirror and stores
  its outputs, or calls the native entry when Lean does not cover the call.
- **Level B** (instruction execution): a patched rocjitsu selects, per compute unit, an execution
  backend for gfx950 (`native`, `lean` or `shadow`). The Lean backends route every cdna4 class
  through an adapter that sends the wave's scalar state and the registers the instruction names
  (a register batch) to Lean and applies (`lean`) or checks (`shadow`) the reply. Lean reads the request as the operand layer's slice and runs
  a class's program over it (`RjIsa.Operand`, docs/operands.md). Lean serves the classes of
  `RjIsaFfi.Cdna4.servedClasses` (the ALU classes `RjIsa.Exec.Table.coveredClasses` and the
  memory classes `RjIsa.Exec.Table.memClasses`) and answers "not covered" for the others, whose
  calls run the native callback (see "Covering a class"). A reply carries register writes (PC and
  FLAT_SCRATCH included), pending ALU causes, NaN allowances of written words, the body's events
  (ends, waits, sleeps, messages, trap flags, cache maintenance, diagnostics, clock reads), which
  the adapter applies through the rocjitsu calls the native body makes, and the memory request a
  memory class prepares, which rocjitsu's own pipeline completes (wire version 4).

A second library, `libRjIsaFfiTest.so`, adds the fault-injection hook the tests need; the
production library has none (see "The test library").

| Path | Content |
|---|---|
| `RjIsaFfi.lean`, `RjIsaFfi/` | Lean side: wire codecs (`Bytes`, `Slice`), Level A (`Arith`), Level B (`Exec`: requests as operand-layer slices, the register batch, bodies, replies, allowances; `Mem`: memory request records; `Cdna4`: class registry derived from the exec tables; `BatchSpec`: the batch run is version 3's run), `@[export]`s (`Export`), generated tables (`Gen/`) |
| `RjIsaFfiTest.lean`, `RjIsaFfiTest/` | the test library: `RJISA_STUB_INJECT`, `RJISA_BATCH_CHECK`, `RJISA_STUB_WIRE_VERSION` (`Inject`) and its exports (`Export`) |
| `ffi/glue/rjisa_ffi_glue.c` | the C ABI over the Lean exports (the only code that sees Lean objects) |
| `ffi/include/rjisa_ffi.h` | the C ABI |
| `ffi/include/rjisa_wire.hpp` | C++ codec and validation of both wire formats, allowance semantics, the memory request schema |
| `ffi/include/rjisa_arith_table.h` | Level A entry names by id (generated) |
| `ffi/runtime/rjisa_runtime.{h,cpp}` | loading the library into a host, thread guard |
| `ffi/levela/levela_runtime.{h,cpp}` | Level A marshalling, fallback, counters |
| `ffi/rocjitsu/` | Level B adapter (`lean_backend_cdna4.cpp`), memory request records to and from the native request state (`lean_mem_cdna4.{h,cpp}`) and the class table (`cdna4_adapter_table.inc`, generated) |
| `ffi/rocjitsu/cdna5/`, `ffi/rocjitsu/lean_backend_access.h` | the gfx1250 adapter (`lean_backend_cdna5.cpp`) and its class table (`cdna5_adapter_table.inc`, generated); the raw-storage access both adapters share |
| `ffi/patches/0002-lean-execution-backend-cdna5.patch` | rocjitsu patch: cdna5 backend selection and CMake, applied after 0001 |
| `ffi/patches/0001-lean-execution-backend.patch` | rocjitsu patch (backend selection, config key, CMake) against rocm-systems e74d2436 |
| `ffi/build_rocjitsu.sh` | apply the patch and build rocjitsu with the backend |
| `ffi/test/ffi_contract_test.cpp` | contract tests and the replay tool |
| `ffi/test/mem_pair.s`, `ffi/test/mem_pair_launch.cpp`, `tools/ffi/mem_pair.py` | the resident-page store/load check (see "Memory requests") |
| `ffi/test/ffi_events.s`, `ffi/test/ffi_modifiers.s`, `ffi/test/kernel_launch.cpp`, `tools/ffi/ffi_kernels.py` | the events/HWREG kernel and the DPP/SDWA kernel with the docs/v5.md windows (see "Events", "Modifier paths") |
| `ffi/test/cdna4_probe_table.inc` | one valid encoding per cdna4 class (generated from the O0 corpus) |
| `tools/ffi/` | generators (`gen_adapter.py`, `gen_level_a.py`, `gen_probe_table.py`), memory schema check (`check_mem_schema.py`), harness builder, launch, report and pilot-variant checks |
| `scripts/ci_ffi.sh`, `scripts/run_ffi_rocjitsu.sh` | quick CI and the full rocjitsu check |
| `RjIsaFfi/Cdna5.lean`, `RjIsaFfi/Cdna5Wire.lean`, `ffi/test/ffi5_contract_test.cpp`, `scripts/ci_ffi5.sh`, `scripts/run_ffi_rocjitsu5.sh`, `tools/ffi/campaign5.py` | gfx1250: Lean side, wire version 5, contract test, quick CI, full check and campaign (docs/campaign5.md) |

## The library

`lake build RjIsaFfi:shared` writes `.lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so`
("libRjIsaFfi.so" below): the RjIsaFfi modules, the RjIsa and RjArith objects they import
(`static.export` facets) and the C glue, linked against `libleanshared.so` (`DT_NEEDED`; the
toolchain's copy is `$(lean --print-libdir)/libleanshared.so`). `RjIsa` never imports
`RjIsaFfi` (`lake exe isalint` checks it); `RjIsaFfi` and the test library `RjIsaFfiTest` are
the only libraries with `@[export]`s. `lake build RjIsaFfiTest:shared` writes the test library
next to it (see "The test library").

### C ABI (`ffi/include/rjisa_ffi.h`, ABI version 1)

| Function | |
|---|---|
| `uint32_t rjisa_ffi_abi_version(void)` | the glue's ABI version; callable before `init` |
| `int rjisa_ffi_init(void)` | initialize the Lean runtime and the RjIsaFfi modules, once per process (later calls return the first result) |
| `int rjisa_ffi_thread_enter(void)`, `void rjisa_ffi_thread_exit(void)` | register a thread with the Lean runtime and release it (no-ops on the initializing thread) |
| `uint32_t rjisa_ffi_lean_abi_version(void)` | the Lean side's ABI version (`RjIsaFfi.abiVersion`) |
| `int rjisa_ffi_arith_table(uint32_t *count, uint64_t *digest, uint32_t *registered)` | Level A entry table: entries, FNV-1a digest of the names, entries with a mirror |
| `int rjisa_ffi_arith_call(uint32_t entry, const uint8_t *frame, size_t size, rjisa_ffi_buf *reply)` | Level A call |
| `int rjisa_ffi_cdna4_table(uint32_t *count, uint64_t *digest)` | Level B class table: classes, FNV-1a digest of the class names |
| `int rjisa_ffi_cdna4_coverage(rjisa_ffi_buf *out)` | one byte per class, 1 when Lean answers it |
| `int rjisa_ffi_exec_cdna4(uint32_t class_id, const uint32_t *words, uint32_t nwords, uint64_t literal, const uint8_t *slice, size_t size, rjisa_ffi_buf *reply)` | Level B call |
| `void rjisa_ffi_buf_free(rjisa_ffi_buf *)` | release a reply |

Results are 0 or a negative code: `-1` initialization failed, `-2` allocation failed, `-3` not
initialized, `-4` bad argument (null pointer, more than 64 encoding words).

**Ownership.** Inputs stay owned by the caller and are copied into Lean byte arrays (the Lean
exports take owned `ByteArray`s). A reply is a `malloc`'d copy owned by the caller.

**Threading.** `rjisa_ffi_init` must run before any other thread calls into the library; it
calls `lean_initialize_runtime_module`, the module initializer
`initialize_lean_x2drj_x2disa_RjIsaFfi(builtin = 1)` (which initializes RjIsa, RjArith and Init
first) and `lean_io_mark_end_initialization`. Every other thread calls
`rjisa_ffi_thread_enter` (`lean_initialize_thread`) before its first call and
`rjisa_ffi_thread_exit` (`lean_finalize_thread`) before it ends. The Lean functions are pure and
the library keeps no mutable shared state, so calls from any number of threads run
concurrently.

**Hosts** use `ffi/runtime/rjisa_runtime.h`: `load(path)` dlopens the library once per process
(`RTLD_NOW | RTLD_LOCAL`, never closed; `RJ_LEAN_SHARED_LIB`, when set, is dlopened first so
that `libleanshared.so` resolves without `LD_LIBRARY_PATH`), resolves every symbol, checks the
glue's ABI version before initializing, initializes, then checks the Lean ABI version. A
mismatch fails the load with a message. `enter_thread(api)` is the per-thread guard: the first
call on a thread enters it, and a `thread_local` destructor calls `rjisa_ffi_thread_exit` when
the thread ends.

### Versions

`RJISA_FFI_ABI_VERSION` (C functions and Lean exports, 1), `RJISA_ARITH_WIRE_VERSION` (Level A
bytes, 1) and `RJISA_EXEC_WIRE_VERSION` (Level B bytes, 4) are independent; each is defined on
both sides (`ffi/include/rjisa_ffi.h`, `RjIsaFfi/Version.lean`). Any change to a layout, a tag or
a status meaning bumps its version. A host refuses a library of another ABI; Lean rejects a frame
or request of another wire version (a status-3 reply, "request wire version 3, expected 4"); the
C++ parsers reject a reply of another wire version ("reply wire version 3, expected 4") before
reading anything else, so an older peer on either side is a clean, fatal version mismatch. The
Level B adapter also asks the library for a reply when it loads it (a call with no words, which
any library answers "rejected") and refuses a library whose reply has another wire version
before the first instruction ("LIB speaks Level B wire version 3, this adapter wire version 4:
build the library and rocjitsu from one checkout").
Wire version 2 (Level B) added the request's apertures, code load bias, LDS window and wave
identity, and the reply's pending ALU causes, NaN allowances, event records (kind code and
payload) and memory request records (the O1 `MemRequest` schema), and applies PC and
FLAT_SCRATCH writes. Wire version 3 added the request's run state, wait counters, trap fields,
register block bases and CU view (offsets 160..247) and defines the event kinds (see "Events");
the reply layout is that of version 2. Wire version 4 replaced the operand records with a
register batch, requires `sgprs_per_wf`, and adds the reply's batch-miss flag (see "Wire version
4"). The
entry and class tables are tied by FNV-1a 64 digests over the names, each followed by a 0 byte
(`fnv1a64` in `RjIsaFfi/Bytes.lean` and `rjisa_wire.hpp`); a host refuses a library whose table
differs from the one it was built with.

### Byte order

Every integer in both wire formats is little-endian; there is no padding beyond the fields
listed. Encoding words are passed to `rjisa_ffi_exec_cdna4` as host `uint32_t`s (x86-64, so
little-endian as well).

## Level A

### Entries

The entry table is lean-rj-arith's descriptor list (`tools/record_tests/gen_wrappers.py`:
arithmetic entries of `inventory/db/entry_points.jsonl` in file order, 4,064 entries). The entry
id is the index. `tools/ffi/gen_level_a.py lean` generates `RjIsaFfi/Gen/ArithEntries.lean` and
`ffi/include/rjisa_arith_table.h` from it (`--check` compares).

`tools/ffi/gen_level_a.py shims --symbols FILE --out DIR` writes, for every entry named in FILE
whose operands it can marshal, a shim `__wrap_<entry>` with the entry's exact prototype
(`static_assert` against `rj_arith.h`) plus `DIR/wrap.rsp` with one `-Wl,--wrap=<entry>` per
shim, and lists the rest in `DIR/levela_unwrapped.txt`. Entries with BVH node, ray or gradient
inputs are not wrapped (6 of the 3,993 entries the harness link references; 3 more referenced
symbols are not arithmetic entries).

`tools/ffi/build_ffi_harness.py --levela` links the baseline harness
(`oracle/baseline/harness/native_launch.cpp`) the way `tools/baseline/build_harness.py` does,
plus the shims, `ffi/levela` and `ffi/runtime`, with `@wrap.rsp` at that link: the link that
resolves the `rj_arith_*` references against `librj_arith.a`. It writes a link map with a cross
reference table and fails unless every wrapped entry's `__wrap_` symbol is defined by the shims
and referenced by rocjitsu inputs, and no input other than the shims (`__real_`) and
`librj_arith.a` itself still references a wrapped entry.

### Frame (`RJISA_ARITH_FRAME_MAGIC` "RJAF", version 1)

| Offset | Type | Field |
|---|---|---|
| 0 | u32 | magic `0x46414A52` |
| 4 | u16 | wire version |
| 6 | u16 | operand count |
| 8 | u32 | entry id (must equal the call's) |
| 12 | u32 | lanes (wave size of the entry, 0 for scalar entries) |
| 16 | u64 | `flags` argument |
| 24 | u64 | `instruction_flags` argument (0 when absent) |
| 32 | u64 | EXEC argument (0 when absent) |
| 40 | u8 | 1 if the entry has `instruction_flags` |
| 41 | u8 | 1 if the entry has an EXEC argument |
| 42 | u16 | 0 |
| 44 | | operands |

Each operand: u8 name length, the C parameter name (UTF-8), u8 tag, payload:

| Tag | Payload | From |
|---|---|---|
| 0 vgprs | u16 registers, u16 lanes, registers × lanes u32 (register-major) | VGPR inputs and outputs (`K_VIN`, `K_VOUT`; outputs carry their pre-call contents) |
| 1 word | u64 | values (`K_SIN`, `K_CTRL`), scalar outputs (`K_SOUT` scalar, pre-call contents) and status storage (`K_STATUS`) |
| 2 elems | u32 count, count × u64 | element arrays (`K_SOUT` arrays, `K_PIN` u32 arrays) |
| 3 null | — | a null pointer |
| 4 empty | — | a pointer with extent 0 |

The extent of a pointer operand is its count argument when it has one, else the descriptor's
extent `e0` (the largest the recorded reference calls accessed). The frame is strict
(`Frame.fill = none`): a mirror that reads beyond what was sent answers `badFrame`.

### Reply (`RJISA_ARITH_REPLY_MAGIC` "RJAR", version 1)

| Offset | Type | Field |
|---|---|---|
| 0 | u32 | magic `0x52414A52` |
| 4 | u16 | wire version |
| 6 | u8 | status |
| 7 | u8 | rj-arith error code (status 1 only) |
| 8 | u32 | output count (status 0 only) |
| 12 | u32 | detail length, then the detail (UTF-8) |

Each output: u16 index of the frame operand, u8 tag, u8 0, payload: tag 0 VGPRs (u16 registers,
u16 lanes, words), tag 1 word (u16 width, u16 0, u64), tag 2 elements (u32 count, count × u32),
tag 3 status word (u32).

| Status | Meaning | Shim |
|---|---|---|
| 0 ok | the mirror's representative outputs | validate every output, then store all; return 0 |
| 1 rj error | the mirror's `RjError` code 1..3 | return the code, store nothing |
| 2 not translated | the mirror does not translate this call | native entry (`__real_`) |
| 3 bad frame | the frame lacks storage the mirror reads, or an output the shim cannot store | native entry |
| 4 no mirror | lean-rj-arith registers no mirror for the entry | native entry |
| 5 rejected | malformed frame, wrong entry or wire version | fatal |

An output the shim cannot store (more VGPRs than the storage sent, a word wider than its
storage, a null output pointer) also runs the native entry (counted as `output`). A reply that
does not parse, or names an operand the frame does not have, is fatal. Native calls happen
before any output is stored.

### Running

The shims load `RJ_LEAN_BACKEND_LIB` in a static constructor (main thread, before `main`) and
compare the entry table; unset, every call goes straight to `__real_`. `RJISA_LEVELA_REPORT`
names a JSON report written at exit (per entry: calls, `lean`, `lean_rj_error`,
`not_translated`, `bad_frame`, `no_mirror`, `marshal`, `output`, the first detail of each
fallback kind, time in Lean); a one-line summary goes to stderr.

## Level B

### Selection (patch 0001)

`ComputeUnitCore::create_decoder` scopes the compute unit's `execution_backend` config key
(`native`, `lean`, `shadow`; any other value is a config error) around decoder creation;
`cdna4::create_target_decoder` passes it to `rjisa::cdna4::select_execution_backend`.
`RJ_EXECUTION_BACKEND` overrides the key for every compute unit. Unset (or `native`), the
decoder gets rocjitsu's own backend, unchanged. `lean` and `shadow` load `RJ_LEAN_BACKEND_LIB`
once per process, during compute unit construction (before any worker thread), check its ABI,
class count and class digest against the adapter's table, read the coverage table, and give
the decoder the adapter backend: a 1,510-entry callback table with rocjitsu's operand backend.
A missing library, a mismatch or an unknown value is fatal. In a rocjitsu build without
`RJ_LEAN_BACKEND_DIR`, any selection other than native is fatal.

Every adapter callback (`dispatch<Mode>` in `ffi/rocjitsu/lean_backend_cdna4.cpp`) counts the
call and runs rocjitsu's own callback for the class (`execution_backend().instruction_callbacks
[id]`) when Lean will not execute it (a fallback, counted by reason):

- `lean` mode and the class is not covered (no gather, no Lean call): `not_covered`;
- a scoped operand delegate is active, or the instruction is a memory operation whose
  destination lies outside the allocation (the native callback's own guards: delegate
  validation and the empty-mask path): `guard`;
- Lean answers `notCovered` (`not_covered`) or `modelGap` (`model_gap`; the report keeps the
  first detail per class), of which `batch_miss` (the reply's batch-miss flag: the body needed a
  register the request's batch does not hold, see "Wire version 4");
- `lean` mode and a served reply carries effects the adapter cannot apply:
  `effect_unsupported`, of which `effect_memory` (a memory request whose values the native
  request state cannot hold, see "Memory requests"; nothing is applied). Events are always
  applied (wire version 3, see "Events").

### Wire version 4

Version 3 sent one record per decoded operand with its values, and Lean answered every read by
scanning the records, rebuilding the VGPR write mask as a big number, and keeping writes in a
map. In round 2 that cost about 2.3 µs per call (gather 1.3 µs, reply 0.7 µs). Version 4 sends the
same values as a **register batch** that Lean indexes once.

**Request.** The header (the scalar state: EXEC, VCC, M0, STATUS, MODE, TRAPSTS, PC,
FLAT_SCRATCH, the configuration and the views of version 3) is followed by the batch: the keys of
the vector registers (unified index: `v[n]` is n, `a[n]` is 256 + n), the keys of the scalar
words (SGPR i is 2i, TTMP i is 2i + 1), then their values (every lane of each vector register,
register-major, then one word per scalar key). The adapter's gather puts in every register of
every decoded source and destination operand: all `width` dwords, every lane, read from raw
storage without callbacks. A destination is sent with its old contents, because a masked write
keeps the other lanes and a body may read its destination. A register named twice is sent
once. Special registers travel only in the header (see "Request").

**Lean side.** `RjIsaFfi.Exec.Batch.ofRequest` turns the request into a register file. A scalar
array holds the twelve header words and then the scalar batch words; a vector array holds one
slot per batch register and lane (`e * waveSize + l`). Both arrays are unshared, so a write
(`Batch.put`, `Array.set!`) updates them in place. Flags mark the written slots and reply units,
and `log` records each unit in the order the body first wrote it. The VGPR write mask is
converted once per request. A read (`Batch.read`) finds a register's slot by its first key
position (`findKey`, linear over the few keys of one instruction); other locations come from the
header (`loc?`).

**Read-after-write.** A body's reads see its own earlier writes: the batch is the state the body
updates, as version 3's `runBody` let earlier writes win. Form callbacks (`execExec`) read only
the pre-state: all their reads come before their writes.

**Reply.** There is one write per reply unit, in first-write order:
- the header pairs and words (EXEC, VCC, FLAT_SCRATCH, PC; M0, STATUS, MODE, TRAPSTS);
- one word per SGPR or TTMP;
- one write per VGPR or AccVGPR, whose lane mask is the written lanes. A batch register's other
  lanes carry the request's values; a register outside the batch carries 0 there.

Each write carries its unit's final value. The adapter applies the writes in reply order, as
before (`apply`: one `write_sgpr` per word, one `write_vgpr_region` per register over its lane
mask, the special registers through their setters). Read-after-write inside the instruction is
already resolved in Lean, and no location is written twice. On gfx950, VCC and FLAT_SCRATCH do
not alias SGPRs (`sgpr_alias_end` applies to gfx942 only), so the writes name disjoint locations
and their order only sets the order of the observer callbacks. The state after `apply` equals the
state after the native callback whenever the values agree, which shadow mode checks.

**Batch miss.** The body may need a register cell the batch does not hold. Examples:
- a register the decoded operands do not name (`Operand::to_register_ref` names none for some
  encodings the fuzz harness reaches: issue log U94-U96);
- lanes 32-63 of a VGPR in a wave32 (inside `vgprLanes` but not sent);
- a masked write of a cell outside the batch.

The run then stops with `Stop.miss`. Lean answers a model gap with reply flag bit 0 and the
location as detail. The adapter runs the native callback, applies nothing, and counts
`model_gap` and `batch_miss` for the class (the report keeps `first_batch_miss`). Correctness
therefore never depends on the gather naming every register a body reads: a read outside the
batch falls back to the native callback. A whole-word write of a register outside the batch is
kept in `over` and sent like a batch register. A write of a lane at or above the wave size is a
model gap.

**Shadow mode stays exact.** Shadow mode compares as in version 3. It snapshots the wave, runs
the native callback, and compares the native state with the snapshot plus the reply's writes,
using each vector write's lane mask (the written lanes) and every word of a scalar write.
Unwritten lanes are outside the mask, so they are neither applied nor compared as written. A
batch miss runs only the native callback and is not compared.

**Proof and check.** `RjIsaFfi.BatchSpec` proves:
- `get_ofRequest`, `read_ofRequest`: a read of the request's batch is the request's read
  (`cell?`, `loc?`; `none` exactly for a register outside the batch).
- `runBatch_eq_spec`, `runBatch_stop`: on a well-formed request, the batch run (`runBatch`) and
  the reference run (`runSpec`) stop for the same reason, a batch miss included, or end in states
  that agree on every cell, the execution error and the other effects. The reference run reads
  each cell as the body's last write of it, else its request value, and keeps writes in a list,
  as version 3's `runBody` did.
- `execExec_eq`, `formAnswer_eq`: the production path (`execExec`: a form callback's read
  program run on the batch, then its writes) is `execute` on `ofExec` of the callback.
- `replyOf_miss`: a miss answers the flagged model gap.

The reply construction is checked by testing, not proved. The test library under
`RJISA_BATCH_CHECK=1` compares every production reply byte for byte with
`BatchSpec.specExecute`, the reference reply built from the reference state with the same unit
order, and answers "rejected" (fatal) on any difference. `scripts/run_ffi_rocjitsu.sh` runs it on
the baseline (lean and shadow), the pilot fixture, the store/load pair and the kernels.

**Mixed versions.** A version 4 library rejects a version 3 request ("request wire version 3,
expected 4"), and a version 4 adapter refuses a version 3 library when it loads it (see
"Versions"). `RJISA_STUB_WIRE_VERSION=3` (test library) checks the second.

### Request (`RJISA_SLICE_MAGIC` "RJSL", version 4)

`rjisa_ffi_exec_cdna4(class_id, words, nwords, literal, request)`: `class_id` is the index in
rocjitsu's `cdna4::InstructionExecutionId` (the order of
`G/cdna4/execution_backend_exec.cpp`, which `cdna4_adapter_table.inc` reproduces and the
adapter checks with one `static_assert` per class); `words` are all encoding words of the
instruction, literal included; `literal` has bit 32 set when the encoding has a literal, which
is then bits 31..0 (bits 63..33 are 0). The adapter derives it from the class
(`wire::cdna4_literal`): base-1 encodings with two words, unless the second is an SDWA or DPP
word (VOP1, VOP2, VOPC with src0 249 or 250).

| Offset | Type | Field |
|---|---|---|
| 0 | u32 | magic `0x4C534A52` |
| 4 | u16 | wire version (4) |
| 6 | u16 | header bytes (256) |
| 8 | u32 | target (`rj_code_target_id_t`, 2 = gfx950) |
| 12 | u32 | class id (must equal the call's) |
| 16 | u32 | flags (0) |
| 20 | u8 | wave size (32 or 64) |
| 21 | u8 | 0 (reserved; the operand record count in version 3) |
| 22 | u8 | encoding word count (must equal `nwords`) |
| 23 | u8 | wave flags: bit 0 `in_trap_handler()` (other bits 0) |
| 24 | u64 | EXEC (`exec_raw()`) |
| 32 | u64 | VCC (`vcc()`) |
| 40 | u64 | VGPR write mask (`vgpr_write_mask()`) |
| 48 | u64 | the compute unit's `arithmetic_flags()` |
| 56 | u64 | PC (`wf.pc`, the instruction's address) |
| 64 | u64 | FLAT_SCRATCH (`scratch_base()`) |
| 72 | u32 | M0 |
| 76 | u32 | STATUS (SCC is bit 0) |
| 80 | u32 | MODE |
| 84 | u32 | TRAPSTS |
| 88 | u16 | `num_sgprs()` |
| 90 | u16 | `num_vgprs()` (ordinary plus AccVGPRs) |
| 92 | u16 | `accum_vgpr_base()` |
| 94 | u16 | the CU's `sgprs_per_wf()`, the wave's SGPR block (not 0) |
| 96 | u64 | `shared_aperture_base()` |
| 104 | u64 | `shared_aperture_limit()` |
| 112 | u64 | `private_aperture_base()` |
| 120 | u64 | `private_aperture_limit()` |
| 128 | u64 | `code_load_bias()` |
| 136 | u32 | `lds_base()` |
| 140 | u32 | `lds_size()` |
| 144 | u32 | `process_id()` |
| 148 | u32 | `wg_id()` |
| 152 | u32 | `wf_id()` (the wave slot) |
| 156 | u32 | 0 (reserved; a request with another value is rejected) |
| 160 | u8 | run state (`state()`, `WfState` 0..9) |
| 161 | u8 | trap flags: bit 0 resume EXEC edited (`trap_resume_exec_edited_`), bit 1 `self_halted()`, bit 2 `debug_halted()`, bit 3 `trap_interrupt_sent()` (other bits 0) |
| 162 | u8 | CU flags: bit 0 the CU has an XCC id, bit 1 `in_multiwave_workgroup()`, bit 2 the trap handler's debugger flag (other bits 0) |
| 163 | u8 | 0 (reserved) |
| 164 | u8 × 10 | wait counters (`wait_counters()`): vmcnt, lgkmcnt, expcnt, vscnt, dscnt, kmcnt, tensorcnt, asynccnt, samplecnt, bvhcnt |
| 174 | u16 | 0 (reserved) |
| 176 | u32 | `trap_saved_status()` |
| 180 | u32 | `sgpr_alloc().base` |
| 184 | u32 | `vgpr_alloc().base` |
| 188 | u32 | the CU's `shader_engine_id()` |
| 192 | u32 | `shader_array_cu_id()` |
| 196 | u32 | `cus_per_shader_array()` |
| 200 | u32 | `shader_engine_cu_count()` |
| 204 | u32 | `xcc_id()` (0 without CU flag bit 0) |
| 208 | u64 | `trap_saved_exec()` |
| 216 | u64 | TBA of the CU's trap handler (`trap_handler_config`; 0 without one) |
| 224 | u64 | TMA |
| 232 | u64 | `shader_cycles()` at the call |
| 240 | u64 | `realtime_clock()` at the call |
| 248 | u16 | vector batch registers `nv` (at most 512) |
| 250 | u16 | scalar batch words `ns` (at most 512) |
| 252 | u32 | 0 (reserved) |
| 256 | | the batch |

Version 1 ended the header at offset 96 (header bytes 96); version 2 appends the apertures, the
code load bias, the LDS window and the wave identity (offsets 96..159); version 3 the run state,
wait counters, trap fields, register block bases and CU view (offsets 160..247); version 4 the
batch counts (offsets 248..255), makes byte 21 reserved and requires `sgprs_per_wf` (0 meant the
family's block in version 3; a version 4 request with 0 is rejected). Lean rejects a run state
above 9, trap flags above 15, CU flags above 7, an XCC id without its flag and non-zero reserved
bytes.

**The batch** follows the header (see "Wire version 4"):

| Bytes | Content |
|---|---|
| 2 × `nv`, padded with zeros to a multiple of 4 | vector keys (u16): unified VGPR index, `v[n]` is n, `a[n]` is 256 + n (below 512) |
| 2 × `ns`, padded with zeros to a multiple of 4 | scalar keys (u16): SGPR i is 2i, TTMP i is 2i + 1 (i below 16) |
| 4 × `nv` × wave size | vector values (u32), register-major: key e, lane l at e × wave size + l |
| 4 × `ns` | scalar values (u32), in key order |

Lean rejects counts above 512, keys out of range, non-zero padding, and missing or trailing
bytes. A key named twice reads its first position. The adapter's gather (`gather_operand` in
`ffi/rocjitsu/lean_backend_cdna4.cpp`) sends the registers of every decoded source, then every
decoded destination (`Instruction::src_operand(i)`, `dst_operand(i)`, `Operand::to_register_ref`):
- SGPRs inside the 16-rounded allocation (`rounded_sgpr_count`, `read_sgpr_storage`);
- VGPR n at offset n of the wave's VGPR allocation and AccVGPR n at `ACC_VGPR_OFFSET` (256) + n,
  inside their banks (`Wavefront::vgpr_bank`, raw storage), every lane, at the offset the native
  body accesses: with VGPR indexing on (`s_set_gpr_idx_on`: MODE bit 27 GPR_IDX_EN, M0[7:0]
  the offset, M0[15:12] the roles SRC0, SRC1, SRC2, DST) the offset plus M0[7:0] when the
  operand's role is enabled (`amdgpu::apply_gpr_idx`, `vm/amdgpu/wavefront.h:1737-1753`). A
  source takes its `vgpr_msb_role()`, a destination its role or DST when that is none, as the
  native operand reads and writes do (`generated/cdna4/operand_exec.cpp:126-127`, `:158-160`);
  the key is the indexed register;
- TTMPs (`wf.ttmp`).

Values are read without observation callbacks, and each register is sent once. Constants,
special registers and registers outside those ranges are not sent; the header holds the special
registers. MODE and M0 are in the header too, and Lean applies the same index
(`RjIsa/Operand/Slice.lean` `applyGprIdxP`), so an indexed read or write finds the indexed
register in the batch. `ffi/test/ffi_gpr_idx.s` checks indexed sources, destinations, both, and a
partial EXEC in lean and shadow mode.

**The request as operand-layer locations** (`RjIsaFfi.Exec.loc?`). Lean reads a request as the
operand layer's slice (`RjIsa.Operand.Loc`, docs/operands.md). From the header, so every location
is mapped:
- `Cell.execLo/Hi`, `vccLo/Hi`, `flatScratchLo/Hi`, `pcLo/Hi`, `m0`, `status`, `mode`, `trapsts`;
- `Loc.inTrapHandler`, `Loc.vgprWriteMask`;
- the apertures (`sharedApertureBase/Limit`, `privateApertureBase/Limit`), `ldsBase`, `ldsSize`,
  `codeLoadBias`, `processId`, `wgId` and `waveSlot`;
- `Loc.run`, `Loc.waitCounter i`, the trap fields (`Loc.trapField`), `sgprBase`, `vgprBase` and
  the CU view (`Loc.cu`: topology, XCC id, TBA, TMA, debugger and multi-wave flags, the two
  clocks).

From the batch (`cell?`, `scell?`, `vcell?`): `Cell.sgpr i`, `Cell.ttmp i` and `Cell.vgpr u lane`
(unified index: `u < 256` is `v[u]`, `u ≥ 256` is `a[u - 256]`; lanes below the wave size).
A cell outside the wave's storage reads 0 (`Cell.InBounds`, as `WaveState.readCell`).

The wave configuration is `RjIsaFfi.Exec.config`: gfx950, the wave size, `num_sgprs`,
`num_vgprs`, `accum_vgpr_base`, the SGPR block `sgprs_per_wf` (`WaveConfig.sgprsPerWf`; 104 on
mi350x, not the family's 112), and the semantics (bits 18:16) and host CPU bits (15:0) of the
arithmetic flags. A configuration `WaveConfig` cannot express (other flag bits, a reserved
semantics), or one that `WaveConfig.validate` rejects, is a model gap.

Lean rejects a request whose magic, version, header size, reserved fields, class id, word count,
target, `sgprs_per_wf` or batch are wrong. It decodes the words with the generated cdna4 decoder
(`RjIsa.Decode.decodeWindow`): the decoded class must equal `class_id`, the decoder must consume
exactly `nwords` words, and its literal must equal `literal`. Any disagreement is a rejected
request, which the adapter treats as fatal (status 3, detail "request wire version 3, expected
4", "class mismatch: ..." etc.).

### Reply (`RJISA_REPLY_MAGIC` "RJRP", version 4)

| Offset | Type | Field |
|---|---|---|
| 0 | u32 | magic `0x50524A52` |
| 4 | u16 | wire version (4) |
| 6 | u16 | header bytes (40) |
| 8 | u32 | class id (echo) |
| 12 | u8 | status |
| 13 | u8 | execution error (`amdgpu::InstructionExecutionError`, 0 none, at most 9) |
| 14 | u8 | flags: bit 0 batch miss (only with status 2; other bits 0) |
| 15 | u8 | 0 (reserved) |
| 16 | u32 | pending ALU causes (`raise_alu_causes`; 0 unless served) |
| 20 | u32 | write count (at most 64) |
| 24 | u32 | allowance count (at most 8,192) |
| 28 | u32 | event count (at most 64) |
| 32 | u32 | memory request record count (at most 4) |
| 36 | u32 | detail bytes |
| 40 | | detail (UTF-8), writes, allowances, events, memory request records |

Version 1 had a 32-byte header (no causes, no allowance count; a memory request byte count) and
event records of two u32s. Version 3 keeps the version 2 layout and defines the event kinds.
Version 4 splits the reserved u16 at 14 into the flags and a reserved byte, and lists the writes
in first-write order, one per register or header pair (see "Wire version 4").

**Write** (unchanged from version 1): u8 kind, u8 0, u16 register index, u16 width (1..32),
u16 0, u64 lane mask, u32 value count, u32 0, values. Vector kinds carry `width × wave size`
values and apply the lanes of the mask (which must lie in the wave); scalar kinds carry `width`
values and a zero mask. Writable kinds: SGPR, VGPR, AccVGPR, EXEC, VCC, SCC, M0, FLAT_SCRATCH,
TTMP, PC, MODE, TRAPSTS, STATUS. EXEC, VCC, FLAT_SCRATCH and PC writes name words 0 (low) and 1
(high): index + width at most 2; Lean sends both words of a written pair as one write
(`RjIsaFfi.Exec.Batch.reply`).

**PC.** A PC write replaces `wf.pc` exactly as the native body's `wf.pc = target - size` does: the
issue loop's common advance (`active->pc += inst_size`, compute_unit.cpp, after the callback)
still follows, so a body that branches writes `target - size`, and the instruction's own PC
leaves the program unchanged.

**Pending ALU causes.** The reply's causes are ORed into the wave's pending ALU causes
(`Wavefront::raise_alu_causes`), as the native body's cause classifiers do. The issue loop clears
the pending causes before the callback, so after it they equal the reply's; it takes its slow
issue path when any is pending (`pending_alu_causes() & kAluExceptionTrapstsMask`,
compute_unit.cpp:3866-3871) and delivers the causes the MODE trap enables select after the PC
advance. Lean reports causes whatever MODE enables (delivery is the issue loop's job).

| Status | Meaning | Adapter |
|---|---|---|
| 0 served | Lean executed the instruction | `lean`: apply; `shadow`: compare |
| 1 not covered | no Lean function for the class | native callback |
| 2 model gap | the class is covered, not this input (flag bit 0: a batch miss) | native callback, counted (`model_gap`; `batch_miss` with the flag) |
| 3 rejected | malformed or inconsistent request | fatal |

A reply that is not served carries no write, allowance, event, memory request, causes or
execution error.

### Allowances

An arithmetic result may be "any NaN" where rocjitsu's semantics leaves the payload free (loose
semantics: lean-rj-arith's `MirrorOut` freedom, `elemAllowed`): Lean's written word is then one
representative of a set, and the native word may be another member. Each such written word
carries an allowance record (descriptor kind 1, "NaN elements"):

| Offset | Type | Field |
|---|---|---|
| 0 | u8 | kind of the written word: SGPR, VGPR, AccVGPR or TTMP |
| 1 | u8 | descriptor kind (1) |
| 2 | u16 | register index |
| 4 | u8 | lane (vector kinds; 0 otherwise) |
| 5 | u8 | element format |
| 6 | u8 | n: words in the group (1..8) |
| 7 | u8 | pos: the written word's position in the group (< n) |
| 8 | u64 | free: bit e frees element e |
| 16 | | n u32: the group's representative words (word 0 lowest) |

The group is the lane's slice of the output operand (`RjIsa.Exec.NanSet`, built by
`RjIsa.Exec.nanSetOf` from the mirror output): n words read as one little-endian bit string,
split into `count = 32n / width` elements of the format (element 0 lowest). Formats
(`RjIsaFfi.Exec.formatCode`, `RjArith.ElemFormat` order): 0 f16, 1 bf16, 2 f32, 3 f64, 4 fp8
E4M3, 5 bf8 E5M2, 6 fp8 E4M3 FNUZ, 7 bf8 E5M2 FNUZ, 8 fp6, 9 fp4, 10 int (width 16, 16, 32, 64,
8, 8, 8, 8, 6, 4, 32). A native group is **allowed** (`wire::allowed`, `NanSet.groupOk`) when
every element either equals the representative's or is free
and a NaN in both (the format's `isNaN`: f16/bf16/f32/f64 exponent all ones and a non-zero
mantissa, E4M3 `0x7f/0xff`, E5M2 exponent all ones and a non-zero mantissa, FNUZ `0x80`; fp6,
fp4 and int have none), and the bits above the last element are equal. All written words of one lane are checked together, including both halves of an F64.
Unwritten positions retain their representatives in the group and are checked exactly against
the pre-state by the shadow comparator.

Lean sends only allowances that admit another value (`NanSet.nontrivial`); each must name a word
the reply writes. An allowance whose data form is missing, disagrees with its predicate on probe
values, names a word the wire cannot carry, or exceeds 8 words or 64 elements is a model gap,
not a reply. The parser rejects a descriptor of another kind, a kind other than SGPR, VGPR,
AccVGPR or TTMP, an unknown format, a group of 0 or more than 8 words, `pos ≥ n`, more than 64
elements, free bits at or above `count`, a lane outside the wave (or a lane for a scalar kind),
and an allowance of a word no write covers.

`lean` mode applies the representative (the written value). `shadow` mode counts a differing
native word inside its allowance as an allowed difference, any other difference as a mismatch.

**Clock allowance** (shadow mode only, no wire field). The cdna4 callbacks that sample a clock
are `s_memtime` (`Wavefront::shader_cycles`) and `s_memrealtime` (`Wavefront::realtime_clock`),
which write the 64-bit value to SDATA and SDATA + 1 (`generated/shared/execute_shared.h:347-361`,
called from `generated/cdna4/smem_exec.cpp:516` and `:520`); the CDNA3/4 HWREG table has no
clock register (`vm/amdgpu/hwreg.cpp:246`, `:442-443`). Lean writes the request's sample
(`shader_cycles` or `realtime` in the header, see "Events"), and the native callback samples the
same counter again, later (the real-time clock is the host clock for KFD-queue dispatches,
`vm/amdgpu/wavefront.cpp:243-251`). When the reply carries the class's clock event (22 or 23)
and writes exactly the sample in two 32-bit units (low word first), a native value after the
sample (unsigned, 64 bits) is accepted for those two words; the call counts as
`shadow_clock_allowed` (when it has no other difference) besides `shadow_compared`. Any other
difference stays a mismatch, a Lean value other than the sample and a native value before it
included. `lean` mode applies Lean's value, as before.

### Events

An event record is a kind code and a payload (`RjIsaFfi.Exec.eventRecord` of `Event.wireKind`
and `Event.wirePayload`; docs/control.md, "Wire encoding"):

| Offset | Type | Field |
|---|---|---|
| 0 | u16 | kind (1..23) |
| 2 | u16 | 0 |
| 4 | u32 | payload words (at most 64) |
| 8 | | payload (u32) |

`wire::check_event` checks each record's word count and ranges; a record outside them makes the
reply malformed. Lean sends a result's events in order (`ofExec`; more than 64 events is a model
gap). The adapter applies them after the writes, causes and execution error (as
`Step.afterBody`), each through the call the native body makes (`apply_events`):

| Kind | Event | Payload | `lean` mode | `shadow` mode compares |
|---|---|---|---|---|
| 1 | end | [reason ≤ 3] | `Wavefront::end` | run state (HALTED when nothing is outstanding, else ENDING), end reason |
| 2 | wait | 10 thresholds ≤ 255 | `wait_for` | wait target, run state (WAITCNT unless satisfied) |
| 3 | sleep | [cycles] | `set_sleep_cycles` | sleep count |
| 4 | yield | none | `cu().request_functional_yield()` | the yield request (captured) |
| 5 | run state | [≤ 9] | `set_state` | run state |
| 6 | wake workgroup | none | `cu().wake_sleeping_workgroup` | not compared |
| 7 | message | [message, M0] | `cu().deliver_sendmsg` | the messages with M0 (captured) |
| 8-11 | trap interrupt sent, self halt, debug halt, single step | [0 or 1] | the setters | the flags |
| 12 | in trap handler | [0 or 1] | `set_in_trap_handler`, keeping the EXEC and STATUS words Lean wrote | the flag |
| 13 | trap complete | none | `cu().notify_trap_complete` | trap completions (captured) |
| 14 | icache invalidate | none | `instruction_cache().invalidate_all()` | the instruction cache epoch |
| 15-18 | scalar invalidate, writeback [pid], discard [addr lo, addr hi, lines, pid], vector invalidate | | the `l1_scalar()`/`l1_vector()` calls | not compared |
| 19-20 | L2 flush [pid], L2 buffer invalidate [sc0 0 or 1] | | `l2()->flush_all`, `invalidate_buffer_scope` | not compared |
| 21 | undefined behavior | [length ≤ 252, UTF-8 bytes four per word, zero padding] | `report_undefined_behavior` | counted (below) |
| 22-23 | shader clock, real-time clock read | none | nothing: the value read is in the writes | the written registers |

A clock read takes the value the request carries (`shader_cycles()` and `realtime_clock()` at the
call), so a body writes what the native one would at that moment; the native callback samples
again, and shadow mode accepts a later native value (the clock allowance, "Allowances"). The
captured CU-side calls come from
`LeanBackendAccess::capture` (a friend of `ComputeUnitCore`, patch 0001): it swaps the CU's
message and trap-completion handlers for recorders that forward to the originals, and reads and
restores the functional-yield request around the native callback. Events with no state the
adapter can read (wake, the scalar, vector and L2 cache calls) count per event as
`shadow_events_uncompared`. When the native callback ends the wave with nothing outstanding
(`Wavefront::end` frees and resets it), shadow mode compares only the halt and the captured
calls.

**Diagnostics.** Undefined behavior is compared as a count: shadow mode counts Lean's events
(`ub_lean`) and the native `report_undefined_behavior` calls of the same callback (the CU's
`isa_diagnostic_count()` delta, `shadow_ub_native`); a call where the two differ is a mismatch
(detail `undefined_behavior`, logged as a `"shadow_mismatch"` record) and is also counted as
`shadow_ub_differ` and logged as a `"shadow_ub_differ"` record with both counts (replayable).
Static diagnostics rocjitsu reports before the callback (`check_static_isa_diagnostics`) are not
in the delta, and the handler, which runs the locked body, does not report them
(`RjIsa.Step.withStatic` adds them only at the O1 boundaries).

The HWREG view runs in the model: `s_getreg_b32` reads MODE, STATUS (with its computed bits),
TRAPSTS, HW_ID, GPR_ALLOC, LDS_ALLOC, IB_STS, TBA/TMA and XCC_ID from the request and writes the
field (0 when rocjitsu would refuse it); `s_setreg_b32` and `s_setreg_imm32_b32` write MODE,
TRAPSTS or STATUS (a STATUS write also clears the self-halt latch, a `self halt` event when it
changes) under rocjitsu's read-only and privileged policies.

`ffi/test/ffi_events.s` (two wave64 waves per workgroup, two workgroups; `tools/ffi/ffi_kernels.py`)
runs the HWREG reads and writes, both clocks, `s_sleep`, `s_setprio`, `s_icache_inv`, the
`s_dcache_*` maintenance, discards with positive and negative combined offsets, an `s_load_dword`
with a negative offset, `buffer_wbl2` and `buffer_inv` with each scope, `s_wakeup`, `s_sendmsg`,
`s_sethalt 0`, `s_setkill`, `s_barrier`, waits and an `s_endpgm` with stores outstanding, under
a trap handler configuration (TBA 0x200000, TMA 0x300000) and a recording message handler. The
check requires the native values (TBA_LO, MODE after the writes and the restore, M0, one message
per wave), lean and shadow equal to native (output, halts, messages, instruction counts), each
event class served with its events and compared, the HWREG classes served and compared, no model
gap, no mismatch.

### Modifier paths

A VOP1, VOP2 or VOPC call whose base word has src0 250 (DPP) or 249 (SDWA) carries its modifier
word as the second encoding word (no literal); the report counts served calls of each path
(`served_dpp`, `served_sdwa`; in shadow mode every served call is compared). `ffi/test/ffi_modifiers.s`
(one wave64, a full and a partial EXEC) runs DPP `row_shr`, `row_shl`, `row_ror`, `row_mirror`,
`row_bcast:15`, `wave_shr` and `quad_perm` with and without `bound_ctrl`, full, partial and zero
row masks and a zero bank mask, on `v_mov_b32`, `v_add_u32`, `v_add_f32`, `v_sub_f32` (with
source modifiers), `v_max_i32`, `v_mul_f32` (also with a write mask narrower than EXEC, the
compatibility staged multiply) and `v_xor_b32`; SDWA byte and word selects, `sext`,
`dst_sel` byte/word/dword and `dst_unused` pad/sext/preserve on `v_mov_b32`, `v_add_u32`,
`v_mul_f32`, `v_add_f16`, `v_sub_u32`, `v_cmp_gt_u32` and `v_cvt_f32_ubyte0`. It also runs the
before and after windows of each docs/v5.md case study with their exact encodings (PRs #243196,
#230701, #243098 test_126 and test_12, #241946, #248230; the divergent variants of #243196 and
#230701, `v_cmp` into VCC, `s_nop`, VOP3 `v_cndmask`; #237629, `v_pk_mov_b32`), on two condition
values, and the O2 loop `loop_count` (`s_sub_u32`, `s_cmp_lg_u32`, `s_cbranch_scc1`, three
trips), and requires natively that each pair agrees on its live-out rows and the loop on its
unrolled result. The check requires lean and shadow equal to
native, each DPP and SDWA class served on its path, every docs/v5.md class compared, no model
gap and no mismatch. In lean mode the register callbacks are the adapter's (a read of each
source operand on EXEC, one write per destination register): where they differ from native
(cross-lane and selected reads, per-lane SDWA writes) the check prints them per mnemonic.

### Memory requests

A memory request record is the prepared request of a memory instruction (`VectorMemState` or
`ScalarMemState`, filled by the class body before any access), in the schema of the O1 memory
oracle (docs/memory_oracle.md, `RjIsaTest.O1.MemCompare`):

| Offset | Type | Field |
|---|---|---|
| 0 | u16 | kind: 1 global (`VectorMemState`), 2 local (`VectorMemState`), 3 scalar (`ScalarMemState`); the oracle's request tags |
| 2 | u16 | schema (1) |
| 4 | u32 | payload bytes (a multiple of 4) |
| 8 | u32 | field count |
| 12 | | fields |

A field: u16 field index, u8 encoding, u8 0, u32 value bytes, the value, zero bytes up to a
multiple of 4. The index is the field's position in schema 1's list (`vectorFields`, 89 fields,
for kinds 1 and 2; `scalarFields`, 16, for kind 3; 0-based, in record order); indices strictly
increase. Only `exact` fields appear (the ones the class body prepares); the 7 vector and 2 scalar
`pipeline` fields (`routed_issue_info`, `buffer_missing_lanes`, `buffer_residency_checked`,
`issue_pc`, `response_data`, `ds2_response_data`, `translated`) belong to the compute unit and
the memory-system model, and a record that names one is rejected. An absent field is at its
member initializer (`vm/amdgpu/mem_state.h`), as in the oracle's comparison.

Encodings (`wire::MemEnc`, little-endian, fixed by the field's schema kind):

| Code | Schema kinds | Value |
|---|---|---|
| 1 | hex64, nat | u64 |
| 2 | int | i64 |
| 3 | hex32 | u32 |
| 4 | bool | u8 0 or 1 |
| 5 | atomic op | u8, the `AtomicOp` index (`atomic_op.h` order, `RjIsa.Mem.AtomicOp`; < 30) |
| 6, 7 | optional hex64, hex32 | empty (null) or u64, u32 |
| 8, 9, 10 | 64 lanes of 16, 8, 2 hex digits | 64 × u64, u32, u8, lane 0 first |
| 11 | 16 scalar data words | 16 × u32 |
| 12 | bytes | the bytes |
| 13 | hex64 list | n × u64 |
| 14 | name list | NUL-terminated UTF-8 names, concatenated |
| 15 | object | the members in schema order (hex64/nat u64, hex32 u32, bool u8, lists u32 count + items); empty for a null nullable object |

`ffi/include/rjisa_wire.hpp` holds schema 1 as data (`kVectorMemFields`, `kScalarMemFields`: key,
encoding, rule, nullability, fixed object size); `tools/ffi/check_mem_schema.py` (in
`scripts/ci_ffi.sh`) requires it to equal `MemCompare.lean`. The parser rejects another kind or
schema, a field index out of range, out of order or naming a `pipeline` field, an encoding other
than the field's, a value of the wrong size (fixed encodings, fixed-size objects), a bool above 1,
an atomic op of 30 or more, an unterminated name list, non-zero padding, and a payload size that
differs from its fields.

**Lean** (`RjIsaFfi.Mem.records`, called by `RjIsaFfi.Cdna4.ofExec`): the request a body hands
over (`RjIsa.Exec.Result.mem`, docs/memory.md) becomes one record; a reply has at most one (the
adapter rejects more). Every field of `RjIsa.Mem.VectorReq` (46 fields) and `ScalarReq` (11) is
sent, always, except that `dst_reg_base` and `ds2_dst_reg_base` are absent when the body left
them unset; set, they are **relative to the wave's VGPR allocation** (AccVGPR `k` is `256 + k`).
The schema's other `exact` fields are absent (their initializers, as in the Lean type). The scalar
`dst_register` is {storage 0, register selector, width}. A value the record or its C++ member
cannot hold is a model gap of the class, never a silent drop: a number above the member's width
(`u32`; `u16`/`u8` for the scalar destination index and width, `u8` for `transpose`), a decoded
buffer format without four channel widths, a field over 64 KiB. `carriedVector_eq` and
`carriedScalar_eq` fail the Lean build when a request type gains a field the encoder does not
send; `tools/ffi/check_mem_schema.py` checks the encoder's schema (`vectorSchema`,
`scalarSchema`) against `MemCompare.lean` too.

**Adapter** (`ffi/rocjitsu/lean_mem_cdna4.cpp`, `rjisa::mem::build`): the record becomes a
`VectorMemState` (kinds 1, 2, with the kind's pipeline tag) or `ScalarMemState` (kind 3), every
`exact` field by name (a constexpr schema lookup, so a renamed key does not compile), VGPR bases
plus `vgpr_alloc().base`. `build` fails, and the call falls back as `effect_memory` before any
write, for a value outside its member (an enum or width out of range, a base that overflows),
`image_bc_format` set or a non-empty `aux_state` (owned by the image pipeline). In `lean` mode the
writes are applied and the state is attached to the instruction (`Instruction::acquire_data`, then
`set_data`), exactly where the native callback attaches its own; `execute_instruction_locked`
then qualifies it (`qualify_cdna4_memory_destination`) and the compute unit routes, translates,
completes and writes it back as for a native request (wait counters, plugin routing and access
hooks, LDS/global/scalar responses). `served_memory` counts these replies.

**Comparison** (`shadow` mode, `rjisa::mem::compare`; Phase 3, integrator decision): the native
callback's request (the state it attached) and the one built from Lean's record must both exist
or both be absent (`memory_request`); then the kind and every `exact` field compare exactly, the
per-lane fields only in the lanes of either side's `exec_mask` (itself compared exactly); a
difference is a `memory_field` mismatch at `field` or `field[lane]` (VGPR bases absolute). The
`pipeline` fields are not compared (the callback leaves them at their initializers).
`served_memory` counts the compared replies with a request; a record the adapter cannot build is
counted as `effect_memory` and only its presence is compared.

**Resident-page check** (`tools/ffi/mem_pair.py`, in `scripts/run_ffi_rocjitsu.sh`; plan Phase 1,
last step before Phase 3): `ffi/test/mem_pair.s` (one wave64 workgroup) runs `s_load_dword`,
`flat_store_dword`/`flat_load_dword` to a buffer page, `global_store_dword`/`global_load_dword`,
`ds_write_b32`/`ds_read_b32` and `buffer_load_dword` through a raw buffer resource (the five
memory pilot classes 180, 1456, 1448, 1241, 1374). `ffi/test/mem_pair_launch.cpp` (built by
`build_ffi_harness.py --source`) launches it with a plugin that counts instructions, routing and
routed accesses per mnemonic and register callbacks, records every routed access (route, lanes,
addresses) and the returned VGPRs v6-v9 at halt, and dumps the three resident pages. The check
requires the expected values natively, and the lean and shadow runs equal to the native one in
every event count, access, returned register and page byte, with each pilot memory class served
with its request (lean) and compared (shadow) once per dynamic instruction, no fallback and no
mismatch.

### Validation

The adapter parses the complete reply before using it (`wire::parse_reply`: magic, version,
header size, class echo, status, error range, reserved field, no effects unless served, counts,
kinds, widths, lane masks, value counts, allowances, events and memory records as above, no
trailing bytes) and checks every write against the wave (`wire::check_writes`: SGPRs inside the
16-rounded allocation, VGPRs and AccVGPRs inside their banks, TTMP below 16, EXEC/VCC/
FLAT_SCRATCH/PC within their two words, other special registers at index 0 with width 1). Any
failure is fatal, before any write: the process prints a replayable JSON record (below) and
aborts. There is no silent fallback for a malformed reply, a rejected request, a reply of
another wire version, an ABI or table mismatch.

### `lean` mode

A served reply is applied through `amdgpu::RegisterAccess` (so plugins observe the writes): first the source reads of every gathered source register are published
(`read_sgpr_region`, `read_vgpr_region` over EXEC), then SGPR and VGPR/AccVGPR writes (one
`write_vgpr_region` per write over its lane mask: one write callback per register, as native
bodies make), EXEC (`write_exec`, `write_exec_lo/hi`), VCC
(`set_vcc_raw`), SCC (`write_scc`), M0, MODE, TRAPSTS, STATUS, TTMP, FLAT_SCRATCH
(`set_scratch_base`), PC (`wf.pc`), the pending ALU causes (`raise_alu_causes`) and the execution
error (`report_instruction_execution_error`), and its memory request is attached (see "Memory
requests"); then its events, in reply order (see "Events"; an end with nothing outstanding frees
the wave, so it comes last). NaN allowances need nothing: the written words are Lean's
representatives.

### `shadow` mode

Lean is called for every instruction (outside the guards). Served replies are checked (§2.8):
the adapter snapshots the wave without side effects (EXEC, VCC, M0, STATUS, MODE, TRAPSTS, PC,
FLAT_SCRATCH, wave state, execution error, pending ALU causes, TTMP0-15, the vm/lgkm/exp/vs
wait counters, whether the instruction holds dynamic memory state, every SGPR of the 16-rounded
allocation, every VGPR and AccVGPR of its banks in every lane), runs the native callback once,
snapshots again and compares the native state with the first snapshot plus Lean's writes and
causes. A differing SGPR, VGPR, AccVGPR or TTMP word that Lean wrote and whose native value lies
in its allowance is an allowed difference (counted per word, and the call as `shadow_allowed`
when it is the call's only kind of difference). Every other differing location is a mismatch:
`value` (Lean wrote it and native disagrees), `unexpected` (outside Lean's writes: native wrote
something Lean did not predict, including PC, wave state and wait counters), `pending_alu_causes`,
`exec_error`, `memory_request` (native issued memory work and Lean's reply has no request, or the
reverse), `memory_field` (a request field, see "Memory requests"), and the state events change:
`wf_state`, `end_reason`, `sleep_cycles`, `wait_target.*`, the trap flags, `sendmsg`,
`notify_trap_complete`, `functional_yield`, `icache_invalidate` (see "Events"; diagnostics are
counted, not compared). Every mismatching call is counted per class; the first `RJISA_SHADOW_LOG_MAX` (default
16) are appended to `RJISA_SHADOW_LOG` as JSON lines:

```json
{"event":"shadow_mismatch","class_id":265,"class":"VMovB32Vop1","mnemonic":"V_MOV_B32",
 "pc":"0x...","wave":{"dispatch_id":0,"wg_id":0,"wave_in_group":0},"words":"0003027e",
 "literal":"0x0","request":"524a534c04000001...","reply":"524a525004002800...",
 "mismatches":64,"details":[{"what":"value","loc":"v1[0]","pre":"0x...","lean":"0x...",
 "native":"0x..."}, ...]}
```

`ffi_contract_test [--test-lib] LIB --replay LOG` re-runs each logged call (`class_id`, `words`,
`literal`, `request`) through the library and requires the reply bytes to match the log (with the
same `RJISA_STUB_INJECT` for the test library). Fatal errors print the same record with
`"event": "malformed_reply"` or `"rejected_request"` and a `"why"`.

### Reports

`RJISA_FFI_REPORT` names a JSON report written at exit (`lean-rj-isa/lean-backend-report/v6`;
`%p` in the name becomes the process id, so processes sharing the variable write separate files):
modes used, covered classes, totals and per executed class: `calls`, `guard`, `not_covered`,
`model_gap`, `served`, `effect_unsupported` (`effect_memory`), `served_allowance` (served replies
with an allowance), `served_memory` (served replies whose memory request was attached or
compared), `served_events` (served replies with events, applied or compared), `served_dpp`,
`served_sdwa` (served calls on a modifier path), `shadow_compared`, `shadow_mismatched`,
`shadow_allowed`, `shadow_allowed_words`, `shadow_clock_allowed` (see "Allowances"),
`shadow_events_uncompared` (per event), `ub_lean`, `shadow_ub_native`, `shadow_ub_differ` (see
"Events"), the class's `first_model_gap` detail, `batch_miss` (model gaps flagged as batch
misses) and `first_batch_miss`, and `fallback_details`: every model gap, batch miss and
unsupported effect by kind and detail with its call count (the first 16 distinct details of a
class; the calls of further details in `fallback_details_other`), plus `shadow_logged`,
`shadow_ub_logged` and the time in Lean. v4 dropped `effect_event` and added the event, modifier
and diagnostic counters; v5 added `batch_miss` and `first_batch_miss`; v6 added
`shadow_clock_allowed` and `fallback_details`. A one-line summary goes to stderr.
`tools/ffi/check_ffi_report.py` checks these counters and prints the summary served (with
memory, events, DPP, SDWA) / fallbacks by reason / compared / allowed / clock allowances /
mismatched / diagnostics, and every fallback detail.

### The test library

The production library has no fault injection: nothing in `RjIsaFfi` reads `RJISA_STUB_INJECT`.
`lake build RjIsaFfiTest:shared` builds the test library
`.lake/build/lib/liblean_x2drj_x2disa_RjIsaFfiTest.so` ("libRjIsaFfiTest.so"): the `RjIsaFfi`,
`RjIsa` and `RjArith` objects, the `RjIsaFfiTest` modules and the C glue compiled with
`RJISA_FFI_TEST_LIB`, which initializes `RjIsaFfiTest` and routes `rjisa_ffi_exec_cdna4` and
`rjisa_ffi_cdna4_coverage` to its exports (`rjisa_lean_test_exec_cdna4`,
`rjisa_lean_test_cdna4_coverage`). It has the same C ABI, so rocjitsu and the contract tests load
it like the production library. `scripts/ci_ffi.sh` checks that the production `.so` contains no
`RJISA_STUB_INJECT` string and no `stubInject`, `RjIsaFfiTest` or `rjisa_lean_test_` symbol, and
the contract tests check with `dlsym` that only the test library exports the test symbols and that
the production library ignores the variable (also an unparsable value).

In the test library, `RJISA_STUB_INJECT=<class id>:<mode>` (read when the library initializes;
an unparsable value fails initialization) answers one class with an injected reply
(`RjIsaFfiTest.Inject`); every other class gets the production answer:

| Mode | Reply |
|---|---|
| `copy` | served: destination 0 receives source 0 in every lane of EXEC (a correct `v_mov_b32` for plain VOP1 encodings) |
| `value` | served: as `copy` with bit 0 flipped (wrong values) |
| `mask` | served: source 0 into destination 0 in the lanes outside EXEC only (wrong lanes) |
| `pc` | served: `copy` plus a PC write of the instruction's own PC (no change to the program) |
| `causes` | served: `copy` plus the pending ALU cause INVALID, which the native `v_mov_b32` never raises |
| `nanflip` | served: `copy`, except that f32 NaN lanes get the sign bit flipped, each written word with the allowance "any f32 NaN" (allowed differences, not mismatches) |
| `event` | served: `copy` plus a sleep event of 7 cycles, which the native `v_mov_b32` never sets (a shadow mismatch) |
| `ub` | served: `copy` plus the diagnostic "RJISA_STUB_INJECT ub" (lean: reported; shadow: a diagnostic difference, a mismatch) |
| `gap` | model gap |
| `malformed` | the `value` reply truncated by 3 bytes |
| `wmask` | class 551 only: the pilot handler with the seeded wrong VGPR write mask (every lane published; docs/pilot.md), which shadow mode must detect |

The served modes are programs over the operand layer (`execMaskP`, `readLane32P`,
`writeLanes32P` on the decoded operands, `srcOperandsMeta`, `dstOperandsMeta`) run through the
same path as a handler (`RjIsaFfi.Cdna4.execWith`); they answer a model gap unless destination 0
is a VGPR and the encoding is plain (one word or a literal).

The test library has two more switches, also read once:
- `RJISA_BATCH_CHECK=1` checks every production answer byte for byte against the reference
  reply (`RjIsaFfi.BatchSpec.specExecute` on the class's handler body; see "Wire version 4"). A
  difference answers "rejected" with the first differing byte, which fails the adapter.
- `RJISA_STUB_WIRE_VERSION=<n>` patches the wire version of every reply to `n`, as a library
  built from another checkout would answer; the adapter must refuse the library at load.

## Covering a class

A covered class is a Lean function of type `RjIsaFfi.Exec.Handler`:

```lean
structure Fx where                                        -- effects besides writes and the error
  causes : BitVec 32 := 0                                 -- raise_alu_causes
  allow : List RjIsa.Exec.Allow := []                     -- NaN allowances of written words
abbrev Body := RjIsa.Operand.Prog (Except String Fx)     -- .ok fx executed, .error why = model gap
abbrev Handler := RjIsa.WaveConfig → RjIsa.Decode.DecodedInst → Body
def Body.ofEffWith (fx : Fx) : RjIsa.Operand.Eff → Body  -- Eff = Rd (List Write), reads see the pre-state
def Body.ofEff : RjIsa.Operand.Eff → Body                -- no other effects
def Body.gap (why : String) : Body
```

It models the class's execution callback, which rocjitsu runs inside
`execute_instruction_locked` (the error clear, `discards_valu_result` and the protected-TTMP SCC
restore happen outside it; `compute_unit.h:1680-1723`). It gets the request's wave
configuration and the Lean decode of the words (`srcOperandsMeta`/`dstOperandsMeta`, the
decoder's setters, docs/operands.md) and returns its program over the operand slice model.

The handlers are derived: `RjIsaFfi.Cdna4.handlers` registers every class of
`RjIsaFfi.Cdna4.servedClasses` (`Exec.Table.coveredClasses ++ Exec.Table.memClasses`, so a class a
family or memory unit adds is served without an FFI change) with its `Exec.Table.forms` callback,
converted by `ofExec` (an `RjIsa.Exec.Result`'s writes in native order, its `causes`, its `allow`
and its memory request as a record, `RjIsaFfi.Mem.records`; a `Gap` or a request the record
cannot carry becomes a model gap). An allowance is sent with its data form (`Allow.wire`, a `NanSet`); `nanSetOf`
builds it for mirror outputs.

`RjIsaFfi.Exec.execute` runs the body on the request's batch (`runBatch`). Reads come from the
batch and earlier writes of the same body win; a register the batch does not hold is a batch
miss. It then builds the reply (`Batch.reply`):
- one write per written unit in first-write order: EXEC/VCC/FLAT_SCRATCH/PC as pairs, the other
  header words, SGPR and TTMP words, and one vector write per VGPR or AccVGPR with the written
  lanes as its mask;
- the last reported execution error, the causes, and the allowances of the written words.

The production answers run a form callback directly (`RjIsaFfi.Cdna4.execExec`, equal to
`execute` on `ofExec`: `RjIsaFfi.BatchSpec.execExec_eq`).

Steps: add the class's form to the family tables so that it joins `coveredClasses` or
`memClasses`; then
`scripts/ci_ffi.sh` and `RJISA_FFI_SKIP_BUILD=1 scripts/run_ffi_rocjitsu.sh` (the adapter is
generic, so rocjitsu is not rebuilt), plus a shadow and a lean launch whose report shows
`served > 0` for the class, `shadow_mismatched == 0`, and the native result reproduced. No C++
change is needed unless the class reads a location version 4 does not carry or needs an effect
it cannot express; such a change bumps `RJISA_EXEC_WIRE_VERSION` on both sides.

## Building and running

```sh
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
export RJ=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu
export RJB=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436
scripts/ci_ffi.sh            # both libraries, generator and schema checks, contract tests
scripts/run_ffi_rocjitsu.sh  # full: Level A, patched rocjitsu, Level B runs
```

### Contract tests

`scripts/ci_ffi.sh` (run by `scripts/ci.sh`) checks the generated tables (adapter table, Lean
class and entry lists, the probe table `ffi/test/cdna4_probe_table.inc` from
`tools/ffi/gen_probe_table.py`) and the memory request schema (`tools/ffi/check_mem_schema.py`),
builds `RjIsaFfi:shared` and `RjIsaFfiTest:shared`, checks their `DT_NEEDED libleanshared.so` and
the production library's lack of an injection path, and builds `ffi/test/ffi_contract_test.cpp`
(g++-13; it loads a library like a host). One run covers:

- start-up: ABI and table identity (loading with another ABI fails before initialization), the
  test symbols present in the test library only, the coverage table (the pilot classes covered), the reply version of the load-time
  probe (4);
- memory requests of production bodies: `global_load_dword` with SADDR (one global record, masks,
  `dst_reg_base` 7 relative, per-lane addresses SADDR + VADDR in the active lanes, no
  `ds2_dst_reg_base`), `flat_store_dword` (a store without `dst_reg_base`, lane-major store data),
  `s_load_dword` (one scalar record: address, destination s10, one dword, lgkmcnt);
- Level A: `rj_arith_v_add_f32_w64` (1 + 2 = 3 in active lanes, inactive lanes kept); a frame of
  another wire version rejected;
- Level B requests: the pilot `v_mov_b32` handler served like `copy` (its write, no causes, no
  allowances, a mock wave committing exactly its lanes); a request without v0 a model gap naming
  the missing cell; a reserved semantics a configuration model gap; s_mov_b32 words under the
  v_mov_b32 class id a class mismatch; a request in the wire version 1 layout rejected as a
  version mismatch, a version 3 request (its header and one operand record) rejected with
  "expected 4", versions 2 and 5 rejected, a truncated request, non-zero reserved header
  fields (bytes 21, 156, 163, 174, 175, 252, 255) and out-of-range version 3 fields (run state 10, trap
  flags 16, CU flags 8, an XCC id without its flag) rejected, the same fields in range accepted;
  an SGPR block (`sgprs_per_wf`) below `num_sgprs` a configuration model gap and 0 rejected;
  batches with 513 vector or scalar keys, vector key 512, scalar key 33, non-zero key padding, a
  trailing or a missing word rejected, scalar keys 31 (TTMP15) and 200 (s100) accepted; a read
  outside the batch a model gap with the batch-miss flag ("does not hold");
- every class the library reports uncovered answering "not covered" for a valid encoding of it
  (the probe table: one encoding per class from the O0 decode corpus, `oracle/o0/corpus`, with
  the literal the adapter would derive);
- Level B effects of a production body (`v_add_f32` VOP2): 1 + 2 without causes or allowances;
  sNaN + 2 in compatibility semantics without an allowance and with the same reply under every
  MODE trap enable, its causes committed with its writes; sNaN + 2 in loose semantics with one
  f32 NaN allowance per active lane that admits other NaNs and nothing else;
- events and the HWREG view of production bodies: `s_endpgm` (an end, normal), `s_sleep 3`
  (192 cycles, then a yield), `s_sendmsg` (message and M0), `s_waitcnt lgkmcnt(0)` (one wait),
  `s_getreg_b32` of HW_ID[15:8] from the CU view (and 0 when the view cannot express CU_ID),
  `s_setreg_imm32_b32` of MODE[7:4], `s_memtime` (the request's clock in s[12:13] and a clock
  event), `s_dcache_discard` with a negative offset (a diagnostic, then the discard); events
  commit to the mock wave in order;
- `wire::allowed` cases for f32, f16 pairs, f64 word pairs, fp8 E4M3/E5M2/FNUZ, bf16 and int;
- replies: a well-formed reply with writes, a PC write, causes and an allowance committing all
  of them; event records parsing and committing after the writes, in order; a memory request
  record parsing, and a reply carrying one committing nothing (lean mode falls back); 54
  malformed replies (magic, versions 1, 2, 3 and 5, the batch-miss flag on a served reply, flag bit 1, header size, effects or causes without
  `served`, reserved field, execution error, writes outside the wave, kind 0, short value count,
  a 3-word PC write, trailing and missing bytes, allowances of unwritten words, of format 11,
  freeing past their elements, of descriptor 2, of 9 words, with `pos` past the group, with a lane
  on an SGPR, events of kind 0 or 24, with padding, of 65 words, of the wrong word count for
  their kind (end, wait, message, discard, clock read), out of range (end reason 4, wait
  threshold 256, run state 10, flag 2, L2 scope 2), diagnostics of 253 bytes, with a short
  payload, non-zero padding or no length, memory records of kind 4 or schema 2, naming a pipeline
  field, with a wrong encoding, out of order, with bad padding, a bool of 2, 511 lane bytes, a
  scalar index of 16, a wrong size), a reply for another class and a reply in the wire version 1
  layout, each committing nothing to a mock wave;
- 2 × 8 worker threads × 300 calls agreeing with the main thread, each thread entered and
  finalized once.

It runs on the production library plain and with `RJISA_STUB_INJECT` set to `265:value`,
`551:wmask` and `bogus` (no effect), and on the test library plain and under each injection mode
(the served modes: the body reads v0 from the request and writes v1 in exactly its lanes; `pc`
adds the PC write, `causes` the cause, `nanflip` allowances admitting the native copy of NaN
lanes, `event` the sleep event, `ub` the diagnostic); an unparsable `RJISA_STUB_INJECT` must fail the test library's start-up.

### Full check

`scripts/run_ffi_rocjitsu.sh` builds the harnesses (`tools/ffi/build_ffi_harness.py`), runs the
gfx950 baseline launch (`matmul_tiled`, CPU baseline tier, observers on) for each
configuration and compares all check values of `native_baseline.reduce_run` with
`oracle/baseline/manifest.json` (`tools/ffi/check_ffi_launch.py`), and runs the pilot fixture the
same way (`oracle/pilot/pilot_native.py compare` against `oracle/pilot/manifest.json`):

| Launch | Library | Modes | Requirement |
|---|---|---|---|
| baseline | — | Level A, unset, native | the manifest |
| baseline | production | lean, shadow, config key | the manifest; no fallback for an effect, no allowance, no mismatch; v_mov_b32 served; memory requests served (lean) and compared (shadow) |
| mem_pair | production | native, lean, shadow | expected values; lean and shadow equal to native (event counts, accesses, returned registers, pages); each pilot memory class served with its request and compared once per dynamic instruction, no fallback, no mismatch |
| ffi_events, ffi_modifiers | production | native, lean, shadow | expected values (HWREG reads, messages, the docs/v5.md pairs agreeing); lean and shadow equal to native (output, halts, messages, instruction counts; shadow also every register callback); each event class served with its events and compared, the HWREG classes, every DPP/SDWA path and every docs/v5.md class compared; no model gap, no fallback, no mismatch |
| pilot | production | native, lean, shadow | the manifest; each pilot class served and compared as often as the manifest's dynamic count; no model gap, no allowance, no mismatch |
| pilot, loose semantics | production | native, lean, shadow | lean and shadow against the native loose run (`tools/ffi/pilot_variant.py`): bit identical, unless lean mode served an allowance (then only output words that are NaNs in both may differ); no mismatch |
| baseline | test (`265:copy`, `pc`) | lean, shadow | the manifest; served; no mismatch |
| baseline | test (`265:gap`) | lean | the manifest; model gaps, v_mov_b32 never served |
| baseline | test (`265:causes`) | lean | the manifest (no trap enabled) |
| baseline | test (`265:value`, `mask`, `causes`, `event`) | shadow | mismatches detected and logged; each log replayed byte for byte |
| baseline | test (`265:ub`) | lean, shadow | the manifest; lean: diagnostics reported; shadow: diagnostic differences detected as mismatches, counted and logged (replayed) |
| pilot | test (`265:nanflip`) | lean, shadow | lean: as the loose case; shadow: the manifest, no mismatch, allowed differences counted |
| pilot | test (`551:wmask`) | shadow | v_add_f32 VOP2 mismatches detected and logged (only that class); replayed |
| baseline | test (`RJISA_BATCH_CHECK=1`) | lean, shadow | the manifest; every reply equal to the reference reply; no mismatch |
| pilot, mem_pair, ffi_events, ffi_modifiers | test (`RJISA_BATCH_CHECK=1`) | pilot: shadow; others: native, lean, shadow | as with the production library; every reply equal to the reference reply |
| baseline | test (`265:malformed`) | lean | fatal |
| baseline | test (`RJISA_STUB_WIRE_VERSION=3`) | lean | fatal at load (wire version 3) |
| baseline | none | shadow | fatal |

`tools/ffi/check_ffi_report.py --class NAME:EXPR` checks per-class counters. Environment:
`RJISA_ROCM_FFI` (rocm-systems checkout, default `~/rjisa-rocm-ffi`), `RJISA_FFI_BUILD`
(default `~/rjisa-builds/ffi`), `RJISA_FFI_OUT` (default `~/rjisa-builds/ffi-runs`),
`RJISA_FFI_SKIP_BUILD=1`, `RJISA_FFI_REPEAT`. Building rocjitsu by hand:
`ffi/build_rocjitsu.sh ROCM_SYSTEMS BUILD_DIR [targets]`; it copies `ffi/include`, `ffi/runtime`
and `ffi/rocjitsu` to `BUILD_DIR/rjisa-ffi` and configures `RJ_LEAN_BACKEND_DIR` there, so the
build does not refer to the checkout (a worktree) it was started from.

| Variable | Effect |
|---|---|
| `RJ_LEAN_BACKEND_LIB` | libRjIsaFfi.so or libRjIsaFfiTest.so (Level A shims; Level B `lean`/`shadow`) |
| `RJ_LEAN_SHARED_LIB` | libleanshared.so, loaded first (optional) |
| `RJ_EXECUTION_BACKEND` | `native`, `lean`, `shadow` (overrides the config key) |
| `RJISA_LEVELA_REPORT`, `RJISA_FFI_REPORT` | JSON reports at exit |
| `RJISA_SHADOW_LOG`, `RJISA_SHADOW_LOG_MAX` | shadow log (JSON lines): mismatch and diagnostic difference records, records kept of each |
| `RJISA_STUB_INJECT` | the test library's injection (ignored by the production library) |
| `RJISA_BATCH_CHECK`, `RJISA_STUB_WIRE_VERSION` | the test library's reference-reply check and claimed wire version |

## Limits of version 4

- Lean serves the classes of `RjIsaFfi.Cdna4.servedClasses` (`coveredClasses ++ memClasses`).
- `shadow` mode does not compare wakeups and the scalar, vector and L2 cache events (no state
  the adapter can read; counted), and counts diagnostics instead of comparing them.
- `lean` mode applies events after the writes: `s_sendmsghalt` delivers its message natively
  before STATUS.HALT is set, in `lean` mode after (a message handler sees HALT set).
- In `lean` mode the register callbacks are the adapter's: one read of each gathered source
  operand on EXEC and one write per destination register. Native bodies read one lane
  (`v_readfirstlane_b32`), the selected operand (`s_cselect_b32`, `v_cndmask_b32`) or the DPP
  source lanes, write SGPR pairs as one register and SDWA results lane by lane; observers see
  different callback counts (values and state are the same).
- A memory request carries the fields of `RjIsa.Mem.VectorReq`/`ScalarReq`; the image fields
  (`image_bc_format`, `aux_state`) are not built, and the `pipeline` fields belong to rocjitsu.
- NaN allowances name SGPR, VGPR, AccVGPR and TTMP words only, in groups of at most 8 words and
  64 elements; an allowance outside that is a model gap.
- The batch holds the decoded operands' registers (VGPRs at their GPR-indexed offset); a body
  that reads another register (an operand `to_register_ref` does not name, wave32 lanes 32-63)
  is a batch miss and runs natively. SDWA/DPP selection and
  source modifiers are left to the Lean function (the encoding words are in the request).
- Level A returns the mirror's representative for NaN-free elements of loose-mode calls; a
  native NaN payload may differ there (the baseline launch has none).

## Level B, gfx1250 (wire version 5)

Phase 8 unit p8-ffi5. rocjitsu's cdna5 decoders (gfx1250, gfx1251) get the same three backends
as cdna4. The cdna5 adapter is `ffi/rocjitsu/cdna5/lean_backend_cdna5.cpp`, and its class table is
`cdna5_adapter_table.inc`: 1,623 classes, generated by `tools/ffi/gen_adapter.py --arch cdna5`
from `inventory/isa/cdna5/forms.jsonl` and checked id by id against rocjitsu's
`cdna5::InstructionExecutionId`. The Lean side is `RjIsaFfi.Cdna5` and `RjIsaFfi.Cdna5Wire`;
its exports are `rjisa_ffi_cdna5_table`, `rjisa_ffi_cdna5_coverage` and `rjisa_ffi_exec_cdna5`.

The cdna5 path adds to cdna4 without changing it:
- the cdna4 functions, version 4 bytes, logs and replays are unchanged;
- `gen_adapter.py --check` still reproduces the cdna4 outputs byte for byte;
- a process that runs both architectures keeps its cdna4 decoders on their own selection.

The campaign is in docs/campaign5.md.

### Selection (patch 0002)

`ffi/patches/0002-lean-execution-backend-cdna5.patch` is applied after 0001.
`ffi/build_rocjitsu.sh` applies `ffi/patches/*.patch` in order. The patch changes two files:
- `cdna5/target_provider.cpp`: `create_target_decoder` calls
  `rjisa::cdna5::select_execution_backend` for a target with execution.
- `cdna5/CMakeLists.txt`: with `RJ_LEAN_BACKEND_DIR`, it compiles `<dir>/rocjitsu/cdna5/*.cpp`
  into `rocjitsu_isa_cdna5_exec`. The loader and `LeanBackendAccess` come from the cdna4 library.

The selection is the first of these that is set:
1. `RJ_EXECUTION_BACKEND_CDNA5`, which selects the cdna5 backend alone;
2. `RJ_EXECUTION_BACKEND`;
3. the compute unit's `execution_backend` key.

Unset or `native` gives rocjitsu's own backend. With `lean` or `shadow`, the adapter loads
`RJ_LEAN_BACKEND_LIB` once and checks it:
- it resolves the three cdna5 functions (`rjisa::ffi::load_cdna5`);
- it probes the reply version (5);
- it checks the class count (1,623) and the class digest against the table;
- it reads the coverage table.

Any failure is fatal, as for cdna4. The variables `RJISA_FFI_REPORT`, `RJISA_SHADOW_LOG` and
`RJISA_SHADOW_LOG_MAX` are read first with the suffix `_CDNA5`, so that a process running both
adapters writes two reports.

### Wire version 5

`RJISA_EXEC_WIRE_VERSION_CDNA5` is 5 and is `RjIsaFfi.Cdna5Wire.execWireVersion5` on the Lean side.
A request uses version 4's header layout and register batch, with these differences:

- The version is 5 and the target is gfx1250 (5) or gfx1251 (6). The target selects the
  architecture: the wave configuration and the Lean decoder's feature mask.
- `wave size` is 32 and `accum_vgpr_base` is 0. gfx1250 has no AccVGPRs.
- The literal argument is 0, because a cdna5 literal is part of the encoding words.
- The word at offset 156, reserved in version 4, is the wave's scratch lane size
  (`scratch_lane_size()`). A VFLAT body reads it to translate private addresses.
- A vector key is the **physical** VGPR that the native body accesses:
  - The key is the operand's field plus 256 × the VGPR-MSB bank of the operand's role (MODE[19:12],
    `vgpr_msb_for_role`).
  - `apply_gpr_idx` then applies, as `Isa::resolved_vgpr_offset` does. gfx1250 has no GPR
    indexing, so the offset is unchanged.
  - Keys are below 1,024 (`kVgprKeyBound5`).
  - A key at or past the wave's VGPR allocation is left out. Lean reads 0 there, as the native
    storage does.

A reply uses version 4's layout with version 5. Its VGPR writes and allowances name physical
VGPRs, and the AccVGPR kind never appears. Version 5 adds one event kind, 24,
`setreg_vgpr_msb_hazard`, with no payload. The adapter applies it with
`Wavefront::arm_setreg_vgpr_msb_hazard`, and shadow mode expects the latch armed. A version 4
reply with kind 24 is still malformed (`check_event` takes the version). Lean checks every request against its own cdna5
decode of the words: the decoded class must equal the class id, and every word passed must be
consumed. Otherwise the request is rejected, which is fatal in the adapter.

**Gather.** The batch holds every register that a decoded operand names:
- SGPRs inside the addressable allocation;
- VGPRs at their physical key;
- TTMPs.

Three kinds of instruction read registers that no decoded operand names, so the adapter adds
them:

- **M0-relative VGPRs** (`v_movrels_b32`, `v_movreld_b32`, `v_movrelsd_b32`, `v_movrelsd_2_b32`,
  `v_swaprel_b32`, VOP1 and VOP3):
  - The adapter computes the relative source and destination as the native body does
    (`relative_vgpr_index` on the physical field). The offset is M0, or M0[9:0] and M0[25:16] for
    the split forms.
  - The relative source is published as the read; the encoded source is not.
  - An out-of-range source falls back to v0, as the native body does.
- **M0-relative SGPRs** (`s_movrels_b32/b64`, `s_movreld_b32/b64`, `s_movrelsd_2_b32`):
  - `relative_scalar_selector` gives the selector.
  - The adapter adds its SGPRs, or its TTMPs for selectors 108-123.
- **The tied accumulator of `v_swmmac_bf16f32_16x16x64_bf16`**:
  - `exec_sparse_matrix<…, 4, …, 8>` reads eight registers from the destination and writes four.
  - The destination operand names only four, so the adapter adds the other four.

A body that reads any other register is a batch miss and runs natively.

### The callback boundary

The adapter answers a class callback. rocjitsu runs that callback inside
`execute_instruction_locked`, after `report_static_isa_diagnostics`. That function reports these
static diagnostics (`compute_unit.cpp:2050-2083`):
- invalid VOPD operand combinations;
- WMMA/IU modifiers;
- misaligned scalar tuples;
- FP8 scale selectors.

Some cdna5 bodies report these diagnostics first, because the cdna5 step does not
(`Glue.Cdna5.Vopd.pair`, `Glue.Cdna5.Wmma.staticUbP`, `Glue.Cdna5.VfpConv.staticUbP`).
`RjIsaFfi.Cdna5.callbackBody` drops undefined-behaviour events with those reasons from the reply.
Without this, shadow mode counted a VOPD bank conflict twice and reported a diagnostic
mismatch. The contract test keeps that request as a fixture.

### Served classes

`RjIsaFfi.Cdna5.answer` serves every class of `RjIsa.Exec.Table.forms5` whose form has a body
kernel (`Kernel.body`) or a memory body (`Form.mem`). The production path is cdna4's
`Cdna4.execExec`, which runs the read program on the batch with the Lean decode's instruction
carrier; a memory body runs the same way (`runMemRd`). A VFLAT body that translates private
addresses (`Form.memAt`) also reads the wave's scratch lane size, so the adapter runs it on
`memStateOf`: `WaveState.dispatchRaw` with the header's `scratch_lane_size`. Theorem
`memVflat_memAt_laneSize` shows that such a body reads no other part of that state, and a
`#guard` checks that every `memAt` class is a VFLAT class. These classes are not served and run
natively:
- full-state kernels (`Kernel.full`): S_GETREG, S_SETREG_B32, S_SLEEP*, S_SENDMSG_RTN* and the
  barrier forms, and S_SETREG_IMM32_B32 for any HWREG but MODE (see below);
- class 7, `s_get_shader_cycles_u64`. It reads the engine's global time, which the request does
  not carry, and the SCTRL table fixes `CuInputs` at its defaults;
- the tensor DMA (`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`) and the cluster multicast loads
  (`CLUSTER_LOAD_*`), by design (`nativeMemClasses`);
- the async stores from LDS (`GLOBAL_STORE_ASYNC_FROM_LDS_*`, `nativeMemClasses`). The native
  callback copies each lane's LDS source bytes into the request's store data
  (`vglobal_exec.cpp:2025-2035`). The request carries no LDS contents, and the Lean body leaves a
  zero payload for the issue boundary to fill (`Mem.Cdna5.Flat.Spec.form`). In the campaign
  these classes gave 4 shadow mismatches on `store_data` and 4 failing lean-mode gtests before
  they were made native (P174).

**S_SETREG_IMM32_B32 to MODE** (`setregAnswer`). On gfx1250 the MODE write of
`S_SETREG_IMM32_B32` also arms the `S_SET_VGPR_MSB` hazard latch, so the class has a full-state
kernel. For a MODE HWREG, `write_hwreg_field` reads only MODE and the literal, and changes only
MODE and the latch. The answer runs the form's own kernel on the request's wave (`waveOf`:
`WaveState.dispatchRaw` with the header's words). It replies with the MODE write and, when the
kernel armed the latch, the `setreg_vgpr_msb_hazard` event (gfx1250 arms it, gfx1251 has no
fixup and does not). It is a model gap when the kernel changes anything else that it
checks (`setregOthersKept`). Any other HWREG is a model gap ("HWREG n is not MODE").

### Memory requests

A cdna5 memory body ends in the gfx1250 request (`RjIsa.Mem.Cdna5.MemRequest`). Its `VectorReq` is
cdna4's with the fields only gfx1250 bodies set: the block transfer mask (`block_dword_mask`,
`is_block_transfer`), the cluster loads' `request_force_l1_bypass`, the async stores' `lds_src`
and `per_lane_lds_src_bytes`, and the cluster multicast (`cluster_multicast`,
`cluster_mcast_mask`). Schema 1 already names all of them, because it lists every
`VectorMemState` field. So the reply carries the request as cdna4's record: the record of its
cdna4 projection plus those seven fields, in schema order (`RjIsaFfi.Cdna5.records5`). The scalar
request is cdna4's. A tensor DMA request has no request state the adapter builds and is a model
gap.

The adapter handles the record as the cdna4 adapter does (`../lean_mem_cdna4.h`):
- In `lean` mode it builds the native `VectorMemState` or `ScalarMemState` before any effect and
  attaches it with `set_data`. A record it cannot build runs the native callback
  (`effect_memory`).
- In `shadow` mode it compares the native callback's request field by field with the state built
  from the record (`mem::compare`), and the presence of a request.

The library covers 1,595 of the 1,623 classes: 1,235 body kernels, 359 memory bodies and
S_SETREG_IMM32_B32. The other 28 are:
- the 14 full-state kernels;
- class 7;
- the 13 tensor DMA (2), cluster multicast (7) and async store from LDS (4) classes.

### Modes and reports

`lean` and `shadow` mode work as for cdna4 (above), on the cdna5 wave.

Shadow mode snapshots and compares these words:
- every SGPR word, every VGPR word in all four banks and every TTMP word;
- EXEC, VCC, M0, STATUS, MODE (which carries the VGPR-MSB bank), TRAPSTS, FLAT_SCRATCH, PC;
- the pending ALU causes, the execution error and the run state;
- the end reason, the wait target and counters, the sleep count and the trap flags;
- the gfx12 words that no served reply writes: TRAP_CTRL, the exception, XNACK and scheduling
  words, IB_STS2, the VGPR allocation and the setreg VGPR-MSB hazard latch.

The comparison policy is cdna4's:
- Every word is compared exactly.
- A NaN allowance (`Allow.wire`) admits a native word inside it.
- The clock allowance applies to a reply that carries one clock event and writes exactly its
  sample.
- A difference in undefined-behaviour reports is a mismatch.

The report is `lean-rj-isa/lean-backend-report/v6` with `"arch": "cdna5"`. It has the cdna4
counters; `served_sdwa` is always 0, because gfx12 has no SDWA. `served_dpp` counts served
VOP1/VOP2/VOPC calls with a DPP16 or DPP8 word.

### Contract test

`scripts/ci_ffi5.sh` runs these checks:
1. both generators with `--check` (cdna4 byte for byte, and `--arch cdna5`);
2. `lake build RjIsaFfi:shared`, with the cdna5 exports and `rjisa_lean_exec_cdna4` present;
3. `ffi/test/ffi5_contract_test.cpp` on the production library.

The contract test covers:
- start-up, table identity and coverage;
- version 5 probes;
- the sixteen VGPR-MSB bank pairs of a served `v_mov_b32`;
- a wave32 EXEC with a non-zero upper half;
- gfx1251;
- batch keys up to 1,023;
- every request rejection;
- the cdna4 entry unchanged: a version 4 request is served and a version 5 request is rejected;
- the memory request records of `s_load_b32`, `ds_load_b32` and `ds_store_b32`;
- `flat_load_b32` on addresses above FLAT_SCRATCH: with a scratch lane size of 0 they stay
  global, and with 0x100 the body translates them as private;
- `s_setreg_imm32_b32`:
  - the MODE write on gfx1250, with the hazard latch event;
  - the same write on gfx1251, which does not arm the latch;
  - a model gap for TRAP_CTRL;
  - the event valid in version 5 only;
- the campaign's triage fixtures (docs/campaign5.md, "Triage").

`ffi5_contract_test LIB --replay LOG` re-runs the cdna5 records of a shadow log byte for byte.
`ffi5_contract_test LIB --bench N` times a served `v_mov_b32`, a not-covered `s_mov_b32` and a
rejected request.

### Performance

`ffi5_contract_test LIB --bench 2000`, pinned to one CPU of nod:

| Call | Time per call |
|---|---|
| served `v_mov_b32` (banks 1 and 2) | 163.6 µs |
| served `v_mov_b32` with 64 VGPRs in the batch | 166.3 µs |
| `s_mov_b32` answered "not covered" after the decode check | 6.5 µs |
| request rejected by the header parse | 3.1 µs |

For comparison, cdna4 spends 1,440.5 ns per served call (reports/perf.md). The decode check
costs about 3 µs. Almost all of the rest is the cdna5 body's read program
(`RjIsa.Operand.Rd`, a free monad whose `bind` re-associates every continuation,
`RjIsa/Operand/Slice.lean:149-151`): the cdna5 glue has none of the `csimp` fast paths of the
cdna4 bodies.

The cdna4 adapter only moved `LeanBackendAccess` into `lean_backend_access.h`, and the version 4
codec only gained defaulted bound and version parameters. docs/campaign5.md, "cdna4 unchanged",
has the cdna4 measurement.

### Limits of version 5

- Full-state kernels and class 7 run natively (see "Served classes"). Tensor DMA and cluster
  multicast stay native by design. The async stores from LDS stay native because the request
  carries no LDS contents. docs/campaign5.md, "Unserved paths", lists each class with its reason.
- In `lean` mode the SWMMAC classes' reads of their destination (the tied accumulator) are not
  published as reads, as for every destination operand.
- The cdna4 limits above apply (register callbacks in `lean` mode, uncompared events).
