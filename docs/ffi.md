# Running Lean inside rocjitsu (FFI)

Plan §2.8 and Phase 1 unit 1f. Two levels share one shared library, `libRjIsaFfi.so`:

- **Level A** (arithmetic substitution): every `rj_arith_*` call that rocjitsu makes is redirected,
  at the link that resolves it, to a shim that runs the entry's lean-rj-arith mirror and stores
  its outputs, or calls the native entry when Lean does not cover the call.
- **Level B** (instruction execution): a patched rocjitsu selects, per compute unit, an execution
  backend for gfx950 (`native`, `lean` or `shadow`). The Lean backends route every cdna4 class
  through an adapter that sends the instruction's operand slice to Lean and applies (`lean`) or
  checks (`shadow`) the reply. Lean reads the request as the operand layer's slice and runs
  a class's program over it (`RjIsa.Operand`, docs/operands.md). Lean covers the four pilot
  classes (docs/pilot.md) and answers "not covered" for the other 1,506, whose calls run the
  native callback. Later units register more (see "Covering a class").

| Path | Content |
|---|---|
| `RjIsaFfi.lean`, `RjIsaFfi/` | Lean side: wire codecs (`Bytes`, `Slice`), Level A (`Arith`), Level B (`Exec`: requests as operand-layer slices, bodies, replies; `Cdna4`: class registry), `@[export]`s (`Export`), generated tables (`Gen/`) |
| `ffi/glue/rjisa_ffi_glue.c` | the C ABI over the Lean exports (the only code that sees Lean objects) |
| `ffi/include/rjisa_ffi.h` | the C ABI |
| `ffi/include/rjisa_wire.hpp` | C++ codec and validation of both wire formats |
| `ffi/include/rjisa_arith_table.h` | Level A entry names by id (generated) |
| `ffi/runtime/rjisa_runtime.{h,cpp}` | loading the library into a host, thread guard |
| `ffi/levela/levela_runtime.{h,cpp}` | Level A marshalling, fallback, counters |
| `ffi/rocjitsu/` | Level B adapter (`lean_backend_cdna4.cpp`) and its class table (`cdna4_adapter_table.inc`, generated) |
| `ffi/patches/0001-lean-execution-backend.patch` | rocjitsu patch (backend selection, config key, CMake) against rocm-systems e74d2436 |
| `ffi/build_rocjitsu.sh` | apply the patch and build rocjitsu with the backend |
| `ffi/test/ffi_contract_test.cpp` | contract tests and the replay tool |
| `tools/ffi/` | generators (`gen_adapter.py`, `gen_level_a.py`), harness builder, launch and report checks |
| `scripts/ci_ffi.sh`, `scripts/run_ffi_rocjitsu.sh` | quick CI and the full rocjitsu check |

## The library

`lake build RjIsaFfi:shared` writes `.lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so`
("libRjIsaFfi.so" below): the RjIsaFfi modules, the RjIsa and RjArith objects they import
(`static.export` facets) and the C glue, linked against `libleanshared.so` (`DT_NEEDED`; the
toolchain's copy is `$(lean --print-libdir)/libleanshared.so`). `RjIsa` never imports
`RjIsaFfi` (`lake exe isalint` checks it); `RjIsaFfi` is the only library with `@[export]`s.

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

`RJISA_FFI_ABI_VERSION` (C functions and Lean exports), `RJISA_ARITH_WIRE_VERSION` (Level A
bytes) and `RJISA_EXEC_WIRE_VERSION` (Level B bytes) are independent; each is defined on both
sides (`ffi/include/rjisa_ffi.h`, `RjIsaFfi/Version.lean`). Any change to a layout, a tag or a
status meaning bumps its version. A host refuses a library of another ABI; Lean rejects a frame
or request of another wire version; the C++ parsers reject a reply of another wire version. The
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
[id]`) when Lean will not execute it:

- `lean` mode and the class is not covered (no gather, no Lean call);
- a scoped operand delegate is active, or the instruction is a memory operation whose
  destination lies outside the allocation (the native callback's own guards: delegate
  validation and the empty-mask path);
- Lean answers `notCovered` or `modelGap`;
- `lean` mode and a served reply carries effects the adapter cannot apply yet (events, a memory
  request, a FLAT_SCRATCH or PC write): counted as `effect_unsupported`.

### Request (`RJISA_SLICE_MAGIC` "RJSL", version 1)

`rjisa_ffi_exec_cdna4(class_id, words, nwords, literal, request)`: `class_id` is the index in
rocjitsu's `cdna4::InstructionExecutionId` (the order of
`G/cdna4/execution_backend_exec.cpp`, which `cdna4_adapter_table.inc` reproduces and the
adapter checks with one `static_assert` per class); `words` are all encoding words of the
instruction, literal included; `literal` has bit 32 set when the encoding has a literal, which
is then bits 31..0 (bits 63..33 are 0). The adapter derives it from the class: base-1
encodings with two words, unless the second is an SDWA or DPP word (VOP1, VOP2, VOPC with
src0 249 or 250).

| Offset | Type | Field |
|---|---|---|
| 0 | u32 | magic `0x4C534A52` |
| 4 | u16 | wire version |
| 6 | u16 | header bytes (96) |
| 8 | u32 | target (`rj_code_target_id_t`, 2 = gfx950) |
| 12 | u32 | class id (must equal the call's) |
| 16 | u32 | flags (0) |
| 20 | u8 | wave size (32 or 64) |
| 21 | u8 | operand record count |
| 22 | u8 | encoding word count (must equal `nwords`) |
| 23 | u8 | wave flags: bit 0 `in_trap_handler()` (other bits 0) |
| 24 | u64 | EXEC (`exec_raw()`) |
| 32 | u64 | VCC (`vcc()`) |
| 40 | u64 | VGPR write mask (`vgpr_write_mask()`) |
| 48 | u64 | the compute unit's `arithmetic_flags()` |
| 56 | u64 | PC |
| 64 | u64 | FLAT_SCRATCH (`scratch_base()`) |
| 72 | u32 | M0 |
| 76 | u32 | STATUS (SCC is bit 0) |
| 80 | u32 | MODE |
| 84 | u32 | TRAPSTS |
| 88 | u16 | `num_sgprs()` |
| 90 | u16 | `num_vgprs()` (ordinary plus AccVGPRs) |
| 92 | u16 | `accum_vgpr_base()` |
| 94 | u16 | 0 |
| 96 | | operand records |

One record per decoded source, then per decoded destination (`Instruction::src_operand(i)`,
`dst_operand(i)`):

| Offset | Type | Field |
|---|---|---|
| 0 | u8 | direction: 0 source, 1 destination |
| 1 | u8 | position in the instruction's source or destination list |
| 2 | u8 | kind |
| 3 | u8 | width: dwords per lane (vector kinds) or dwords |
| 4 | u16 | operand size in bits |
| 6 | u16 | register index (sN, vN, accN, ttmpN; word index for EXEC/VCC/PC) |
| 8 | u32 | encoding value |
| 12 | u32 | physical register in the compute unit's file (SGPR, VGPR kinds), else `0xffffffff` |
| 16 | u32 | value count |
| 20 | u32 | flags: bit 0 reads its value, bit 1 writable, bit 2 resolved |
| 24 | | values (u32) |

Kinds: 0 none, 1 SGPR, 2 VGPR, 3 AccVGPR, 4 EXEC, 5 VCC, 6 SCC, 7 M0, 8 FLAT_SCRATCH, 9 TTMP,
10 PC, 11 constant (inline or literal, `Operand::const_value`), 12 MODE, 13 TRAPSTS, 14 STATUS.
Register operands come from `Operand::to_register_ref` (or `to_special_reg_class`). A resolved
record carries `width` values (scalar kinds) or `width × wave size` values, register-major
(vector kinds), for sources and destinations alike (a destination's values are its old
contents); an unresolved one (a register outside the addressable range, FLAT_SCRATCH, an operand
with no register or constant, such as VCC_LO or M0 as plain source selectors) carries none, and
the header fields hold those registers. SGPRs are resolved inside the 16-rounded allocation
(`rounded_sgpr_count`), VGPR n at offset n of the wave's VGPR allocation and AccVGPR n at
`ACC_VGPR_OFFSET` (256) + n, inside their banks (`Wavefront::vgpr_bank`); values are read from
raw storage without observation callbacks. The records name the registers of the decoded
operands without GPR_IDX relative indexing; MODE and M0 are in the header, so a body that
applies GPR_IDX reads the indexed register and, when the request lacks it, answers a model gap.

**The request as operand-layer locations** (`RjIsaFfi.Exec.loc?`). Lean reads a request as the
operand layer's slice (`RjIsa.Operand.Loc`, docs/operands.md): `Cell.execLo/Hi`, `vccLo/Hi`,
`flatScratchLo/Hi`, `pcLo/Hi`, `m0`, `status`, `mode`, `trapsts`, `Loc.inTrapHandler` and
`Loc.vgprWriteMask` from the header; `Cell.sgpr i`, `Cell.ttmp i` and `Cell.vgpr u lane` (unified
index: `u < 256` is `v[u]`, `u ≥ 256` is `a[u - 256]`) from the resolved records; 0 for a cell
outside the wave's storage (`Cell.InBounds`, as `WaveState.readCell`). The apertures, the LDS
window and the identity locations (`ldsBase`, `codeLoadBias`, ...) are not in version 1. The
wave configuration is `RjIsaFfi.Exec.config`: gfx950, the wave size, `num_sgprs`, `num_vgprs`,
`accum_vgpr_base`, and the semantics (bits 18:16) and host CPU bits (15:0) of the arithmetic
flags; a configuration `WaveConfig` cannot express (other flag bits, a reserved semantics) or
that `WaveConfig.validate` rejects is a model gap.

Lean rejects a request whose magic, version, header size, class id, word count, target or
record counts are wrong, and decodes the words with the generated cdna4 decoder
(`RjIsa.Decode.decodeWindow`): the decoded class must equal `class_id`, the decoder must consume
exactly `nwords` words and its literal must equal `literal`. Any disagreement is a rejected
request (status 3, detail "class mismatch: ..." etc.), which the adapter treats as fatal.

### Reply (`RJISA_REPLY_MAGIC` "RJRP", version 1)

| Offset | Type | Field |
|---|---|---|
| 0 | u32 | magic `0x50524A52` |
| 4 | u16 | wire version |
| 6 | u16 | header bytes (32) |
| 8 | u32 | class id (echo) |
| 12 | u8 | status |
| 13 | u8 | execution error (`amdgpu::InstructionExecutionError`, 0 none, at most 9) |
| 14 | u16 | 0 |
| 16 | u32 | write count (at most 64) |
| 20 | u32 | event count (at most 64) |
| 24 | u32 | memory request bytes |
| 28 | u32 | detail bytes |
| 32 | | detail (UTF-8), writes, events, memory request |

A write: u8 kind, u8 0, u16 register index, u16 width (1..32), u16 0, u64 lane mask, u32 value
count, u32 0, values. Vector kinds carry `width × wave size` values and apply the lanes of the
mask (which must lie in the wave); scalar kinds carry `width` values and a zero mask. Writable
kinds: SGPR, VGPR, AccVGPR, EXEC, VCC, SCC, M0, FLAT_SCRATCH, TTMP, PC, MODE, TRAPSTS, STATUS. An
event is (u32 kind, u32 argument); version 1 defines no event kind and no memory request format
(reserved for Phase 3).

| Status | Meaning | Adapter |
|---|---|---|
| 0 served | Lean executed the instruction | `lean`: apply; `shadow`: compare |
| 1 not covered | no Lean function for the class | native callback |
| 2 model gap | the class is covered, not this input | native callback, counted |
| 3 rejected | malformed or inconsistent request | fatal |

The adapter parses the complete reply before using it (`wire::parse_reply`: magic, version,
header size, class echo, status, error range, no effects unless served, counts, kinds, widths,
lane masks, value counts, no trailing bytes) and checks every write against the wave
(`wire::check_writes`: SGPRs inside the 16-rounded allocation, VGPRs and AccVGPRs inside their
banks, TTMP below 16, special registers at index 0 with their widths). Any failure is fatal,
before any
write: the process prints a replayable JSON record (below) and aborts. There is no silent
fallback for a malformed reply, a rejected request, an ABI or table mismatch.

### `lean` mode

A served, applicable reply is applied through `amdgpu::RegisterAccess` (so plugins observe
the writes): first the source reads of every resolved source record are published
(`read_sgpr_region`, `read_vgpr_region` over EXEC), then SGPR and VGPR/AccVGPR writes (vector
writes per lane of the mask), EXEC (`write_exec`, `write_exec_lo/hi`), VCC (`set_vcc_raw`), SCC
(`write_scc`), M0, MODE, TRAPSTS, STATUS, TTMP, and the execution error
(`report_instruction_execution_error`).

### `shadow` mode

Lean is called for every instruction (outside the guards). Served replies are checked (§2.8):
the adapter snapshots the wave without side effects (EXEC, VCC, M0, STATUS, MODE, TRAPSTS, PC,
FLAT_SCRATCH, wave state, execution error, TTMP0-15, the vm/lgkm/exp/vs wait counters, whether
the instruction holds dynamic memory state, every SGPR of the 16-rounded allocation, every VGPR
and AccVGPR of its banks in every lane), runs the native callback once, snapshots again and
compares the native
state with the first snapshot plus Lean's writes. Each differing location is a mismatch:
`value` (Lean wrote it and native disagrees), `unexpected` (outside Lean's writes: native wrote
something Lean did not predict, including PC, wave state and wait counters), `exec_error`,
`memory_request` (native issued memory work and Lean's reply has no request, or the reverse;
request contents are not compared in version 1). Every mismatching call is
counted per class; the first `RJISA_SHADOW_LOG_MAX` (default 16) are appended to
`RJISA_SHADOW_LOG` as JSON lines:

```json
{"event":"shadow_mismatch","class_id":265,"class":"VMovB32Vop1","mnemonic":"V_MOV_B32",
 "pc":"0x...","wave":{"dispatch_id":0,"wg_id":0,"wave_in_group":0},"words":"0003027e",
 "literal":"0x0","request":"524a534c01005000...","reply":"524a525001002000...",
 "mismatches":64,"details":[{"what":"value","loc":"v1[0]","pre":"0x...","lean":"0x...",
 "native":"0x..."}, ...]}
```

`ffi_contract_test LIB --replay LOG` re-runs each logged call (`class_id`, `words`, `literal`,
`request`) through the library and requires the reply bytes to match the log (with the same
`RJISA_STUB_INJECT`, if any). Fatal errors print the same record with `"event":
"malformed_reply"` or `"rejected_request"` and a `"why"`.

### Reports

`RJISA_FFI_REPORT` names a JSON report written at exit (`lean-rj-isa/lean-backend-report/v1`):
modes used, covered classes, totals and per executed class: `calls`, `guard`, `not_covered`,
`model_gap`, `served`, `effect_unsupported`, `shadow_compared`, `shadow_mismatched`, plus
`shadow_logged` and the time in Lean. A one-line summary goes to stderr.
`tools/ffi/check_ffi_report.py` checks these counters.

### Test hook

`RJISA_STUB_INJECT=<class id>:<mode>` (read when the library initializes; an unparsable value
fails initialization) makes the Lean stub cover one class:

| Mode | Reply |
|---|---|
| `copy` | served: destination 0 receives source 0 in every lane of EXEC (a correct `v_mov_b32` for plain VOP1 encodings) |
| `value` | served: as `copy` with bit 0 flipped (wrong values) |
| `mask` | served: source 0 into destination 0 in the lanes outside EXEC only (wrong lanes) |
| `gap` | model gap |
| `malformed` | the `value` reply truncated by 3 bytes |
| `wmask` | class 551 only: the pilot handler with the seeded wrong VGPR write mask (every lane published; docs/pilot.md), which shadow mode must detect |

The served modes are `Body.ofEff` programs over the operand layer (`execMaskP`, `readLane32P`,
`writeLanes32P` on the decoded operands with the decoder's setters, `srcOperandsMeta` and
`dstOperandsMeta`) run through the same path as a
handler (`RjIsaFfi.Exec.execute`); they answer a model gap unless destination 0 is a VGPR and
the encoding is plain (one word or a literal).

## Covering a class

A covered class is a Lean function of type `RjIsaFfi.Exec.Handler`:

```lean
abbrev Body := RjIsa.Operand.Prog (Option String)        -- result: none = executed, some why = model gap
abbrev Handler := RjIsa.WaveConfig → RjIsa.Decode.DecodedInst → Body
def Body.ofEff : RjIsa.Operand.Eff → Body                 -- Eff = Rd (List Write), reads see the pre-state
def Body.gap (why : String) : Body
```

It models the class's execution callback, which rocjitsu runs inside
`execute_instruction_locked` (the error clear, `discards_valu_result` and the protected-TTMP SCC
restore happen outside it; `compute_unit.h:1680-1723`). It gets the request's wave
configuration and the Lean decode of the words (`srcOperandsMeta`/`dstOperandsMeta`, the
decoder's setters, docs/operands.md) and returns its program over the operand slice model: usually
`Body.ofEff` of an `Eff` built from `readLane32P`, `readScalar32P`, `writeLanes32P`,
`writeScalar32P`, `writeSccW`, ...; a native-order `Prog` when the body reads a location it
wrote; `Body.gap why` (or a `.done (some why)` leaf) for a form or input it does not model.

`RjIsaFfi.Exec.execute` runs the body on the request (`runBody`: reads from the request,
earlier writes of the same body win, a location the request does not hold is a model gap),
folds the writes into final cell values and builds the reply (`toReply`: one write per written
scalar cell, EXEC/VCC/FLAT_SCRATCH/PC as pairs, one vector write per VGPR or AccVGPR with the
written lanes as its mask, the last reported execution error).

Steps:

1. Write the handler in a module `RjIsaFfi/Cdna4.lean` imports (its semantics can live in
   `RjIsa/`; only the registration is in `RjIsaFfi`).
2. Register it in `RjIsaFfi.Cdna4.handlers : List (String × Handler)` under the class name of
   `RjIsaFfi.Gen.Cdna4Classes.names` (the order of `G/cdna4/execution_backend_exec.cpp`; a
   `#guard` checks every name). The pilot classes are `SAddU32Sop2` (id 127), `VMovB32Vop1`
   (265), `VAddF32Vop2` (551) and `VAddF32Vop3` (805). `coverage` follows.
3. `scripts/ci_ffi.sh`, then `RJISA_FFI_SKIP_BUILD=1 scripts/run_ffi_rocjitsu.sh` (the adapter is
   generic, so rocjitsu is not rebuilt), plus a shadow and a lean launch whose report shows
   `served > 0` for the class, `shadow_mismatched == 0`, and the native baseline reproduced.

No C++ change is needed unless the class reads a location version 1 does not carry or needs an
effect it cannot express (events, a memory request); such a change bumps
`RJISA_EXEC_WIRE_VERSION` on both sides.

## Building and running

```sh
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
export RJ=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu
export RJB=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436
scripts/ci_ffi.sh            # libRjIsaFfi.so, generator checks, contract tests (a few seconds)
scripts/run_ffi_rocjitsu.sh  # full: Level A, patched rocjitsu, Level B runs
```

`scripts/ci_ffi.sh` (run by `scripts/ci.sh`) checks the generated tables, builds
`RjIsaFfi:shared`, checks its `DT_NEEDED libleanshared.so`, and builds and runs
`ffi/test/ffi_contract_test.cpp` (g++-13; it loads the library like a host): start-up (ABI and
table identity; loading with another ABI fails before initialization), a Level A call
(`rj_arith_v_add_f32_w64`, 1 + 2 = 3 in active lanes, inactive lanes kept; a frame of another
wire version is rejected), Level B (the pilot coverage table; the pilot `v_mov_b32` handler
served like `copy`; `not covered` for s_mov_b32; s_mov_b32 words under the
v_mov_b32 class id rejected as a class mismatch; a request of another wire version and a
truncated request rejected), ten malformed replies (bad magic, wire version 2, effects without
`served`, writes outside the wave, kind 0, short value count, trailing and missing bytes,
another class) each committing no write to a mock wave, and 2 × 8 worker threads × 300 calls
agreeing with the main thread, each thread entered and finalized once; then the same under
each `RJISA_STUB_INJECT` mode (the served modes: the operand-layer body reads v0 from the
request and writes v1 in exactly its lanes, a mock wave commits only those lanes, a request
without v0 is a model gap naming the missing cell, and a reserved semantics field is a
configuration model gap; `551:wmask` as well), and an unparsable `RJISA_STUB_INJECT` failing
start-up.

`scripts/run_ffi_rocjitsu.sh` builds the harnesses (`tools/ffi/build_ffi_harness.py`), runs the
gfx950 baseline launch (`matmul_tiled`, CPU baseline tier, observers on) for each
configuration and compares all check values of `native_baseline.reduce_run` with
`oracle/baseline/manifest.json` (`tools/ffi/check_ffi_launch.py`); it then runs the native pilot
fixture the same way (`oracle/pilot/pilot_native.py compare` against `oracle/pilot/manifest.json`)
natively, in `lean` and in `shadow` mode, requiring each pilot class served and compared as often
as the manifest's dynamic count, and the `551:wmask` injection detected in `shadow` mode
(`tools/ffi/check_ffi_report.py --class NAME:EXPR` checks per-class counters). Environment:
`RJISA_ROCM_FFI` (rocm-systems checkout, default `~/rjisa-rocm-ffi`), `RJISA_FFI_BUILD`
(default `~/rjisa-builds/ffi`), `RJISA_FFI_OUT` (default `~/rjisa-builds/ffi-runs`),
`RJISA_FFI_SKIP_BUILD=1`, `RJISA_FFI_REPEAT`. Building rocjitsu by hand:
`ffi/build_rocjitsu.sh ROCM_SYSTEMS BUILD_DIR [targets]`.

| Variable | Effect |
|---|---|
| `RJ_LEAN_BACKEND_LIB` | libRjIsaFfi.so (Level A shims; Level B `lean`/`shadow`) |
| `RJ_LEAN_SHARED_LIB` | libleanshared.so, loaded first (optional) |
| `RJ_EXECUTION_BACKEND` | `native`, `lean`, `shadow` (overrides the config key) |
| `RJISA_LEVELA_REPORT`, `RJISA_FFI_REPORT` | JSON reports at exit |
| `RJISA_SHADOW_LOG`, `RJISA_SHADOW_LOG_MAX` | shadow mismatch log (JSON lines), records kept |
| `RJISA_STUB_INJECT` | test hook above |

## Limits of version 1

- Lean covers the pilot classes 127, 265, 551 and 805 (docs/pilot.md). A served reply carries
  one value per word and no pending ALU causes: the pilot handlers answer a model gap for a free
  NaN payload and for causes under the MODE trap enables (`RjIsaFfi.Cdna4.wireGap?`).
- Events, memory requests, FLAT_SCRATCH and PC writes are not applied in `lean` mode (it
  falls back); `shadow` compares FLAT_SCRATCH and PC writes, and the presence of a memory
  request only.
- The request carries no aperture, LDS window or wave identity values; a body that reads them is
  a model gap.
- Operand values are those of the decoded registers; GPR_IDX redirection, SDWA/DPP selection
  and source modifiers are left to the Lean function (the encoding words are in the request).
- Level A returns the mirror's representative for NaN-free elements of loose-mode calls; a
  native NaN payload may differ there (the baseline launch has none).
