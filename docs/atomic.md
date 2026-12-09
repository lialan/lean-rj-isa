# Atomic read-modify-write semantics (Phase 3 U-ATOM)

`RjIsa/Mem/Atomic.lean` is the value every cdna4 atomic stores, exactly as the pinned rocjitsu
memory pipeline (e74d2436) computes it when a lane's access completes. It is pure Lean on
`BitVec`; the floating-point additions run on lean-rj-arith (`RjArith.Float.Host`), with no
`Float` and no `extern`. Lemmas are in `RjIsa/Verify/Atomic.lean`. The differential oracle is
`oracle/atomic/` (direct) plus a cross-check against the O1 memory corpus
(`docs/memory_oracle.md`).

Paths below are relative to `emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/`.

## Semantics

### Completion paths (`Route`)

The pipeline evaluates an atomic in one of four places. Each place has its own admission rule and
passes its own request flags to the evaluators.

| `Route` | Requests | Admission | Completion | Evaluator and flags |
|---|---|---|---|---|
| `scalar` | SMEM atomics | `apply_int_atomic<uint32_t>(op, 0, 0)` succeeds (`memory_pipeline.cpp:953-958`) | `execute_translated_scalar_atomic_rmw` / `execute_cached_scalar_atomic_rmw` (`memory_pipeline.cpp:903-950`) | `apply_int_atomic<T>` at the element width; operands are the source dwords `[0, n)` and the compare dwords `[n, 2n)`, with `n = elem_size / 4` |
| `global` | FLAT/GLOBAL/SCRATCH lanes to global or private memory, MUBUF | `rejects_atomic_operation(local = false)` (`memory_pipeline.cpp:2161-2180`) | `execute_atomic_rmw` (L2) / `execute_translated_atomic_rmw` (`memory_pipeline.cpp:1590-1810`) | packed adds: denormal mode 3 and `atomic_source_nan_first`; FP: `atomic_denorm_mode`, `atomic_legacy_minmax`, `atomic_source_nan_first`, `atomic_minmax_snan_wins`; otherwise `apply_int_atomic` |
| `flatLds` | FLAT lanes the shared aperture routes to LDS | the global rule (`local = false`) | `execute_lds_atomic_rmw` (`memory_pipeline.cpp:1816-1955`) | the LDS evaluator below |
| `lds` | DS atomics | `rejects_atomic_operation(local = true)` (`memory_pipeline.cpp:2808`) | `execute_lds_atomic_rmw` | APPEND/CONSUME: `old ± popcount(lane_mask)`; packed adds: `packed_denorm_mode`, source NaN first; BARRIER_ARRIVE: `lds_barrier_cell_update_arrive`; FP: `atomic_lds_denorm_mode`, source NaN first forced (`apply_fp_atomic` with `local`, `memory_pipeline.cpp:1321-1328`); otherwise `apply_int_atomic` |

`rejects r op w` is the admission rule. Scalar requests admit the 32-bit integer evaluator's
operations at both widths. Vector requests admit:

- the FP operations;
- the integer evaluator's operations at the width (ORDERED_ADD at 8 bytes only);
- the packed adds at 4 bytes;
- on LDS only: APPEND/CONSUME at 4 bytes and BARRIER_ARRIVE at 8 bytes.

A refused operation fails the whole instruction before any memory side effect
(`UnsupportedOperandValue`). `admitted_*` in `RjIsa/Verify/Atomic.lean` lists the admitted sets.

### Integer operations (`intAtomic` = `apply_int_atomic`, `vm/amdgpu/atomic_op.h:65-135`)

| op | stored value |
|---|---|
| SWAP | `src` |
| CMPSWAP | `src` if `old = cmp`, else `old` |
| MSKOR | `(old & ~src) \| cmp` |
| ADD / SUB / RSUB | `old + src` / `old - src` / `src - old` (mod 2^n) |
| SUB_CLAMP / COND_SUB | `old - src` if `src ≤ old`, else `0` / `old` |
| WRAP | `old - src` if `src ≤ old`, else `old + cmp` |
| SMIN / SMAX / UMIN / UMAX | signed or unsigned min/max (`std::min`/`std::max`; ties keep `old`, which has the same bits) |
| AND / OR / XOR | bitwise |
| INC | `0` if `src ≤ old` (unsigned), else `old + 1` |
| DEC | `src` if `old = 0` or `old > src` (unsigned), else `old - 1` |
| CONDXCHG32 | for each 32-bit half: if bit 31 of the source half is set, the source half with bit 31 cleared, else the old half |
| ORDERED_ADD (8 bytes) | if the low dwords match: the high dwords added and the 12-bit ID advanced; else `old` |

Every other operation is the evaluator's failure, `Fail.unsupported`. Admission makes it
unreachable (`apply_ne_unsupported`).

### Floating point (`fpAtomic` = `fp_mode::atomic_scalar`, `isa/arch/amdgpu/shared/fp_mode.h:24-123`)

Operations: FADD, FMIN, FMAX and FCMPSWAP, on `float` and `double` words.

**Input flush.** Bit 0 of the denormal mode keeps input denormals. When it is clear, every input
with a zero exponent field becomes the zero of its sign.

**FCMPSWAP.** The flushed `old` and `cmp` compare equal when neither is a NaN and they are
bit-equal or both zeros. Then the stored value is `src`; otherwise it is the original (unflushed)
`old`.

**FADD.** NaN selection comes first:

- the source NaN when `sourceNanFirst` is set;
- else the `old` NaN;
- else the source NaN.

The selected NaN is quieted. Opposite infinities give the negative default quiet NaN. Otherwise
the result is the host addition: `Host.addF32`/`Host.addF64`, round to nearest even, denormals
kept, which is the x86 SSE result under the default MXCSR. Bit 1 of the denormal mode keeps
output denormals; when it is clear the sum is flushed. The add never sees a NaN, so the host NaN
rule does not matter.

**FMIN/FMAX, `legacy` set.** A signaling NaN wins: `old`'s first, then the source's, quieted.
The other results are the original, unflushed bits of the selected operand.

**FMIN/FMAX, `legacy` clear.** The results are the flushed operands. With `snanWins` set, a
signaling NaN wins, the source's first.

**FMIN/FMAX, both cases.** Against a number, a NaN loses. When both operands are NaNs, the
result is `old` (legacy) or `src` (non-legacy), quieted. Numbers are ordered by the sign-magnitude
total order, so −0 < +0.

### Packed 16-bit adds (`addPacked16` = `fp_mode::atomic_add_packed_16`, `fp_mode.h:127-193`)

PK_ADD_F16 and PK_ADD_BF16 are evaluated per 16-bit half, low half first:

- inputs are flushed unless bit 0 of the mode is set;
- the first NaN is quieted: the source's first when `sourceNanFirst` is set (always on LDS),
  else `old`'s;
- opposite infinities give the negative quiet NaN;
- otherwise the sum is computed in `float` and rounded to the format. F16 uses the `_Float16`
  path g++-13 compiles at x86-64-v3 (`vcvtph2ps` / `vcvtps2ph`, round to nearest even). BF16 uses
  `util::f32_to_bf16_rne` (`lib/util/include/util/data_types.h:138-147`);
- the output is flushed unless bit 1 is set.

The global path passes mode 3. The LDS path passes `packed_denorm_mode`, which DS bodies set from
`MODE` and FLAT bodies leave at its default, 3.

### The lane (`rmw`) and the return value

`apply` returns only the stored value, like the C++ evaluators. The return value lives in the
pipeline, and `rmw` models it:

- every completion path writes the pre-operation value into the lane's `response_data`
  (`memory_pipeline.cpp:914-937,1656-1675,1774-1798,1844-1853,1907-1908,1939-1940`). So
  `Lane.returned = old` (`rmw_returned`);
- APPEND/CONSUME broadcast the old counter to every active lane;
- RTN and non-RTN forms have the same memory effect. Only the class bodies of RTN forms copy
  `response_data` into VGPRs. That copy belongs to the register writeback, not to this module;
- the translated scalar and global paths skip the compare-exchange of a failed integer CMPSWAP
  (`memory_pipeline.cpp:919-922,1658-1661`). For that lane `Lane.exchanges = false`, and the
  stored value is `old` (`rmw_exchanges`, `rmw_skip_stored`);
- FCMPSWAP is not short-circuited. The L2 path (`atomic_update`, a CAS loop) and the LDS path
  always write, with `old` for a failed comparison. `exchanges` describes the translated paths
  only.

## Reachable operations on cdna4

All 202 atomic forms of `inventory/isa/cdna4/forms.jsonl` appear in the O1 memory corpus. Every
(route, op, width) triple they reach is `cdna4Reachable` (134 triples), and each one is admitted
(`cdna4Reachable_admitted`).

| Forms | Routes | 4 bytes | 8 bytes |
|---|---|---|---|
| SMEM `S_ATOMIC_*`, `S_BUFFER_ATOMIC_*` | `scalar` | SWAP CMPSWAP ADD SUB SMIN UMIN SMAX UMAX AND OR XOR INC DEC | same |
| MUBUF `BUFFER_ATOMIC_*` | `global` | the SMEM set + FADD PK_ADD_F16 PK_ADD_BF16 | the SMEM set + FADD FMIN FMAX |
| FLAT `FLAT_ATOMIC_*`, `GLOBAL_ATOMIC_*` | `global`; FLAT lanes in the shared aperture `flatLds` | as MUBUF | as MUBUF |
| DS | `lds` | the SMEM set + FADD FCMPSWAP FMIN FMAX MSKOR RSUB WRAP PK_ADD_F16 PK_ADD_BF16 APPEND CONSUME | the SMEM set + FADD FCMPSWAP FMIN FMAX MSKOR RSUB CONDXCHG32 |

Request flags the cdna4 bodies set (`isa/arch/amdgpu/generated/cdna4/*_exec.cpp`):

- `DS_{MIN,MAX}_F32/F64` (RTN too): legacy off, snan-wins on, `atomic_lds_denorm_mode` from
  `MODE`.
- `DS_CMPST_F32/F64`: legacy off, `atomic_lds_denorm_mode` from `MODE`.
- `DS_ADD_F32`: `atomic_lds_denorm_mode` from `MODE`. It also sets `atomic_denorm_mode = 2`
  (`ds_exec.cpp:701`), which the LDS path never reads.
- `DS_ADD_F64`: `atomic_lds_denorm_mode = 3`.
- `DS_PK_ADD_*`: `packed_denorm_mode` from `MODE`.
- FLAT/MUBUF `*_ADD_F32/F64`: `atomic_denorm_mode = 3`, source NaN first.
- FLAT/MUBUF `*_MIN/MAX_F64`: `atomic_denorm_mode = 3`, legacy off, snan-wins on.
- FLAT/MUBUF `*_PK_ADD_*`: source NaN first.
- The integer forms set no flag.

Not reachable on cdna4:

- SUB_CLAMP and COND_SUB: only RDNA2-4 and CDNA5 bodies set them.
- BARRIER_ARRIVE: only `cdna5/vds_exec.cpp:2137`.
- ORDERED_ADD: only `rdna4/vglobal_exec.cpp:1560`. cdna4 has no `DS_ORDERED_COUNT` or `DS_GWS_*`
  form.
- FCMPSWAP and 4-byte FMIN/FMAX on the global path.
- The DS-only integer operations on the global and scalar paths.
- Every GDS form: each of the 122 cdna4 DS bodies reports `UnimplementedInstruction` when
  `gds` is set, before building a request (`ds_exec.cpp:33-36` and the other bodies).

The model still admits and evaluates these operations exactly as the pipeline would, and the
direct oracle covers them.

## Interface for U-MEMSYS

```lean
RjIsa.Mem.Atomic.apply (r : Route) (cfg : Cfg) (op : AtomicOp) (w : Width)
    (old src cmp : BitVec w.bits) : Except Fail (BitVec w.bits)
RjIsa.Mem.Atomic.rmw   (r : Route) (cfg : Cfg) (op : AtomicOp) (w : Width)
    (old src cmp : BitVec w.bits) : Except Fail (Lane w.bits)   -- returned, stored, exchanges
```

- **Width.** `Width.ofBytes? elem_size`. The pipeline admits only 4 and 8 bytes.
- **Route.** Use `scalar` for SMEM and `lds` for DS. For vector FLAT requests, use `flatLds` for
  lanes in `flat_local_lane_mask` and `global` for the other lanes.
- **Cfg.** The request's six policy fields. Scalar requests use the default `{}`, which they
  never read.
- **Operands.** For vector lanes, `src` is bytes `[0, esz)` and `cmp` is bytes `[esz, 2·esz)` of
  the lane's `store_data` slot. Pass `cmp = 0` unless `usesTwoSources op` (the result ignores it
  then: `apply_cmp_irrelevant`). For scalar requests, use the dwords above.
- **APPEND/CONSUME.** Call once per instruction, at the first active lane's address, with
  `src = (activeCount lane_mask).setWidth 32`. Every active lane returns `old`.
- **Admission.** `Fail.rejected` depends only on `(r, op, w)`. Check it at issue, before any
  memory effect, for the whole instruction. `Fail.notAtomic` means `op = .none`, a plain load or
  store.
- **Order.** Apply the lanes in lane order. A two-address DS form (`DS_WRXCHG2*_RTN`) runs the
  first address set, then the second (`execute_lds_access` twice, `memory_pipeline.cpp:2861-2871`).
  The second set runs only when `has_second_ds_address` holds (`mem_state.h:655-662`): on cdna4
  (`coincident_ds_ignores_data1`) only when the two addresses differ at the first request lane.
  The second set uses `lane_mask & ~ds2_oob_lane_mask` and `ds2_store_data`.
- **Misaligned DS atomics.** They are not refused on cdna4 (`native_ds_atomic_misaligned` covers
  RDNA4/CDNA5 only, `memory_pipeline.cpp:2789-2803`). Overlapping cells therefore see the
  earlier lanes' bytes. Lanes outside the LDS window are not executed.

## Oracle and regeneration

**Direct harness.** `oracle/atomic/src/atomic_oracle.cpp` includes the pinned `atomic_op.h`,
`fp_mode.h` and `lds_barrier_cell.h`. It transcribes the pipeline's per-path calls
(`scalar_fp_atomic_operation`, `apply_fp_atomic`, `is_packed_add`, the two admission rules) and
links against the pinned build. `oracle/atomic/build.sh` builds it with the rocjitsu test
compiler and flags (`ATOMIC_BUILD`, default `~/rjisa-builds/atomic`).

**Plan.** `tools/atomic/gen.py` writes the plan. It sweeps every operation (all 30, `NONE`
included) × width × route × each combination of the flags the path's evaluator reads:

- FADD: denormal mode 0-3 × source-first;
- FMIN/FMAX: mode × legacy × snan-wins;
- FCMPSWAP: mode;
- packed adds: source-first (global) or `packed_denorm_mode` 0-3 (LDS).

Flags the evaluator ignores are random per configuration. Value sets:

- integer boundaries: 0, 1, −1, INT_MIN/MAX, sign and half boundaries, 64-bit half patterns;
- FP classes: ±0, denormals, smallest normals, 1.0 and neighbours, ±max finite, ±inf, quiet and
  signaling NaNs of both signs with several payloads;
- packed words pairing every half class in both halves.

Each set appears as `core` and `full` products (pairs, or triples for two-source operations),
plus seeded random cases (splitmix64, class-shaped, with relations such as `src = old`,
`src = −old` and `cmp = old`).

**Corpus.** The full corpus is 1968 records and 2,920,222 cases in 30 shards
(`oracle/atomic/records/`, gitignored). Its manifest, `inventory/isa/cdna4/atomic_manifest.json`,
holds the identity: generator, harness sources, plan, seed, the six cited upstream sources,
rocjitsu build id, compiler and flags. The committed fixtures (`oracle/atomic/fixtures/`) are the
`core` products and the small random jobs: 984 records, 133,568 cases.

**Replay.** `isatest_atomic --manifest FILE [--results FILE] SHARD.jsonl...` checks every case
bit for bit against `apply`, or against `Fail.rejected`/`Fail.notAtomic` when rocjitsu refused it.
It prints counts per operation, width and route, and per configuration in `--results`.

**Memory-corpus cross-check.** `tools/atomic/memcheck.py` turns every atomic record of the O1
memory corpus into `isatest_atomic` records:

- backing accesses: `atomic_load` and then `cmpxchg` (`data`, `data2`, `expected`, `exchanged`)
  per lane. A load without a compare-exchange is a skipped CMPSWAP. These are checked with `rmw`,
  including `exchanges`;
- LDS lanes: regions of overlapping cells, compared against the initial and final LDS image.

The corpus has no `atomic_modify` (cache-path) access.

**Commands (on nod):**

- `scripts/ci_atomic.sh` (in `scripts/ci.sh`, about 1 s) checks the manifest and fixture
  identity, replays the fixtures, runs the tamper self-tests, and cross-checks the committed O1
  memory fixtures (131 atomic records, 3469 cases).
- `scripts/atomic_full.sh` rebuilds the harness, re-records the full corpus, compares it with the
  manifest and replays every case. It then cross-checks the full O1 memory corpus (record it first
  with `scripts/isarec_mem_full.sh` or `python3 -I tools/isarec/gen_mem.py run`).
- `scripts/atomic_full.sh --update` rewrites the manifest and the fixtures.

**Results at e74d2436:**

- direct: 2,920,222 cases, 0 mismatches;
- memory cross-check: 4315 atomic records, 124,720 cases (59,711 exchanges, 2282 skipped
  CMPSWAPs, 62,727 LDS lanes in regions), 0 mismatches.

## Decided gaps and assumptions

- **Host floating-point environment.** FADD and the packed adds use the host `float`/`double`
  addition and F16C conversions (`fp_mode.h:78-80,166-168`). rocjitsu does not pin MXCSR, so the
  model assumes the default: round to nearest even, no FTZ/DAZ. A host thread running with
  another MXCSR would get different bits. That result is not a function of the inputs, and this
  model does not cover it.
- **Concurrency.** `atomic_update` and the translated compare-exchange retry when another host
  thread changes the word. The memory cross-check sees such retries (`contended`) and checks the
  successful attempt. The order of lanes against other waves or host threads belongs to the
  memory system (U-MEMSYS), not to this function.
- **Side effects.** Not modelled here: BARRIER_ARRIVE's barrier observation
  (`report_lds_barrier_arrival`), the LDS window and bounds checks, and the VGPR writeback of RTN
  forms. They belong to the pipeline. Only the cell value is part of `apply`.
