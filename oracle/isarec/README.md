# O1 per-instruction oracle (`isarec`)

`isarec` records how the pinned rocjitsu executes single gfx950 (cdna4) instructions, for the
Lean model to be compared against (docs/plan.md §3 O1). It covers the 1160 non-memory classes of
`inventory/isa/cdna4/forms.jsonl`.

| Path | What |
| --- | --- |
| `oracle/isarec/src/` | recorder: case generator (`gen.cpp`, `values.cpp`, `encode.cpp`), harness (`harness.cpp`), record writer (`record.cpp`), CLI (`main.cpp`) |
| `oracle/isarec/build.sh` | builds `$ISAREC_BUILD/isarec` (default `~/rjisa-builds/isarec`) against the read-only `$RJB` |
| `oracle/isarec/comparator.json` | comparator options (part of the results identity) |
| `oracle/isarec/fixtures/` | committed fixture shards + their manifest (CI replay) |
| `oracle/isarec/records/` | full corpus shards (gitignored; `tools/isarec/gen.py run`) |
| `inventory/isa/cdna4/o1_manifest.json` | committed full-corpus manifest |
| `tools/isarec/gen.py` | plan, parallel recording, shards, manifest, `check`, `check-results`, `fixtures` |
| `tools/isarec/test_identity.py` | identity self-test (four violations) |
| `RjIsaTest/O1/`, exe `isatest_o1` | Lean replay: identity, Lean decode, round trip, comparison driver |
| `scripts/ci_isarec.sh`, `scripts/isarec_full.sh` | CI step (fixtures only), on-demand full check |

## Harness

Every case runs on a fresh `ComputeUnitCore` (cdna4/gfx950, one wave slot, 112-SGPR block,
64 KB LDS, functional mode, memory-wait diagnostics off, CPU tier capped at the baseline,
semantics = the record's mode). The wave is dispatched with 102 SGPRs, 512 VGPRs and ACCUM_OFFSET
256 (`WaveConfig.gfx950Full`), or 102/32/0 for the unallocated-destination cases. An observer
plugin (hot hooks off) snapshots the state at halt or cancellation, before rocjitsu frees the
registers, and counts trap entries; the sendmsg and ALU-exception handlers only record and decline.

* `callback` boundary: load the full pre-state, decode the words with rocjitsu's decoder and call
  `ComputeUnitCore::execute_instruction` once (static ISA diagnostics, TTMP/SCC rule, discard rule,
  the class callback), then read the full post-state. PC is not advanced.
* `issue` boundary: write the words at PC `0x100000` (followed by `s_nop`), load the state and call
  `ComputeUnitCore::step()` once: fetch, decode, MODE.VSKIP, `s_trap`/trap entry (with
  `trap_handler`, TBA `0x200000`, TMA `0x300000`), execution, PC advance, ALU exception delivery.

Each case's words are built with rocjitsu's generated builders (`G/cdna4/builders.h`); a case is
kept only if rocjitsu decodes the words to the intended class id. Skipped cases are counted per
reason in the manifest (`skipped_cases`).

## Inputs

Per class, in order (`schedule()` in `gen.cpp`): the mandatory boundary sweep (every source
format's table in every lane, then (src0, src1) pairs; `values.cpp`) in mode 7, then mode 3 and
modes 0/1/2; MODE variants (rounding, denormal flush in/out, IEEE, DX10_CLAMP, FP16_OVFL); EXEC
patterns (zero, alternating, single lane, random); SGPR, inline-constant, literal and special
register sources; VOP3/VOP3P/MFMA modifiers (abs/neg/omod/clamp/op_sel, cbsz/abid/blgp); aliasing,
M0 GPR indexing, unallocated destinations; SALU special and TTMP destinations (PRIV and in-trap);
DPP and SDWA controls on modifier paths; random cases; issue-boundary cases. Modes the routes
matrix rejects for a class (`arith_routes.jsonl`) keep two witnesses. Classes with an extra
budget (`BUDGETS` in `tools/isarec/gen.py`, the plan's `budget` column) get more cases after that
thinning: `pilot` (the unit-1e pilot classes 127, 265, 551, 805; `docs/pilot.md`) adds, per mode
0-3, EXEC = 0, sweeps, random sources, VOP3 modifiers, a random VGPR write mask
(`pilot_wmask/...`; every other case keeps all lanes) and an issue case, plus MODE variants in
modes 0 and 2. Every record of a budgeted class is also a fixture. The per-record seed is
`splitmix64(SEED ^ splitmix64(class << 20 | index))`.

## Record format (one JSON object per line)

| Key | Value |
| --- | --- |
| `v` | format version (1) |
| `corpus` | corpus identity (manifest `corpus_identity`) |
| `class`, `mnemonic`, `family`, `index` | class id, mnemonic, shard family, schedule position |
| `seed` | per-record seed (background and value streams) |
| `control` | generator control label (`sweep/3`, `mode_rtz/0`, `dpp/2`, `issue_vskip`, ...) |
| `boundary` | `callback` or `issue` |
| `mode`, `flags` | rj-arith semantics mode; the CU's effective `arithmetic_flags()` |
| `trap_handler` | issue boundary: a trap handler is configured |
| `cfg` | `sgprs`, `vgprs`, `accum` of the dispatch |
| `words`, `decode` | encoded words; rocjitsu's decode: class `id`, `size`, `dis` |
| `decl` | declared operands: `name`, `dir`, `kind` (vgpr sgpr special const literal imm implicit), `locs` (`v12`, `s3`, `t5`, `f:vcc`; AccVGPR n is `v(256+n)`), `value` |
| `implicit` | frame locations the class body touches (execspec scan; informative) |
| `pre`, `post` | `frame` (pc exec vcc m0 status mode trapsts flat_scratch vgpr_write_mask), `misc` (run, sleep_cycles, wait, wait_target, in_trap_handler, trap_id, trap_saved_status, trap_saved_exec, pending_alu, end_reason, self_halted), and the slice `s`/`t`/`v` over every declared location |
| `diff` | independent full-state diff: every frame/misc field, SGPR, TTMP and VGPR that differs between the full pre- and post-state, with its post value |
| `effects` | `result` (callback return), `exec_error`, `detail`, `halted`, `cancelled`, `slot_released`, `trap_entries`, `sendmsg` ([message, M0]), `alu_exceptions`, `isa_diagnostics`, `step`, `load_mismatch` |

Words are `0x`-prefixed lower-case hex (32-bit: 8 digits, 64-bit: 16); a VGPR is 512 hex digits,
lane 0 first. The full pre-state is the background (every SGPR/TTMP/VGPR word not in the
pre-slice is the low 32 bits of `splitmix64(seed + key)`, keys SGPR i ↦ i, TTMP i ↦ 0x100+i,
VGPR r lane l ↦ 0x10000+64r+l), plus the pre-slice, the frame and misc. The full post-state is
the full pre-state plus `diff`. The generator writes values only into declared locations.

Memory classes are not recorded yet. The format leaves room for them: a `mem` object (pre/post
contents of the touched byte ranges, keyed by address) next to `pre`/`post`, memory locations in
`decl.locs`, and memory events in `effects`; readers ignore keys they do not know.

## Identity

`gen.py` hashes the inputs (forms, execspec, arith_routes), itself, the recorder sources, the
plan, the seed, the rocjitsu build id, the compiler and the target/environment into the
`corpus_identity` every record carries. `results_identity` adds the comparator options and the
ordered shard list; replay results carry it and `gen.py check-results` refuses results of another
identity. `gen.py check` refuses a manifest whose identity differs from the tree, and a record
directory with missing, changed, miscounted or unlisted shards.

```
oracle/isarec/build.sh                       # ~10 s
python3 -I tools/isarec/gen.py run           # full corpus + manifest
python3 -I tools/isarec/gen.py fixtures      # committed fixtures + manifest
python3 -I tools/isarec/gen.py check [--regen | --manifest-only]
scripts/isarec_full.sh [--update]            # rebuild, regenerate, compare, replay everything
```
