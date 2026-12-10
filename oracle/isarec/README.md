# O1 per-instruction oracle (`isarec`)

`isarec` records how the pinned rocjitsu executes single gfx950 (cdna4) instructions, for the
Lean model to be compared against (docs/plan.md §3 O1). It covers the 1160 non-memory classes of
`inventory/isa/cdna4/forms.jsonl`. The 350 memory classes have their own recorder
(`oracle/isarec/mem`), corpus and replay (`isatest_o1_mem`); `docs/memory_oracle.md` describes
their record format and the `MemRequest` comparison schema.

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
matrix rejects for a class (`arith_routes.jsonl`) keep two witnesses. The per-record seed is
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
| `pre`, `post` | `frame` (pc exec vcc m0 status mode trapsts flat_scratch vgpr_write_mask), `misc` (run, sleep_cycles, wait, wait_target, in_trap_handler, trap_id, trap_saved_status, trap_saved_exec, pending_alu, end_reason, self_halted, debug_halted, trap_interrupt_sent, debug_single_step), and the slice `s`/`t`/`v` over every declared location |
| `diff` | independent full-state diff: every frame/misc field, SGPR, TTMP and VGPR that differs between the full pre- and post-state, with its post value |
| `effects` | `result` (callback return), `exec_error`, `detail`, `halted`, `cancelled`, `slot_released`, `trap_entries`, `sendmsg` ([message, M0]), `alu_exceptions`, `isa_diagnostics`, `step`, `load_mismatch` |
| `env` | the CU clocks after the boundary, the values `s_memtime` (`shader_cycles`, the CU cycle counter: 0 at the callback boundary, 1 after the one issue step) and `s_memrealtime` (`realtime`) read |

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

## cdna5 (gfx1250)

`tools/isarec/gen.py --arch cdna5` records the 1253 non-memory gfx1250 classes (the
`memory: null` forms of `inventory/isa/cdna5/forms.jsonl`) with a separate recorder, corpus and
fixtures. `gen.py` without `--arch` is the cdna4 generator, frozen byte for byte as
`gen_cdna4.py`. The cdna4 recorder digest lists only the files directly in `oracle/isarec/src/`,
and cdna4 budgets only the `.json` files directly in `tools/isarec/budgets/`, so the cdna5
subdirectories leave the cdna4 identity unchanged. The cdna5 memory classes have their own
recorder; see `docs/memory_oracle.md` "cdna5 (gfx1250)".

| Path | What |
| --- | --- |
| `oracle/isarec/src/cdna5/` | recorder `isarec5` (namespace `isarec5`, self-contained): case generator (`gen.cpp`, `values.cpp`, `encode.cpp`), harness, record writer, CLI (`record`, `schedule`, `decode`, `probe`) |
| `oracle/isarec/build_cdna5.sh` | builds `$ISAREC_CDNA5_BUILD/isarec5` against the read-only `$RJB`; `ISAREC_CDNA5_BUILD` is required and must be a private directory: the shared `~/rjisa-builds/isarec-cdna5` (which `gen.py --arch cdna5` reads when the variable is unset) is refused unless `ISAREC_ALLOW_SHARED=1` (the integrator installs it after a corpus change) |
| `oracle/isarec/comparator_cdna5.json` | comparator options (cdna4's, plus `sequence.steps`) |
| `oracle/isarec/fixtures/cdna5/` | committed fixture shards and their manifest |
| `oracle/isarec/records_cdna5/` | full corpus shards (gitignored) |
| `inventory/isa/cdna5/o1_manifest.json` | committed full-corpus manifest |
| `tools/isarec/gen_cdna5.py` | `run`, `check`, `fixtures`, `check-results`, `plan`, `budgets [--check]`, `gate`, `validate` |
| `tools/isarec/budgets/cdna5/*.json` | per-family budgets: `{class id: [kind]}` |
| `tools/isarec/test_identity_cdna5.py` | identity self-test (five violations) |
| `scripts/ci_isarec_cdna5.sh`, `scripts/isarec_cdna5_full.sh` | CI step (manifest, budgets, fixtures, structure, gate witnesses, identity), on-demand full check |

### Harness

* **Compute unit.** Every case runs on a fresh `ComputeUnitCore` with these settings:
  * `IsaFamily::Cdna5` with target `ROCJITSU_CODE_TARGET_GFX1250`. The decoder's ISA features
    are `kGfx1250IsaFeatures`, which contains only `SetregVgprMsbFixup`.
  * One wave slot, `sgprs_per_wf` 128, `vgprs_per_wf` 1024 and 64 KB LDS.
  * Functional mode, memory-wait diagnostics off and the CPU tier capped at the baseline.
  * Semantics set to the record's mode: 0, 1, 2, 3 or 7.
* **Dispatch.** Each wave is wave32 with 106 SGPRs, 1024 VGPRs and no AccVGPRs.
  * VGPR operands reach v256..v1023 through the four VGPR-MSB bank selectors in MODE[19:12]:
    dst [13:12], src0 [15:14], src1 [17:16] and src2 [19:18].
  * Physical VGPR = bank * 256 + encoded field. A tuple continues past its bank.
  * Unallocated-destination cases dispatch 106/256 and put the destination in bank 1-3.
* **EXEC and VCC.** The upper halves are loaded with random, zero or all-ones values. In wave32
  they are scalar scratch.
* **Traps and ALU exceptions.** ALU exception enables are TRAP_CTRL[6:0] (gfx12). The trap
  handler, TBA and TMA are as for cdna4.
* **Boundaries.** `callback` and `issue` are as for cdna4. `sequence` writes several
  instructions at PC `0x100000` and calls `step()` once per instruction, recording a step
  summary after each.
* **Instruction words.** They are built with rocjitsu's generated cdna5 builders. VOPD/VOPD3 and
  VOP3PX2 (a scale word followed by a matrix word) are assembled from their fields.
* **Kept cases.** A case is kept only if rocjitsu decodes it to the intended class and consumes
  every word. For a sequence, every instruction must decode and the instructions together must
  cover the words.

### Inputs and budgets

The inputs are `forms.jsonl` and `execspec.jsonl`. cdna5 has no `arith_routes.jsonl`, so there
are no rejected-mode witnesses.

Each class gets the cdna4 schedule, with these changes:
* EXEC patterns also include EXEC_HI ones/zero and EXEC=0 with EXEC_HI ones.
* 64-bit literal sources (`src_literal64`).
* VGPR-MSB controls:
  * `msb/k`: random MODE[19:12].
  * `msb_all3`: every selector set to 3.
  * `span/k`: a tuple ending past a bank boundary.
  * `span_end`: a tuple past v1023.
* `hazard` and `issue_hazard`: the `s_setreg` MSB hazard latch is armed on entry.
* `issue_exec_hi`.
* `src_special64_cross/0..4` (VALU and SALU classes with a 64-bit scalar-capable source; last in
  the schedule, so the earlier cases keep their indices): the first such source reads the
  selector whose pair crosses a register region (105 `s[105:106]`, 107 VCC_HI, 123 TTMP15, 127
  EXEC_HI, 231 SRC_FLAT_SCRATCH_BASE_HI; `scalar_operand_resolve.h:26-35`). rocjitsu reports UB
  and reads 0 (`:221-226`), so `effects.isa_diagnostics` is 1 unless the class does not resolve
  the source (P168).
* DPP16/DPP8 on a VGPR-only src0 (`V_MOVRELS*`): the source moves into the DPP dword (P151).

The budget files in `tools/isarec/budgets/cdna5/` are written from the rules in
`gen_cdna5.py budgets` and checked in CI with `budgets --check`. They are part of the plan, so
they also enter the identity.

| Kind | Classes | Budget |
| --- | --- | --- |
| `valu` | 929 | per mode: EXEC/EXEC_HI patterns, VGPR write mask, modifiers, VGPR banks, MODE variants, TRAP_CTRL enables, issue |
| `dpp` | 658 | DPP16 controls (quad_perm, row shl/shr/ror, mirror, row_share, row_xmask, reserved values, row/bank masks, bound_ctrl, FI, source modifiers); DPP8 lane selects with FI 0/1 |
| `salu` | 202 | SCC, 32/64-bit literals, special sources and destinations, TTMP destinations, EXEC_HI |
| `sctrl` | 54 | branches (with wave32 EXEC/VCC upper halves), HWREG ids 0-63 by shape, every S_SET_VGPR_MSB pattern with and without the hazard, SENDMSG_RTN ids, barriers, SOPP immediates |
| `vopd` | 1 (class 0) | every VOPD X/Y opcode pair and every VOPD3 pair |
| `wmma` | 40 | WMMA/SWMMAC A/B formats (F8F6F4: every legal pair), neg/neg_hi/clamp, banks, bank-spanning tuples |
| `px2` | 1 (class 1260) | VOP3PX2 scale op (SCALE/SCALE16) × matrix op (16x16x128 / 32x16x128 F4), every legal format and scale-format combination |
| `gate` | 24 | the gate witnesses below |

### Record format additions

Records follow the cdna4 format (`"v":1`), with these additions:

* `arch` (`"cdna5"`) follows `v`.
* A VGPR is 256 hex digits (32 lanes). VGPR locations are physical (`v0`..`v1023`), and `cfg.accum`
  is 0.
* True16 operands are the 16-bit VGPR operands of VOP1/VOP2/VOPC encodings, including DPP16 and
  DPP8. Their field holds the register in bits [6:0] and the half in bit 7. `decl.locs` names
  the 32-bit register, and `decl.value` is `.l` or `.h`.
* V_MOVRELSD_2_B32 and V_SWAPREL_B32 read and write M0-relative registers that `decl` does not
  name. The full-state `diff` carries them.
* `frame` adds `trap_ctrl`, `excp_flag_user_extra`, `xnack_state_priv`, `xnack_mask` and
  `sched_mode`. `misc` adds `setreg_msb_hazard`.
* Background keys: SGPR i ↦ i (128-SGPR block), TTMP i ↦ 0x100+i, VGPR r lane l ↦
  0x10000+32r+l.
* `boundary` may be `sequence`. Such a record adds
  `sequence: {decode: [{id, size, dis}], steps: [{step, run, pc, exec, vcc, mode, setreg_msb_hazard}]}`,
  with one entry per instruction; a step whose `isa_diagnostic_count()` delta is not 0 adds
  `isa_diagnostics` (the count) to its entry, and `effects.isa_diagnostics` is the sum over the
  steps (at `callback` and `issue` it is the one step's delta). `words` holds every instruction, and `decode` is the first
  instruction's.
* `control` suffixes: VOPD records end in `/vopd` or `/vopd3`. VOP3PX2 records end in `/s0x35`
  or `/s0x3a` followed by `/m0x33` or `/m0x88`.

### Gate witnesses (native results; `gen.py --arch cdna5 gate`)

**Wave32 upper halves** (`gate_w32_*`)
* S_CBRANCH_EXECZ/EXECNZ and VCCZ/VCCNZ branch on the low 32 bits only. EXEC = `0xffffffff00000000`
  takes EXECZ.
* V_CMP and V_CMPX write VCC_LO/EXEC_LO and keep VCC_HI/EXEC_HI.
* S_AND_SAVEEXEC_B32 and S_MOV_B32 to EXEC_LO/VCC_LO keep the upper half. So does
  V_READFIRSTLANE_B32 to VCC_LO; its SDST cannot be EXEC.
* V_CNDMASK_B32 ignores VCC_HI.

**Bank-spanning registers** (`gate_span_*`)
* With dst bank 1, a 64-bit destination at field 255 writes v511 and v512, and a source at
  v255 reads v255 and v256.
* A 64-bit destination at v1023 (bank 3, field 255) is dropped entirely: v1023 is unchanged
  and there is no execution error.
* A 64-bit source at v1023 reads 0 in both words.

**Back-to-back `s_setreg`** (`gate_setreg_*`, `gate_msb_*`)
* S_SETREG_IMM32_B32 to MODE arms the hazard latch, and an S_SET_VGPR_MSB right after it is
  dropped.
* An S_NOP or an S_SETREG_B32 in between clears the latch, so the S_SET_VGPR_MSB applies.
* A second S_SETREG_IMM32_B32 right after the first takes effect and re-arms the latch, so an
  S_SET_VGPR_MSB after it is still dropped.
* S_SETREG_B32 does not arm the latch: S_SETREG_B32 followed by S_SET_VGPR_MSB applies both.
* With the gfx1250 MSB fixup, a MODE setreg takes the MSB selectors from the unshifted source
  bits [19:12]:
  * `hwreg(MODE,0,4)` with source `0x9003` sets dst 1 / src0 2.
  * `hwreg(MODE,12,8)` with source `0x9` leaves MSB 0.

### Not driven

* Nine classes need gfx1251-only ISA features, so the gfx1250 decoder rejects every encoding:
  * V_PK_{FMA,MUL,ADD,MAX_NUM,MIN_NUM}_F64: packed FP64, feature mask 2.
  * V_PK_{ADD,SUB}_NC_U64 and V_PK_LSHL_ADD_U64: packed U64, mask 4.
  * V_WMMA_F64_16X16X4_F64: mask 8.
* DPP on 64-bit operands needs DPP64 (gfx1251), so it is rejected at decode, as are reserved
  DPP16 controls. VALU/SALU source selectors 237-239 (private base/limit, POPS) and 251
  (`src_vccz`) are also rejected. All of these are counted in `skipped_cases`.
* TENSOR_LOAD_TO_LDS and TENSOR_STORE_FROM_LDS (`memory: null`) are recorded here without memory
  backing, so these records hold register effects and operand validation only. The memory
  recorder drives their DMA.
* There is no Lean replay: `isatest_o1` is cdna4 only, so the cdna5 corpus is native only.

```
oracle/isarec/build_cdna5.sh
python3 -I tools/isarec/gen.py --arch cdna5 budgets      # rewrite tools/isarec/budgets/cdna5
python3 -I tools/isarec/gen.py --arch cdna5 run          # full corpus + manifest
python3 -I tools/isarec/gen.py --arch cdna5 fixtures     # committed fixtures + manifest
python3 -I tools/isarec/gen.py --arch cdna5 gate         # gate witness observations
scripts/isarec_cdna5_full.sh [--update]
```
