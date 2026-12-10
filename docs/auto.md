# Automated gfx1250 region proofs

For a hand-written gfx1250 equivalence (`docs/v5.md`, "How to prove a gfx1250 equivalence"), the
proof is the only manual step. That means per-instruction step lemmas, symbolic runs of both sides,
a closed-form comparison, then `equivAt`, the machine lift and the goal adapter. For straight-line
ALU regions, this unit automates that step. One command takes an exported rj_isa_diff region pair
to one of two results:

* a checked proof: the V5 theorem at issue level and machine level, the exported `goal`, and its
  keep-inactive clause;
* a failure that names the instruction or the live-out lane it could not handle.

A second command writes a V6 kernel for every proved region, so V6 evidence needs no
hand-written kernel.

## Use

1. **Region pair.** Get the case with `rj_isa_diff analyze ... --target gfx1250 --wave-size 32
   --context 1` and `rj_isa_diff test --case case --seed 1` (`docs/v5.md` step 2). For a
   hand-written pair, add a spec `oracle/isadiff/cdna5/auto/corpus/<name>.json`:
   * `old`, `new`: the instruction lines;
   * `entry_vgprs`;
   * optional `strict_nan`.

   Then run `tools/isadiff/auto5_corpus.py --tool DIR --llvm-bin DIR --only <name>` on nod. It
   assembles the two functions, runs analyze and test, and copies the case to
   `oracle/isadiff/cdna5/auto/<name>/`.
2. **Manifest.** Add an entry to `oracle/isadiff/cdna5/auto/manifest.json` with these fields:
   * `case`, `region`, `module`, `title`, `provenance`;
   * optional `goal`: the cdna5 export's goal module, when `export_lean.py --arch cdna5` already
     exports the region, as it does for #247220;
   * optional `pr`;
   * optional `expect`: `PROVED` or `FAILED`. `prove` exits 1 when the result differs.
3. **Prove.** Run `python3 -I tools/isadiff/auto5.py prove [--only MODULE ...]` from the
   repository root on nod. It writes:
   * the goal `RjIsa/Logic/Export/Cdna5/Auto/Gen/<Module>.lean`. This is the
     `export_lean.py --arch cdna5` goal, written unless the entry has `goal`;
   * the proof `RjIsa/Logic/Export/Cdna5/Auto/<Module>.lean`, which `lake env lean` elaborates;
   * `oracle/isadiff/cdna5/auto/status.json`;
   * the index `RjIsa/Logic/Export/Cdna5/Auto.lean`, which imports the goals and the proved
     modules;
   * the `auto5` block of `RjIsa.lean`, which imports the index and every generated module
     (`scripts/ci_logic.sh` wants every `RjIsa/Logic` module there).

   It prints one line per entry, with the elaboration time:
   * `PROVED`;
   * `FAILED instruction k (old|new) <mnemonic>: <reason>`: the instruction is not a plain ALU
     issue, no family lemma covers it, its operands are outside the family, or its body did not
     reduce;
   * `FAILED compare v<r> lane l: <residual goal>`: `lane_equiv` could not show that the two
     exit states agree on that live-out lane. The residual is the lane goal left after
     rewriting;
   * `FAILED <export refusal>`: `export_lean.py` refused the region.

   A failed module stays under `.lake/auto5-failed/` with its log.
4. **V6.** Run `python3 -I tools/isadiff/auto5_v6.py` to write the kernels
   (`oracle/v6/cdna5/auto/<Module>.hip`). Then run `scripts/v6_kernels5.sh` (or
   `KERNELS="auto/<Module>" scripts/v6_kernels5.sh` for one kernel), followed by
   `tools/v6_report.py --arch cdna5 --refresh-auto --kernels-root OUT` and
   `tools/v6_report.py --arch cdna5`. The report registers the proved entries itself:
   `THEOREMS5` is not edited.
5. **Check.** `scripts/ci_auto5.sh` (below).

## What the generated module contains

Each module holds only applications of the generic lemmas and tactics below. Per side:

* one `InstOk` instance theorem per instruction. It applies the instruction's family lemma to the
  decoded words: `old<k>` / `new<k>`, where `k` is the word index, and the doc comment names the
  form's class;
* the program `oldProg` / `newProg` (`Prog`: the length and the writes of each instruction),
  with `oldProg_ok` (`ProgOk`);
* the footprint `oldFp` / `newFp` (the PC and the written VGPRs), with `oldProg_fp` (`FpOk`).

Then the theorems:

* `equivAt b₁ b₂`: V5 on `aluMachine` (the plain issue machine), from every `Ready` wave. It
  comes from `equiv_of_progs`; then, for each live-out lane, `lane_equiv`.
* `equiv b`: V5 on the cdna5 issue machine (`Logic.Cdna5.Equiv.of_alu`).
* `machine`: V5 on the gfx1250 wave machine (`Examples.Cdna5.Machine.lift`).
* `goal_holds : goal` and `keep_holds : keep`: the exported goal and its keep-inactive clause,
  through `goal_of_auto` / `keep_of_auto` (`Export/Cdna5/Auto/Adapt.lean`).

## The layers

### Generic step (`RjIsa/Logic/Cdna5/Auto/Step.lean`)

* `PlainAlu cls` is decidable from the class's form metadata. It holds exactly under the side
  conditions of `step_of` (`Examples/Cdna5/Bodies.lean`):
  * the class is not a memory class and not a CU-value class;
  * no software trap, code end, indirect PC or `S_SET_VGPR_MSB`;
  * the kernel is `.body`;
  * the class is not in `misalignedClasses`.
* `writesOf d s` is the locked body's writes on `s`. `BodyOk d s` says the body neither fails
  nor errors and writes only EXEC-maskable VGPR bits (`PlainW`).
* `step_alu`: `PlainAlu`, `Ready`, the fetch, the decode and `BodyOk` give
  `(aluMachine cfg).step b code s = .next (issuePost s (writesOf d s) n)`.
* `ready_post'`: a plain issue keeps `Ready`. `execOf_post'`: it keeps EXEC.
* `readCell_issuePost_eq` / `cellAfter`: a read after the issue.

### Families (`Vint.lean`, `Perm.lean`, `Family.lean`)

`InstOk b code k n W` says that from every `Ready` wave at word `k`, the instruction issues as
`issuePost s (W s) n` with `PlainW (W s)`. The family lemmas prove it from decode facts (`rfl`,
`decide`) and the class's body. The body is the shape's helper on the decoded operands
(`body_rfl`: `specBody_off_modifier`, then `rfl`).

| family | lemma | writes | instructions |
|---|---|---|---|
| empty body | `instOk_empty` | `wNone` | classes with an empty locked body and no destination (`s_delay_alu`, ...) |
| VINT unary | `instOk_unary` + `MirrorU` | `wUnary r F a` | `V_MOV_B32` (`mirrorU_mov`), e32 and e64 |
| VINT binary | `instOk_binary` + `MirrorB` | `wBinary r F a c` | `V_AND_B32`, `V_OR_B32`, `V_XOR_B32`, `V_ADD_NC_U32` (`mirrorB_*`), e32 and e64 |
| lane op | `instOk_perm` | `wPerm cross r a k₁ k₂` | `V_PERMLANE16_B32`, `V_PERMLANEX16_B32` (no FI, no BOUND_CTRL) |

* **Sources.** A VGPR, an SGPR s0-s101 (`ssrcOf?`) or an inline constant (`SrcK`, `srcK?`).
* **Destination.** A VGPR, written on the EXEC lanes (`vWrites`).
* **Lane functions.** `MirrorU` / `MirrorB` state the lane-wise function of the arithmetic entry
  as a closed-form equation over a 32-lane frame. One lemma per entry, proved by unfolding the
  lean-rj-arith definition.
* **Adding an entry.** Prove its `mirrorB_*` lemma and add a row to `MIRROR_U` / `MIRROR_B` in
  `tools/isadiff/auto5.py`.

### Run (`Prog.lean`)

* `Prog` is the list of `(length, writes)` of a straight-line window.
* `ProgOk b code k P` chains the `InstOk` of its instructions to the window's end.
* `run_prog` runs a `ProgOk` program from a `Ready` wave to the region exit at the nested
  `issuePost` state (`runW`). This is the `run_region` of the plan, as a lemma that the
  generator instantiates.
* `equiv_of_progs` turns two such runs and a per-cell comparison into `Equiv`.

### Lane comparison (`Tactic.lean`)

* `lane_equiv` closes `readCell (runW s P₁) x = readCell (runW s P₂) x` for a lane
  `x = .vgpr r l`. It rewrites with `simp +contextual` over:
  * the programs;
  * the families' closed forms (`permWr_getLsbD`, `cellAfter_vWrites_*`);
  * reads at the region entry;
  * EXEC kept across issues;
  * commutativity and associativity of the lane functions (`addNc_eq` and the BitVec `+`,
    `&&&`, `|||`, `^^^` laws, `x ^^^ x = 0`).

  The case split on the lane's EXEC bit is contextual. On failure it prints the residual goal.
* `body_rfl` proves a family's body hypothesis.

### Decoding for the generator (`Describe.lean`)

* `describe code` prints one JSON object per instruction:
  * the class, the length and the words;
  * `PlainAlu`, the form and the VINT entry/shape;
  * whether the body is empty;
  * the sources and destinations as VGPR / SGPR / constant.
* The generator `#eval`s it, so it decides families with the same decoder the proof uses.

### Exported goal (`RjIsa/Logic/Export/Cdna5/Auto/Adapt.lean`)

* `progA_of` turns a `ProgOk` program and its footprint (`FpOk`, `nw_*`) into the
  step-at-a-time form the cdna5 adapters need (`ProgA`).
* `goal_of_auto` / `keep_of_auto` close `goal` / `keep` from `equivAt`, as `goal_of_v5` /
  `keep_of_v5` do for the hand-written proofs.

## The corpus

`oracle/isadiff/cdna5/auto/manifest.json` holds 12 gfx1250 region pairs:

* the two #247220 regions. These are the llc output of the PR (`docs/v5.md`), with the goals of
  the cdna5 export;
* 10 hand-written function bodies (`corpus/*.json`). Each went through `rj_isa_diff analyze
  --target gfx1250 --wave-size 32 --calling-convention c --context 1` and `test --seed 1`
  (`--strict-nan` for the VFP pair), and the provenance line of each entry says so.

The cdna4 PR test IRs compiled for gfx1250 were scanned first. Their regions load and wait
(`s_load_*`, `s_wait_kmcnt`), and some are whole functions, so none is a straight-line ALU region.

The PROVED/FAILED status and the time to elaborate each proof module on nod (6 threads) are those
of the last `auto5.py prove` (`status.json`).

| module | old → new | covers | result | time |
|---|---|---|---|---|
| `Pr247220_permlane16_uniform` | `v_mov_b32 v0, s0; s_delay_alu; v_permlane16_b32 v0, v0, s1, s2` → `v_mov_b32 v0, s0` | lane op, VOP3, lengths differ, EXEC-dependent writes | PROVED | 16.3 s |
| `Pr247220_permlanex16_uniform` | the same with `v_permlanex16_b32` | lane op, VOP3, lengths differ | PROVED | 16.4 s |
| `Corpus_add_reassoc` | `v_add_nc_u32 v0, s0, v0; v_add_nc_u32 v0, s1, v0` → s1 first | VINT, associativity | PROVED | 24.3 s |
| `Corpus_add_vop3` | `v_add_nc_u32_e32 v0, v1, v0` → `_e64` | VINT, 64-bit (VOP3) encoding | PROVED | 12.0 s |
| `Corpus_and_commute` | `v_and_b32_e32 v0, 1, v0` → `v_and_b32_e64 v0, v0, 1` | VINT, inline constant, VOP3 | PROVED | 11.8 s |
| `Corpus_cndmask_vop3` | `v_cmp_eq_u32 vcc_lo, 0, v0; v_cndmask_b32_e64 v0, 0, v1, vcc_lo` → `_e32` | VINT compare/select through VCC | FAILED instruction 1 (old) `v_cndmask_b32`: no family lemma for VINT shape cndmask | 0 |
| `Corpus_mov_or_fold` | `v_mov_b32 v0, s0; v_or_b32 v0, s1, v0` → s1 and s0 swapped | VINT, EXEC-dependent write read back | PROVED | 24.3 s |
| `Corpus_or_sgpr_vop3` | `v_or_b32_e32 v0, s0, v0` → `v_or_b32_e64 v0, v0, s0` | VINT, SGPR source, VOP3 | PROVED | 11.6 s |
| `Corpus_permlane_uniform_sel` | `v_mov_b32 v0, s0; v_permlane16_b32 v0, v0, s2, s1` → `v_mov_b32 v0, s0` | lane op, other selectors | PROVED | 16.2 s |
| `Corpus_salu_add_commute` | `s_add_co_i32 s0, s0, s1; v_mov_b32 v0, s0` → `s_add_co_i32 s0, s1, s0; ...` | SALU | FAILED instruction 0 (old) `s_add_co_i32`: no family lemma (SALU) | 0 |
| `Corpus_vfp_add_vop3` | `v_add_f32_e32 v0, v0, v1` → `_e64` | VFP, VOP3 | FAILED instruction 0 (old) `v_add_f32_e32`: no family lemma (not VINT) | 0 |
| `Corpus_xor_twice` | `v_xor_b32 v0, v0, v1` twice → `v_mov_b32 v0, v0` | VINT, lengths differ, `x ^ y ^ y = x` | PROVED | 18.6 s |

## Negative checks

`oracle/isadiff/cdna5/auto/negative.json` mutates the new side of three corpus pairs:

| check | mutation | rj_isa_diff | generator |
|---|---|---|---|
| `Neg_or_wrong_sgpr` | `or_sgpr_vop3`, wrong register: `v_or_b32_e64 v0, v0, s1` | LOCAL_MISMATCH (1801 cases) | `FAILED compare v0 lane l`: `... s0 ||| v0 ... = ... s1 ||| v0 ...` |
| `Neg_and_wrong_mask` | `and_commute`, wrong mask: `v_and_b32_e64 v0, v0, 3` | LOCAL_MISMATCH (980 cases) | `FAILED compare v0 lane l`: `... 1#32 &&& v0 ... = ... 3#32 &&& v0 ...` |
| `Neg_permlane_lanes` | `permlane_uniform_sel`, wrong lanes: the uniform move dropped, so the permlane reads the per-lane entry `v0` | LOCAL_MISMATCH (1269 cases) | `FAILED compare v0 lane l`: `exec[l] → s0 = v0[l]` |

* **How it runs.** `auto5.py negative` checks the rj_isa_diff verdict in each case's
  `results.json`. It then writes the goal and proof that the exporter and generator would write if
  the tester had passed (the same region and contract), as one file under `.lake/auto5-neg/`. The
  proof must fail with `FAILED compare` and a residual.
* **The permlane region.** For the permlane mutation, rj_isa_diff's region is the deleted window
  (`v_mov_b32 v0, s0; s_delay_alu` against nothing). The permlane is common to both sides and
  lies outside it, so the residual is that window's.

## V6 without hand-written kernels

`tools/isadiff/auto5_v6.py` writes `oracle/v6/cdna5/auto/<Module>.hip` for every PROVED entry.
Each kernel:

* loads per-lane values into the region's VGPRs and uniform values into its live-in SGPRs. The
  register sets come from the case's contract (`vgpr_entry_equal`, `vgpr_writes_*`,
  `vgpr_observable`, `entry_equal`);
* ANDs EXEC_LO with a mask: full, every third lane off, one lane, half, ... (never zero);
* runs the old side's words as inline asm `.long`, clobbering every register it sets or may
  write, then restores EXEC_LO;
* does the same for the new side from the same inputs;
* stores every lane of the live-out VGPRs.

The host checks that the two sides agree on every lane over 24 input rounds; zero and all-ones
SGPRs come first. A kernel exits 0 only when they agree.

* **Runs.** `scripts/v6_kernels5.sh` builds and runs these kernels with the hand-written ones,
  natively and in shadow mode under the patched rocjitsu CLI (`~/rjisa-builds/p8-ffi5-rocjitsu`).
  This is the kernel route of the plan, not rj_isa_diff under `RJ_EXECUTION_BACKEND_CDNA5=shadow`.
* **Snapshot.** `tools/v6_report.py --arch cdna5 --refresh-auto` keeps the per-kernel class
  counters, and each kernel source's sha256, in `oracle/v6/cdna5/auto/v6_shadow.json`.
* **Registration.** `tools/v6_report.py --arch cdna5` reads the manifest and `status.json`. For
  every PROVED entry it registers `<Module>.equiv` (issue level) and `<Module>.machine` (machine
  level, plus `two-dword` when an instruction is 8 bytes), with the forms the status file
  records.
* **Verdict.** The rule is the gfx950 one. In addition, every form must be shadow-compared by the
  theorem's own kernel.
* **Hand-written theorems.** Their rows read only the campaign and kernel snapshots they read
  before.
* **Checks.** `--check-kernels` checks the generated kernels' counters too.

## CI: `scripts/ci_auto5.sh`

1. cdna4 is unchanged: `export_lean.py --arch cdna4 gen --check` passes, and `v6_report.py --arch
   cdna4` matches `reports/v6.md` byte for byte.
2. Build the automation layer.
3. `auto5.py gen --check` and `auto5_v6.py --check` pass: the goals, proofs, index, `auto5`
   block of `RjIsa.lean` and kernels are byte-identical to a regeneration.
4. Build the generated proofs (`RjIsa.Logic.Export.Cdna5.Auto`).
5. `auto5.py prove` over the manifest into a temporary status file gives the committed status,
   report line and forms for every entry, and leaves the generated modules unchanged.
6. `auto5.py negative`.
7. The generated theorems' axioms are only `propext`, `Classical.choice` and `Quot.sound`.

The kernels run in `scripts/ci_v5_cdna5.sh` (`v6_kernels5.sh`, `--check-kernels`), and the V6
verdicts are checked by its `v6_report.py --arch cdna5 --check`.

## Limits

* **SALU.** SALU bodies are data-driven (`Glue.Cdna5.Scalar.run spec ops`), the locked body adds
  the TTMP/SCC rule, and they write SGPRs and SCC. `PlainW` admits only EXEC-masked VGPR writes,
  and the lane comparison reads only VGPR lanes. A SALU family needs SGPR/SCC writes in
  `PlainW`, `cellAfter` lemmas for them, and an SGPR footprint in `FpOk`.
* **VFP.** The VFP entries (`rj_arith_v_add_f32_w32_gfx1250`, ...) write the FP exception status
  (`excp_flag_user`, `trapsts`) with data-dependent values, so their writes are not `PlainW`. Not
  attempted:
  * a family with status writes;
  * FP congruence (both sides call the same lean-rj-arith function);
  * loose-NaN goals (`export_lean.py` refuses `nan_tolerated` regions).
* **VOPD.** Not attempted: two lane functions per word.
* **Compare/select.** `V_CNDMASK`, `V_CMP` and other reads and writes of VCC or SGPR lane masks
  (`condRead`) are not modeled by the families.
* **SCTRL.** Only bodies that are empty and have no destination (`s_delay_alu`). Waits
  (`s_wait_*`) are not plain issues: their body has a wait event. That is why the corpus
  functions have no wait prologue.
* **Memory, branches, loops.** These are out of scope. Neither the plain issue step nor
  straight-line runs cover them.
* **Live-outs.** Only VGPR lanes are compared. A written SGPR live-out has no footprint lemma
  (`FpOk`), and MODE must be 0xf0 (VGPR-MSB bank 0).
* **Second strategy.** The per-encoding evaluation (`decide`/`rfl` on a whole step) is not used:
  `step` on a symbolic state does not reduce by `rfl`. Every proved instruction goes through a
  family lemma.
