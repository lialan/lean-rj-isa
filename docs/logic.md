# Program logic for regions and loops (plan §2.9 V3, V4)

This is the proof side of the end state (`docs/decisions.md`, "End state"). Differential runs
inside rocjitsu give broad coverage; this logic gives guarantees for chosen regions and loops of
AMDGPU code. A loop guarantee holds for every trip count, never only up to a fuel bound.

Sources: `RjIsa/Logic/Machine.lean` (machine, runs, regions), `RjIsa/Logic/Hoare.lean` (V3),
`RjIsa/Logic/Equiv.lean` (V4), `RjIsa/Logic/Wave.lean` (the wave machine of a region),
`RjIsa/Logic/WavePilot.lean` (the wave machine on the issue step, `RjIsa.Step.issue`),
`RjIsa/Logic/WaveSctrl.lean` (branch step equations on the issue step),
`RjIsa/Logic/Examples/` (toy instance and loop proofs, a real region and a real counted loop on
the issue step).
`scripts/ci_logic.sh` checks that every theorem named in the tables below exists.

## Definitions

**Steps and outcomes.** `Step σ` is what one step does: `next s` (continue), `halt s` (normal end
of the program, `s_endpgm`), `stall s`, `fault s`, `error s` (a modeled native error, such as an
instruction execution error that cancels the dispatch) and `gap s` (the model does not cover this
step). `Outcome σ` adds `exit s` (the exit test held) and `fuel s` (fuel exhausted). `fuel` is
the only outcome that is not `Done`; `stall`, `fault`, `error` and `gap` are `Bad`.

**Runs.** `run step ex n s` tests the exit predicate `ex` before each step and spends one unit of
fuel per step. `runPlus` takes the first step before the first test; it is what a loop body runs
from its head back to its head. `Reach step ex s o` is `∃ n, run step ex n s = o`.

* Fuel monotonicity: a finished run gives the same outcome for every larger fuel (`run_mono`), so
  finished outcomes are unique (`run_det`, `Reach.det`). An exhausted run resumes where it
  stopped (`run_add`).
* `Path step ex s t`: `t` follows `s` after one or more `next` steps, every state strictly
  between failing `ex`. Paths are the glue between runs with a larger exit set (a loop head, the
  end of a prefix) and runs with a smaller one (`Path.of_runPlus`, `Path.runPlus`, `Reach.seq`,
  `runPlus_split`).

**Machines and regions.** `Machine κ σ π` has a PC (`pc`, `setPc`) and `step base code`, the step
of `code` placed at PC `base`. `Region κ σ π` is `code` placed at `base` (the PC range is the
code's extent), an `entry` PC, a list of `exits` and a precondition `pre`. `runRegion M r n s`
sets the PC of `s` to the entry and runs `r.code` until the PC is an exit PC. `Region.reloc δ`
moves base, entry and exits by `δ`; `runRegion_reloc` says the relocated region runs like the
original, every outcome moved by `δ`, when the machine steps the code position-independently
(`Machine.PosIndep`).

**Unary triples (V3).** All are defined through `run`, and every rule is a theorem.

* `Total step ex P Q`: from every `P` state the run reaches an exit, in a `Q` state. By
  `Reach.det` no other finished outcome is possible, so a total triple also rules out halts,
  stalls, faults, errors and gaps.
* `Partial step ex P Q`: every exit a `P` state reaches is a `Q` state.
* `TotalPlus`, `PartialPlus`: the same over `runPlus`.
* `Spec step ex P Φ`: from every `P` state the run finishes in an outcome that `Φ` accepts; this is
  how a contract states an expected non-normal outcome.
* `Safe step ex P`: at no fuel does a `P` state's run stall, fault, error or hit a gap.
* `Region.Total M r Q`: the region triple, `Total` over the region's entry states
  (`Region.total_iff`).

**Frame.** `Agree rd W s t`: `s` and `t` agree at every location outside the footprint `W`,
reading locations with `rd`. `Modifies step ex J rd W`: every `next` step from a non-exit `J`
state stays in `J` and agrees with its start outside `W`. `Indep rd W F`: `F` depends only on
locations outside `W`. For the wave machine, `rd` is `RjIsa.Operand.readLoc` and `W` is a set of
`Loc`s; `agree_applyWrites` turns the operand layer's `readLoc_applyWrites` into `Agree`, and the
PC is a location (`pcLo`, `pcHi`, `agree_setPc`).

**Relational triples (V4).** `RTotal step₁ ex₁ step₂ ex₂ Pre Post`: from every `Pre`-related pair
both runs reach an exit, and the exit states are `Post`-related. `RTotalPlus` is the same over
`runPlus`.

**Equivalence and refinement.** `Equiv M pre obs r₁ r₂` holds when:

* `pre` is satisfiable;
* from every `pre` state both regions reach an exit PC;
* the two exit states have equal sets of permitted observations: `∀ ω, obs t₁ ω ↔ obs t₂ ω`.

`Refines` replaces the last condition with inclusion (`obs t₁ ω → obs t₂ ω`). Observations are
sets (`obs : σ → Ω → Prop`), so a loose output such as a NaN payload is a set of permitted values.
Both regions start from the same state with the PC at their own entries, so `obs` names the
live-outs and leaves out what legitimately differs, such as the exit PC.

Fuel exhaustion never counts as agreement. An equivalence implies that both runs finish, so a
state from which the runs are exhausted at every fuel refutes it (`Equiv.not_exhausted`). The toy
`spin_not_equiv` shows a non-terminating loop that is not equivalent to itself.

## Rules and their soundness theorems

Each rule is a theorem in `RjIsa.Logic`; its statement is its soundness.

<!-- rules:begin -->
| Rule | Theorem | Shape |
|---|---|---|
| exit | `total_exit` | `P → ex ∧ Q` gives `Total P Q` |
| step | `total_step` | one `next` step from a non-exit `P` state into `R`, then `Total R Q` |
| step (step-first) | `totalPlus_step` | the same for `TotalPlus` |
| step-first to plain | `total_of_totalPlus` | `TotalPlus` from non-exit states is `Total` |
| sequencing | `total_seq` | `Total ex' P R`, `Total ex R Q`, `ex ⊆ ex'` |
| sequencing (mid PC) | `total_seq_mid` | `Total (ex ∨ mid) P R`, `Total ex R Q` |
| sequencing (step-first) | `totalPlus_seq` | the same for `TotalPlus` |
| consequence | `total_conseq` | strengthen `P`, weaken `Q` |
| consequence (step-first) | `totalPlus_conseq` | the same for `TotalPlus` |
| disjunction | `total_disj` | `Total P₁ Q`, `Total P₂ Q` gives `Total (P₁ ∨ P₂) Q` |
| existential | `total_exists` | `∀ x, Total (P x) Q` gives `Total (∃ x, P x) Q` |
| pure fact | `total_pure` | `φ → Total P Q` gives `Total (φ ∧ P) Q` |
| conditional | `total_cases` | split the precondition on a test |
| branch | `total_branch` | a branch step into `R₁` (taken) or `R₂` (not taken) |
| frame | `total_frame` | `Total P Q`, `Modifies J W`, `P → J`, `Indep W F` gives `Total (P ∧ F) (Q ∧ F)` |
| loop (total) | `total_loop` | head test `h`, invariant `I`, measure `m`; each iteration from the head is `TotalPlus (ex ∨ h)` back to the head with `I` and a smaller `m`, or to an exit in `Q` |
| loop (total, paths) | `total_loop_path` | the same with each iteration given as a `Path` |
| loop (partial) | `partial_loop` | invariant only, no measure |
| partial from total | `partial_of_total` | |
| partial step | `partial_step`, `partial_exit` | |
| partial sequencing | `partial_seq` | |
| partial consequence | `partial_conseq` | |
| partial disjunction | `partial_disj` | |
| partial frame | `partial_frame` | |
| no failure | `safe_of_total` | a total triple rules out stall, fault, error and gap at every fuel |
| no failure (invariant) | `safe_inv` | every non-exit `J` state steps into `J` or halts |
| contract from triple | `spec_of_total` | |
| contract consequence | `spec_conseq` | |
| contract sequencing | `spec_seq` | a total prefix, then a contract |
| contract step | `spec_step` | |
| expected outcome | `spec_stop` | a final non-`next` step, with the outcome it produces |
| expected fault | `spec_fault` | the step faults into `R` |
| expected error | `spec_error` | the step reports a modeled error into `R` |
| outcome is fixed | `spec_outcome` | every finished run of a `P` state is accepted by the contract |
| relational exit | `rtotal_exit` | |
| relational consequence | `rtotal_conseq` | |
| relational sequencing | `rtotal_seq` | both sides to exits of larger exit sets, then on |
| relational sequencing (mid PCs) | `rtotal_seq_mid` | |
| unary on the left | `rtotal_left` | for each right state, a unary triple of the left prefix |
| unary on the right | `rtotal_right` | |
| two unary triples | `rtotal_prod` | |
| relational disjunction | `rtotal_disj` | |
| relational existential | `rtotal_exists` | |
| relational loop | `rtotal_loop` | invariant `R` at the heads (not exits); each round, each side follows a `Path` of its own length (lockstep or a stated alignment); both return to `R`-related heads with a smaller measure, or both leave together in `Post` |
| relational loop (lockstep) | `rtotal_loop_lockstep` | one body iteration per side and round, as an `RTotalPlus` over `ex ∨ head` |
| equivalence | `equiv_of_rtotal` | an `RTotal` over the regions' entry states with equal observation sets, and a satisfiable `pre` |
| refinement | `refines_of_rtotal` | the same with inclusion |
| equivalence algebra | `Equiv.refines`, `Equiv.symm`, `Equiv.trans`, `Refines.trans` | |
| exhausted runs | `Equiv.not_exhausted` | two runs exhausted at every fuel never discharge an equivalence |
| exhausted runs (one side) | `Equiv.not_exhausted_left`, `Equiv.not_exhausted_right` | |
| relocation | `runRegion_reloc` | a position-independent region runs the same at any base |
<!-- rules:end -->

## Examples

`RjIsa/Logic/Examples/Toy.lean` is a three-register machine with a conditional branch, `halt` and
`trap`. Branch targets are offsets from the base, so its code is position-independent
(`posIndep`). Its symbolic-execution simp set is `step`, `exec`, `exitTest`, `TState.get`,
`TState.set`, `Nat.add_assoc` and the run equations. With every PC a literal offset from the
base, `simp` executes a fixed number of steps.

<!-- examples:begin -->
| Example | Theorem | What it shows |
|---|---|---|
| counting loop | `sumLoop_total` | for every `n`, the loop counts `r0` down to 0 and adds `tri n` to `r1` (`total_loop`) |
| frame | `sumLoop_frame` | `r2` survives the loop (`total_frame`, footprint `{r0, r1}`) |
| no failure | `sumLoop_safe` | no fuel makes the loop fail (`safe_of_total`) |
| 2× unrolling | `sum_unroll_equiv` | the loop and its 2× unrolled form are equivalent for every trip count (`rtotal_loop`; two iterations against one per round) |
| relocation | `sumLoop_reloc` | the loop runs the same at any base (`runRegion_reloc`) |
| expected fault | `guard_fault` | a contract that expects a fault and excludes every other outcome |
| exhausted runs | `spin_not_equiv` | a loop exhausted at every fuel on both sides is not equivalent to itself |
| issue as a step | `issue_alu`, `issue_vskip` | an ALU issue without error or causes is `next` into `issuePost` (writes applied, PC advanced); the VSKIP path only advances the PC |
| issue frame | `issue_next_agree` | a `next` issue changes only the callback's footprint, STATUS and the PC |
| real region | `addMov_total` | `s_add_u32 s0, s1, s2; v_mov_b32 v0, s0` at any `b` exits at `b + 8` with `s0 = s1 + s2`, SCC the carry-out and `s1 + s2` in every lane of `v0` in `EXEC & vgpr_write_mask` |
| real footprint | `addMov_modifies` | each step writes only `s0`, STATUS, the PC and VGPR lanes of `EXEC & vgpr_write_mask` (from `sAddU32Sop2_frame`, `vMovB32Vop1_frame`) |
| real frame | `addMov_frame` | every other location keeps its value (`total_frame`) |
| step equations | `step_add`, `step_mov` | the machine step at each instruction as `issuePost` of explicit writes |
| branch step | `issue_condBranch` | a relative branch at issue is `next` into `branchPost`: the pre-issue state at `pc + 4 + 4 * int16(simm16)` when taken, at the next instruction otherwise |
| branch forms | `issue_branch`, `issue_scc0`, `issue_scc1` | `s_branch` always taken, `s_cbranch_scc0` taken iff SCC is 0, `s_cbranch_scc1` taken iff SCC is 1, on the production table |
| counted loop | `loop_total` | `loop: s_add_u32 s0, s0, -1; s_cbranch_scc1 loop` at any `b`, for every initial `s0`, exits at `b + 8` with `s0 = -1` and SCC clear (`total_loop`, measure `s0`) |
| loop iteration | `loop_body` | one iteration from the head returns to the head with a smaller `s0` or leaves (`step_br`, `target_br`) |
<!-- examples:end -->

**The wave machine on the issue step.** `RjIsa/Logic/Wave.lean` builds the wave machine of a
region over an abstract issue step. `RjIsa/Logic/WavePilot.lean` instantiates it with
`RjIsa.Step.issue` over a class table: `WavePilot.machine c` runs the production table
`RjIsa.Exec.Table.forms`, the one the O1 executor and the FFI backend run. A cancelling issue is an
`error` step; a model gap is a `gap` step at the state that could not be issued. The bridge lemmas
connect the pilot's callback-boundary lemmas (`RjIsa.Verify.ExecPilot`) to steps:

- `issue_alu`: a decoded, covered, not-skipped class whose locked body yields writes with no
  error and no causes is a `next` step into `issuePost`;
- `issue_next_agree`: a per-form frame lemma gives the `Modifies` premise of the frame rule;
- `lockedX_run`: the locked body without a discard or an SCC restore.

**Real region.** `RjIsa/Logic/Examples/Pilot.lean` proves the triple above for gfx950
(`WaveConfig.gfx950Full`), from any state with MODE.VSKIP and GPR indexing off (`Ready`). The
symbolic-execution set is:

- the per-form step equations `step_add` and `step_mov`;
- the exit test `exitTest_eq`;
- the read-back lemmas `issuePost_pc`, `readCell_issuePost`, `readCell_issuePost_of`,
  `addWrites_sgpr0`, `addWrites_scc` and `readCell_v0Writes`.

The step equations rest on facts evaluated by `rfl`: the decode of the two words (`decode_add`,
`decode_mov`), the callbacks on the decoded operands (`callback_add`, `callback_mov`) and the CU
flags (`flags_mov`). The pilot lemmas `sAddU32Sop2_spec` and `vMovB32Vop1_copies` give the
bodies. The move's lane loop is reduced to explicit writes for every EXEC, including an empty one
(`writeLanesAux_v0`, `body_mov`).

**Real loop.** `RjIsa/Logic/Examples/CountedLoop.lean` runs `loop: s_add_u32 s0, s0, -1;
s_cbranch_scc1 loop` on the same machine. The branch step equation `issue_scc1`
(`RjIsa/Logic/WaveSctrl.lean`) rests on `issue_body`: the locked branch body writes the target
minus the instruction size to the PC words (`branchWrites`), and the issue step's PC advance lands
on the target (`applyWrites_setPcW`, `bodyPost_writes`). The loop proof is `total_loop` with the
head test `pc = b`, the invariant "the wave can issue" and the measure `s0`. Each iteration runs
`step_add` then `step_br`. When `s0` was not 0, the add carries out (`uaddOverflow_m1`) and the
branch returns to `b` (`target_br`) with `s0 - 1` (`toNat_add_m1`); when it was 0, the loop
leaves at `b + 8`.

## From a kernel region or loop to a goal

1. **Code.** Take the encoded words of the kernel's PC range `[lo, hi)` from the code object, or
   from an rj_isa_diff export, which carries each side's words and PC range. Then
   `Wave.Region.ofRange lo words pre extra` is the region:
   - it is entered at `lo`;
   - it is left at `hi` or at the extra exits (branch targets outside the range);
   - `pre` is the contract's precondition (modes, EXEC, live-in register values, no pending
     memory).
2. **Machine.** `WavePilot.machine c` with the target configuration `c` (the issue step over the
   production table; `Wave.machine c issue` for any other issue step). Fetching stops at the
   range: a PC outside it, or an instruction running past `hi`, is a model gap, so a proof can
   never rely on bytes outside the region.
3. **Unary goal.** `(Region.ofRange …).Total (WavePilot.machine c) Q`, where `Q` states the
   live-out values and the exit PC. Expected faults or errors use `Spec`. `addMov_total` is an
   instance.
4. **Equivalence goal.** For the two sides `r₁`, `r₂` of an rj_isa_diff pair, the goal is
   `Equiv (WavePilot.machine c) pre obs r₁ r₂`, where:
   - `pre` is the exported contract's precondition;
   - `obs` maps an exit state to the permitted values of the contract's live-outs: defined lanes
     only, the FP status bits it names, and a set of values for loose outputs;
   - refinement in a stated direction is `Refines`.
5. **Loops.** Choose the head PC and the exit PCs of the loop. Then state:
   - the invariant at the head and a measure (usually the trip counter) for `total_loop`;
   - for two loops, a relational invariant at the two heads and an alignment, i.e. how many
     iterations of each side make one round, for `rtotal_loop`.

   The result holds for every trip count. Fuel-bounded unrolling cannot discharge it
   (`Equiv.not_exhausted`).
6. **Proof.** Execute straight-line parts symbolically with the per-form step equations. Glue
   the parts with `total_step`, `total_seq_mid`, `total_branch` and the loop rules. Carry
   untouched state with `total_frame`, whose footprint comes from the per-form frame lemmas (V1)
   through `issue_next_agree` (as in `addMov_modifies` and `addMov_frame`).

## rj_isa_diff export

`tools/isadiff/export_lean.py` (run on nod) reads rj_isa_diff's `case.json` (each region's
words, PCs and contract) and `results.json` (each region's test result). For each region pair it
writes a module under `RjIsa/Logic/Export/Gen/`, or it refuses the pair with a reason. The
vocabulary is in `RjIsa/Logic/Export.lean`. A module defines `oldCode`, `newCode`, `oldBase`,
`newBase`, `contract : Contract`, the regions
`rOld := Wave.Region.ofRange oldBase oldCode contract.Pre` and `rNew`, and states:

- `goal := Equiv (WavePilot.machine cfg) contract.Pre contract.Obs rOld rNew`, with
  `cfg = WaveConfig.gfx950Full`;
- `inputs := InputsOnly (WavePilot.machine cfg) contract rOld`. rj_isa_diff starts the two sides
  equal on `entry_equal` only and gives every canary an independent value per side. `Equiv`
  runs both sides from one state, so the old side's observation must not depend on the
  canaries. `relational` turns `goal` and `inputs` into the two-state claim;
- `frame`: each side keeps the `frame_preserved` items (`Preserves`). An `Equiv` observation sees
  only the exit state, so it cannot state this;
- `full := goal ∧ inputs ∧ frame`, the whole contract.

The contract's fields map to the goal as follows (`case.json` → `regions[]`; R1 to R6 are
refusal reasons, listed below):

| rj_isa_diff field | Lean |
|---|---|
| `old`/`new` `.insts[].words`, `.pc` | `oldCode`/`newCode` (words in order), `oldBase`/`newBase` (first PC). One contiguous range per side, otherwise R6 |
| region `status` `READY`, not `synthetic` | otherwise R6 |
| `contract.target` `gfx950`, `wave` `wave64`, `arithmetic` `default` | `WavePilot.machine cfg` over the CDNA4 table. Otherwise R1 |
| `mapping` `identity_at_common_cutpoint`, no `entry_map`/`exit_map` | one location set observed on both sides. Otherwise R5 |
| `mode_old` (equal to `mode_new`) | `Contract.Pre.mode`. Different MODEs: R5 |
| `pending_effects` `NONE` | `Contract.Pre.idle`: every wait counter 0. Otherwise R2 |
| (the wave issues) | `Contract.Pre.issuable` |
| `exec_nonzero` | `Contract.Pre.exec` |
| `constraints[]`: `known_zero`/`known_one`, `umin`/`umax`, `equal_to` | `Constraint.bits`, `.range`, `.eq` (`Contract.Pre.cons`) |
| `vgpr_input_masks` | `Contract.Pre.masks`: every lane within the mask |
| `entry_equal`, `vgpr_entry_equal` | the shared start state of `Equiv` |
| `canary`; VGPRs below `vgpr_count` outside `vgpr_entry_equal` | `Contract.canary`, `Contract.vgprCanary`, `InputsOnly`. SGPRs past the target's count (s102-s105 on gfx9) are 0 on both sides in rj_isa_diff and are not canaries |
| `observable` with `exit_masks` | `Item.key` (`.cell`, `.scc`) and its mask (`Contract.Obs`) |
| `vgpr_observable`, `vgpr_exit_masks`, `vgpr_active_lanes_only` | `Item.lanes r mask active` |
| `exits[]`: one fall-through exit with the region's live-outs | both regions exit at the end of their range. Otherwise R3 |
| `frame_preserved` | `frameItems : List FrameItem`, `Preserves` |
| `status` `ESTABLISHED`/`ASSUMED` | ASSUMED is noted in the module docstring. `UNRESOLVED`: R5 |
| `undef_old`/`undef_new`, `vgpr_undef_old`/`vgpr_undef_new` | compared exactly (docstring note); see R4 |
| `memory_reads`, `memory_writes`, `memory_dead_at_exit`, `inline_asm` | R2 |
| `results.json`: `test_status`, `counts.nan_tolerated`, `counts.dont_care_masked` | `NO_MISMATCH_FOUND`, 0, 0, otherwise R4 |
| `declared_writes_*`, `vgpr_writes_*`, `wide_reads`, `downstream_*`, `composition`, `depends_on`, `sources`, `exit_mapping` | the tester's own checks and provenance; no obligation of the goal |

Every location the contract does not constrain is arbitrary in `Contract.Pre`, so a goal is
never weaker than the contract. It can be stronger: the VGPR write mask, VGPRs at or above
`vgpr_count` and s102-s105 are arbitrary in Lean but fixed by rj_isa_diff. Refusals:

- **R1** target or wave size other than gfx950 wave64. The Lean table is CDNA4 only.
- **R2** memory, inline-asm def blocks, or pending effects. The contract's input domain excludes
  inputs on which the old side faults, and it compares stored bytes over the accessed addresses.
  The JSON gives neither the address set nor the memory window. Inline-asm blocks write per-case
  values that the machine has no input for.
- **R3** control flow: several exits or branch targets. The paired-exit observation is not
  exported yet.
- **R4** no test result (rj_isa_diff tests `f0` only when the regions leave the verdict open), a
  test status other than `NO_MISMATCH_FOUND`, NaN-tolerant cases (they need each output's FP
  format, which the JSON does not carry), or don't-care-masked cases (a refinement over refills
  of undefined inputs, which an observation of the exit state cannot state). Without
  don't-care cases, undefined inputs are compared exactly. rj_isa_diff accepts any new value
  where old passes an undefined input through (`counts.undef_masked`, e.g. M0 in every
  #237629 case); the goal compares those exactly too, which is stronger.
- **R5** a register map, different entry MODEs, or an `UNRESOLVED` contract.
- **R6** an unknown contract field, frame item or location (AGPRs included), a region that is
  not `READY`, a synthetic side, or a side that is not one contiguous range.

On the reruns for #237629, #230701 and #243196 (586 regions, at gfx950 and at the test files'
own RUN-line targets), 11 regions export. Of the 575 refused, 510 are R1 (gfx908, gfx90a,
gfx942, gfx1030), 61 are R2 (the shufflevector tests store their result) and 4 are R4 (`f0`
without a test result).

Fixtures and CI: `oracle/isadiff/<pr>/<function>/` holds the committed `case.json` and
`results.json`. `oracle/isadiff/manifest.json` lists each with its sha256, its provenance (the
rj_isa_diff build, the llc pair and the corpus) and either the module to generate or the
expected refusal. `export_lean.py add` copies a case into it. `scripts/ci_export.sh` runs
`export_lean.py gen --check`, which checks the hashes and the refusals, regenerates every module,
the `Gen.lean` index and the export block of `RjIsa.lean`, and compares them byte for byte. It
then builds the modules and their proofs. `export_lean.py scan DIR…` tabulates every region of
`rj_isa_diff_pr` output directories.

Exported goals (fixtures from `rj_isa_diff_pr` reruns of each PR's llc pair, `--corpus-mcpu
gfx950`):

| Module (`RjIsa.Logic.Export.Gen.`) | Window | `goal` |
|---|---|---|
| `Pr230701_and_anyext_bool` | `combine-and-sext-bool.ll` `and_anyext_bool`, 0x1304 | proved: `Proofs.Pr230701_and_anyext_bool.goal_holds` from `V5.Pr230701Div.equivAt` |
| `Pr243196_or_sext_bool` | `or.ll` `or_sext_bool`, 0x1304 | proved: `Proofs.Pr243196_or_sext_bool.goal_holds` from `V5.Pr243196Div.equivAt` |
| `Pr243196_or_sext_bool_uniform_cond` | `or.ll` `or_sext_bool_uniform_cond`, 0x1304 | proved from `V5.Pr243196.equivAt` |
| `Pr230701_and_anyext_bool_uniform_cond` | `and_anyext_bool` with an `inreg` operand, 0x1308 | proved directly. The region starts after the common `s_cmp`, so no V5 window matches; `Proofs.Pr230701_and_anyext_bool_uniform_cond.equivAt` runs both sides with the V5 step equations |
| `Pr230701_setcc_multiple_use_f` | `setcc-multiple-use.ll` `f`, 0x1314 | stated |
| `Pr237629_v3i32_v2i32_1_0_0` and five more `Pr237629_*` (`v3f32`, `v3i32`, `v3p3`; `1_0_0`, `3_2_2`) | `shufflevector.*.ll`, 0x130c | stated. `v3i32_v2i32_1_0_0` is p7-v5c's `Pr237629` window |

There is no automation tactic for the stated goals. The remaining ones use instruction
encodings without a step equation yet (`v_mov_b32_e32` and `v_pk_mov_b32` in #237629,
`v_cndmask_b32_e64 v1, 0, 1, vcc` in `setcc-multiple-use.ll` `f`), and step equations for every
operand choice need the decoder's field facts ("Status and deferred work").

The proofs use `goal_of_v5` (`RjIsa/Logic/Export/Adapt.lean`). The V5 theorem compares every
lane of the result VGPR from every `Ready` state, on the plain ALU issue step. The contract's
precondition implies `Ready` (`ready_of_pre`). A `Prog` per side lists the instruction starts
and, for each start, the V5 step equation and a write footprint. `Prog.modifies` turns this into
`Modifies`, so every live-out outside both footprints keeps its entry value on both sides
(`equiv_of_lanes`, `Item.FrameOk` checked by `decide`). `Equiv.of_alu` lifts the result to
`WavePilot.machine`.

What the JSON lacks for wider export: each output's FP format (NaN-tolerant comparison); the
address set and memory window of memory regions; per-exit labels and the branch condition of
control-flow regions; per-instruction read and write sets (the step footprint has to be
re-derived); and the values of the frame items (only their names).

## Program logic on gfx1250

The definitions and rules above are generic over the issue step and the machine. The gfx1250
instances are in `RjIsa/Logic/Cdna5/`:

* `Wave.lean` (V3):
  * `issueStep c table` classifies `Step.Cdna5.issueWords` as a `Logic.Step`. `issueWords`
    decodes with the gfx1250 features, then runs `Step.Cdna5.issue` over a cdna5 class table
    (`Exec.Table.forms5` by default).
  * `machine c table` is `Wave.machine c (issueStep c table)`.
  * `aluMachine` keeps only plain ALU issues (`plainIssue`): no memory class, no class that
    reads CU values, no clock read, the sleep counter and the CU view kept, and no pending
    memory trap.
  * `reach_of_alu` and `Equiv.of_alu` carry results from `aluMachine` to `machine`.
  * `issue_alu` is the step equation of a plain body: `issuePost s ws n` applies the writes on
    `issuePre`, then advances the PC by `4n`.
* `MachineWave.lean` (V3/V4):
  * `isaMachine I c table inp` is the machine of any ISA bundle `I` as a `Logic.Machine`. For
    gfx950, `isaMachine_cdna4` shows it is the existing `MachineWave.machine`.
  * `mmachine` is the gfx1250 instance (`Isa.cdna5`).
  * Step lemmas: `machine_step_issue`, `step_alu_cu`, `issueWords_withCuInputs`,
    `machine_step_halted`.
* `MachineLift.lean` (V4):
  * `Equiv.lift` lifts an `aluMachine` equivalence to `mmachine`, with the code in memory.
  * Its precondition `MPre` is the issue-level precondition, `Idle` (which here includes "no
    pending memory trap") and both codes `Loaded`. `mpre_sat` shows `MPre` is satisfiable.

The gfx1250 V5 theorems are stated over these machines (`docs/v5.md`, "V5 on gfx1250").

## rj_isa_diff export on gfx1250

`export_lean.py --arch cdna5` exports gfx1250 wave32 region pairs. The default, `--arch cdna4`,
is the gfx950 export above, and its output is unchanged byte for byte.

* Vocabulary: `RjIsa/Logic/Export/Cdna5/Basic.lean` (namespace `RjIsa.Logic.Export.Cdna5`).
  * The contract data are the gfx950 export's types: `Key`, `Constraint`, `Item`, `Contract`,
    `FrameItem`.
  * `cfg` is `WaveConfig.gfx1250Full` and `machine` is `Logic.Cdna5.machine cfg`.
  * `Pre k` is `Contract.Pre` plus two facts that rj_isa_diff's gfx1250 wave fixes: no pending
    memory trap (`noMemTrap`), and every lane in the VGPR write mask (`writeMask`).
  * `Obs k`, `InputsOnly` and `Preserves` are as on gfx950, over lanes 0-31.
* Modules: `RjIsa/Logic/Export/Cdna5/Gen/*.lean`, from `oracle/isadiff/cdna5/manifest.json`. The
  generator also writes the index `Cdna5/Gen.lean` and the `export5` block of `RjIsa.lean`.
  * Each module states `goal`, `inputs` and `frame` as on gfx950.
  * It adds `keep := KeepsInactive machine (Pre contract) keepInactive rOld rNew`. This is the
    contract's `vgpr_keep_inactive`: on the lanes outside the entry EXEC, new's exit agrees with
    old's on the listed VGPRs.
  * `full := goal ∧ inputs ∧ frame ∧ keep`.
* Contract fields beyond the gfx950 table:
  * `target` must be `gfx1250` and `wave` must be `wave32` (otherwise R1).
  * `vgpr_undef_inactive_old` and `vgpr_undef_inactive_new` mark undefined inactive input lanes.
    The goal compares them exactly, and the module docstring notes it.
  * `vgpr_keep_inactive` becomes `keep`.
  * The target has 106 SGPRs.
  * `pending_effects` `DISJOINT` with the structured pending state `pending_old`/`pending_new`
    (memory in flight at the entry) and the regions' waits (`s_wait_*`, listed as `waits`):
    `docs/auto.md`, "Waits in the region" and "Memory in flight at the entry". The goal is over
    `PreInflight` (`Export/Cdna5/Inflight.lean`) or `PreWait` (`Export/Cdna5/Wait.lean`) in
    place of `Pre`.
  * Memory in the region (`s_load_b32`..`b128`, SADDR `global_store_b32/b64`): a goal on the
    gfx1250 wave machine with memory instead (`MemGoal`, `Export/Cdna5/Mem.lean`;
    `docs/auto.md`, "Memory in the region"). Its precondition `MemPre` adds an idle wave, both
    codes loaded and every listed access completing (neither side faults); its observation
    `MemObs` adds every data byte.
* Proofs: `RjIsa/Logic/Export/Cdna5/Adapt.lean`.
  * `ready_of_pre`: the MODE banks are 0, so `Pre` implies `Ready`.
  * `StepAt` and `Prog` are as on gfx950, with `VgprW` writes.
  * `goal_of_v5` is as on gfx950.
  * `keep_of_v5` needs every lane of each kept VGPR to be compared by the V5 theorem or outside
    both footprints (`keepOk`). It uses that a run has one exit (`Reach.det`).

| Module (`RjIsa.Logic.Export.Cdna5.Gen.`) | Window | proved |
|---|---|---|
| `Pr247220_permlane16_uniform` | `oracle/isadiff/cdna5/corpus/pr247220.ll` `permlane16_uniform`, 0x1308 | `goal`, `keep`: `Proofs.Pr247220_permlane16_uniform.goal_holds`, `keep_holds`, from `Examples.Cdna5.Pr247220.equivAt false` |
| `Pr247220_permlanex16_uniform` | `permlanex16_uniform`, 0x1308 | `goal_holds`, `keep_holds`, from `equivAt true` |

`scripts/ci_export_cdna5.sh` runs three checks:

1. `--arch cdna4 gen --check`;
2. `--arch cdna5 gen --check`;
3. a build of the gfx1250 modules and their proofs.

As on gfx950, `inputs` and `frame` are stated, not proved.

## What a proof means relative to rocjitsu

A proof is a theorem about the Lean model, not about rocjitsu. The differential runs tie each form
the proof uses to rocjitsu (`docs/decisions.md`, "End state", item 3). Per plan §2.9 V6, the trust
report of a proved region or loop lists:

- the forms the region executes (class, modifier path, mode);
- each form's O1 status;
- each form's shadow-mode comparison and mismatch counts.

The proof is reported as applying to rocjitsu only when every listed form has nonzero comparisons
and zero mismatches. The logic itself uses no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (isalint). A lemma that needs `bv_decide` belongs to a separate proof library outside
`RjIsa`, and V6 reports `Lean.ofReduceBool` for it.

## Status and deferred work

- The step results `stall` and `fault` exist in the interface. The issue step produces only
  `next`, `error` (an instruction execution error cancels the dispatch) and `gap`. Memory, wait
  counters, traps and `s_endpgm` arrive with the families that add them.
- The issue step has no branches yet, so the real instance is straight-line (`addMov_total`).
  Loops are proved on the toy instance. A real loop waits for the scalar control-flow unit
  (p2-sctrl), which adds branch PC writes, halt and per-branch step lemmas.
- The step equations `step_add` and `step_mov` are for fixed encodings. Step equations for every
  operand choice of a form need the decoder's field facts for that encoding, which are not proved
  yet.
- Machine-level regions (several waves, an environment or schedule) are not modeled yet. The
  runner is per wave, as plan §2.9 V3 starts.
- Relocation of wave regions needs, per form, that issue commutes with moving the PC
  (`posIndep_of_issue`). This is a V1-style per-form lemma, not proved yet.
- rj_isa_diff exports Lean goals for straight-line gfx950 wave64 region pairs without memory
  ("rj_isa_diff export"). Memory, branches, NaN-tolerant and don't-care comparisons, register
  maps and other targets are refused with a reason; `inputs` and `frame` of the exported modules
  are stated, not proved. gfx1250 wave32 pairs export with `--arch cdna5` ("rj_isa_diff export on
  gfx1250").
