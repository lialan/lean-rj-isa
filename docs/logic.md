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
- rj_isa_diff does not export Lean goals yet (Phase 7 "done when").
