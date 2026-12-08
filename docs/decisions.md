# Decisions

The plan (`docs/plan.md`, §7) lists seven decisions. On 2026-12-08 the user asked to start the
plan without answering them individually, so the recommended option of each is in force. Any of
them can be revisited; record the change here with its date.

| # | Decision | In force (2026-12-08) |
|---|---|---|
| D1 | Repository | New private repo `lialan/lean-rj-isa` (this one), requiring lean-rj-arith by commit (`afb4a5b`) |
| D2 | Pin | rocm-systems `e74d2436`; the RegionExecutor (fork commit `9734ccdef79`) is ported onto it for the oracles |
| D3 | First target | gfx950 (rocjitsu `cdna4`, wave64), then gfx1250 (`cdna5`) |
| D4 | Spec authority | rocjitsu-faithful; hardware differences are logged, not modelled |
| D5 | Memory inside rocjitsu | rocjitsu's memory pipeline performs accesses; Lean produces the requests |
| D6 | Upstreaming | backend hook and adapter stay downstream patches (`rocjitsu/patches/`) |
| D7 | Issue log | `~/Downloads/lean-rj-isa-issue-log.md` on the Mac, same table format as the lean-rj-arith log |

Workflow (carried over from lean-rj-arith): land on main and push, no PRs; units work in nod
worktrees on local branches, are merged into main by the integrator, and only main is pushed.

## End state (user direction, 2026-12-08)

The practical combination the project must deliver:

1. **Broad, fast coverage from rocjitsu-driven differential runs.** rocjitsu runs real workloads
   with `RJ_EXECUTION_BACKEND=lean` and `=shadow` (plan §2.8 Level B, Phase 5). Every eligible
   callback is served by Lean or compared against the native callback, with per-suite counts and
   fallbacks by reason. Zero semantic mismatches is the gate. This is the main evidence that the
   Lean model matches rocjitsu across whole kernels.
2. **Guarantees from Lean proofs for specific regions or loops** (plan §2.9 V3-V5, Phase 7).
   - A region or loop is taken from a kernel, by PC range or rj_isa_diff export, together with
     its contract.
   - It is proved about the Lean model, as a Hoare triple or a region equivalence/refinement.
   - Loops are in scope, not only straight-line regions:
     - V3 has a loop rule: an invariant plus a decreasing measure.
     - V4 relates two loops by a relational invariant over their iterations.
     - A loop guarantee holds for every trip count, not up to a fuel bound.
3. **The link between them.** A proof is about the Lean model; the differential runs tie the model
   to rocjitsu.
   - Each proved region lists the forms it executes (class, modifier path, mode).
   - The V6 trust report shows each form's O1 status and its shadow comparison and mismatch counts.
   - A proof is reported as applying to rocjitsu only when every form it uses has nonzero
     comparisons and zero mismatches.
   - Proofs that use `bv_decide` live in a separate proof library, outside the isalint core, and
     V6 reports `Lean.ofReduceBool` for them.

Each phase is judged by how far it moves one of these toward done.
