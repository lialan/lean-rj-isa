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
