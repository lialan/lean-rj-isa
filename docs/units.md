# Phase 2 family units: common rules

### Project goal
The project's end state is in `docs/decisions.md`, under "End state". In short:
- **Broad coverage:** rocjitsu-driven differential runs. The Lean backend plus shadow mode run inside rocjitsu over real workloads.
- **Guarantees:** Lean proofs for specific regions and loops.

Your family makes its classes executable by Lean in both places: the O1 per-instruction oracle, and the FFI backend inside rocjitsu. It also proves the plan's V1 structure lemmas for them.

### What to read first
- `docs/plan.md`:
  - §1.2-§1.4;
  - §2.1;
  - §2.3-§2.6;
  - §2.8 "One execution model";
  - §2.9 V1;
  - §3 (O1 and the NaN policy);
  - §4 Phase 2, including "Done when".
- `docs/decisions.md`.
- **`docs/pilot.md`, which is the template to copy.** The four pilot forms (classes 127, 265, 551, 805) show the whole pattern:
  - body;
  - glue;
  - `Form`;
  - O1 budget;
  - FFI handler;
  - lemmas.
  Their files are `RjIsa/Exec/{Types,Mirror,Cdna4}.lean`, `RjIsa/Exec/Hand/Cdna4/Pilot.lean`, `RjIsa/Glue/Vector.lean`, `RjIsa/Step.lean` and `RjIsa/Verify/ExecPilot.lean`.
- `docs/operands.md`.
- `docs/ffi.md`.
- The inventory:
  - `inventory/isa/cdna4/forms.jsonl` gives class ids, operands and body lines;
  - `inventory/isa/cdna4/execspec.jsonl` gives per-body shape, arith entries per mode, reads and writes;
  - `reports/isa/cdna4_shapes.md`;
  - `reports/isa/cdna4_arith_routes.md`.
- The issue list: `docs/plan.md` references it. The integrator keeps it on the Mac; relevant rows are quoted in your brief.

### Where to work
- All work happens on `ssh nod@10.0.0.177` (user `nod`). Never build or run project code on localhost. Localhost is only for ssh/scp and scratch files under `$CLAUDE_JOB_DIR/tmp/<unit>/`.
- The repo is `~/lean-rj-isa` on nod. Do NOT commit to main and do NOT push.
- Create your worktree and seed Lake:
  ```
  git -C ~/lean-rj-isa worktree add ~/lean-rj-isa-wt/<unit> -b <unit> main
  cd ~/lean-rj-isa-wt/<unit>
  mkdir -p .lake/packages
  cp -a ~/lean-rj-isa/.lake/packages/lean-rj-arith .lake/packages/
  cp -a ~/lean-rj-isa/.lake/build .lake/
  ```
  Never run `lake update`.
- Commit often, with concise messages and no AI attribution trailers.
- Environment:
  ```
  export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
  export RJ=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu
  export RJB=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436
  ```
  `$RJ` and `$RJB` are read-only.
- Use your own recorder build dir: `ISAREC_BUILD=$HOME/rjisa-builds/isarec-<unit>`. For cdna5, `ISAREC_CDNA5_BUILD` / `ISAREC_MEM_CDNA5_BUILD` are required by `oracle/isarec/build_{,mem_}cdna5.sh`, `scripts/isarec_{,mem_}cdna5_full.sh` and `tools/o1_cdna5/o1.py --record`, and must be private (`~/rjisa-builds/<unit>-*`): the shared `~/rjisa-builds/isarec-cdna5` / `isarec-mem-cdna5` are refused unless `ISAREC_ALLOW_SHARED=1` (the integrator only). Pass `o1.py` absolute `--records` / `--mem-records` paths.

### Where your code goes
Each family owns one registry file. The FFI handlers and the O1 executor pick it up automatically through `RjIsa.Exec.Table`, so do not edit `RjIsaFfi/**`.
- **Registration:** only in `RjIsa/Exec/Families/<Family>.lean`. Set `table : Nat → Option Cdna4.Form` and `classes : List Nat`. `RjIsa.Exec.Table`'s guards check that the class lists are disjoint and match the tables.
- **Bodies:** `RjIsa/Exec/Hand/Cdna4/<Family>/*.lean` for hand-written ports, which need `Upstream:` provenance docstrings (isalint enforces this under `RjIsa.Exec.Hand` and `RjIsa.Glue`; the auxiliaries Lean generates for an inductive type or structure, such as `noConfusionType`, `ctorIdx`, projections and `deriving` instances, are exempt (P154, `RjIsaLint/Provenance.lean`), so record types and inductives may live there, while every hand-written definition still needs its line). Generated forms go in `RjIsa/Exec/Gen/Cdna4/<Family>*.lean`.
- **Glue:** new modules `RjIsa/Glue/<Family>*.lean`. Extend `RjIsa/Glue/Vector.lean` and other shared modules only compatibly. Keep the pilot's definitions and lemmas working.
- **Generated forms:** the plan requires "no hand edits". Classes whose bodies are a mechanical ExecSpec shape should be emitted by a generator (`tools/exec_gen/<family>.py`) from `execspec.jsonl`/`forms.jsonl`, with a regenerate-and-compare check in your CI script. Hand bodies are only for ExecSpec `hand` records or shapes too irregular to generate. Say which is which.
- **O1 budgets:** only in `tools/isarec/budgets/<family>.json` (class id → budget kinds the recorder knows; see the `pilot` budget and `oracle/isarec/src/gen.cpp`).
  - A new budget kind needs recorder changes in `oracle/isarec/src/gen.cpp`. Keep them minimal and in new functions, because other units edit the recorder too (p3-isarec-mem is extending it for memory).
  - After changing budgets or the recorder, regenerate in order and commit:
    ```
    python3 -I tools/isarec/gen.py run --jobs 32
    python3 -I tools/isarec/gen.py fixtures
    python3 -I tools/pilot/refresh_preserved.py
    ```
- **Pilot classes:** do not re-implement 127, 265, 551 or 805. They stay in `RjIsa/Exec/Cdna4.lean`, which takes precedence.
- **Off-limits:** `RjIsaFfi/**`, `ffi/**` (the wire-v2 unit owns them), `scripts/ci.sh` and other units' family files. Add `scripts/ci_<family>.sh` and keep it fast; `ci.sh` runs every executable `scripts/ci_*.sh`.

### Acceptance for every family
These come from plan §4 Phase 2 "Done when".
- **O1:** every corpus record of your classes passes, or is a separately identified model gap with a reason and a reproducer. Passing means exact in modes 2 and 3, and within the `MirrorOut` allowed set in modes 0, 1 and 7 (`RjIsa.Exec.Allow`; plan §2.5). Native rejections must match too: `execError`, mode-3 `unsupportedOperandValue`, EXEC = 0 paths. Zero mismatches.
  - Use `isatest_o1`, with `--subset` for shard subsets, and generalise or reuse `tools/pilot/check_o1_pilot.py` for per-class and per-mode counts.
  - Report counts per class and mode, with the callback and issue boundaries separately.
  - Run the full corpus for your classes, not just the fixtures.
- **V1 lemmas,** per glue shape and instantiated for every form by `rfl`/`simp`:
  - writes ⊆ the ExecSpec write set;
  - lanes outside the write mask unchanged;
  - SCC, VCC and EXEC unchanged unless declared;
  - slice factoring, by instantiating `exec_eq_slice` as `RjIsa/Verify/ExecPilot.lean` does.
- **Lean rules (isalint):**
  - no `sorry`;
  - axioms only `propext`, `Classical.choice` and `Quot.sound`; no `bv_decide` or `native_decide`;
  - no `Float`, `extern`, `partial` or `unsafe`;
  - after adding citations, run `python3 -I tools/check_lean_citations.py "$RJ" --update` and commit the manifest.
- **Inside rocjitsu:** `RJISA_FFI_SKIP_BUILD=1 scripts/run_ffi_rocjitsu.sh` must still pass, with zero shadow mismatches on the baseline and pilot fixtures. Report the served counts of your classes. Wire v1 cannot apply PC, events, memory requests or pending ALU causes; such results are model gaps (fallback) until wire v2 lands.
- **Status:** the per-class status (pass or decided gap) is visible in a report, extending `tools/isa_status.py` or writing a family section of `reports/isa/status.md` through that tool.
- `lake build`, `lake exe isalint` and `scripts/ci.sh` pass in your worktree after merging local main.
- **Merge main often.** If main's O1 manifest or fixtures conflict with yours, take either side and regenerate with the three commands above.

### Tool hygiene
- No heredocs inside a quoted ssh command. Write files locally and scp them.
- If the local Write/Edit tool refuses, use Bash.
- Use `python3 -I` on nod.
- Wait on long remote jobs with done-marker files, never `pgrep -f`.
- Keep `scripts/*.sh` at mode 100755.

### Reporting
- Do not write any issue log. List bugs or potential issues (rocjitsu or project) in your final report, with evidence as path:line.
- Validate the final code only.

### Final report (your last message)
- branch and head commit;
- files;
- generated vs hand classes;
- per-class/mode O1 counts (summarised by shape if large);
- gaps with reasons;
- lemmas;
- rocjitsu run counts;
- deferred items;
- open questions;
- issues found.
