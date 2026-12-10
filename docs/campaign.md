# Campaign: rocjitsu's suites in the native, shadow and lean backends

The campaign (plan §4 Phase 5) runs rocjitsu's own test suites with the Lean execution backend
(`docs/ffi.md`, Level B): each suite in `native`, `shadow` and `lean` mode
(`RJ_EXECUTION_BACKEND`) against a patched rocjitsu build, counts what the adapter did with every
callback, and checks the Phase 5 "done when" items. The results are
`inventory/isa/cdna4/campaign.json` (generated) and `reports/campaign.md` (its rendering).

| Piece | Where |
|---|---|
| build (patched rocjitsu, programs, Lean library, CTS) | `scripts/campaign_build.sh` |
| full campaign | `scripts/campaign_run.sh [SUITE...]` |
| suites: selection, commands, output checks | `tools/campaign/suites.py` |
| running units in a mode | `tools/campaign/runner.py`, `tools/campaign/campaign.py` |
| counts, "done when", report | `tools/campaign/report.py` |
| reproducers | `tools/campaign/triage.py` |
| approved fallbacks, triage classifications | `tools/campaign/approved.json`, `tools/campaign/triage.json` |
| adapter completeness | `tools/campaign/adapter_check.py` |
| rj_isa_diff fixture snapshot | `tools/campaign/isadiff_fixtures.{py,json}` |
| CI subset | `scripts/ci_campaign.sh` (run by `scripts/ci.sh`) |
| run outputs | `~/rjisa-builds/campaign-p5/<suite>/<mode>/<unit>/` on nod |

## Building

`scripts/campaign_build.sh` (nod; defaults in its header):

1. a rocm-systems worktree at the pin (`inventory/upstream.lock.json`) with `ffi/patches` and the
   region runner of `oracle/region` (`~/rjisa-rocm-p5-campaign`);
2. `ffi/build_rocjitsu.sh` into `~/rjisa-builds/ffi-p5-campaign` with `rocjitsu_tests`,
   `rj_execution_fuzz` and `rj_region_run`, then the rocjitsu CLI (`tools/rocjitsu/rocjitsu`), its
   hooks and memory keeper and the gfx950 HIP/HSA test programs;
3. `lake build RjIsaFfi:shared rjisa_bench`;
4. the gfx950 build of the rocjitsu test corpus's CTS (`corpus/cts` of
   `~/rj-arith-upstream/rocjitsu-test-corpus`, read-only; ROCm 7.2.3, `CMAKE_HIP_ARCHITECTURES=gfx950`)
   in `~/rjisa-builds/campaign-p5-cts`, with `campaign-source.json` (corpus commit, ROCm root).

The O3 recorder of the kernels suite is built by `campaign.py prepare kernels`
(`oracle/kernel/build.sh` against the patched build).

## Running

```
scripts/campaign_run.sh                 # simd kernels fuzz isadiff hip cts
scripts/campaign_run.sh fuzz isadiff    # some suites (the report keeps the others' last runs)
```

For each suite: `campaign.py prepare` (the unit list, `units.json`), `run --mode shadow`, `run
--mode native`, `run --mode lean`, `verdicts`; then `triage.py all`, `report.py build`, `render`,
`verify` and `gate` (exit status: 0 when every "done when" item holds). `RJISA_CAMPAIGN_JOBS`
(default 16) runs in parallel; the CLI suites (hip, cts) use half, since the rocjitsu CLI runs
several host threads per process. `campaign.py run --only UNIT` reruns single units and merges
them into the mode's `runs.json`.

Every run of a mode gets its own directory with the program's `log`, `result.json` (argv, exit,
seconds, time-out, environment) and, in shadow and lean mode, the adapter report
(`RJISA_FFI_REPORT`, `report.json`) and the shadow log (`RJISA_SHADOW_LOG`, the first 16
mismatch records). The runner removes inherited `RJ_EXECUTION_BACKEND`, `RJ_LEAN_*`, `RJISA_*`
and `RJ_FORCE_SCALAR` and sets them per mode; `RJ_LEAN_BACKEND_LIB` is the worktree's
`liblean_x2drj_x2disa_RjIsaFfi.so` and a missing library is fatal in the backend (the run fails).
Each run is time-boxed (`timeout` per suite); a time-out fails the run, except in the CTS suite,
whose time box is a declared outcome (below).

## CPU tier

Every run sets `RJ_FORCE_SCALAR=1`: `ArithmeticExecution::flags()` drops the host CPU bits and
`force_scalar()` holds (`arithmetic_policy.h:45-49`), the flags and gate of
`limit_cpu_level(RJ_CPU_BASELINE)` (`arithmetic_policy.cpp:68-71`). The adapter sends
`ComputeUnitCore::arithmetic_flags()` in every request, so Lean and native use the same flags. The
O3 recorder also limits the tier (`--cpu-limit baseline`), fuzz inputs get CPU selector 1
(`RJ_CPU_BASELINE`). The effective settings the harnesses report (fuzz `arithmetic_cpu`, O3
`cu_arithmetic_flags`) are aggregated in `campaign.json` (`cpu.effective`).

## Suites

The selection, issue counting rule and output check of each suite are the `selection`,
`counting` and `output_check` texts in `tools/campaign/suites.py`, repeated in
`reports/campaign.md`. In short:

| suite | units | gfx950 selection | issue attempts | output check |
|---|---|---|---|---|
| simd | every gtest case of `$RJ/tests/simd_correctness` in `rocjitsu_tests` | the shadow run makes a cdna4 callback | not counted (direct `execute_instruction` calls) | the case passes |
| kernels | every recorded O3 fixture (`docs/o3.md`) | all are gfx950 | recorder trace (`onAmdgpuBeforeExecuteInstruction`), traced fixtures | expected outcome; lean/shadow recording equal to native; native equal to the committed recording |
| fuzz | `rj_execution_fuzz --emit-seeds --target gfx950`, 128 inputs per base seed, base seeds 0, 1000, ..., 63000 | all | the harness's `executed` | summary equal to native |
| isadiff | rj_isa_diff's 81 gfx950 fixtures under 2 entry states, as regions (`rj_region_run`) | all | the region executor's `executed` | outcome and machine state equal to native |
| hip | ctest entries running a gtest through the rocjitsu CLI with a gfx950 configuration | the shadow run makes a cdna4 callback | rocjitsu statistics (`execution.wave_instructions.*`) | the program passes |
| cts | every gtest case of the corpus's gfx950 CTS build, through the rocjitsu CLI | the shadow run makes a cdna4 callback | rocjitsu statistics | the program passes |

Fuzz sampling: the harness has no checked-in corpus; it generates 128 inputs per base seed (one
generated kernel, arbitrary and encoding-assembled streams of 8 to 1024 bytes). The campaign
takes the base seeds `range(0, 64000, 1000)` (`RJISA_CAMPAIGN_FUZZ_BASES` overrides them), which
is deterministic and reproducible from the seed list alone.

rj_isa_diff: its runner executes regions on a standalone compute unit built from the fork tree
(`~/workspace/rj-incremental-isa-diff-20261115`), which has no execution backend selection and
is not the patched e74d2436 tree. Running it through the backend would take the fork rebased on
the pin with `ffi/patches` applied and its runner wired to `RJ_EXECUTION_BACKEND`. The campaign
instead runs its fixture corpus (`tests/isa_diff/fixtures/fixtures.inc`, snapshotted in
`tools/campaign/isadiff_fixtures.json`; `scripts/ci_campaign.sh` checks the snapshot against the
worktree when it exists) through the RegionExecutor port of `oracle/region`, linked against the
patched build. The region executor runs `s_endpgm` and `s_barrier` itself
(`region_executor.cpp:1319-1333`), so they are issue attempts without a callback.

HIP corpus: rocjitsu's tests ship gfx950 code objects beyond `tests/kernels` only in the HIP/HSA
programs the rocjitsu CLI runs (hip suite: vector add, cvt narrow, BFE, hw id, shader RTC,
instruction failure, memcpy, the HSA DBI nop probes and the CDNA4-to-CDNA3 DBT guest
dispatches). The external rocjitsu test corpus (`rocjitsu-test-corpus`, `corpus/cts`) adds the
fpsan programs, built for gfx950 here. Programs that do not build on the host are listed with
their reason (units.json `excluded`); the KFD/DRM interposer tests and hsa_init_test do not, and
neither does `fpsan_wave_test`. CTS time box: 600 s per case and mode; a case over it is listed
as time-boxed (not completed, no counts) and is not a failure; native mode also runs the cases
time-boxed in shadow mode, lean mode does not.

The CLI suites run each test through ctest's command with a copy of its configuration that adds
rocjitsu's `statistics` (component scope, `execution.*`, JSONL under the run directory). A run
fails when more than one process made callbacks (the report keeps the last writer's counts) or
the report differs from the calling process's stderr totals.

## Counting rules

Per suite and mode (shadow, lean), over the runs' adapter reports:

- **eligible callbacks**: every adapter callback (`calls`), i.e. every instruction rocjitsu sent
  to its cdna4 execution callback;
- each callback falls in exactly one class: **served** (Lean's reply applied in lean mode, compared
  in shadow mode) or a fallback by reason, **guard** (the native callback's own guards: an active
  operand delegate, a memory destination outside the allocation), **not covered**, **model gap**
  (Lean declined; at wire version 4 the report also counts the model gaps that are **batch
  misses**, reads of a register outside the request's batch, as a part of them, not a separate
  class), or in lean mode **effect unsupported** (a served reply whose effect the adapter
  cannot apply). `report.py verify` checks the partition per run and per class, and in shadow mode
  served = compared;
- **Lean results** = callbacks minus guards (Lean is called for every other callback);
- **comparisons**, **mismatches**: shadow `shadow_compared`, `shadow_mismatched`;
- **issue attempts**: where the harness counts them (table above), summed over the runs that made
  callbacks; **pre-callback exits** = issue attempts minus callbacks over those runs. Known
  reasons are split out (region executor `s_endpgm`/`s_barrier`); the rest is reported as one
  remainder (`execute_instruction_locked` early returns and other issue-loop exits);
- **served / eligible** = served / calls; **served / dynamic** = served / issue attempts over the
  counted runs.

Native runs report their issue attempts only (no adapter).

Static coverage beside the dynamic counts: per class of `isa_status.json`, whether it executed
and was compared in shadow mode, and per class/modifier path (`execute_impl`, `modifier:dpp`,
`modifier:sdwa`) whether a compared call took it (`served_dpp`, `served_sdwa`, the rest
`execute_impl`), by path and by family.

## "Done when"

`report.py` computes each item from the counts (`campaign.json` `done_when`; `verify` checks that
it follows):

- **shadow, zero semantic mismatch**: compared > 0, every class row partitions, and every
  mismatched call is non-semantic: a run's mismatching calls of a class count as non-semantic only
  when every one was logged and each logged record matches a triage entry with
  `"semantic": false` (an input the two sides sample separately; the clock reads have their own
  allowance, below); they stay listed with their classification;
- **shadow, supported subset**: no unapproved fallback in shadow mode and every executed class
  compared at least once, except a class whose every shadow call is an approved fallback (it is
  outside the supported subset and listed as `executed_only_on_approved_fallback`);
- **lean passes**: every lean run passes its output check and no unapproved fallback occurs in
  lean mode;
- **Lean serves ≥ 99%** of the eligible callbacks in lean mode and in shadow mode, every unserved
  path listed by form, mode and reason;
- **runs clean**: no failing run in any mode (missing library, disabled or skipped gfx950 fixture,
  time-out outside the CTS time box, failed output check). A gtest case that skips itself in
  shadow mode without a cdna4 callback (the program's own "not a gfx950 op" or host-only skips) is
  not a gfx950 case: it is listed with its skip location and not run in the other modes; a case
  that skips after a callback fails.

An unserved path is a class, suite, mode, reason and detail: model gaps and unsupported effects
split by the adapter's per-class detail histogram (`fallback_details`, docs/ffi.md "Reports"; the
calls beyond its 16 details per class form one path without a detail). A path is approved when an
entry of `tools/campaign/approved.json` names its class (`class`, or a `classes` list; `*` is
any), its reason, and its detail (`detail`: a substring; `detail_regex`: a match of the whole
detail), and, with `"batch_miss": true`, every call of the path is a batch miss; `why` gives the
reason it is out of scope. The approvals: wave32 requests (gfx950 waves are wave64; one upstream
test dispatches a 32-lane cdna4 wave), lean-rj-arith's declared gap G3 (`Loose` transcendentals
evaluated with the host's libm, which the fuzz harness selects), and three rocjitsu bugs the fuzz
harness reaches, each limited to its classes, batch misses and the cells of its selector or field
(issue log U94: scalar selectors 104/105; U95: AccVGPR source fields below 256; U96: MFMA source
fields below 256).

Shadow mode compares every result exactly, except the clock allowance: an `s_memtime` or
`s_memrealtime` result is accepted when native's value is greater than the clock sample the
request carries (native samples its clock again; docs/ffi.md "Allowances"). Those calls count as
compared and as `shadow_clock_allowed`, reported per suite beside the comparisons.

## Triage

`triage.py all` (part of `campaign_run.sh`) writes a reproducer for every unserved path (per
suite and class, the listed shadow unit with the fewest calls of the class, preferring one within
the capture limit of 20,000 requests per class) and every mismatching class: the unit rerun in shadow mode
with request capture (`RJISA_FFI_CAPTURE`), the records of the class (encoding words, literal,
request bytes: the registers, lanes and memory replies the instruction reads), each replayed alone
through Lean (`rjisa_bench replay`) for Lean's status, the shadow-log records of the class (native
vs Lean per location) and the adapter report's row. `report.py build` attaches them
(`OUT/triage/<suite>/<class>/<unit>/repro.json`). Lean's status per record comes from replaying
chunks of the class's captured requests and bisecting the chunks with a non-served status; the
reproducer keeps up to 4 records Lean does not serve and the first served one. Classifications
(Lean model bug, rocjitsu bug upstream, harness bug) are `tools/campaign/triage.json` entries
(classes, a substring of `reason: detail` or of the mismatch kinds, the classification and
path:line evidence); an unserved path with neither a triage entry nor an approval is
`unclassified`. A triaged path stays unapproved: it counts against the "done when" items until it
is fixed.

## Adapter completeness

`adapter_check.py` (stored in `campaign.json` `adapter`) checks the generated adapter table
(`ffi/rocjitsu/cdna4_adapter_table.inc`) against the form inventory and ExecSpec: one row per
class, ids in class order with the inventory's class, mnemonic and encoding; every ExecSpec class
body and DPP/SDWA modifier body on a row; every memory class a row (the memory-request handoff
runs for whatever class Lean answers with a memory effect). Every adapter report of the campaign
names 1,510 classes, all covered by Lean. It lists the adapter inputs still maintained by hand
rather than generated from ExecSpec (p6-wire4's files, reported, not changed here).

## Missing counters

The adapter counts callbacks only. The counters still missing (`campaign.json`
`missing_counters`, with where they would go): issue attempts for every suite (simd_correctness
calls `execute_instruction` directly), pre-callback exits by reason, and the effective arithmetic
flags per callback.

## CI

`scripts/ci_campaign.sh` (minutes): `report.py verify` and `render --check` on the committed
files, the rj_isa_diff snapshot check, and, when the campaign build exists, a subset in a scratch
directory in the three modes (8 gfx950 simd_correctness cases including an approved wave32
fallback, fuzz base seed 0, every rj_isa_diff fixture, 2 HIP tests). Every run must pass, shadow
mode must compare without a mismatch, and every unserved path must be one `campaign.json` lists
with the same classification (`report.py ci`). Without the build the subset is skipped with a
notice; `RJISA_CAMPAIGN_CI=require` makes that a failure.
