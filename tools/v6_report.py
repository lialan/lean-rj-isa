#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""V6 status of the V5 case studies (docs/v5.md): does each theorem (the PR equivalences and the
loop spec) apply to rocjitsu?

  v6_report.py [--arch cdna4|cdna5] [--root DIR] [--out FILE] [--o2-results FILE] [--check]
  v6_report.py [--arch cdna4|cdna5] --refresh-snapshot [--runs-root DIR]... [--kernels-root DIR]
  v6_report.py --arch cdna5 --check-kernels DIR
  v6_report.py --arch cdna5 --refresh-auto [--kernels-root DIR]

Every input of the report and of --check is in the tree; nothing outside it is read:

* O1: the per-path status of tools/isa_status.py (`build`): evidence rows of another pin do not
  count, an O1 row naming another corpus identity than the current o1_manifest.json (memory
  classes: o1_mem_manifest.json) is stale, and a path is passing only when it has rows, none
  stale, and every row that is not a decided gap passes. A memory class uses its
  o1_mem_verdicts.json callback and issue verdicts.
* shadow comparisons: the snapshot `SNAPSHOT` of the per-class counters of the production shadow
  reports (`PRODUCTION`, the runs of scripts/run_ffi_rocjitsu.sh on the production library,
  including the events and DPP/SDWA kernels of tools/ffi/ffi_kernels.py). The counters are per
  class (report schema v4): a DPP path counts the class's `served_dpp` calls (served calls with
  a DPP word, each compared in shadow mode), `execute_impl` the compared calls without a DPP or
  SDWA word; mismatches are the class's (not attributable to a path). `--refresh-snapshot`
  rewrites the snapshot from `RUNS_ROOT/runs/` of each `--runs-root` (default only the shared
  run root of scripts/run_ffi_rocjitsu.sh, ~/rjisa-builds/ffi-runs; other units' run roots are
  never read unless named), listing each report it read with its sha256; it fails when a named
  root has no production shadow report. Run it after the FFI suites are rerun, then regenerate
  the report.
* O2: the committed region fixtures (oracle/region/fixtures), replayed on the wave machine by
  isatest_o2 (built in the tree; `--o2-results` takes the results of a replay already run). The
  manifest must match the shards and the tree (inputs, generator, recorder sources; the
  rocjitsu build id is checked by scripts/ci_o2.sh) and the results its results identity; a
  record counts when it passes.
* axioms: `#print axioms` of every theorem (`lake env lean`).

Rule. An issue-level theorem (`level` "issue", over `Step.issue`) applies to rocjitsu when every
form (class id and execution path) its regions use is O1-passing and shadow-compared with zero
mismatches. A machine-level theorem (`level` "machine", over the wave machine of RjIsa.Machine)
applies when, in addition, every machine path it uses (`MPATHS`) is covered by a passing O2
fixture record. Otherwise the theorem is Lean-only and the report names the missing pieces.

Writes reports/v6.md (or --out). --check recomputes everything and fails (exit 1) when a
theorem's file lacks the theorem or one of its class ids, a form has no O1 evidence, a theorem
depends on an axiom other than propext, Classical.choice and Quot.sound, the snapshot or the O2
fixtures are unusable, or the committed report's verdicts or axioms differ from the recomputed
ones. Counts may drift without failing the check; verdicts and axioms may not.

--arch cdna5 (default cdna4, everything above, unchanged) reports the gfx1250 theorems
(`THEOREMS5`) to reports/v6_cdna5.md by the same rule, with the gfx1250 inputs:

* O1: the cdna5 status (`build("cdna5")`); names from inventory/isa/cdna5/forms.jsonl.
* shadow comparisons: the sum of two committed snapshots. `SNAPSHOT5` holds p8-ffi5's campaign
  (`PRODUCTION5`: the suites of tools/ffi/campaign5.py, docs/campaign5.md, summed by
  `campaign5.py v6`). `KSNAPSHOT5` holds the shadow kernels `KERNELS5`
  (oracle/v6/cdna5/<name>.hip, run by scripts/v6_kernels5.sh on the same patched rocjitsu and
  production library). `--arch cdna5 --refresh-snapshot [--runs-root CAMPAIGN] [--kernels-root
  DIR]` rewrites both: `SNAPSHOT5` by `campaign5.py v6` over the campaign run root (default
  ~/rjisa-builds/p8-ffi5-campaign), `KSNAPSHOT5` from DIR/<name>/shadow/report.json (default
  ~/rjisa-builds/v6-kernels5). `--check-kernels DIR` fails unless the shadow reports under DIR
  (a rerun of scripts/v6_kernels5.sh) have the per-class counters of `KSNAPSHOT5`.
* O2: the gfx1250 region fixtures (inventory/isa/cdna5/o2_fixtures, checked by `gen.py --arch
  cdna5 check --fixtures`) replayed on the gfx1250 machine `Isa.cdna5` by `isatest_o2 --arch
  cdna5` (results checked by `gen.py --arch cdna5 check-results`: no failing record). The
  results count the outcomes per region, not per record, so a record counts when every record
  of its region passes (no pending record, no decided gap); the machine paths are those of
  `MPATHS` read from its `executed` trace with the cdna5 forms (`o2_coverage`).

The generated gfx1250 proofs (tools/isadiff/auto5.py, docs/auto.md) are registered from the
tree, not by editing `THEOREMS5`: every entry of `AUTO5_MANIFEST` that `AUTO5_STATUS` lists as
PROVED adds its `equiv` (issue) and `machine` theorems, with the forms the status file records
(the class of every instruction of the two sides; `two-dword` when one is two words). Their shadow
counters add the generated kernels' snapshot `AUTO5_SNAPSHOT` (oracle/v6/cdna5/auto/<Module>.hip
of tools/isadiff/auto5_v6.py, run by scripts/v6_kernels5.sh into DIR/auto/<Module>/;
`--refresh-auto` rewrites the snapshot from them, `--check-kernels` checks them too), and a
generated theorem applies only when its own kernel shadow-compared each of its forms. The snapshot
records each kernel source's sha256; a kernel changed since the snapshot is a problem. The
hand-written theorems' rows do not read `AUTO5_SNAPSHOT`.
"""

import argparse
import collections
import gzip
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile

E = "execute_impl"
DPP = "modifier:dpp"
SDWA = "modifier:sdwa"
SNAPSHOT = "inventory/isa/cdna4/v6_shadow.json"
CORE_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]

# The production shadow runs of scripts/run_ffi_rocjitsu.sh (production library, no
# RJISA_STUB_INJECT); the other shadow reports seed differences on the test library.
PRODUCTION = ["shadow-pilot", "config-shadow", "pilot-shadow", "loose-shadow", "mem_pair/shadow",
              "kernels/ffi_events-shadow", "kernels/ffi_modifiers-shadow"]

# Machine paths: what a machine-level theorem's run does on the wave machine beyond issuing its
# instructions, and what an O2 record must show (`executed`: [step, pc, mnemonic]) to cover it.
MPATHS = collections.OrderedDict([
    ("fetch", "instruction fetch through the I-cache from an executable code page "
              "(a record with a fetch and an issued instruction)"),
    ("alu-issue", "issue of an ALU instruction with no memory request outstanding (an executed "
                  "instruction of an arithmetic class, forms.jsonl kind `rj_arith_*`)"),
    ("two-dword", "fetch and issue of an 8-byte instruction (an arithmetic instruction followed "
                  "by the one 8 bytes on)"),
    ("branch-taken", "a conditional SOPP branch taken (`s_cbranch_*` not followed by PC + 4)"),
    ("branch-not-taken", "a conditional SOPP branch not taken (`s_cbranch_*` followed by "
                         "PC + 4)"),
    ("release-running", "a wait-counter completion of the inputs on a step that starts with the "
                        "wave RUNNING and issues (a case release at step n, the step record "
                        "n - 1 RUNNING, an instruction executed at step n)"),
    ("global-load", "a GLOBAL load that completes in its issue step (`global_load_dword` "
                    "followed at the next step by PC + 8)"),
    ("global-store", "a GLOBAL store that completes in its issue step (`global_store_dword` "
                     "followed at the next step by PC + 8)"),
    ("waitcnt-satisfied", "an `s_waitcnt` whose counters are already satisfied (followed at the "
                          "next step by PC + 4)"),
])
LIFT = ("fetch", "alu-issue")
ARITH = ("rj_arith_direct", "rj_arith_helper")

V5 = "RjIsa/Logic/Examples/V5/"
MV5 = "RjIsa/Logic/Examples/Machine/V5.lean"

# gfx1250 (`--arch cdna5`): p8-ffi5's campaign snapshot and its production shadow runs (the
# campaign5.py suites, docs/campaign5.md "Suites"); the snapshot of the shadow kernels of
# scripts/v6_kernels5.sh; the O2 fixtures.
SNAPSHOT5 = "inventory/isa/cdna5/v6_shadow.json"
PRODUCTION5 = ["fuzz", "gtest", "semantics", "simd"]
KSNAPSHOT5 = "inventory/isa/cdna5/v6_shadow_kernels.json"
KERNELS5 = ["permlane16"]
FIXTURES5 = "inventory/isa/cdna5/o2_fixtures"
FORMS5 = "inventory/isa/cdna5/forms.jsonl"
C5 = "RjIsa/Logic/Examples/Cdna5/"
# The generated gfx1250 proofs (tools/isadiff/auto5.py), their status (with the forms) and the
# counters of their generated kernels (tools/isadiff/auto5_v6.py, scripts/v6_kernels5.sh).
AUTO5_MANIFEST = "oracle/isadiff/cdna5/auto/manifest.json"
AUTO5_STATUS = "oracle/isadiff/cdna5/auto/status.json"
AUTO5_SNAPSHOT = "oracle/v6/cdna5/auto/v6_shadow.json"
AUTO5 = "RjIsa/Logic/Export/Cdna5/Auto/"


def thm(path, name, pr, title, before, after, level="issue", doc=None, mpaths=(), loop=None):
    """A theorem: its file, name, PR (or None for a loop, named by `loop`), title, the forms of
    its two regions ((class id, path); a loop has one), its level, the file naming its classes
    and its machine paths."""
    return {"path": path, "thm": name, "pr": pr, "title": title, "before": before,
            "after": after, "level": level, "doc": doc or path, "mpaths": list(mpaths),
            "loop": loop}


def subject(t):
    """`#PR`, or the O2 region of a loop (a generated proof of no PR: its corpus pair)."""
    if t.get("auto") and not t["pr"]:
        return f"corpus `{t['auto']}`"
    return f"#{t['pr']}" if t["pr"] else f"loop `{t['loop']}`"


ISSUE = [
    ("Pr243196", "equiv", 243196,
     "`or_sext_bool_uniform_cond`: `OR` of a sign-extended SGPR boolean to `SELECT`",
     [(60, E), (137, E), (570, E)], [(61, E), (138, E), (550, E)], (), "equiv243196"),
    ("Pr230701", "equiv", 230701,
     "`and_anyext_bool_uniform_cond`: `AND` of an any-extended SGPR boolean to `SELECT`",
     [(60, E), (137, E), (566, E), (569, E)], [(60, E), (566, E), (138, E), (550, E)], (),
     "equiv230701"),
    ("Pr243098", "equiv126", 243098, "`test_126`: `(a ^ b) | (a ^ c)` as one `V_BITOP3`",
     [(571, E), (570, E)], [(924, E)], ("two-dword",), "equiv243098_126"),
    ("Pr243098", "equiv12", 243098, "`test_12`: `~a & b` as `V_BFI` instead of `V_BITOP3`",
     [(924, E)], [(864, E)], ("two-dword",), "equiv243098_12"),
    ("Pr241946", "equiv", 241946, "`s_select_inc_icmp`: a conditional increment as `S_ADDC_U32`",
     [(129, E), (63, E), (137, E), (265, E)], [(63, E), (131, E), (265, E)], (), "equiv241946"),
    ("Pr248230", "equiv", 248230,
     "`update_dpp_row_mask_zero`: `update.dpp` with a zero row mask is `old`",
     [(265, DPP)], [], ("two-dword",), "equiv248230"),
    ("Pr230701Div", "equiv", 230701,
     "`and_anyext_bool` (divergent): VOPC compare, `s_nop`, VOP3 `V_CNDMASK` to VOP2",
     [(496, E), (566, E), (74, E), (804, E), (569, E)], [(566, E), (496, E), (74, E), (550, E)],
     ("two-dword",), "equiv230701Div"),
    ("Pr243196Div", "equiv", 243196,
     "`or_sext_bool` (divergent): VOPC compare, `s_nop`, VOP3 `V_CNDMASK` to VOP2",
     [(496, E), (74, E), (804, E), (570, E)], [(499, E), (74, E), (550, E)], ("two-dword",),
     "equiv243196Div"),
    ("Pr237629", "equiv", 237629,
     "64-bit shuffle: two `v_mov_b32` as one `v_pk_mov_b32 op_sel:[1,0]`",
     [(265, E)], [(647, E)], ("two-dword",), "equiv237629"),
]

# Machine-level theorems for inputs that complete wait counters (`MachineLift.Equiv.liftRel`).
REL = [
    ("Pr243196", 243196, "`or_sext_bool_uniform_cond`: `OR` of a sign-extended SGPR boolean to "
     "`SELECT`, any inputs (wait-counter completions)", [(60, E), (137, E), (570, E)],
     [(61, E), (138, E), (550, E)], (), "equiv243196Rel"),
    ("Pr230701", 230701, "`and_anyext_bool_uniform_cond`: `AND` of an any-extended SGPR boolean "
     "to `SELECT`, any inputs (wait-counter completions)", [(60, E), (137, E), (566, E), (569, E)],
     [(60, E), (566, E), (138, E), (550, E)], (), "equiv230701Rel"),
    ("Pr241946", 241946, "`s_select_inc_icmp`: a conditional increment as `S_ADDC_U32`, any "
     "inputs (wait-counter completions)", [(129, E), (63, E), (137, E), (265, E)],
     [(63, E), (131, E), (265, E)], (), "equiv241946Rel"),
    ("Pr243098", 243098, "`test_126`: `(a ^ b) | (a ^ c)` as one `V_BITOP3`, any inputs "
     "(wait-counter completions)", [(571, E), (570, E)], [(924, E)], ("two-dword",),
     "equiv243098_126Rel"),
    ("Pr243098", 243098, "`test_12`: `~a & b` as `V_BFI` instead of `V_BITOP3`, any inputs "
     "(wait-counter completions)", [(924, E)], [(864, E)], ("two-dword",), "equiv243098_12Rel"),
    ("Pr248230", 248230, "`update_dpp_row_mask_zero`: `update.dpp` with a zero row mask is "
     "`old`, any inputs (wait-counter completions)", [(265, DPP)], [], ("two-dword",),
     "equiv248230Rel"),
    ("Pr230701Div", 230701, "`and_anyext_bool` (divergent): VOPC compare, `s_nop`, VOP3 "
     "`V_CNDMASK` to VOP2, any inputs (wait-counter completions)",
     [(496, E), (566, E), (74, E), (804, E), (569, E)], [(566, E), (496, E), (74, E), (550, E)],
     ("two-dword",), "equiv230701DivRel"),
    ("Pr243196Div", 243196, "`or_sext_bool` (divergent): VOPC compare, `s_nop`, VOP3 "
     "`V_CNDMASK` to VOP2, any inputs (wait-counter completions)",
     [(496, E), (74, E), (804, E), (570, E)], [(499, E), (74, E), (550, E)], ("two-dword",),
     "equiv243196DivRel"),
    ("Pr237629", 237629, "64-bit shuffle: two `v_mov_b32` as one `v_pk_mov_b32 op_sel:[1,0]`, "
     "any inputs (wait-counter completions)", [(265, E)], [(647, E)], ("two-dword",),
     "equiv237629Rel"),
]

# The O2 region `loop_count`: s_mov_b32, v_add_u32_e32, s_add_u32, s_sub_u32, s_cmp_lg_u32,
# s_cbranch_scc1.
LOOP = [(0, E), (602, E), (127, E), (128, E), (61, E), (79, E)]
LOOP_TITLE = "`loop_count`: total correctness of a counted loop (`s3 = s2 * s4`, `v1 += s4 * v2`)"

# The O2 region `kernel_saxpy` (its loop, sixteen words): v_lshlrev_b32_e32, s_mov_b32,
# global_load_dword, s_waitcnt, v_mad_u32_u24, global_store_dword, v_add_u32_e32 (literal),
# s_add_u32, s_cmp_lt_u32, s_cbranch_scc1.
SAXPY = [(568, E), (0, E), (1448, E), (86, E), (857, E), (1456, E), (602, E), (127, E), (64, E),
         (79, E)]
SAXPY_TITLE = ("`kernel_saxpy`: total correctness on the wave machine, `y[j, l] := (x[j, l] & "
               "0xffffff) * (a & 0xffffff) + y[j, l]` on EXEC for `max 1 s5` slots, every other "
               "byte kept")

THEOREMS = (
    [thm(V5 + m + ".lean", f"RjIsa.Logic.Examples.V5.{m}.{n}", pr, title, b, a)
     for (m, n, pr, title, b, a, _, _) in ISSUE]
    + [thm(MV5, f"RjIsa.Logic.Examples.Machine.V5.{mn}", pr, title, b, a, "machine",
           V5 + m + ".lean", LIFT + extra)
       for (m, _, pr, title, b, a, extra, mn) in ISSUE]
    + [thm("RjIsa/Logic/Examples/Machine/V5Rel.lean", f"RjIsa.Logic.Examples.Machine.V5.{mn}",
           pr, title, b, a, "machine", V5 + m + ".lean", LIFT + extra + ("release-running",))
       for (m, pr, title, b, a, extra, mn) in REL]
    + [thm(V5 + "LoopCount.lean", "RjIsa.Logic.Examples.V5.LoopCount.loop_spec", None,
           LOOP_TITLE, LOOP, [], loop="loop_count"),
       thm("RjIsa/Logic/Examples/Machine/LoopCount.lean",
           "RjIsa.Logic.Examples.Machine.LoopCount.loop_machine", None,
           LOOP_TITLE + ", memory system kept", LOOP, [], "machine", V5 + "LoopCount.lean",
           LIFT + ("branch-taken", "branch-not-taken"), loop="loop_count"),
       thm("RjIsa/Logic/Examples/Machine/Saxpy.lean",
           "RjIsa.Logic.Examples.Machine.Saxpy.saxpy_machine", None, SAXPY_TITLE, SAXPY, [],
           "machine", V5 + "SaxpyInsts.lean",
           LIFT + ("two-dword", "branch-taken", "branch-not-taken", "global-load",
                   "global-store", "waitcnt-satisfied"), loop="kernel_saxpy")]
)


# PR #247220 on gfx1250: v_mov_b32_e32, s_delay_alu, v_permlane16_b32 (v_permlanex16_b32) to the
# v_mov_b32_e32 alone.
PR247220 = [(292, E), (143, E), (842, E), (843, E)]
PR247220_TITLE = ("`permlane16_uniform`/`permlanex16_uniform` (gfx1250): `V_PERMLANE16`/"
                  "`V_PERMLANEX16` of a uniform value to its source")

THEOREMS5 = [
    thm(C5 + "Pr247220.lean", "RjIsa.Logic.Examples.Cdna5.Pr247220.equiv", 247220,
        PR247220_TITLE, PR247220, [(292, E)]),
    thm(C5 + "Machine.lean", "RjIsa.Logic.Examples.Cdna5.Machine.equiv247220", 247220,
        PR247220_TITLE, PR247220, [(292, E)], "machine", C5 + "Pr247220.lean",
        LIFT + ("two-dword",)),
]


def load_tool(root, rel, name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(root, rel))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha256(data):
    return hashlib.sha256(data).hexdigest()


# ---- O1 ----

def load_o1(root, arch="cdna4"):
    """class id -> the class of tools/isa_status.py's build of `arch` (paths with their status
    and rows, stale rows marked; `memory` for a memory class)."""
    if arch == "cdna5":
        o1 = load_tool(root, "tools/o1_cdna5/o1.py", "o1_cdna5")
        if o1.check_evidence(o1.families(), quiet=True):
            raise SystemExit("invalid CDNA5 O1 evidence")
    st = load_tool(root, "tools/isa_status.py", "isa_status")
    with open(os.path.join(root, "inventory/upstream.lock.json")) as f:
        lock = json.load(f)
    doc = st.build(arch, lock, root)
    return {c["id"]: c for c in doc["classes"]}, doc["evidence_identity"]


def o1_status(classes, form):
    """(passing, text) of a form."""
    cls, path = form
    c = classes.get(cls)
    if c is None:
        return False, "not in forms.jsonl"
    if c["kind"] == "memory":
        m = c.get("memory", {})
        ok = m.get("callback") == "pass" and m.get("issue") == "pass"
        return ok, f"o1_mem_verdicts.json: callback {m.get('callback')}, issue {m.get('issue')}"
    prow = next((p for p in c["paths"] if p["path"] == path), None)
    rows = prow["evidence"] if prow else []
    if not rows:
        return False, "no O1 evidence"
    stale = sum(1 for e in rows if e.get("stale"))
    modes = sorted({e["mode"] for e in rows})
    recs = sum(e.get("records", 0) for e in rows)
    text = (f"{prow['status']} ({len(rows)} rows" + (f", {stale} stale" if stale else "")
            + f"; modes {','.join(map(str, modes))}; {recs} records)")
    return prow["status"] == "passing", text


# ---- shadow snapshot ----

def add_shadow_rows(path, report, classes):
    """Check each report before aggregation so invalid counts cannot cancel out."""
    if not isinstance(report.get("per_class"), list):
        sys.exit(f"{path}: missing shadow class counters")
    for row in report["per_class"]:
        cls = str(row["class_id"])
        comp, dpp, sdwa, mis = (row.get(k, 0) for k in
                                ("shadow_compared", "served_dpp", "served_sdwa", "shadow_mismatched"))
        if (any(type(n) is not int or n < 0 for n in (comp, dpp, sdwa, mis)) or
                dpp + sdwa > comp or mis > comp):
            sys.exit(f"{path}: class {cls}: invalid shadow counters")
        t = classes.setdefault(cls, {
            "reports": 0, "mismatched": 0, "compared": {E: 0, DPP: 0, SDWA: 0}})
        t["reports"] += 1
        t["mismatched"] += mis
        t["compared"][E] += comp - dpp - sdwa
        t["compared"][DPP] += dpp
        t["compared"][SDWA] += sdwa


def refresh_snapshot(root, runs_roots):
    classes, reports = {}, []
    for d in runs_roots:
        d = os.path.abspath(os.path.expanduser(d))
        found = 0
        for n in PRODUCTION:
            p = os.path.join(d, "runs", n + ".report.json")
            if not os.path.exists(p):
                continue
            with open(p, "rb") as f:
                raw = f.read()
            r = json.loads(raw)
            if "shadow" not in r.get("modes", []):
                continue
            found += 1
            reports.append({"path": os.path.relpath(p, os.path.dirname(d)), "sha256": sha256(raw),
                            "schema": r.get("schema")})
            add_shadow_rows(p, r, classes)
        if not found:
            sys.exit(f"v6_report: no production shadow report under {d}/runs; snapshot not "
                     "written")
    tilde = lambda d: os.path.abspath(os.path.expanduser(d)).replace(os.path.expanduser("~"), "~")
    head = {"schema": 1, "generated_by": "tools/v6_report.py --refresh-snapshot",
            "runs_roots": [tilde(d) for d in runs_roots],
            "production": PRODUCTION, "reports": reports}
    text = json.dumps(head, indent=1, sort_keys=True)
    rows = ",\n".join(f"  {json.dumps(k)}: {json.dumps(v, sort_keys=True)}"
                      for k, v in sorted(classes.items(), key=lambda kv: int(kv[0])))
    text = text[:-2] + ',\n "classes": {\n' + rows + "\n }\n}\n"
    json.loads(text)
    with open(os.path.join(root, SNAPSHOT), "w") as f:
        f.write(text)
    print(f"v6_report: wrote {SNAPSHOT}: {len(reports)} reports, {len(classes)} classes")


def check_shadow_counts(label, classes, reports):
    """Validate before adding snapshots so one negative count cannot cancel another."""
    if not isinstance(classes, dict) or not classes:
        sys.exit(f"{label}: no shadow classes")
    for cls, row in classes.items():
        compared = row.get("compared") if isinstance(row, dict) else None
        if not isinstance(compared, dict) or set(compared) != {E, DPP, SDWA} or any(
                type(n) is not int or n < 0 for n in compared.values()):
            sys.exit(f"{label}: class {cls}: invalid shadow comparisons")
        n, mis = row.get("reports"), row.get("mismatched")
        if (type(n) is not int or not 0 < n <= reports or
                type(mis) is not int or not 0 <= mis <= sum(compared.values())):
            sys.exit(f"{label}: class {cls}: invalid report or mismatch count")


def check_shadow_report(label, report, campaign=False):
    key = "sha256_of_report_sha256s" if campaign else "sha256"
    if (not isinstance(report, dict) or
            not re.fullmatch(r"lean-rj-isa/lean-backend-report/v[1-9][0-9]*", str(report.get("schema"))) or
            not re.fullmatch(r"[a-f0-9]{64}", str(report.get(key)))):
        sys.exit(f"{label}: invalid shadow report schema or digest")


def load_snapshot(root, snapshot=SNAPSHOT):
    p = os.path.join(root, snapshot)
    if not os.path.exists(p):
        return None, [f"{snapshot} missing (run --refresh-snapshot)"]
    with open(p) as f:
        snap = json.load(f)
    reports = snap.get("reports")
    arch = "cdna4" if snapshot == SNAPSHOT else "cdna5"
    if (snap.get("schema") != 1 or snap.get("arch", "cdna4") != arch or
            not isinstance(reports, list) or not reports):
        sys.exit(f"{snapshot}: invalid shadow snapshot or missing reports")
    for r in reports:
        check_shadow_report(snapshot, r, snapshot == SNAPSHOT5)
    if snapshot == SNAPSHOT5:
        if (sorted(str(r.get("suite")) for r in reports) != sorted(PRODUCTION5) or
                any(type(r.get("reports")) is not int or r["reports"] <= 0 for r in reports)):
            sys.exit(f"{snapshot}: invalid campaign suites or report counts")
        count = sum(r["reports"] for r in reports)
    else:
        paths = [r.get("path") for r in reports]
        if snapshot == SNAPSHOT:
            allowed = {"runs/" + name + ".report.json" for name in PRODUCTION}
            if (snap.get("production") != PRODUCTION or
                    any(not isinstance(path, str) or path.partition("/")[2] not in allowed
                        for path in paths) or len(set(paths)) != len(paths)):
                sys.exit(f"{snapshot}: invalid production shadow reports")
        elif paths != [f"{name}/shadow/report.json" for name in KERNELS5]:
            sys.exit(f"{snapshot}: invalid kernel reports")
        count = len(reports)
    check_shadow_counts(snapshot, snap.get("classes"), count)
    return snap, []


def shadow_of(snap, form):
    """(compared, mismatched, note) of a form."""
    cls, path = form
    t = (snap or {}).get("classes", {}).get(str(cls))
    if t is None:
        return 0, 0, "class in no production shadow report"
    note = f"{t['reports']} reports"
    comp = t["compared"].get(path)
    if comp is None:
        comp = 0
        note += f"; path {path} not attributable"
    elif path == DPP:
        note += "; DPP calls (served_dpp), mismatches of the class"
    elif path == SDWA:
        note += "; SDWA calls (served_sdwa), mismatches of the class"
    return comp, t["mismatched"], note


def write_snapshot(path, head, classes):
    """A snapshot in the schema of `SNAPSHOT` (one line per class)."""
    text = json.dumps(head, indent=1, sort_keys=True)
    rows = ",\n".join(f"  {json.dumps(k)}: {json.dumps(v, sort_keys=True)}"
                      for k, v in sorted(classes.items(), key=lambda kv: int(kv[0])))
    text = text[:-2] + ',\n "classes": {\n' + rows + "\n }\n}\n"
    json.loads(text)
    with open(path, "w") as f:
        f.write(text)


def add_kernel_report(kernels_root, name, classes):
    """Add the per-class counters of DIR/<name>/shadow/report.json to `classes` (summed as
    `campaign5.py v6` sums: `modifier:dpp` the served DPP calls, `execute_impl` the rest); the
    report's path, sha256 and schema."""
    p = os.path.join(os.path.expanduser(kernels_root), name, "shadow", "report.json")
    if not os.path.exists(p):
        sys.exit(f"v6_report: no shadow report {p} (scripts/v6_kernels5.sh)")
    with open(p, "rb") as f:
        raw = f.read()
    r = json.loads(raw)
    if r.get("arch") != "cdna5" or "shadow" not in r.get("modes", []):
        sys.exit(f"v6_report: {p} is not a cdna5 shadow report")
    add_shadow_rows(p, r, classes)
    return {"path": f"{name}/shadow/report.json", "sha256": sha256(raw), "schema": r.get("schema")}


def kernel_counters(kernels_root):
    """(reports, per-class counters) of the shadow reports of `KERNELS5` under `kernels_root`
    (scripts/v6_kernels5.sh), summed as `campaign5.py v6` sums (`modifier:dpp` the served DPP
    calls, `execute_impl` the rest)."""
    classes, reports = {}, []
    for name in KERNELS5:
        reports.append(add_kernel_report(kernels_root, name, classes))
    return reports, classes


def auto_theorems5(root):
    """The theorems of the generated gfx1250 proofs: `equiv` (issue level) and `machine` of every
    entry of `AUTO5_MANIFEST` that `AUTO5_STATUS` lists as PROVED, with its recorded forms (not
    the memory goals, kind "mem", and the refinements over undefined inactive lanes, kind
    "undef", which have neither theorem)."""
    mp, sp = os.path.join(root, AUTO5_MANIFEST), os.path.join(root, AUTO5_STATUS)
    if not (os.path.exists(mp) and os.path.exists(sp)):
        return []
    with open(mp) as f:
        entries = json.load(f)["entries"]
    with open(sp) as f:
        status = json.load(f)
    out = []
    for e in entries:
        mod = e["module"]
        st = status.get(mod, {})
        if st.get("status") != "PROVED" or st.get("kind") in ("mem", "undef"):
            continue
        forms = st.get("forms")
        if (not isinstance(forms, dict) or set(forms) != {"old", "new"}
                or any(not isinstance(xs, list) or not xs for xs in forms.values())
                or any(not isinstance(pair, list) or len(pair) != 2
                       or any(type(n) is not int or n < 0 for n in pair)
                       for xs in forms.values() for pair in xs)):
            sys.exit(f"v6_report: {mod}: missing or malformed instruction forms")
        side = lambda s: [(c, E) for c, _ in forms[s]]  # noqa: E731
        two = any(n == 2 for xs in forms.values() for _, n in xs)
        path, ns = AUTO5 + mod + ".lean", "RjIsa.Logic.Export.Cdna5.Auto." + mod
        with open(os.path.join(root, path)) as f:
            goal = re.search(r"^import (RjIsa\.Logic\.Export\.Cdna5\.(?:Auto\.)?Gen\."
                             + re.escape(mod) + r")$", f.read(), re.M)
        if not goal:
            sys.exit(f"v6_report: {path}: missing generated goal import")
        title = e.get("title", mod)
        for name, level, mpaths in (("equiv", "issue", ()),
                                    ("machine", "machine", LIFT + (("two-dword",) if two else ()))):
            t = thm(path, f"{ns}.{name}", e.get("pr"), title, side("old"), side("new"), level,
                    mpaths=mpaths)
            t["auto"] = mod
            if level == "issue":
                t["goal"], t["forms"] = goal.group(1), forms
            out.append(t)
    return out


def auto_kernel_classes(root, kernels_root, mods):
    """{module: {"source", "source_sha256", "report", "classes"}} of the generated kernels."""
    out = {}
    for mod in mods:
        src = f"oracle/v6/cdna5/auto/{mod}.hip"
        if not os.path.exists(os.path.join(root, src)):
            sys.exit(f"v6_report: no generated kernel {src} (tools/isadiff/auto5_v6.py)")
        with open(os.path.join(root, src), "rb") as f:
            ssha = sha256(f.read())
        classes = {}
        rep = add_kernel_report(kernels_root, f"auto/{mod}", classes)
        out[mod] = {"source": src, "source_sha256": ssha, "report": rep,
                    "classes": {k: classes[k] for k in sorted(classes, key=int)}}
    return out


def refresh_auto5(root, kernels_root):
    """`AUTO5_SNAPSHOT` from DIR/auto/<Module>/shadow/report.json of every generated theorem."""
    tilde = lambda d: os.path.abspath(os.path.expanduser(d)).replace(os.path.expanduser("~"), "~")
    mods = sorted({t["auto"] for t in auto_theorems5(root)})
    snap = {"schema": 1, "arch": "cdna5",
            "generated_by": "tools/v6_report.py --arch cdna5 --refresh-auto",
            "runs_root": tilde(kernels_root),
            "kernels": auto_kernel_classes(root, kernels_root, mods)}
    with open(os.path.join(root, AUTO5_SNAPSHOT), "w") as f:
        f.write(json.dumps(snap, indent=1, sort_keys=True) + "\n")
    print(f"v6_report: wrote {AUTO5_SNAPSHOT}: {len(mods)} generated kernels")


def load_auto5(root, auto):
    """(`AUTO5_SNAPSHOT`, problems) for the generated theorems `auto`."""
    if not auto:
        return {"kernels": {}}, []
    p = os.path.join(root, AUTO5_SNAPSHOT)
    if not os.path.exists(p):
        return {"kernels": {}}, [f"{AUTO5_SNAPSHOT} missing (run --refresh-auto)"]
    with open(p) as f:
        snap = json.load(f)
    bad = []
    if snap.get("schema") != 1 or not isinstance(snap.get("kernels"), dict):
        return {"kernels": {}}, [f"{AUTO5_SNAPSHOT}: not a schema 1 snapshot"]
    mods = {t["auto"] for t in auto}
    if snap.get("arch") != "cdna5" or set(snap["kernels"]) - mods:
        sys.exit(f"{AUTO5_SNAPSHOT}: wrong architecture or unexpected kernels")
    for mod in sorted(mods):
        k = snap["kernels"].get(mod)
        src = os.path.join(root, f"oracle/v6/cdna5/auto/{mod}.hip")
        if k is None:
            bad.append(f"{AUTO5_SNAPSHOT}: no kernel for {mod} (run --refresh-auto)")
            continue
        check_shadow_report(mod, k.get("report"))
        if (k["report"].get("path") != f"auto/{mod}/shadow/report.json" or
                k.get("source") != f"oracle/v6/cdna5/auto/{mod}.hip"):
            sys.exit(f"{AUTO5_SNAPSHOT}: incorrect shadow source for {mod}")
        check_shadow_counts(mod, k.get("classes"), 1)
        if not os.path.exists(src):
            bad.append(f"oracle/v6/cdna5/auto/{mod}.hip: missing")
        else:
            with open(src, "rb") as f:
                if sha256(f.read()) != k.get("source_sha256"):
                    bad.append(f"{AUTO5_SNAPSHOT}: oracle/v6/cdna5/auto/{mod}.hip changed since "
                               "the snapshot (rerun scripts/v6_kernels5.sh, --refresh-auto)")
    return snap, bad


def shadow_of_auto(snap, asnap, mod, form):
    """(compared, mismatched, note, own) of a generated theorem's form: `shadow_of5` plus every
    generated kernel; `own` the compares of the theorem's own kernel."""
    comp, mis, note = shadow_of5(snap, form)
    cls, path = form
    kc = km = own = 0
    for name, k in sorted(asnap.get("kernels", {}).items()):
        t = k.get("classes", {}).get(str(cls))
        if t is not None:
            kc += t["compared"].get(path, 0)
            km += t["mismatched"]
            if name == mod:
                own = t["compared"].get(path, 0)
    note = (note if comp else "") + ("; " if comp else "") + f"generated kernels {kc} (own {own})"
    return comp + kc, mis + km, note, own


def check_kernels(root, kernels_root):
    """Whether the kernel reports under `kernels_root` have `KSNAPSHOT5`'s per-class counters
    (and the generated kernels' `AUTO5_SNAPSHOT`'s)."""
    ks, bad = load_snapshot(root, KSNAPSHOT5)
    if ks is None or bad:
        for b in bad:
            print("v6_report:", b, file=sys.stderr)
        return False
    _reports, classes = kernel_counters(kernels_root)
    diff = sorted((k for k in set(classes) | set(ks["classes"])
                   if classes.get(k) != ks["classes"].get(k)), key=int)
    for k in diff:
        print(f"v6_report: {KSNAPSHOT5}: class {k}: committed {ks['classes'].get(k)}, rerun "
              f"{classes.get(k)}", file=sys.stderr)
    auto = auto_theorems5(root)
    asnap, abad = load_auto5(root, auto)
    for b in abad:
        print("v6_report:", b, file=sys.stderr)
    mods = sorted({t["auto"] for t in auto})
    rerun = auto_kernel_classes(root, kernels_root, mods) if mods else {}
    adiff = [m for m in mods if rerun[m]["classes"] != asnap["kernels"].get(m, {}).get("classes")]
    for m in adiff:
        print(f"v6_report: {AUTO5_SNAPSHOT}: kernel {m}: per-class counters differ from the "
              "rerun", file=sys.stderr)
    return not diff and not abad and not adiff


def refresh_snapshot5(root, runs_roots, kernels_root):
    """`SNAPSHOT5` by `tools/ffi/campaign5.py v6` over the campaign run root, `KSNAPSHOT5` from the
    shadow reports of `KERNELS5` under `kernels_root` (`kernel_counters`)."""
    tilde = lambda d: os.path.abspath(os.path.expanduser(d)).replace(os.path.expanduser("~"), "~")
    if len(runs_roots) != 1:
        sys.exit("v6_report: --arch cdna5 takes one campaign run root (--runs-root)")
    env = dict(os.environ, RJISA_CAMPAIGN5_OUT=os.path.abspath(os.path.expanduser(runs_roots[0])))
    subprocess.run([sys.executable, "-I", "tools/ffi/campaign5.py", "v6"], cwd=root, env=env,
                   check=True)
    with open(os.path.join(root, SNAPSHOT5)) as f:
        snap = json.load(f)
    if snap.get("production") != sorted(PRODUCTION5):
        sys.exit(f"v6_report: {SNAPSHOT5} sums the suites {snap.get('production')}, not "
                 f"PRODUCTION5 {sorted(PRODUCTION5)}")
    reports, classes = kernel_counters(kernels_root)
    head = {"schema": 1, "arch": "cdna5",
            "generated_by": "tools/v6_report.py --arch cdna5 --refresh-snapshot",
            "runs_roots": [tilde(kernels_root)], "production": [f"kernels/{n}" for n in KERNELS5],
            "sources": {n: f"oracle/v6/cdna5/{n}.hip" for n in KERNELS5}, "reports": reports}
    write_snapshot(os.path.join(root, KSNAPSHOT5), head, classes)
    print(f"v6_report: wrote {KSNAPSHOT5}: {len(reports)} reports, {len(classes)} classes")


def load_snapshot5(root):
    """The gfx1250 counters: `SNAPSHOT5` plus `KSNAPSHOT5`, summed per class and path."""
    snap, bad = load_snapshot(root, SNAPSHOT5)
    ks, kbad = load_snapshot(root, KSNAPSHOT5)
    bad += kbad
    if snap is None or ks is None or bad:
        return snap, bad
    if snap.get("production") != sorted(PRODUCTION5):
        bad.append(f"{SNAPSHOT5}: suites {snap.get('production')}, not PRODUCTION5")
    if ks.get("production") != [f"kernels/{n}" for n in KERNELS5]:
        bad.append(f"{KSNAPSHOT5}: kernels {ks.get('production')}, not KERNELS5")
    classes = json.loads(json.dumps(snap["classes"]))
    for k, v in ks["classes"].items():
        t = classes.setdefault(k, {"reports": 0, "mismatched": 0,
                                   "compared": {E: 0, DPP: 0, SDWA: 0}})
        t["reports"] += v["reports"]
        t["mismatched"] += v["mismatched"]
        for p, n in v["compared"].items():
            t["compared"][p] = t["compared"].get(p, 0) + n
    return {"campaign": snap, "kernels": ks, "classes": classes}, bad


def shadow_of5(snap, form):
    """`shadow_of` on the summed gfx1250 counters, the note split by snapshot."""
    comp, mis, _ = shadow_of(snap, form)
    cls, path = form
    parts = []
    for key, what in (("campaign", "campaign"), ("kernels", "kernels")):
        t = ((snap or {}).get(key) or {}).get("classes", {}).get(str(cls))
        if t is not None:
            parts.append(f"{what} {t['compared'].get(path, 0)} ({t['reports']} "
                         f"report{'s' if t['reports'] != 1 else ''})")
    return comp, mis, "; ".join(parts) or "class in no production shadow report"


# ---- O2 ----

def replay_o2(root, gen, m):
    subprocess.run(["lake", "build", "isatest_o2"], cwd=root, check=True,
                   stdout=subprocess.DEVNULL)
    with tempfile.TemporaryDirectory() as tmp:
        files = []
        for sh in m["shards"]:
            out = os.path.join(tmp, sh["path"][:-len(".gz")])
            with open(os.path.join(root, gen.FIXTURES, sh["path"]), "rb") as f:
                data = gzip.decompress(f.read())
            with open(out, "wb") as f:
                f.write(data)
            files.append(out)
        res = os.path.join(tmp, "results.json")
        subprocess.run([os.path.join(root, ".lake/build/bin/isatest_o2"), "--manifest",
                        os.path.join(root, gen.FIXTURE_MANIFEST), "--results", res] + files,
                       cwd=root, stdout=subprocess.DEVNULL)
        if not os.path.exists(res):
            return {}
        with open(res) as f:
            return json.load(f)


def load_o2(root, results_path):
    """The passing fixture records, the manifest and the identity problems."""
    gen = load_tool(root, "tools/region/gen.py", "o2gen")
    with open(os.path.join(root, gen.FIXTURE_MANIFEST)) as f:
        m = json.load(f)
    bad = []
    ident = m.get("identity", {})
    if m.get("corpus_identity") != sha256(gen.canonical(ident).encode())[:32]:
        bad.append("the corpus identity is not the hash of the manifest identity")
    tree = {"schema": gen.SCHEMA, "set": "fixtures", "target": gen.TARGET,
            "inputs": {p: gen.sha256_file(os.path.join(root, p))
                       for p in (gen.REGIONS_PY, gen.ASSEMBLED)},
            "generator": gen.sha256_file(os.path.join(root, gen.GENERATOR)),
            "recorder_sources_sha256": gen.recorder_sources_digest(root)}
    diff = sorted(k for k, v in tree.items() if ident.get(k) != v)
    if diff:
        bad.append(f"the fixture manifest identity differs from the tree in {diff}")
    if m.get("results_identity") != gen.results_identity(m.get("corpus_identity"),
                                                         m.get("shards", [])):
        bad.append("the results identity does not match the shard list")
    records = []
    for sh in m.get("shards", []):
        with open(os.path.join(root, gen.FIXTURES, sh["path"]), "rb") as f:
            data = f.read()
        if sha256(data) != sh["sha256"]:
            bad.append(f"shard {sh['path']} digest differs")
            continue
        for line in gzip.decompress(data).decode().splitlines():
            if line:
                r = json.loads(line)
                if r.get("corpus") != m.get("corpus_identity"):
                    bad.append(f"shard {sh['path']}: a record of another corpus")
                    break
                records.append(r)
    if results_path:
        with open(results_path) as f:
            res = json.load(f)
    else:
        res = replay_o2(root, gen, m)
    bad += gen.result_problems("cdna4", m, records, res)
    fail = set() if bad else set(res["fail"])
    passing = [] if bad else [r for r in records if r.get("control") not in fail]
    return {"passing": passing, "records": len(records), "fail": sorted(fail),
            "corpus": m.get("corpus_identity"), "problems": bad}


def load_o2_5(root, results_path):
    """The counted gfx1250 fixture records: the manifest matches the tree and its shards
    (`gen.py --arch cdna5 check --fixtures`); the replay (`isatest_o2 --arch cdna5`, or
    `results_path`) has the manifest's results identity and no failing record (`gen.py --arch
    cdna5 check-results`). The results count outcomes per region, so a record counts when every
    record of its region passes; `held` lists the other regions with their outcomes."""
    gen = [sys.executable, "-I", "tools/region/gen.py", "--arch", "cdna5"]
    with open(os.path.join(root, FIXTURES5, "manifest.json")) as f:
        m = json.load(f)
    bad = []
    p = subprocess.run(gen + ["check", "--fixtures"], cwd=root, capture_output=True, text=True)
    if p.returncode:
        bad.append(f"gen.py --arch cdna5 check --fixtures: {(p.stderr or p.stdout).strip()}")
    records = []
    with tempfile.TemporaryDirectory() as tmp:
        files = []
        for sh in m.get("shards", []):
            with open(os.path.join(root, FIXTURES5, sh["path"]), "rb") as f:
                data = gzip.decompress(f.read())
            records += [json.loads(l) for l in data.decode().splitlines() if l]
            files.append(os.path.join(tmp, sh["path"][:-len(".gz")]))
            with open(files[-1], "wb") as f:
                f.write(data)
        res_path = results_path
        if not res_path:
            subprocess.run(["lake", "build", "isatest_o2"], cwd=root, check=True,
                           stdout=subprocess.DEVNULL)
            res_path = os.path.join(tmp, "results.json")
            subprocess.run([os.path.join(root, ".lake/build/bin/isatest_o2"), "--arch", "cdna5",
                            "--manifest", os.path.join(root, FIXTURES5, "manifest.json"),
                            "--results", res_path] + files, cwd=root, stdout=subprocess.DEVNULL)
        if not os.path.exists(res_path):
            bad.append("isatest_o2 --arch cdna5 wrote no results")
            res = {}
        else:
            p = subprocess.run(gen + ["check-results", res_path, "--fixtures"], cwd=root,
                               capture_output=True, text=True)
            if p.returncode:
                bad.append(f"gen.py --arch cdna5 check-results: {(p.stderr or p.stdout).strip()}")
            with open(res_path) as f:
                res = json.load(f)
    if bad:
        res = {}
    regions = res.get("regions", {})
    held = {k: v for k, v in sorted(regions.items()) if set(v) != {"pass"}}
    passing = [] if bad else [r for r in records
                              if r.get("region") in regions and r.get("region") not in held]
    return {"passing": passing, "records": len(records), "fail": sorted(res.get("fail", [])),
            "pass": res.get("pass"), "pending": res.get("pending"),
            "decided": res.get("decided_gaps"), "held": held,
            "corpus": m.get("corpus_identity"), "problems": bad}


def o2_coverage(root, passing, forms="inventory/isa/cdna4/forms.jsonl"):
    """machine path -> passing records covering it; class id -> passing records executing it
    (`forms`: the forms.jsonl of the records' architecture, mapping a mnemonic to its classes)."""
    by_mnem, kind = collections.defaultdict(set), {}
    with open(os.path.join(root, forms)) as f:
        for line in f:
            r = json.loads(line)
            kind[r["id"]] = r["kind"]
            for d in r.get("display") or []:
                by_mnem[d].add(r["id"])
    cov = {k: [] for k in MPATHS}
    per_class = collections.Counter()
    for r in passing:
        ex = r.get("executed") or []
        hit, seen = set(), set()
        if int(r.get("fetches", 0)) > 0 and ex:
            hit.add("fetch")
        for k, (_step, pc, mn) in enumerate(ex):
            ids = by_mnem.get(mn, set())
            seen |= ids
            alu = bool(ids) and all(kind[c] in ARITH for c in ids)
            if alu:
                hit.add("alu-issue")
            if k + 1 < len(ex):
                d = int(ex[k + 1][1], 16) - int(pc, 16)
                nxt = ex[k + 1][0] == _step + 1
                if mn.startswith("s_cbranch_"):
                    hit.add("branch-not-taken" if d == 4 else "branch-taken")
                elif alu and d == 8:
                    hit.add("two-dword")
                if nxt and d == 8 and mn == "global_load_dword":
                    hit.add("global-load")
                if nxt and d == 8 and mn == "global_store_dword":
                    hit.add("global-store")
                if nxt and d == 4 and mn == "s_waitcnt":
                    hit.add("waitcnt-satisfied")
        steps = r.get("steps") or []
        issued = {e[0] for e in ex}
        for rel in r.get("releases") or []:
            n = rel.get("step", -1)
            if 0 < n <= len(steps) and steps[n - 1].get("run") == "running" and n in issued:
                hit.add("release-running")
        for h in hit:
            cov[h].append(r["control"])
        for c in seen:
            per_class[c] += 1
    return cov, per_class


# ---- axioms ----

def lean_module(path):
    return path[:-len(".lean")].replace("/", ".")


def check_forms_source(res):
    """Check the ordered classes and lengths against the imported goal constants in Lean."""
    checks = []
    for t in res:
        if "forms" not in t:
            continue
        for side, pairs in t["forms"].items():
            expected = str([tuple(pair) for pair in pairs])
            checks.append(f'#guard matchesForms {t["goal"]}.{side}Code {expected}\n')
    if not checks:
        return ""
    return """
open RjIsa.Decode.Cdna5

def matchesForms (code : Array (BitVec 32)) (forms : List (Nat × Nat)) : Bool := Id.run do
  let mut i := 0
  for (cls, words) in forms do
    if i >= code.size then return false
    let window := code.extract i code.size ++ Array.replicate 4 0xbf800000
    let .ok (d, _) := decodeWindow gfx1250Features window | return false
    if d.cls != cls || d.size != 4 * words then return false
    i := i + words
  return i == code.size

""" + "".join(checks)


def load_axioms(root, res):
    mods = sorted({lean_module(t["path"]) for t in res})
    subprocess.run(["lake", "build"] + mods, cwd=root, check=True, stdout=subprocess.DEVNULL)
    src = "".join(f"import {m}\n" for m in mods)
    src += check_forms_source(res)
    src += "".join(f"#print axioms {t['thm']}\n" for t in res)
    with tempfile.TemporaryDirectory() as tmp:
        p = os.path.join(tmp, "V6Axioms.lean")
        with open(p, "w") as f:
            f.write(src)
        proc = subprocess.run(["lake", "env", "lean", p], cwd=root, capture_output=True, text=True)
        if proc.returncode:
            sys.exit(f"v6_report: Lean form or axiom check failed\n{proc.stdout}{proc.stderr}")
        out = proc.stdout
    ax = {}
    for m in re.finditer(r"'([\w.]+)' depends on axioms: \[(.*?)\]", out, re.S):
        ax[m.group(1)] = [a.strip() for a in m.group(2).split(",")]
    for m in re.finditer(r"'([\w.]+)' does not depend on any axioms", out):
        ax[m.group(1)] = []
    return ax


# ---- evaluation ----

def evaluate(root, o2_results, arch="cdna4"):
    if arch == "cdna5":
        return evaluate5(root, o2_results)
    names = {}
    with open(os.path.join(root, "inventory/isa/cdna4/forms.jsonl")) as f:
        for line in f:
            r = json.loads(line)
            names[r["id"]] = r["mnemonic"]
    o1, o1_ident = load_o1(root)
    snap, snap_bad = load_snapshot(root)
    o2 = load_o2(root, o2_results)
    cov, per_class = o2_coverage(root, o2["passing"])
    ax = load_axioms(root, THEOREMS)
    out = []
    for t in THEOREMS:
        forms = []
        for fm in t["before"] + t["after"]:
            if fm not in forms:
                forms.append(fm)
        rows, missing = [], []
        for fm in forms:
            cls, p = fm
            ok, o1t = o1_status(o1, fm)
            comp, mis, note = shadow_of(snap, fm)
            name = names.get(cls, "?")
            if not ok:
                missing.append(f"class {cls} {name} ({p}) not O1-passing")
            if comp == 0:
                missing.append(f"class {cls} {name} ({p}) never shadow-compared")
            if mis:
                missing.append(f"class {cls} {name} ({p}) has {mis} shadow mismatches")
            rows.append((cls, name, p, o1t, comp, mis, note, per_class.get(cls, 0)))
        mrows = []
        for mp in t["mpaths"]:
            n = len(cov[mp])
            mrows.append((mp, n, cov[mp][:3]))
            if n == 0:
                missing.append(f"machine path {mp} not covered by a passing O2 fixture record")
        axioms = ax.get(t["thm"])
        out.append(dict(t, rows=rows, mrows=mrows, missing=missing, axioms=axioms,
                        verdict="applies to rocjitsu" if not missing else "Lean-only"))
    info = {"o1": o1_ident, "snapshot": snap, "snapshot_bad": snap_bad, "o2": o2}
    return out, info


def evaluate5(root, o2_results):
    """`evaluate` for gfx1250: O1 of the cdna5 build, the summed gfx1250 snapshots
    (`load_snapshot5`), the gfx1250 O2 fixture replay (`load_o2_5`) and its coverage with the
    cdna5 forms."""
    names = {}
    with open(os.path.join(root, FORMS5)) as f:
        for line in f:
            r = json.loads(line)
            names[r["id"]] = r["mnemonic"]
    o1, o1_ident = load_o1(root, "cdna5")
    snap, snap_bad = load_snapshot5(root)
    o2 = load_o2_5(root, o2_results)
    cov, per_class = o2_coverage(root, o2["passing"], FORMS5)
    auto = auto_theorems5(root)
    asnap, abad = load_auto5(root, auto)
    snap_bad = snap_bad + abad
    ax = load_axioms(root, THEOREMS5 + auto)
    out = []
    for t in THEOREMS5 + auto:
        forms = []
        for fm in t["before"] + t["after"]:
            if fm not in forms:
                forms.append(fm)
        rows, missing = [], []
        for fm in forms:
            cls, p = fm
            ok, o1t = o1_status(o1, fm)
            name = names.get(cls, "?")
            if t.get("auto"):
                comp, mis, note, own = shadow_of_auto(snap, asnap, t["auto"], fm)
                if own == 0:
                    missing.append(f"class {cls} {name} ({p}) not shadow-compared by its "
                                   f"generated kernel oracle/v6/cdna5/auto/{t['auto']}.hip")
            else:
                comp, mis, note = shadow_of5(snap, fm)
            if not ok:
                missing.append(f"class {cls} {name} ({p}) not O1-passing")
            if comp == 0:
                missing.append(f"class {cls} {name} ({p}) never shadow-compared")
            if mis:
                missing.append(f"class {cls} {name} ({p}) has {mis} shadow mismatches")
            rows.append((cls, name, p, o1t, comp, mis, note, per_class.get(cls, 0)))
        mrows = []
        for mp in t["mpaths"]:
            n = len(cov[mp])
            mrows.append((mp, n, cov[mp][:3]))
            if n == 0:
                missing.append(f"machine path {mp} not covered by a passing O2 fixture record")
        axioms = ax.get(t["thm"])
        out.append(dict(t, rows=rows, mrows=mrows, missing=missing, axioms=axioms,
                        verdict="applies to rocjitsu" if not missing else "Lean-only"))
    info = {"o1": o1_ident, "snapshot": snap, "snapshot_bad": snap_bad, "o2": o2, "auto": asnap}
    return out, info


def render5(res, info):
    """The gfx1250 report (`render` with the gfx1250 inputs)."""
    snap = info["snapshot"] or {}
    o1, o2 = info["o1"], info["o2"]
    camp, kern = snap.get("campaign") or {}, snap.get("kernels") or {}
    roots = lambda s: ", ".join(f"`{d}`" for d in s.get("runs_roots", []))
    nrep = sum(r.get("reports", 0) for r in camp.get("reports", []))
    suites = ", ".join(sorted(r["suite"] for r in camp.get("reports", [])))
    kernels = ", ".join(f"`{s}`" for s in (kern.get("sources") or {}).values())
    nk = len(kern.get("reports", []))
    held = "; ".join(f"`{k}` ({', '.join(f'{n} {o}' for o, n in sorted(v.items()))})"
                     for k, v in o2.get("held", {}).items())
    lines = [
        "# V6 on gfx1250: do the gfx1250 V5 equivalences apply to rocjitsu?", "",
        "Generated by `tools/v6_report.py --arch cdna5`; see `docs/v5.md` (\"V6 on gfx1250\") for "
        "the theorems, the rule and the evidence. The rule is the gfx950 one: an issue-level "
        "theorem applies to rocjitsu when every form its regions use is O1-passing (current "
        "corpus identity, no stale row) and shadow-compared with zero mismatches; a machine-level "
        "theorem when, in addition, every machine path it uses is covered by a passing O2 fixture "
        "record replayed on the gfx1250 wave machine. Otherwise it is Lean-only.", "",
        f"* O1: `tools/isa_status.py` cdna5 path status; {o1['rows']} evidence rows of the pin, "
        f"{o1['stale']} stale.",
        f"* Shadow counters: the campaign snapshot `{SNAPSHOT5}` ({nrep} production shadow reports "
        f"of the suites {suites}, run root {roots(camp)}) plus the kernel snapshot "
        f"`{KSNAPSHOT5}` ({nk} shadow report{'s' if nk != 1 else ''} of {kernels}, "
        f"scripts/v6_kernels5.sh, run root {roots(kern)}), summed per class.",
        f"* O2: the gfx1250 region fixtures (`{FIXTURES5}`, corpus `{o2['corpus']}`, "
        f"{o2['records']} records) replayed on `Isa.cdna5` by `isatest_o2 --arch cdna5`: "
        f"{o2['pass']} pass, {o2['pending']} pending, {o2['decided']} decided gaps, "
        f"{len(o2['fail'])} failing. Counted: the {len(o2['passing'])} records of the regions "
        "whose every record passes" + (f"; not counted: {held}" if held else "")
        + (f"; problems: {'; '.join(o2['problems'])}" if o2["problems"] else "") + ".", ""]
    nauto = len({t["auto"] for t in res if t.get("auto")})
    if nauto:
        ak = (info.get("auto") or {})
        lines[-1:-1] = [
            f"* Generated proofs: the {nauto} PROVED entries of `{AUTO5_MANIFEST}` "
            "(`tools/isadiff/auto5.py`, docs/auto.md), registered from `" + AUTO5_STATUS + "`; "
            f"their shadow counters add the generated kernels' snapshot `{AUTO5_SNAPSHOT}` "
            f"({len(ak.get('kernels', {}))} kernels oracle/v6/cdna5/auto/<Module>.hip, "
            f"scripts/v6_kernels5.sh, run root `{ak.get('runs_root', '?')}`), and each form must "
            "be shadow-compared by the theorem's own kernel."]
    lines += ["| theorem | level | PR or loop | verdict | axioms |", "|---|---|---|---|---|"]
    for t in res:
        ax = ", ".join(t["axioms"]) if t["axioms"] is not None else "?"
        lines.append(f"| `{t['thm']}` | {t['level']} | {subject(t)} | {t['verdict']} | {ax} |")
    lines.append("")
    for t in res:
        ax = ", ".join(t["axioms"]) if t["axioms"] is not None else "not reported"
        head = (f"Generated proof `{t['auto']}`" if t.get("auto") else f"PR #{t['pr']}")
        lines += [f"## {head}: {t['title']} ({t['level']})", "",
                  f"`{t['thm']}` (`{t['path']}`)", "", f"**Axioms:** {ax}", ""]
        if t["level"] == "machine":
            lines += ["| class | mnemonic | path | O1 | shadow compared | mismatched | O2 records "
                      "| note |", "|---|---|---|---|---|---|---|---|"]
            for (cls, name, p, o1t, comp, mis, note, n2) in t["rows"]:
                lines.append(f"| {cls} | {name} | {p} | {o1t} | {comp} | {mis} | {n2} | {note} |")
            lines += ["", "| machine path | O2 records | e.g. |", "|---|---|---|"]
            for (mp, n, eg) in t["mrows"]:
                lines.append(f"| {mp} | {n} | {', '.join(f'`{c}`' for c in eg)} |")
        else:
            lines += ["| class | mnemonic | path | O1 | shadow compared | mismatched | note |",
                      "|---|---|---|---|---|---|---|"]
            for (cls, name, p, o1t, comp, mis, note, _) in t["rows"]:
                lines.append(f"| {cls} | {name} | {p} | {o1t} | {comp} | {mis} | {note} |")
        lines += ["", f"**Verdict:** {t['verdict']}", ""]
        if t["missing"]:
            lines += ["Missing:", ""] + [f"* {m}" for m in t["missing"]] + [""]
    used = [k for k in MPATHS if any(k in t["mpaths"] for t in res)]
    lines += ["## Machine paths", "", "| path | covered by |", "|---|---|"]
    lines += [f"| {k} | {MPATHS[k]} |" for k in used]
    lines.append("")
    return "\n".join(lines)


def render(res, info):
    snap = info["snapshot"] or {}
    reports = snap.get("reports", [])
    if "runs_roots" in snap:
        roots = ", ".join(f"`{d}`" for d in snap["runs_roots"])
    else:
        # A snapshot written before `--runs-root`: every ffi-runs* directory under `ffi_root`.
        base = snap.get("ffi_root", "?")
        roots = ", ".join(f"`{base}/{d}`"
                          for d in sorted({r["path"].split("/")[0] for r in reports}))
    o2 = info["o2"]
    o1 = info["o1"]
    lines = [
        "# V6: do the V5 equivalences apply to rocjitsu?", "",
        "Generated by `tools/v6_report.py`; see `docs/v5.md` for the theorems and the rule. An "
        "issue-level theorem applies to rocjitsu when every form its regions use is O1-passing "
        "(current corpus identity, no stale row) and shadow-compared with zero mismatches; a "
        "machine-level theorem when, in addition, every machine path it uses is covered by a "
        "passing O2 fixture record. Otherwise it is Lean-only.", "",
        f"* O1: `tools/isa_status.py` path status; {o1['rows']} evidence rows of the pin, "
        f"{o1['stale']} stale.",
        f"* Shadow counters: the snapshot `{SNAPSHOT}` ({len(reports)} production shadow reports "
        f"from the run roots {roots}), summed per class.",
        f"* O2: the region fixtures (`oracle/region/fixtures`, corpus `{o2['corpus']}`, "
        f"{o2['records']} records) replayed by `isatest_o2`: {len(o2['passing'])} passing"
        + (f"; problems: {'; '.join(o2['problems'])}" if o2["problems"] else "") + ".", "",
        "| theorem | level | PR or loop | verdict | axioms |", "|---|---|---|---|---|"]
    for t in res:
        ax = ", ".join(t["axioms"]) if t["axioms"] is not None else "?"
        lines.append(f"| `{t['thm']}` | {t['level']} | {subject(t)} | {t['verdict']} | {ax} |")
    lines.append("")
    for t in res:
        ax = ", ".join(t["axioms"]) if t["axioms"] is not None else "not reported"
        head = f"PR #{t['pr']}" if t["pr"] else "Loop"
        lines += [f"## {head}: {t['title']} ({t['level']})", "",
                  f"`{t['thm']}` (`{t['path']}`)", "", f"**Axioms:** {ax}", ""]
        if t["level"] == "machine":
            lines += ["| class | mnemonic | path | O1 | shadow compared | mismatched | O2 records "
                      "| note |", "|---|---|---|---|---|---|---|---|"]
            for (cls, name, p, o1t, comp, mis, note, n2) in t["rows"]:
                lines.append(f"| {cls} | {name} | {p} | {o1t} | {comp} | {mis} | {n2} | {note} |")
            lines += ["", "| machine path | O2 records | e.g. |", "|---|---|---|"]
            for (mp, n, eg) in t["mrows"]:
                lines.append(f"| {mp} | {n} | {', '.join(f'`{c}`' for c in eg)} |")
        else:
            lines += ["| class | mnemonic | path | O1 | shadow compared | mismatched | note |",
                      "|---|---|---|---|---|---|---|"]
            for (cls, name, p, o1t, comp, mis, note, _) in t["rows"]:
                lines.append(f"| {cls} | {name} | {p} | {o1t} | {comp} | {mis} | {note} |")
        lines += ["", f"**Verdict:** {t['verdict']}", ""]
        if t["missing"]:
            lines += ["Missing:", ""] + [f"* {m}" for m in t["missing"]] + [""]
    lines += ["## Machine paths", "", "| path | covered by |", "|---|---|"]
    lines += [f"| {k} | {v} |" for k, v in MPATHS.items()]
    lines.append("")
    return "\n".join(lines)


def parse_report(text):
    """theorem -> (verdict, axioms), from a rendered report."""
    out, cur, ax = {}, None, None
    for line in text.splitlines():
        m = re.match(r"^`([\w.]+)` \(", line)
        if m:
            cur, ax = m.group(1), None
        m = re.match(r"^\*\*Axioms:\*\* (.+)$", line)
        if m and cur:
            ax = m.group(1)
        m = re.match(r"^\*\*Verdict:\*\* (.+)$", line)
        if m and cur:
            out[cur] = (m.group(1), ax)
    return out


def check(root, res, info, report):
    bad = list(info["snapshot_bad"]) + [f"O2: {p}" for p in info["o2"]["problems"]]
    for t in res:
        gone = sorted(f for f in {t["path"], t["doc"]} if not os.path.exists(os.path.join(root, f)))
        if gone:
            bad += [f"{f}: missing" for f in gone]
            continue
        with open(os.path.join(root, t["path"])) as f:
            src = f.read()
        with open(os.path.join(root, t["doc"])) as f:
            doc = f.read()
        short = t["thm"].rsplit(".", 1)[1]
        if not re.search(rf"^theorem {re.escape(short)}\b", src, re.M):
            bad.append(f"{t['path']}: no theorem {short}")
        for (cls, _, _, o1t, _, _, _, _) in t["rows"]:
            if not re.search(rf"\bclass {cls}\b", doc):
                bad.append(f"{t['doc']}: class {cls} not named in the doc comment")
            if o1t == "no O1 evidence":
                bad.append(f"{t['thm']}: class {cls} has no O1 evidence")
        if t["axioms"] is None:
            bad.append(f"{t['thm']}: no axioms reported")
        elif not set(t["axioms"]) <= set(CORE_AXIOMS):
            bad.append(f"{t['thm']}: depends on {t['axioms']}")
    rp = os.path.join(root, report)
    if not os.path.exists(rp):
        bad.append(f"{report}: missing")
    else:
        with open(rp) as f:
            old = parse_report(f.read())
        new = {t["thm"]: (t["verdict"], ", ".join(t["axioms"] or [])) for t in res}
        if old != new:
            diff = sorted(k for k in set(old) | set(new) if old.get(k) != new.get(k))
            bad.append(f"{report}: verdicts or axioms differ from the recomputed ones for {diff}")
    for b in bad:
        print("v6_report:", b, file=sys.stderr)
    return not bad


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--arch", choices=("cdna4", "cdna5"), default="cdna4")
    ap.add_argument("--root", default=".")
    ap.add_argument("--out", default=None, help="default reports/v6.md (cdna5: "
                    "reports/v6_cdna5.md)")
    ap.add_argument("--o2-results", default=None)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--refresh-snapshot", action="store_true")
    ap.add_argument("--runs-root", action="append", default=None,
                    help="an FFI run root (RJISA_FFI_OUT of scripts/run_ffi_rocjitsu.sh) whose "
                    "runs/ hold production shadow reports; repeatable; default "
                    "~/rjisa-builds/ffi-runs only (cdna5: the campaign run root, default "
                    "~/rjisa-builds/p8-ffi5-campaign)")
    ap.add_argument("--kernels-root", default="~/rjisa-builds/v6-kernels5",
                    help="cdna5: the OUT of scripts/v6_kernels5.sh (default %(default)s)")
    ap.add_argument("--check-kernels", default=None, metavar="DIR",
                    help="cdna5: fail unless the kernel shadow reports under DIR have the "
                    "counters of the kernel snapshot")
    ap.add_argument("--refresh-auto", action="store_true",
                    help="cdna5: rewrite the generated kernels' snapshot from --kernels-root")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    out = a.out or ("reports/v6_cdna5.md" if a.arch == "cdna5" else "reports/v6.md")
    if a.check_kernels:
        if a.arch != "cdna5":
            sys.exit("v6_report: --check-kernels is a cdna5 check")
        ok = check_kernels(root, a.check_kernels)
        print(f"v6_report: kernel counters {'match' if ok else 'DIFFER from'} {KSNAPSHOT5}")
        sys.exit(0 if ok else 1)
    if a.refresh_auto:
        if a.arch != "cdna5":
            sys.exit("v6_report: --refresh-auto is a cdna5 option")
        refresh_auto5(root, a.kernels_root)
        return
    if a.refresh_snapshot and a.arch == "cdna5":
        refresh_snapshot5(root, a.runs_root or ["~/rjisa-builds/p8-ffi5-campaign"],
                          a.kernels_root)
        return
    if a.refresh_snapshot:
        refresh_snapshot(root, a.runs_root or [os.path.expanduser("~/rjisa-builds/ffi-runs")])
        return
    res, info = evaluate(root, a.o2_results, a.arch)
    if info["snapshot_bad"]:
        sys.exit("v6_report: " + ", ".join(info["snapshot_bad"]))
    for t in res:
        print(f"{t['thm']}: {t['verdict']}" + (f" ({len(t['missing'])} missing)"
                                                if t["missing"] else ""))
    if a.check:
        ok = check(root, res, info, out)
        print("v6_report: check", "ok" if ok else "FAILED")
        sys.exit(0 if ok else 1)
    with open(os.path.join(root, out), "w") as f:
        f.write((render5 if a.arch == "cdna5" else render)(res, info))
    print("v6_report: wrote", out)


if __name__ == "__main__":
    main()
