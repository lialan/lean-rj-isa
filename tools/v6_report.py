#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""V6 status of the V5 case studies (docs/v5.md): does each theorem (the PR equivalences and the
loop spec) apply to rocjitsu?

  v6_report.py [--arch cdna4|cdna5] [--root DIR] [--out FILE] [--o2-results FILE] [--check]
  v6_report.py [--arch cdna4|cdna5] --refresh-snapshot [--runs-root DIR]...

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
(`THEOREMS5`) to reports/v6_cdna5.md with the cdna5 O1 status (`build("cdna5")`), the cdna5
forms (inventory/isa/cdna5/forms.jsonl) and the snapshot `SNAPSHOT5`. Until p8-ffi5 lands that
snapshot (and names the gfx1250 production shadow runs, `PRODUCTION5`) the shadow columns and
every verdict not already Lean-only for another reason are `pending (p8-ffi5)`; until a Lean
replay of the gfx1250 O2 fixtures exists (p8-o2, Lean part) a machine-level theorem's machine
paths are pending too (`pending (p8-o2)`). A missing snapshot is no --check failure for cdna5.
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

# gfx1250 (`--arch cdna5`): the snapshot p8-ffi5 writes, and its production shadow runs (named
# when p8-ffi5 lands; until then --refresh-snapshot refuses).
SNAPSHOT5 = "inventory/isa/cdna5/v6_shadow.json"
PRODUCTION5 = []
C5 = "RjIsa/Logic/Examples/Cdna5/"


def thm(path, name, pr, title, before, after, level="issue", doc=None, mpaths=(), loop=None):
    """A theorem: its file, name, PR (or None for a loop, named by `loop`), title, the forms of
    its two regions ((class id, path); a loop has one), its level, the file naming its classes
    and its machine paths."""
    return {"path": path, "thm": name, "pr": pr, "title": title, "before": before,
            "after": after, "level": level, "doc": doc or path, "mpaths": list(mpaths),
            "loop": loop}


def subject(t):
    """`#PR`, or the O2 region of a loop."""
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


def arch_conf(arch):
    """The report inputs and output of `arch`."""
    if arch == "cdna5":
        return {"snapshot": SNAPSHOT5, "production": PRODUCTION5, "theorems": THEOREMS5,
                "forms": "inventory/isa/cdna5/forms.jsonl", "out": "reports/v6_cdna5.md"}
    return {"snapshot": SNAPSHOT, "production": PRODUCTION, "theorems": THEOREMS,
            "forms": "inventory/isa/cdna4/forms.jsonl", "out": "reports/v6.md"}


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

def refresh_snapshot(root, runs_roots, arch="cdna4"):
    conf = arch_conf(arch)
    production, snapshot = conf["production"], conf["snapshot"]
    if not production:
        sys.exit(f"v6_report: no {arch} production shadow runs are named (PRODUCTION5, p8-ffi5); "
                 "snapshot not written")
    classes, reports = {}, []
    for d in runs_roots:
        d = os.path.abspath(os.path.expanduser(d))
        found = 0
        for n in production:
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
            for row in r.get("per_class", []):
                t = classes.setdefault(str(row["class_id"]), {
                    "reports": 0, "mismatched": 0, "compared": {E: 0, DPP: 0, SDWA: 0}})
                comp = row.get("shadow_compared", 0)
                dpp, sdwa = row.get("served_dpp", 0), row.get("served_sdwa", 0)
                t["reports"] += 1
                t["mismatched"] += row.get("shadow_mismatched", 0)
                t["compared"][E] += comp - dpp - sdwa
                t["compared"][DPP] += dpp
                t["compared"][SDWA] += sdwa
        if not found:
            sys.exit(f"v6_report: no production shadow report under {d}/runs; snapshot not "
                     "written")
    tilde = lambda d: os.path.abspath(os.path.expanduser(d)).replace(os.path.expanduser("~"), "~")
    head = {"schema": 1, "generated_by": "tools/v6_report.py --refresh-snapshot",
            "runs_roots": [tilde(d) for d in runs_roots],
            "production": production, "reports": reports}
    text = json.dumps(head, indent=1, sort_keys=True)
    rows = ",\n".join(f"  {json.dumps(k)}: {json.dumps(v, sort_keys=True)}"
                      for k, v in sorted(classes.items(), key=lambda kv: int(kv[0])))
    text = text[:-2] + ',\n "classes": {\n' + rows + "\n }\n}\n"
    json.loads(text)
    with open(os.path.join(root, snapshot), "w") as f:
        f.write(text)
    print(f"v6_report: wrote {snapshot}: {len(reports)} reports, {len(classes)} classes")


def load_snapshot(root, snapshot=SNAPSHOT):
    p = os.path.join(root, snapshot)
    if not os.path.exists(p):
        return None, [f"{snapshot} missing (run --refresh-snapshot)"]
    with open(p) as f:
        snap = json.load(f)
    bad = []
    if snap.get("schema") != 1 or not isinstance(snap.get("classes"), dict):
        bad.append(f"{snapshot}: not a schema 1 snapshot")
    elif not snap.get("reports"):
        bad.append(f"{snapshot}: no reports")
    return snap, bad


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
    if res.get("results_identity") != m.get("results_identity"):
        bad.append(f"results identity {res.get('results_identity')} is not the manifest's")
    if res.get("records") != len(records) or res.get("problems"):
        bad.append(f"the replay covers {res.get('records')} of {len(records)} records "
                   f"({len(res.get('problems') or [])} problems)")
    fail = set(res.get("fail", []))
    passing = [] if bad else [r for r in records if r.get("control") not in fail]
    return {"passing": passing, "records": len(records), "fail": sorted(fail),
            "corpus": m.get("corpus_identity"), "problems": bad}


def o2_coverage(root, passing):
    """machine path -> passing records covering it; class id -> passing records executing it."""
    by_mnem, kind = collections.defaultdict(set), {}
    with open(os.path.join(root, "inventory/isa/cdna4/forms.jsonl")) as f:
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


def load_axioms(root, res):
    mods = sorted({lean_module(t["path"]) for t in res})
    subprocess.run(["lake", "build"] + mods, cwd=root, check=True, stdout=subprocess.DEVNULL)
    src = "".join(f"import {m}\n" for m in mods)
    src += "".join(f"#print axioms {t['thm']}\n" for t in res)
    with tempfile.TemporaryDirectory() as tmp:
        p = os.path.join(tmp, "V6Axioms.lean")
        with open(p, "w") as f:
            f.write(src)
        out = subprocess.run(["lake", "env", "lean", p], cwd=root, capture_output=True,
                             text=True).stdout
    ax = {}
    for m in re.finditer(r"'([\w.]+)' depends on axioms: \[(.*?)\]", out, re.S):
        ax[m.group(1)] = [a.strip() for a in m.group(2).split(",")]
    for m in re.finditer(r"'([\w.]+)' does not depend on any axioms", out):
        ax[m.group(1)] = []
    return ax


# ---- evaluation ----

def evaluate(root, o2_results, arch="cdna4"):
    if arch == "cdna5":
        return evaluate5(root)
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


def evaluate5(root):
    """`evaluate` for gfx1250: O1 of the cdna5 build, the cdna5 snapshot when p8-ffi5 has
    written it (else every shadow column pending), no O2 replay yet (machine paths pending)."""
    conf = arch_conf("cdna5")
    names = {}
    with open(os.path.join(root, conf["forms"])) as f:
        for line in f:
            r = json.loads(line)
            names[r["id"]] = r["mnemonic"]
    o1, o1_ident = load_o1(root, "cdna5")
    snap, snap_bad = load_snapshot(root, SNAPSHOT5)
    if snap is None:
        snap_bad = []
    ax = load_axioms(root, THEOREMS5)
    out = []
    for t in THEOREMS5:
        forms = []
        for fm in t["before"] + t["after"]:
            if fm not in forms:
                forms.append(fm)
        rows, missing, pend = [], [], []
        for fm in forms:
            cls, p = fm
            ok, o1t = o1_status(o1, fm)
            name = names.get(cls, "?")
            if not ok:
                missing.append(f"class {cls} {name} ({p}) not O1-passing")
            if snap is None:
                comp, mis, note = 0, 0, "pending (p8-ffi5): no gfx1250 shadow snapshot"
            else:
                comp, mis, note = shadow_of(snap, fm)
                if comp == 0:
                    missing.append(f"class {cls} {name} ({p}) never shadow-compared")
                if mis:
                    missing.append(f"class {cls} {name} ({p}) has {mis} shadow mismatches")
            rows.append((cls, name, p, o1t, comp, mis, note, 0))
        if snap is None:
            pend.append("p8-ffi5")
        mrows = [(mp, 0, []) for mp in t["mpaths"]]
        if t["mpaths"]:
            pend.append("p8-o2")
        axioms = ax.get(t["thm"])
        if missing:
            verdict = "Lean-only"
        elif pend:
            verdict = f"pending ({', '.join(pend)})"
        else:
            verdict = "applies to rocjitsu"
        out.append(dict(t, rows=rows, mrows=mrows, missing=missing, axioms=axioms,
                        verdict=verdict, pending=pend))
    o2 = {"passing": [], "records": 0, "fail": [], "corpus": None, "problems": []}
    info = {"o1": o1_ident, "snapshot": snap, "snapshot_bad": snap_bad, "o2": o2}
    return out, info


def render5(res, info):
    """The gfx1250 report (`render` with the gfx1250 inputs and the pending pieces)."""
    snap = info["snapshot"]
    o1 = info["o1"]
    if snap is None:
        shadow = (f"* Shadow counters: pending (p8-ffi5): no gfx1250 production shadow snapshot "
                  f"`{SNAPSHOT5}` yet.")
    else:
        roots = ", ".join(f"`{d}`" for d in snap.get("runs_roots", []))
        shadow = (f"* Shadow counters: the snapshot `{SNAPSHOT5}` ({len(snap.get('reports', []))} "
                  f"production shadow reports from the run roots {roots}), summed per class.")
    lines = [
        "# V6 on gfx1250: do the gfx1250 V5 equivalences apply to rocjitsu?", "",
        "Generated by `tools/v6_report.py --arch cdna5`; see `docs/v5.md` (\"V5 on gfx1250\") for "
        "the theorems and the rule, which is the gfx950 one: an issue-level theorem applies to "
        "rocjitsu when every form its regions use is O1-passing (current corpus identity, no stale "
        "row) and shadow-compared with zero mismatches; a machine-level theorem when, in addition, "
        "every machine path it uses is covered by a passing O2 fixture record replayed on the wave "
        "machine. A verdict is pending while a piece it needs does not exist yet: the gfx1250 "
        "shadow snapshot (p8-ffi5) or a Lean replay of the gfx1250 O2 fixtures (p8-o2).", "",
        f"* O1: `tools/isa_status.py` cdna5 path status; {o1['rows']} evidence rows of the pin, "
        f"{o1['stale']} stale.",
        shadow,
        "* O2: pending (p8-o2): no Lean replay of the gfx1250 region fixtures "
        "(`inventory/isa/cdna5/o2_fixtures`, cross-checked against `rj_region_run` only) on the "
        "wave machine yet.", "",
        "| theorem | level | PR or loop | verdict | axioms |", "|---|---|---|---|---|"]
    for t in res:
        ax = ", ".join(t["axioms"]) if t["axioms"] is not None else "?"
        lines.append(f"| `{t['thm']}` | {t['level']} | {subject(t)} | {t['verdict']} | {ax} |")
    lines.append("")
    for t in res:
        ax = ", ".join(t["axioms"]) if t["axioms"] is not None else "not reported"
        lines += [f"## PR #{t['pr']}: {t['title']} ({t['level']})", "",
                  f"`{t['thm']}` (`{t['path']}`)", "", f"**Axioms:** {ax}", "",
                  "| class | mnemonic | path | O1 | shadow compared | mismatched | note |",
                  "|---|---|---|---|---|---|---|"]
        for (cls, name, p, o1t, comp, mis, note, _) in t["rows"]:
            lines.append(f"| {cls} | {name} | {p} | {o1t} | {comp} | {mis} | {note} |")
        if t["level"] == "machine":
            lines += ["", "| machine path | O2 records | e.g. |", "|---|---|---|"]
            for (mp, n, eg) in t["mrows"]:
                lines.append(f"| {mp} | pending (p8-o2) | |")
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
                    "~/rjisa-builds/ffi-runs only")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    out = a.out or arch_conf(a.arch)["out"]
    if a.refresh_snapshot:
        refresh_snapshot(root, a.runs_root or [os.path.expanduser("~/rjisa-builds/ffi-runs")],
                         a.arch)
        return
    res, info = evaluate(root, a.o2_results, a.arch)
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
