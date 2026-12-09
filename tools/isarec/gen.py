#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O1 per-instruction oracle corpus (docs/plan.md §3 O1): generate, manifest, check.

The corpus covers every non-memory cdna4 class of inventory/isa/cdna4/forms.jsonl. The recorder
(oracle/isarec, built by oracle/isarec/build.sh) schedules and records each class's cases; this
script writes the plan, runs the recorder in parallel, writes one deterministic JSONL.gz shard per
encoding family chunk, and the manifest.

  gen.py run      [--jobs N] [--records DIR] [--manifest FILE]    record the corpus + manifest
  gen.py check    [--regen] [--manifest-only] [--records DIR] [--manifest FILE]
  gen.py fixtures                                                 rebuild the committed fixtures
  gen.py check-results FILE [--manifest FILE]                     results identity vs manifest
  gen.py plan     --out FILE                                      write the recorder plan
  gen.py --check  (= check)

Identity. corpus_identity hashes everything the records depend on: input files (forms.jsonl,
execspec.jsonl, arith_routes.jsonl), this generator, the recorder sources (which include the case
generator), the plan, the corpus seed, the rocjitsu build id, the compiler, and the target and
arithmetic environment. Every record carries it ("corpus"). results_identity adds the comparator
options and the ordered shard list; replay results carry it. `check` recomputes the identity
from the working tree and refuses a manifest, record directory or shard that does not match,
including extra (stale) shard files. `check-results` refuses results from another identity.

Environment: RJB (pinned rocjitsu build), ISAREC_BUILD (recorder build dir, default
~/rjisa-builds/isarec).
"""

import argparse
import collections
import gzip
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.realpath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(HERE, "..", "baseline"))
import build_harness as bh  # noqa: E402

INPUTS = [
    "inventory/isa/cdna4/forms.jsonl",
    "inventory/isa/cdna4/execspec.jsonl",
    "inventory/isa/cdna4/arith_routes.jsonl",
]
RECORDER_SRC = "oracle/isarec/src"
GENERATOR = "tools/isarec/gen.py"
COMPARATOR = "oracle/isarec/comparator.json"
MANIFEST = "inventory/isa/cdna4/o1_manifest.json"
RECORDS = "oracle/isarec/records"
FIXTURES = "oracle/isarec/fixtures"
FIXTURE_MANIFEST = "oracle/isarec/fixtures/manifest.json"

# Extra case budgets by class id, beyond the common schedule (the recorder's `schedule`):
#   pilot  every semantics mode on the paths the Lean pilot bodies (docs/pilot.md) distinguish:
#          EXEC = 0 ahead of the mode-3 rejection, sweeps and random sources per mode, VOP3
#          modifiers, MODE variants, a narrowed VGPR write mask, the issue boundary per mode.
#   vfp    (after pilot) MODE trap enables at both boundaries, MODE variants in mode 1, VOP3P
#          modifiers per mode, more VOP3 modifiers, write masks and TRAPSTS on entry.
# Every record of a class with a budget is also a fixture, except that the classes of a budget kind
# in SAMPLED_BUDGETS contribute a bounded sample (fixture_select).
BUDGETS = {
    127: ["pilot"],  # SAddU32Sop2
    265: ["pilot"],  # VMovB32Vop1
    551: ["pilot"],  # VAddF32Vop2
    805: ["pilot"],  # VAddF32Vop3
}
# Per-family budgets (Phase 2 units): tools/isarec/budgets/<family>.json maps a class id to its
# extra budget kinds, merged here in file-name order; a class has a budget in one place only.
BUDGET_DIR = "tools/isarec/budgets"
# Budget kinds whose classes contribute a bounded fixture sample (too many classes for all records).
SAMPLED_BUDGETS = {"vfp"}
# Path budget kinds: added to a class's own budget (not one in place of it); their records carry
# the label prefix `<kind>_` and are fixtures by a sample of their own (fixture_select).
#   dppsdwa  the DPP/SDWA modifier paths (tools/isarec/budgets/dppsdwa.json, gen.cpp
#            add_dppsdwa_budget)
PATH_BUDGETS = {"dppsdwa"}


def _load_family_budgets():
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    d = os.path.join(root, BUDGET_DIR)
    owner = {}
    for name in (sorted(os.listdir(d)) if os.path.isdir(d) else []):
        if not name.endswith(".json"):
            continue
        with open(os.path.join(d, name)) as f:
            table = json.load(f)
        for k, kinds in sorted(table.items(), key=lambda kv: int(kv[0])):
            cid = int(k)
            own = [x for x in kinds if x not in PATH_BUDGETS]
            have = BUDGETS.get(cid, [])
            if own and any(x not in PATH_BUDGETS for x in have):
                sys.exit(f"{BUDGET_DIR}/{name}: class {cid} already has a budget in "
                         f"{owner.get(cid, GENERATOR)}")
            if own:
                owner[cid] = f"{BUDGET_DIR}/{name}"
            BUDGETS[cid] = ([x for x in have if x not in PATH_BUDGETS] + own +
                            [x for x in have + list(kinds) if x in PATH_BUDGETS])


_load_family_budgets()
SEED = 0x01A5EC0D2026
SCHEMA = 1
CLASSES_PER_SHARD = 40
CLASSES_PER_JOB = 3
TARGET = {
    "arch": "cdna4",
    "target": "gfx950",
    "wave": 64,
    "cu": {"num_wf_slots": 1, "sgprs_per_wf": 112, "vgprs_per_wf": 256, "lds_size_kb": 64,
           "memory_wait_diagnostics": "Off", "exec_mode": "FUNCTIONAL"},
    "cpu_limit": "baseline",
    "code_pc": "0x100000",
    "trap_handler": {"tba": "0x200000", "tma": "0x300000"},
}


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def load_jsonl(path):
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def die(msg):
    print(f"gen.py: {msg}", file=sys.stderr)
    sys.exit(1)


# ---- plan ----

FP_FORMAT = re.compile(r"F16|F32|F64|BF16|FP8|BF8|FP6|BF6|FP4|_F\d|F8")
IMPLICIT_TOKENS = [
    (re.compile(r"\bexec(_raw|_mask)?\(|exec_zero|SDST_EXEC|EXECZ|write_exec"), "exec"),
    (re.compile(r"\bvcc(_mask|_raw)?\(|OPR_VCC|set_vcc|VCCZ"), "vcc"),
    (re.compile(r"\bm0\(|set_m0|SDST_M0"), "m0"),
    (re.compile(r"read_scc|write_scc|status_raw|SPECIAL_SCC"), "status"),
    (re.compile(r"dx10_clamp|ieee_mode|fp16_ovfl|fp_denorm|fp_round|mode_raw|gpr_idx"), "mode"),
    (re.compile(r"trapsts|raise_alu|alu_causes"), "trapsts"),
    (re.compile(r"vgpr_write_mask"), "vgpr_write_mask"),
    (re.compile(r"\bttmp\("), "ttmp"),
    (re.compile(r"\.pc\b|OPR_PC|branch"), "pc"),
]


def family_of(f):
    if f["ir_encoding"] in ("VOP3P_MFMA", None):
        return "MFMA"
    return f["encoding"]


def plan_classes(root):
    forms = load_jsonl(os.path.join(root, INPUTS[0]))
    execspec = load_jsonl(os.path.join(root, INPUTS[1]))
    routes = load_jsonl(os.path.join(root, INPUTS[2]))
    bodies = collections.defaultdict(list)
    for e in execspec:
        bodies[e["id"]].append(e)
    rejected = collections.defaultdict(set)
    for r in routes:
        for rt in r["routes"]:
            for m, v in rt["modes"].items():
                if v.get("path") == "rejected":
                    rejected[r["id"]].add(int(m))
    out = []
    for f in forms:
        if f["memory"] is not None:
            continue
        text = canonical([b.get("parts", []) for b in bodies[f["id"]]]) + canonical(f["operands"])
        implicit = {key for pat, key in IMPLICIT_TOKENS if pat.search(text)}
        modifier = (f.get("modifier_path") or {}).get("path") or "-"
        ops = []
        fp = False
        for o in f["operands"]:
            fmt = o["format"] or "-"
            if FP_FORMAT.search(fmt):
                fp = True
            ops.append({
                "name": o["name"],
                "dir": o["dir"] or "-",
                "type": o["type"],
                "size": int(o["size"]),
                "format": fmt,
                "implicit": bool(o["implicit"]),
            })
        if any(t in (f.get("data_type") or "").upper() for t in ("F16", "F32", "F64", "BF16")):
            fp = True
        if fp:
            implicit.add("mode")
        if f["encoding"].startswith("VOP"):
            implicit.add("exec")
        out.append({
            "id": f["id"],
            "class": f["class"],
            "mnemonic": f["mnemonic"],
            "encoding": f["encoding"],
            "ir_encoding": f["ir_encoding"] or "-",
            "opcode": -1 if f["opcode"] is None else f["opcode"],
            "kind": f["kind"] or "-",
            "other_kind": f["other_kind"] or "-",
            "modifier": modifier,
            "family": family_of(f),
            "fp": fp,
            "rejected_modes": sorted(rejected[f["id"]]),
            "implicit": sorted(implicit),
            "budget": BUDGETS.get(f["id"], []),
            "operands": ops,
        })
    return out


def plan_text(classes):
    lines = []
    for c in classes:
        lines.append("\t".join([
            "C", str(c["id"]), c["class"], c["mnemonic"], c["encoding"], c["ir_encoding"],
            str(c["opcode"]), c["kind"], c["other_kind"], c["modifier"], c["family"],
            "1" if c["fp"] else "0",
            ",".join(map(str, c["rejected_modes"])) or "-",
            ",".join(c["implicit"]) or "-",
            ",".join(c["budget"]) or "-",
        ]))
        for o in c["operands"]:
            lines.append("\t".join([
                "O", o["name"], o["dir"], o["type"], str(o["size"]), o["format"],
                "1" if o["implicit"] else "0",
            ]))
    return "\n".join(lines) + "\n"


# ---- identity ----

def recorder_sources_digest(root):
    src = os.path.join(root, RECORDER_SRC)
    names = sorted(n for n in os.listdir(src) if n.endswith((".cpp", ".h")))
    lines = "".join(f"{n} {sha256_file(os.path.join(src, n))}\n" for n in names)
    return sha256_bytes(lines.encode())


def build_dir():
    return os.environ.get("ISAREC_BUILD", os.path.expanduser("~/rjisa-builds/isarec"))


def rjb_dir():
    return os.environ.get("RJB", os.path.expanduser("~/rj-arith-upstream/build-rocjitsu-e74d2436"))


def rocjitsu_build_id(rjb):
    """Same digest as build_recorder.py: the linked rocjitsu inputs (no gtest/gmock)."""
    _rule, objects, variables = bh.link_statement(rjb)
    libs = bh.shlex.split(variables.get("LINK_LIBRARIES", ""))
    inputs = sorted((x, bh.sha256_file(os.path.join(rjb, x)))
                    for x in objects + [l for l in libs if not l.startswith("-")]
                    if not os.path.basename(x).startswith(("libgtest", "libgmock")))
    return sha256_bytes("".join(f"{p} {h}\n" for p, h in inputs).encode())


def compiler_version(rjb):
    compiler, _flags = bh.compile_flags(rjb)
    return subprocess.run([compiler, "--version"], capture_output=True, text=True,
                          check=True).stdout.splitlines()[0]


def corpus_identity(root, rjb, fast_build=None):
    """The fields every record depends on. @p fast_build: a build.json whose sources digest
    matches the tree, reused for the rocjitsu build id instead of rehashing $RJB."""
    classes = plan_classes(root)
    src_digest = recorder_sources_digest(root)
    if fast_build and fast_build.get("recorder_sources_sha256") == src_digest:
        build_id = fast_build["rocjitsu_build_id"]
    else:
        build_id = rocjitsu_build_id(rjb)
    ident = {
        "schema": SCHEMA,
        "inputs": {p: sha256_file(os.path.join(root, p)) for p in INPUTS},
        "generator": {
            "gen.py": sha256_file(os.path.join(root, GENERATOR)),
            "recorder_sources_sha256": src_digest,
            "plan_sha256": sha256_bytes(plan_text(classes).encode()),
            "seed": hex(SEED),
        },
        "rocjitsu_build_id": build_id,
        "toolchain": {"compiler": compiler_version(rjb)},
        "target": TARGET,
    }
    return ident, sha256_bytes(canonical(ident).encode())[:32], classes


def comparator_digest(root):
    return sha256_file(os.path.join(root, COMPARATOR))


def results_identity(corpus_id, comparator_sha, shards):
    return sha256_bytes(canonical({"corpus": corpus_id, "comparator": comparator_sha,
                                   "shards": [[s["path"], s["sha256"]] for s in shards]}).encode())[:32]


# ---- recording ----

def load_build(bdir, root):
    path = os.path.join(bdir, "build.json")
    if not os.path.exists(path):
        die(f"no recorder build at {bdir}: run oracle/isarec/build.sh")
    b = json.load(open(path))
    if b["recorder_sources_sha256"] != recorder_sources_digest(root):
        die(f"stale recorder build at {bdir} (sources changed): run oracle/isarec/build.sh")
    if sha256_file(os.path.join(bdir, "isarec")) != b["recorder_binary_sha256"]:
        die(f"recorder binary at {bdir} does not match its build.json: rebuild")
    return b


def run_jobs(exe, plan_path, corpus_id, groups, tmp, jobs):
    """Run the recorder over class groups; a crashed group is rerun with --isolate."""
    def one(k):
        ids = ",".join(map(str, groups[k]))
        out = os.path.join(tmp, f"g{k:04d}.jsonl")
        summ = os.path.join(tmp, f"g{k:04d}.sum")
        base = [exe, "record", "--plan", plan_path, "--seed", hex(SEED), "--corpus", corpus_id,
                "--classes", ids, "--out", out, "--summary", summ]
        r = subprocess.run(base, capture_output=True, text=True)
        if r.returncode != 0:
            r = subprocess.run(base + ["--isolate"], capture_output=True, text=True)
            if r.returncode != 0:
                return k, f"recorder failed on {ids}: {r.stderr[-2000:]}"
        return k, None

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        errors = [e for _k, e in pool.map(one, range(len(groups))) if e]
    if errors:
        die("\n".join(errors))


def gzip_bytes(data):
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, compresslevel=6, mtime=0) as g:
        g.write(data)
    return buf.getvalue()


def write_shards(classes, tmp, groups, out_dir, select=None):
    """Assemble per-family shards (chunks of CLASSES_PER_SHARD classes) from the group outputs.
    @p select(record_line_obj) -> bool keeps a subset (fixtures)."""
    lines_of = {}
    summaries = {}
    for k, g in enumerate(groups):
        recs = collections.defaultdict(list)
        with open(os.path.join(tmp, f"g{k:04d}.jsonl")) as f:
            for line in f:
                cid = int(line[line.index('"class":') + 8:line.index(',"mnemonic"')])
                recs[cid].append(line)
        for cid in g:
            lines_of[cid] = recs.get(cid, [])
        with open(os.path.join(tmp, f"g{k:04d}.sum")) as f:
            for line in f:
                s = json.loads(line)
                summaries[s["class"]] = s
    fam = collections.defaultdict(list)
    for c in classes:
        fam[c["family"]].append(c["id"])
    os.makedirs(out_dir, exist_ok=True)
    shards = []
    for family in sorted(fam):
        ids = sorted(fam[family])
        for n in range(0, len(ids), CLASSES_PER_SHARD):
            chunk = ids[n:n + CLASSES_PER_SHARD]
            body = []
            for cid in chunk:
                for line in lines_of[cid]:
                    if select is None or select(cid, line):
                        body.append(line)
            if not body:
                continue
            name = f"{family}-{n // CLASSES_PER_SHARD:02d}.jsonl.gz"
            data = gzip_bytes("".join(body).encode())
            with open(os.path.join(out_dir, name), "wb") as f:
                f.write(data)
            shards.append({"path": name, "family": family, "classes": [chunk[0], chunk[-1]],
                           "records": len(body), "bytes": len(data), "sha256": sha256_bytes(data)})
    return shards, summaries


def coverage(classes, summaries, shards):
    fam = collections.defaultdict(lambda: {"classes": 0, "exercised": 0, "records": 0})
    not_exercised = []
    for c in classes:
        s = summaries.get(c["id"], {"recorded": 0, "skipped": {}})
        f = fam[c["family"]]
        f["classes"] += 1
        f["records"] += s["recorded"]
        if s["recorded"]:
            f["exercised"] += 1
        else:
            not_exercised.append({"class": c["id"], "mnemonic": c["mnemonic"],
                                  "reasons": s.get("skipped", {})})
    skipped = collections.Counter()
    for s in summaries.values():
        for k, v in s.get("skipped", {}).items():
            skipped[re.sub(r"class \d+", "class N", k)] += v
    return dict(sorted(fam.items())), not_exercised, dict(sorted(skipped.items()))


def record_corpus(root, records_dir, jobs, select=None, class_ids=None):
    bdir = build_dir()
    b = load_build(bdir, root)
    ident, corpus_id, classes = corpus_identity(root, rjb_dir(), b)
    if class_ids is not None:
        classes = [c for c in classes if c["id"] in class_ids]
    tmp = tempfile.mkdtemp(prefix="isarec-")
    try:
        plan_path = os.path.join(tmp, "plan.tsv")
        with open(plan_path, "w") as f:
            f.write(plan_text(classes))
        ids = [c["id"] for c in classes]
        groups = [ids[i:i + CLASSES_PER_JOB] for i in range(0, len(ids), CLASSES_PER_JOB)]
        t0 = time.time()
        run_jobs(os.path.join(bdir, "isarec"), plan_path, corpus_id, groups, tmp, jobs)
        elapsed = time.time() - t0
        if os.path.isdir(records_dir):
            for n in os.listdir(records_dir):
                if n.endswith(".jsonl.gz"):
                    os.remove(os.path.join(records_dir, n))
        shards, summaries = write_shards(classes, tmp, groups, records_dir, select)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    probe = json.loads(subprocess.run([os.path.join(bdir, "isarec"), "probe"], capture_output=True,
                                      text=True, check=True).stdout)
    return ident, corpus_id, classes, shards, summaries, probe, b, elapsed


def manifest_for(root, ident, corpus_id, classes, shards, summaries, probe, build, note):
    fam, not_ex, skipped = coverage(classes, summaries, shards)
    comp = comparator_digest(root)
    return {
        "schema": SCHEMA,
        "note": note,
        "corpus_identity": corpus_id,
        "identity": ident,
        "comparator": {"path": COMPARATOR, "sha256": comp},
        "results_identity": results_identity(corpus_id, comp, shards),
        "recorder": {"binary_sha256": build["recorder_binary_sha256"],
                     "compiler_version": build["compiler_version"],
                     "compile_flags_sha256": sha256_bytes(canonical(build["compile_flags"]).encode())},
        "host_probe": probe,
        "totals": {"classes": len(classes), "records": sum(s["records"] for s in shards),
                   "shards": len(shards), "bytes": sum(s["bytes"] for s in shards)},
        "coverage": fam,
        "not_exercised": not_ex,
        "skipped_cases": skipped,
        "shards": shards,
    }


def write_json(path, obj):
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")


# ---- check ----

def check(root, manifest_path, records_dir, regen=False, manifest_only=False, jobs=None):
    """Return a list of violations (empty = ok)."""
    bad = []
    if not os.path.exists(manifest_path):
        return [f"missing manifest {manifest_path}"]
    m = json.load(open(manifest_path))
    bpath = os.path.join(build_dir(), "build.json")
    fast = json.load(open(bpath)) if os.path.exists(bpath) else None
    ident, corpus_id, _classes = corpus_identity(root, rjb_dir(), fast)
    old = m.get("identity", {})
    for key in sorted(set(ident) | set(old)):
        if canonical(ident.get(key)) != canonical(old.get(key)):
            if isinstance(ident.get(key), dict) and isinstance(old.get(key), dict):
                for k2 in sorted(set(ident[key]) | set(old[key])):
                    if canonical(ident[key].get(k2)) != canonical(old[key].get(k2)):
                        bad.append(f"identity changed: {key}.{k2}")
            else:
                bad.append(f"identity changed: {key}")
    if m.get("corpus_identity") != corpus_id and not bad:
        bad.append("corpus_identity does not match its identity fields")
    comp = comparator_digest(root)
    if m.get("comparator", {}).get("sha256") != comp:
        bad.append("comparator options changed since the manifest (results identity is stale)")
    if m.get("results_identity") != results_identity(m.get("corpus_identity"), comp, m.get("shards", [])):
        bad.append("results_identity does not match the comparator and shard list")
    if manifest_only:
        return bad
    if not os.path.isdir(records_dir):
        return bad + [f"records directory {records_dir} is missing"]
    listed = {s["path"] for s in m["shards"]}
    present = {n for n in os.listdir(records_dir) if n.endswith(".jsonl.gz")}
    for n in sorted(present - listed):
        bad.append(f"stale shard not in the manifest: {n}")
    for s in m["shards"]:
        p = os.path.join(records_dir, s["path"])
        if not os.path.exists(p):
            bad.append(f"missing shard {s['path']}")
            continue
        if sha256_file(p) != s["sha256"]:
            bad.append(f"shard {s['path']} sha256 differs from the manifest")
        n = 0
        with gzip.open(p, "rt") as f:
            for line in f:
                n += 1
                if f'"corpus":"{m["corpus_identity"]}"' not in line:
                    bad.append(f"shard {s['path']} record {n} has another corpus identity")
                    break
        if n != s["records"]:
            bad.append(f"shard {s['path']} has {n} records, manifest says {s['records']}")
    if regen and not bad:
        tmp = tempfile.mkdtemp(prefix="isarec-regen-")
        try:
            sel = fixture_select if m.get("note", "").startswith("fixtures") else None
            _i, _c, _cl, shards, _s, _p, _b, _e = record_corpus(root, tmp, jobs or os.cpu_count(),
                                                                select=sel)
            got = [[s["path"], s["sha256"], s["records"]] for s in shards]
            want = [[s["path"], s["sha256"], s["records"]] for s in m["shards"]]
            if got != want:
                bad.append("regenerated shards differ from the manifest")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    return bad


def check_results(root, manifest_path, results_path):
    """Results are reusable only under the identity of the current comparator options and the
    manifest's corpus and shard list."""
    m = json.load(open(manifest_path))
    r = json.load(open(results_path))
    current = results_identity(m.get("corpus_identity"), comparator_digest(root), m.get("shards", []))
    bad = []
    if m.get("results_identity") != current:
        bad.append("manifest results identity is stale (comparator options or shards changed)")
    if r.get("results_identity") != current:
        bad.append(f"results identity {r.get('results_identity')} != current {current}")
    return bad


# ---- fixtures ----

FIXTURE_CONTROLS = ("sweep/0", "issue", "mods/0", "dpp/0", "sdwa/0", "src_literal/0", "exec_zero")


def fixture_select(cid, line):
    """A few thousand records: one sweep record for every 8th class, for every 24th class the
    issue, modifier, DPP/SDWA, literal and EXEC=0 records, every record of the classes with a
    budget (BUDGETS), except that for the classes of a sampled budget kind (SAMPLED_BUDGETS) only
    the pilot sweep witnesses of modes 0 and 3 plus, for every 16th class, the first record of
    each budget control other than the MODE variants; of a path budget (PATH_BUDGETS) every
    ninth control of each class."""
    own = [k for k in BUDGETS.get(cid, ()) if k not in PATH_BUDGETS]
    sampled = any(k in SAMPLED_BUDGETS for k in own)
    if own and not sampled:
        return True
    m = re.search(r'"control":"([^"]*)","boundary":"([^"]*)","mode":(\d+)', line)
    control, mode = m.group(1), int(m.group(3))
    pm = re.fullmatch(r"(\w+?)_\w+/m\d/(\d+)", control)
    if pm and pm.group(1) in PATH_BUDGETS:
        return int(pm.group(2)) % 9 == cid % 9
    if sampled:
        if re.fullmatch(r"pilot_sweep/m[03]/0", control):
            return True
        if (cid % 16 == 0 and control.endswith("/0") and "_mode_" not in control and
                any(control.startswith(k + "_") for k in BUDGETS[cid])):
            return True
    if mode != 7:
        return False
    if control == "sweep/0":
        return cid % 8 == 0
    return control in FIXTURE_CONTROLS and cid % 24 == 0


def main():
    argv = sys.argv[1:]
    if argv and argv[0] == "--check":
        argv[0] = "check"
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["run", "check", "fixtures", "check-results", "plan"])
    ap.add_argument("results", nargs="?")
    ap.add_argument("--root", default=REPO)
    ap.add_argument("--records")
    ap.add_argument("--manifest")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--regen", action="store_true")
    ap.add_argument("--manifest-only", action="store_true")
    ap.add_argument("--out")
    a = ap.parse_args(argv)
    root = os.path.realpath(a.root)
    if a.cmd == "plan":
        with open(a.out, "w") as f:
            f.write(plan_text(plan_classes(root)))
        return
    if a.cmd == "check-results":
        bad = check_results(root, a.manifest or os.path.join(root, MANIFEST), a.results)
        for b in bad:
            print(f"check-results: {b}")
        sys.exit(1 if bad else 0)
    if a.cmd in ("run", "fixtures"):
        fixtures = a.cmd == "fixtures"
        records = a.records or os.path.join(root, FIXTURES if fixtures else RECORDS)
        mpath = a.manifest or os.path.join(root, FIXTURE_MANIFEST if fixtures else MANIFEST)
        t0 = time.time()
        ident, cid, classes, shards, summ, probe, build, rec_time = record_corpus(
            root, records, a.jobs, select=fixture_select if fixtures else None)
        note = ("fixtures: " + fixture_select.__doc__.split(".")[0]) if fixtures else "full corpus"
        man = manifest_for(root, ident, cid, classes, shards, summ, probe, build, note)
        write_json(mpath, man)
        t = man["totals"]
        print(f"{a.cmd}: {t['records']} records in {t['shards']} shards, {t['bytes']} bytes; "
              f"recording {rec_time:.0f}s, total {time.time() - t0:.0f}s; "
              f"not exercised {len(man['not_exercised'])}")
        return
    records = a.records or os.path.join(root, RECORDS)
    mpath = a.manifest or os.path.join(root, MANIFEST)
    bad = check(root, mpath, records, regen=a.regen, manifest_only=a.manifest_only, jobs=a.jobs)
    for b in bad:
        print(f"check: {b}")
    if not bad:
        print(f"check: ok ({os.path.relpath(mpath, root)})")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
