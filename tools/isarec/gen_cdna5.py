#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O1 per-instruction oracle corpus for gfx1250 (cdna5): generate, manifest, check.

The cdna5 counterpart of gen_cdna4.py (same commands, same identity scheme, separate paths). It
covers every non-memory cdna5 class of inventory/isa/cdna5/forms.jsonl; the recorder
(oracle/isarec/src/cdna5, built by oracle/isarec/build_cdna5.sh) schedules and records each
class's cases on a one-wave gfx1250 compute unit.

  gen.py --arch cdna5 run      [--jobs N] [--records DIR] [--manifest FILE]
  gen.py --arch cdna5 check    [--regen] [--manifest-only] [--records DIR] [--manifest FILE]
  gen.py --arch cdna5 fixtures                        rebuild the committed fixtures
  gen.py --arch cdna5 check-results FILE [--manifest FILE]
  gen.py --arch cdna5 plan     --out FILE             write the recorder plan
  gen.py --arch cdna5 budgets  [--check]              (re)write tools/isarec/budgets/cdna5/*.json
  gen.py --arch cdna5 gate     [--records DIR]        gate witness observations (JSON lines)
  gen.py --arch cdna5 validate [--records DIR]        structural record checks (fixtures)

Identity: as gen_cdna4.py: the inputs (forms.jsonl, execspec.jsonl), this generator, the
recorder sources (oracle/isarec/src/cdna5), the plan (which carries the budgets), the corpus
seed, the rocjitsu build id, the compiler and the target.

Environment: RJB (pinned rocjitsu build), ISAREC_CDNA5_BUILD (recorder build dir, default
~/rjisa-builds/isarec-cdna5).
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
    "inventory/isa/cdna5/forms.jsonl",
    "inventory/isa/cdna5/execspec.jsonl",
]
RECORDER_SRC = "oracle/isarec/src/cdna5"
RECORDER_EXE = "isarec5"
GENERATOR = "tools/isarec/gen_cdna5.py"
COMPARATOR = "oracle/isarec/comparator_cdna5.json"
MANIFEST = "inventory/isa/cdna5/o1_manifest.json"
RECORDS = "oracle/isarec/records_cdna5"
FIXTURES = "oracle/isarec/fixtures/cdna5"
FIXTURE_MANIFEST = "oracle/isarec/fixtures/cdna5/manifest.json"
BUDGET_DIR = "tools/isarec/budgets/cdna5"
SEED = 0x01A5EC0D1250
SCHEMA = 1
CLASSES_PER_SHARD = 40
CLASSES_PER_JOB = 3
TARGET = {
    "arch": "cdna5",
    "target": "gfx1250",
    "wave": 32,
    "cu": {"num_wf_slots": 1, "sgprs_per_wf": 128, "vgprs_per_wf": 1024, "lds_size_kb": 64,
           "memory_wait_diagnostics": "Off", "exec_mode": "FUNCTIONAL"},
    "wave_alloc": {"sgprs": 106, "vgprs": 1024},
    "vgpr_msb": "MODE[19:12]",
    "cpu_limit": "baseline",
    "code_pc": "0x100000",
    "trap_handler": {"tba": "0x200000", "tma": "0x300000"},
}

# Budget kinds (oracle/isarec/src/cdna5/gen.cpp add_*_budget). A class takes the union of the
# kinds listed for it in tools/isarec/budgets/cdna5/*.json (file-name order); `budgets` rewrites
# those files from the rules in budget_rules().
#   valu   per-mode EXEC/EXEC_HI, write mask, modifiers, banks, MODE variants, TRAP_CTRL, issue
#   dpp    explicit DPP16 and DPP8 control dwords (path budget)
#   salu   SCC, 32/64-bit literals, special sources/destinations, EXEC_HI
#   sctrl  branches, HWREG ids, S_SET_VGPR_MSB values with the hazard latch, message ids, barriers
#   vopd   every VOPD/VOPD3 opcode pair (class 0)
#   wmma   WMMA/SWMMAC formats, modifiers, banks, bank-spanning tuples
#   px2    VOP3PX2 scale/matrix op pairs and formats (class 1260)
#   gate   the gate witnesses (sequences and wave32/bank-spanning callbacks)
BUDGET_KINDS = ["valu", "dpp", "salu", "sctrl", "vopd", "wmma", "px2", "gate"]
GATE_MNEMONICS = {
    "S_SETREG_IMM32_B32", "S_SETREG_B32", "S_SET_VGPR_MSB", "S_CBRANCH_EXECZ", "S_CBRANCH_EXECNZ",
    "S_CBRANCH_VCCZ", "S_CBRANCH_VCCNZ", "V_MOV_B64", "V_ADD_F64", "V_PK_ADD_F32", "V_LSHLREV_B64",
    "V_CMP_EQ_U32", "V_CMPX_EQ_U32", "S_AND_SAVEEXEC_B32", "V_CNDMASK_B32", "V_READFIRSTLANE_B32",
    "S_MOV_B32",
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
    print(f"gen_cdna5.py: {msg}", file=sys.stderr)
    sys.exit(1)


# ---- budgets ----

def is_wmma(f):
    return f["ir_encoding"] == "ENC_VOP3P" and f["mnemonic"].startswith(("V_WMMA", "V_SWMMAC"))


def is_px2(f):
    return f["encoding"] == "VOP3P" and f["ir_encoding"] is None


def budget_rules(forms):
    """{file stem: {class id: [kinds]}} from the class categories (the `budgets` command)."""
    out = {k: {} for k in BUDGET_KINDS}
    for f in forms:
        if f["memory"] is not None:
            continue
        cid, enc, mn = f["id"], f["encoding"], f["mnemonic"]
        valu = enc in ("VOP1", "VOP2", "VOPC", "VOP3", "VOP3P") and not is_wmma(f) and not is_px2(f)
        sctrl = (enc == "SOPP" or any(s in mn for s in ("GETREG", "SETREG", "BARRIER", "SENDMSG_RTN"))
                 and enc in ("SOP1", "SOPK", "SOPP"))
        if valu:
            out["valu"][cid] = ["valu"]
        if "dpp" in ((f.get("modifier_path") or {}).get("path") or ""):
            out["dpp"][cid] = ["dpp"]
        if enc in ("SOP1", "SOP2", "SOPC") and not sctrl:
            out["salu"][cid] = ["salu"]
        if sctrl:
            out["sctrl"][cid] = ["sctrl"]
        if enc == "VOPD":
            out["vopd"][cid] = ["vopd"]
        if is_wmma(f):
            out["wmma"][cid] = ["wmma"]
        if is_px2(f):
            out["px2"][cid] = ["px2"]
        if any(m in GATE_MNEMONICS for m in mn.split("|")):
            out["gate"][cid] = ["gate"]
    return out


def budget_text(table):
    return json.dumps({str(k): v for k, v in sorted(table.items())}, indent=1) + "\n"


def load_budgets(root):
    d = os.path.join(root, BUDGET_DIR)
    kinds = collections.defaultdict(list)
    for name in (sorted(os.listdir(d)) if os.path.isdir(d) else []):
        if not name.endswith(".json"):
            continue
        with open(os.path.join(d, name)) as f:
            table = json.load(f)
        for k, ks in sorted(table.items(), key=lambda kv: int(kv[0])):
            for x in ks:
                if x not in BUDGET_KINDS:
                    die(f"{BUDGET_DIR}/{name}: unknown budget kind {x}")
                if x not in kinds[int(k)]:
                    kinds[int(k)].append(x)
    return kinds


# ---- plan ----

FP_FORMAT = re.compile(r"F16|F32|F64|BF16|FP8|BF8|FP6|BF6|FP4|_F\d|F8")
IMPLICIT_TOKENS = [
    (re.compile(r"\bexec(_raw|_mask)?\(|exec_zero|SDST_EXEC|EXECZ|write_exec|OPR_EXEC"), "exec"),
    (re.compile(r"\bvcc(_mask|_raw)?\(|OPR_VCC|set_vcc|VCCZ"), "vcc"),
    (re.compile(r"\bm0\(|set_m0|SDST_M0"), "m0"),
    (re.compile(r"read_scc|write_scc|status_raw|SPECIAL_SCC"), "status"),
    (re.compile(r"dx10_clamp|ieee_mode|fp16_ovfl|fp_denorm|fp_round|mode_raw|vgpr_msb"), "mode"),
    (re.compile(r"trapsts|raise_alu|alu_causes|trap_ctrl"), "trapsts"),
    (re.compile(r"vgpr_write_mask"), "vgpr_write_mask"),
    (re.compile(r"\bttmp\("), "ttmp"),
    (re.compile(r"\.pc\b|OPR_PC|branch"), "pc"),
]


def family_of(f):
    if is_wmma(f) or is_px2(f):
        return "WMMA"
    return f["encoding"]


def operand_size(o):
    try:
        return int(o["size"])
    except (TypeError, ValueError):
        return 0  # an expression (VOP3PX2 operand sizes depend on the encoded formats)


def plan_classes(root):
    forms = load_jsonl(os.path.join(root, INPUTS[0]))
    execspec = load_jsonl(os.path.join(root, INPUTS[1]))
    budgets = load_budgets(root)
    bodies = collections.defaultdict(list)
    for e in execspec:
        bodies[e["id"]].append(e)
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
                "name": o["name"].rstrip("_"),
                "dir": o["dir"] or "-",
                "type": o["type"],
                "size": operand_size(o),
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
            "rejected_modes": [],
            "implicit": sorted(implicit),
            "budget": budgets.get(f["id"], []),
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
    return os.environ.get("ISAREC_CDNA5_BUILD", os.path.expanduser("~/rjisa-builds/isarec-cdna5"))


def rjb_dir():
    return os.environ.get("RJB", os.path.expanduser("~/rj-arith-upstream/build-rocjitsu-e74d2436"))


def rocjitsu_build_id(rjb):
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
            "gen_cdna5.py": sha256_file(os.path.join(root, GENERATOR)),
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
        die(f"no recorder build at {bdir}: run oracle/isarec/build_cdna5.sh")
    b = json.load(open(path))
    if b["recorder_sources_sha256"] != recorder_sources_digest(root):
        die(f"stale recorder build at {bdir} (sources changed): run oracle/isarec/build_cdna5.sh")
    if sha256_file(os.path.join(bdir, RECORDER_EXE)) != b["recorder_binary_sha256"]:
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
            body = [line for cid in chunk for line in lines_of[cid]
                    if select is None or select(cid, line)]
            if not body:
                continue
            name = f"{family}-{n // CLASSES_PER_SHARD:02d}.jsonl.gz"
            data = gzip_bytes("".join(body).encode())
            with open(os.path.join(out_dir, name), "wb") as f:
                f.write(data)
            shards.append({"path": name, "family": family, "classes": [chunk[0], chunk[-1]],
                           "records": len(body), "bytes": len(data), "sha256": sha256_bytes(data)})
    return shards, summaries


def coverage(classes, summaries):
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


def record_corpus(root, records_dir, jobs, select=None):
    bdir = build_dir()
    b = load_build(bdir, root)
    ident, corpus_id, classes = corpus_identity(root, rjb_dir(), b)
    tmp = tempfile.mkdtemp(prefix="isarec5-")
    try:
        plan_path = os.path.join(tmp, "plan.tsv")
        with open(plan_path, "w") as f:
            f.write(plan_text(classes))
        ids = [c["id"] for c in classes]
        groups = [ids[i:i + CLASSES_PER_JOB] for i in range(0, len(ids), CLASSES_PER_JOB)]
        t0 = time.time()
        run_jobs(os.path.join(bdir, RECORDER_EXE), plan_path, corpus_id, groups, tmp, jobs)
        elapsed = time.time() - t0
        if os.path.isdir(records_dir):
            for n in os.listdir(records_dir):
                if n.endswith(".jsonl.gz"):
                    os.remove(os.path.join(records_dir, n))
        shards, summaries = write_shards(classes, tmp, groups, records_dir, select)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    probe = json.loads(subprocess.run([os.path.join(bdir, RECORDER_EXE), "probe"],
                                      capture_output=True, text=True, check=True).stdout)
    return ident, corpus_id, classes, shards, summaries, probe, b, elapsed


def manifest_for(root, ident, corpus_id, classes, shards, summaries, probe, build, note):
    fam, not_ex, skipped = coverage(classes, summaries)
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
        tmp = tempfile.mkdtemp(prefix="isarec5-regen-")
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

FIXTURE_CONTROLS = ("issue", "mods/0", "dpp/0", "dpp8/0", "src_literal/0", "src_literal64/0",
                    "exec_zero", "exec_zero_hi_ones", "msb/0", "span/0", "span_end", "hazard",
                    "issue_hazard", "discard")
_SAMPLE_BUDGET_CLASS = {"valu": 32, "dpp": 48, "salu": 16, "sctrl": 4, "wmma": 4}
FIXTURE_MOVRELS = (349, 676)  # V_MOVRELS_B32 VOP1 / VOP3: DPP on a VGPR-only src0 (P151)


def fixture_select(cid, line):
    """A few thousand records: every gate witness; one sweep record for every 8th class; for
    every 24th class the issue, modifier, DPP16/DPP8, literal, EXEC=0 (with EXEC_HI set), VGPR-MSB,
    bank-spanning, hazard and discard records; of each budget kind, for a sample of its classes
    (every 32nd valu, 48th dpp, 16th salu, 4th sctrl and wmma class), every third budget control
    by its label index; every 6th VOPD pair and every VOP3PX2 budget record; the 64-bit
    region-crossing source records (P168) of every 4th class; the first DPP16 and DPP8 sweep
    records of V_MOVRELS_B32 (P151)."""
    m = re.search(r'"control":"([^"]*)","boundary":"([^"]*)","mode":(\d+)', line)
    control, mode = m.group(1), int(m.group(3))
    if control.startswith(("gate_", "px2_")):
        return True
    if control.startswith("src_special64_cross/"):
        return cid % 4 == 0
    if cid in FIXTURE_MOVRELS and control in ("dpp/0", "dpp8/0"):
        return True
    bm = re.fullmatch(r"([a-z0-9]+)_\w+/m\d/(\d+)(/\w+)?", control)
    if bm and bm.group(1) == "vopd":
        return int(bm.group(2)) % 6 == 0
    if bm and bm.group(1) in _SAMPLE_BUDGET_CLASS:
        return cid % _SAMPLE_BUDGET_CLASS[bm.group(1)] == 0 and int(bm.group(2)) % 3 == 0
    if mode != 7:
        return False
    if control == "sweep/0":
        return cid % 8 == 0
    return control in FIXTURE_CONTROLS and cid % 24 == 0


# ---- structural validation and gate report ----

def iter_records(records_dir):
    for n in sorted(os.listdir(records_dir)):
        if n.endswith(".jsonl.gz"):
            with gzip.open(os.path.join(records_dir, n), "rt") as f:
                for line in f:
                    yield n, json.loads(line)


def validate(records_dir):
    """Structural checks of every record: arch, wave32 VGPR hex, in-block register indices, the
    cdna5 frame/misc keys, sequence records carrying one decode and step per instruction."""
    bad = []
    frame_keys = ["pc", "exec", "vcc", "m0", "status", "mode", "trapsts", "flat_scratch",
                  "vgpr_write_mask", "trap_ctrl", "excp_flag_user_extra", "xnack_state_priv",
                  "xnack_mask", "sched_mode"]
    n = 0
    for shard, r in iter_records(records_dir):
        n += 1
        where = f"{shard}:{r.get('class')}:{r.get('index')}"
        if r.get("arch") != "cdna5":
            bad.append(f"{where}: arch {r.get('arch')}")
        for side in ("pre", "post"):
            st = r[side]
            if list(st["frame"]) != frame_keys:
                bad.append(f"{where}: {side} frame keys")
            if "setreg_msb_hazard" not in st["misc"]:
                bad.append(f"{where}: {side} misc lacks setreg_msb_hazard")
            for k, v in st["v"].items():
                if not 0 <= int(k) < 1024 or len(v) != 32 * 8:
                    bad.append(f"{where}: {side} VGPR {k}")
        for k, v in r["diff"]["v"].items():
            if not 0 <= int(k) < 1024 or len(v) != 32 * 8:
                bad.append(f"{where}: diff VGPR {k}")
        if r["boundary"] == "sequence":
            seq = r.get("sequence")
            if not seq or len(seq["decode"]) != len(seq["steps"]) or not seq["decode"]:
                bad.append(f"{where}: sequence decode/steps")
        if r["decode"]["id"] != r["class"]:
            bad.append(f"{where}: decoded as {r['decode']['id']}")
        if r["effects"]["load_mismatch"]:
            bad.append(f"{where}: load mismatch {r['effects']['load_mismatch']}")
        if len(bad) > 50:
            break
    return n, bad


def msb_banks(mode_hex):
    b = (int(mode_hex, 16) >> 12) & 0xff
    return {"dst": b & 3, "src0": (b >> 2) & 3, "src1": (b >> 4) & 3, "src2": (b >> 6) & 3}


def gate_report(records_dir):
    """One observation per gate witness record (native rocjitsu results)."""
    out = []
    for _shard, r in iter_records(records_dir):
        c = r["control"]
        if not c.startswith("gate_"):
            continue
        pre, post, diff = r["pre"], r["post"], r["diff"]
        o = {"class": r["class"], "mnemonic": r["mnemonic"], "control": c,
             "boundary": r["boundary"], "result": r["effects"]["result"],
             "exec_error": r["effects"]["exec_error"]}
        if r["boundary"] == "sequence":
            dst = [d for d in r["decl"] if d["name"] == "gate_vmov_dst"][0]["locs"]
            written = sorted(int(k) for k in diff["v"] if f"v{k}" in dst)
            o["sequence"] = [d["dis"] for d in r["sequence"]["decode"]]
            o["vmov_dst_written"] = written
            o["vmov_dst_bank"] = [w // 256 for w in written]
            o["mode_msb_after"] = msb_banks(post["frame"]["mode"])
            o["hazard_after_each_step"] = [s["setreg_msb_hazard"] for s in r["sequence"]["steps"]]
            o["runs"] = [s["run"] for s in r["sequence"]["steps"]]
        elif c.startswith("gate_span"):
            o["dis"] = r["decode"]["dis"]
            o["diff_vgprs"] = sorted(int(k) for k in diff["v"])
            o["decl"] = {d["name"]: d["locs"] for d in r["decl"] if d["kind"] == "vgpr"}
            # lane 0 of every declared source VGPR (pre) and every written VGPR (post)
            o["lane0_pre"] = {l: pre["v"][l[1:]][:8] for d in r["decl"] if d["kind"] == "vgpr"
                              and d["dir"] == "in" for l in d["locs"] if l[1:] in pre["v"]}
            o["lane0_post"] = {f"v{k}": v[:8] for k, v in sorted(diff["v"].items())}
        else:
            o["dis"] = r["decode"]["dis"]
            for k in ("exec", "vcc", "pc"):
                o[f"pre_{k}"] = pre["frame"][k]
                o[f"post_{k}"] = post["frame"][k]
        out.append(o)
    return out


def write_budgets(root, check_only):
    forms = load_jsonl(os.path.join(root, INPUTS[0]))
    tables = budget_rules(forms)
    d = os.path.join(root, BUDGET_DIR)
    os.makedirs(d, exist_ok=True)
    bad = []
    for stem, table in tables.items():
        p = os.path.join(d, stem + ".json")
        text = budget_text(table)
        if check_only:
            if not os.path.exists(p) or open(p).read() != text:
                bad.append(f"{BUDGET_DIR}/{stem}.json differs from the budget rules")
        else:
            with open(p, "w") as f:
                f.write(text)
    return bad


def main():
    argv = sys.argv[1:]
    if argv and argv[0] == "--check":
        argv[0] = "check"
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["run", "check", "fixtures", "check-results", "plan", "budgets",
                                    "gate", "validate"])
    ap.add_argument("results", nargs="?")
    ap.add_argument("--root", default=REPO)
    ap.add_argument("--records")
    ap.add_argument("--manifest")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--regen", action="store_true")
    ap.add_argument("--manifest-only", action="store_true")
    ap.add_argument("--check", dest="check_only", action="store_true")
    ap.add_argument("--out")
    a = ap.parse_args(argv)
    root = os.path.realpath(a.root)
    if a.cmd == "plan":
        with open(a.out, "w") as f:
            f.write(plan_text(plan_classes(root)))
        return
    if a.cmd == "budgets":
        bad = write_budgets(root, a.check_only)
        for b in bad:
            print(f"budgets: {b}")
        sys.exit(1 if bad else 0)
    if a.cmd == "gate":
        for o in gate_report(a.records or os.path.join(root, FIXTURES)):
            print(canonical(o))
        return
    if a.cmd == "validate":
        n, bad = validate(a.records or os.path.join(root, FIXTURES))
        for b in bad:
            print(f"validate: {b}")
        print(f"validate: {n} records, {len(bad)} problems")
        sys.exit(1 if bad or n == 0 else 0)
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
        note = ("fixtures: " + fixture_select.__doc__.split(";")[0]) if fixtures else "full corpus"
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
