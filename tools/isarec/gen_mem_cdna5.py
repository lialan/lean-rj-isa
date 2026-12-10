#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O1 memory oracle corpus for gfx1250 (cdna5; docs/plan.md §3 O1, Phase 8; docs/memory_oracle.md,
"cdna5 (gfx1250)"): generate, manifest, check.

The corpus covers the 370 memory classes of inventory/isa/cdna5/forms.jsonl (forms whose
`memory` is set: SMEM, VDS, VGLOBAL, VFLAT, VBUFFER, VSCRATCH) plus the two VIMAGE tensor-DMA
classes TENSOR_LOAD_TO_LDS / TENSOR_STORE_FROM_LDS (TENSOR_CLASSES), whose forms carry no
`memory` record although they move data between global memory and LDS. The class list is
derived from forms.jsonl alone; it does not depend on inventory/isa/cdna5/families.json. The
gfx1250 memory recorder (oracle/isarec/mem/cdna5, built by oracle/isarec/build_mem_cdna5.sh)
schedules and records each class's cases; this script writes the plan, runs the recorder in
parallel, writes one deterministic JSONL.gz shard per family chunk, and the manifest. Same scheme
as the cdna4 generator (tools/isarec/gen_mem_cdna4.py), separate files and identity.

  gen_mem.py --arch cdna5 run      [--jobs N] [--records DIR] [--manifest FILE]
  gen_mem.py --arch cdna5 check    [--regen] [--manifest-only] [--records DIR] [--manifest FILE]
  gen_mem.py --arch cdna5 fixtures                          rebuild the committed fixtures
  gen_mem.py --arch cdna5 check-results FILE [--manifest FILE]
  gen_mem.py --arch cdna5 plan     --out FILE               write the recorder plan
  gen_mem.py --arch cdna5 digest   [--records DIR]          sha256 of every shard

Identity. corpus_identity hashes everything the records depend on: forms.jsonl, this generator,
the gfx1250 memory recorder sources (which include the case generator), the plan, the corpus
seed, the rocjitsu build id, the compiler, and the target, address-space and arithmetic
environment. Every record carries it ("corpus"). results_identity adds the comparator options
(oracle/isarec/comparator_mem_cdna5.json) and the ordered shard list; replay results carry it.
`check` recomputes the identity from the working tree and refuses a manifest, record directory or
shard that does not match, including extra (stale) shard files, and requires the tensor classes
to still be tensor-DMA forms without a `memory` record. `check-results` refuses results from
another identity.

Environment: RJB (pinned rocjitsu build), ISAREC_MEM_CDNA5_BUILD (recorder build dir, default
~/rjisa-builds/isarec-mem-cdna5).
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

INPUTS = ["inventory/isa/cdna5/forms.jsonl"]
RECORDER_SRC = "oracle/isarec/mem/cdna5"
GENERATOR = "tools/isarec/gen_mem_cdna5.py"
COMPARATOR = "oracle/isarec/comparator_mem_cdna5.json"
MANIFEST = "inventory/isa/cdna5/o1_mem_manifest.json"
RECORDS = "oracle/isarec/records_mem_cdna5"
FIXTURES = "oracle/isarec/fixtures/cdna5/mem"
FIXTURE_MANIFEST = "oracle/isarec/fixtures/cdna5/mem/manifest.json"
BUILD_ENV = "ISAREC_MEM_CDNA5_BUILD"
BUILD_DEFAULT = "~/rjisa-builds/isarec-mem-cdna5"
BUILD_SCRIPT = "oracle/isarec/build_mem_cdna5.sh"
# VIMAGE tensor DMA (global <-> LDS through SGPR descriptors); forms.jsonl has memory = null.
TENSOR_CLASSES = {1447: ("TENSOR_LOAD_TO_LDS", 1), 1448: ("TENSOR_STORE_FROM_LDS", 0)}
SEED = 0x6D656D1250
SCHEMA = 1
CLASSES_PER_SHARD = 40
CLASSES_PER_JOB = 2
TARGET = {
    "arch": "cdna5",
    "target": "gfx1250",
    "wave": 32,
    "cu": {"num_wf_slots": 1, "isa_family": "Cdna5", "code_target": "GFX1250",
           "sgprs_per_wf": 128, "vgprs_per_wf": 1024, "lds_size_kb": 64,
           "memory_wait_diagnostics": "Off", "exec_mode": "FUNCTIONAL"},
    "dispatch": {"sgprs": 106, "vgprs": 1024, "accum_vgprs": 0, "wave_size": 32,
                 "vgpr_msb": "MODE[19:12] (dst, src0, src1, src2); register = number + 256 * bank"},
    "cpu_limit": "baseline",
    "code_pc": "0x100000",
    "trap_handler": {"tba": "0x200000", "tma": "0x300000"},
    "memory": {"vm": "GpuVm translated (not legacy), identity translation, 4 KiB pages",
               "vmid": 9, "global": {"base": "0x100000000", "pages": 16, "unmapped": [9],
                                     "read_only": [13]},
               "scratch": {"base": "0x200000000", "pages": 32, "swizzle": "dword, wave32",
                           "lane_size": 2048},
               "flat_private": "lane-encoded (address bits 56:52 = lane)",
               "shared_aperture": ["0x100000000000", "0x1000ffffffff"],
               "private_aperture": ["0x200000000000", "0x2000ffffffff"],
               "lds_bytes": 65536},
    "deferred_gate": {"control": "gate_deferred/K",
                      "engine": "recorder-owned ClusterLdsMulticastEngine returning Deferred",
                      "cluster_operations": "lds_targets: one target per selected rank < size; "
                                            "the issuing rank is this CU's workgroup",
                      "tail": "S_WAIT_ASYNCCNT 0",
                      "sequence": "issue, 2 steps, deliver + complete, step to the next pc"},
}
FP_ATOMICS = {"FADD", "FMIN", "FMAX", "FCMPSWAP", "PK_ADD_F16", "PK_ADD_BF16"}
FP_FORMAT = re.compile(r"F16|F32|F64|BF16|FP8|BF8|_F\d")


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
    print(f"gen_mem_cdna5.py: {msg}", file=sys.stderr)
    sys.exit(1)


# ---- plan ----

def family_of(f):
    """Shard family: the encoding; VGLOBAL async LDS transfers are VGLOBAL_LDS, tensor DMA is
    VIMAGE_TENSOR."""
    if f["id"] in TENSOR_CLASSES:
        return "VIMAGE_TENSOR"
    if f["encoding"] == "VGLOBAL" and "ASYNC" in f["mnemonic"]:
        return "VGLOBAL_LDS"
    return f["encoding"]


def tensor_form_errors(forms):
    """TENSOR_CLASSES must still name tensor-DMA forms without a `memory` record."""
    by_id = {f["id"]: f for f in forms}
    bad = []
    for cid, (mnemonic, _load) in sorted(TENSOR_CLASSES.items()):
        f = by_id.get(cid)
        if f is None or f["mnemonic"] != mnemonic or f["memory"] is not None:
            bad.append(f"class {cid} is not a {mnemonic} form without memory")
    return bad


def plan_classes(root):
    forms = load_jsonl(os.path.join(root, INPUTS[0]))
    out = []
    for f in forms:
        m = f["memory"]
        if m is None and f["id"] in TENSOR_CLASSES and f["mnemonic"] == TENSOR_CLASSES[f["id"]][0]:
            m = {"state": "TensorDmaState", "atomic_ops": [],
                 "is_load": [bool(TENSOR_CLASSES[f["id"]][1])]}
        if m is None:
            continue
        atomics = m["atomic_ops"]
        is_load = m["is_load"]
        fp = any(a in FP_ATOMICS for a in atomics) or "FORMAT" in f["mnemonic"] or any(
            FP_FORMAT.search(o["format"] or "") for o in f["operands"]) or any(
            t in (f.get("data_type") or "").upper() for t in ("F16", "F32", "F64", "BF16"))
        out.append({
            "id": f["id"],
            "class": f["class"],
            "mnemonic": f["mnemonic"],
            "encoding": f["encoding"],
            "opcode": -1 if f["opcode"] is None else f["opcode"],
            "family": family_of(f),
            "state": m["state"],
            "atomic": atomics[0] if atomics else "-",
            "is_load": 1 if is_load == [True] else 0 if is_load == [False] else -1,
            "fp": fp,
            "operands": [{"name": o["name"], "dir": o["dir"] or "-", "type": o["type"],
                          "size": int(o["size"]), "format": o["format"] or "-",
                          "implicit": bool(o["implicit"])} for o in f["operands"]],
        })
    return out


def plan_text(classes):
    lines = []
    for c in classes:
        lines.append("\t".join([
            "C", str(c["id"]), c["class"], c["mnemonic"], c["encoding"], str(c["opcode"]),
            c["family"], c["state"], c["atomic"], str(c["is_load"]), "1" if c["fp"] else "0"]))
        for o in c["operands"]:
            lines.append("\t".join([
                "O", o["name"], o["dir"], o["type"], str(o["size"]), o["format"],
                "1" if o["implicit"] else "0"]))
    return "\n".join(lines) + "\n"


# ---- identity ----

def recorder_sources_digest(root):
    src = os.path.join(root, RECORDER_SRC)
    names = sorted(n for n in os.listdir(src) if n.endswith((".cpp", ".h")))
    lines = "".join(f"{n} {sha256_file(os.path.join(src, n))}\n" for n in names)
    return sha256_bytes(lines.encode())


def build_dir():
    return os.environ.get(BUILD_ENV, os.path.expanduser(BUILD_DEFAULT))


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
            "gen_mem_cdna5.py": sha256_file(os.path.join(root, GENERATOR)),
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
        die(f"no recorder build at {bdir}: run {BUILD_SCRIPT}")
    b = json.load(open(path))
    if b["recorder_sources_sha256"] != recorder_sources_digest(root):
        die(f"stale recorder build at {bdir} (sources changed): run {BUILD_SCRIPT}")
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


def control_of(line):
    m = re.search(r'"control":"([^"]*)"', line)
    return m.group(1) if m else ""


def write_shards(classes, tmp, groups, out_dir, select=None):
    """Assemble per-family shards (chunks of CLASSES_PER_SHARD classes) from the group outputs.
    @p select(class_id, family, record_line) -> bool keeps a subset (fixtures)."""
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
                    if select is None or select(cid, family, line):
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


def coverage(classes, summaries):
    fam = collections.defaultdict(lambda: {"classes": 0, "exercised": 0, "records": 0})
    variants = collections.defaultdict(collections.Counter)
    not_exercised = []
    for c in classes:
        s = summaries.get(c["id"], {"recorded": 0, "skipped": {}, "variants": []})
        f = fam[c["family"]]
        f["classes"] += 1
        f["records"] += s["recorded"]
        if s["recorded"]:
            f["exercised"] += 1
        else:
            not_exercised.append({"class": c["id"], "mnemonic": c["mnemonic"],
                                  "reasons": s.get("skipped", {})})
        for v in s.get("variants", []):
            variants[c["family"]][v] += 1
    skipped = collections.Counter()
    for s in summaries.values():
        for k, v in s.get("skipped", {}).items():
            skipped[re.sub(r"class \d+", "class N", k)] += v
    return (dict(sorted(fam.items())), not_exercised, dict(sorted(skipped.items())),
            {k: dict(sorted(v.items())) for k, v in sorted(variants.items())})


def record_corpus(root, records_dir, jobs, select=None, class_ids=None):
    bdir = build_dir()
    b = load_build(bdir, root)
    ident, corpus_id, classes = corpus_identity(root, rjb_dir(), b)
    if class_ids is not None:
        classes = [c for c in classes if c["id"] in class_ids]
    tmp = tempfile.mkdtemp(prefix="isarec-mem-cdna5-")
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
    fam, not_ex, skipped, variants = coverage(classes, summaries)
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
        "variant_classes": variants,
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
    ident, corpus_id, classes = corpus_identity(root, rjb_dir(), fast)
    bad += tensor_form_errors(load_jsonl(os.path.join(root, INPUTS[0])))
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
        tmp = tempfile.mkdtemp(prefix="isarec-mem-cdna5-regen-")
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

# One class per recorder family: 263 S_LOAD_B32, 1261 DS_ADD_U32, 1539 GLOBAL_LOAD_B32,
# 1615 CLUSTER_LOAD_ASYNC_TO_LDS_B32 (with the deferred gate), 1472 FLAT_ATOMIC_CMPSWAP_B32,
# 1393 BUFFER_LOAD_B32, 1521 SCRATCH_STORE_B32, 1447 TENSOR_LOAD_TO_LDS.
FIXTURE_ALL = {263, 1261, 1539, 1615, 1472, 1393, 1521, 1447}
FIXTURE_FIRST = ("basic/0", "imm/0", "global/0", "addtid/0", "async/0", "flat_global/0",
                 "scratch_vaddr/0", "tensor/0")
FIXTURE_EDGES = ("fault_hole", "retry", "oob/0", "flat_lds/0", "flat_dds", "flat_private/0",
                 "global_saddr/1", "scratch_saddr", "scale_offset", "swizzle/0", "page_cross",
                 "same_addr", "exec_zero", "fp/3", "window", "noret", "misaligned", "lds_wrap",
                 "block_m0/1", "msb/3", "msb_span", "neg_ioffset", "tensor_oob/0")
FIXTURE_MISALIGNED = ("sdata_misaligned/0", "sbase_misaligned")  # P153 MISALIGNED_SCALAR_DATA


def fixture_select(cid, family, line):
    """Every scheduled case of one class per family (FIXTURE_ALL), every deferred-gate case, the
    misaligned SMEM data / descriptor cases of every class (FIXTURE_MISALIGNED), the first case
    of every 8th class, the bank-spanning case of every 8th class, and the edge variants
    (FIXTURE_EDGES) of every 24th class."""
    control = control_of(line)
    if cid in FIXTURE_ALL or control.startswith("gate_deferred/") or \
            control in FIXTURE_MISALIGNED:
        return True
    if control in FIXTURE_FIRST or control == "msb_span":
        return cid % 8 == 0
    return control in FIXTURE_EDGES and cid % 24 == 0


def main():
    argv = sys.argv[1:]
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["run", "check", "fixtures", "check-results", "plan", "digest"])
    ap.add_argument("results", nargs="?")
    ap.add_argument("--root", default=REPO)
    ap.add_argument("--records")
    ap.add_argument("--manifest")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--regen", action="store_true")
    ap.add_argument("--manifest-only", action="store_true")
    ap.add_argument("--classes", help="run: only these class ids (comma separated), for debugging")
    ap.add_argument("--out")
    a = ap.parse_args(argv)
    root = os.path.realpath(a.root)
    if a.cmd == "plan":
        with open(a.out, "w") as f:
            f.write(plan_text(plan_classes(root)))
        return
    if a.cmd == "digest":
        d = a.records or os.path.join(root, RECORDS)
        for n in sorted(x for x in os.listdir(d) if x.endswith(".jsonl.gz")):
            print(sha256_file(os.path.join(d, n)), n)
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
        ids = {int(x) for x in a.classes.split(",")} if a.classes else None
        t0 = time.time()
        ident, cid, classes, shards, summ, probe, build, rec_time = record_corpus(
            root, records, a.jobs, select=fixture_select if fixtures else None, class_ids=ids)
        note = ("fixtures: " + fixture_select.__doc__.split(".")[0]) if fixtures else \
            ("full corpus" if ids is None else "partial corpus (--classes)")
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
