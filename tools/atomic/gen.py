#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Direct atomic oracle corpus (docs/atomic.md): plan, record, manifest, fixtures, check.

The harness (oracle/atomic/src, built by oracle/atomic/build.sh into $ATOMIC_BUILD) evaluates
the pinned rocjitsu atomic evaluators per lane exactly as each completion path of the memory
pipeline calls them. This script writes the plan (every operation x width x route x the request
flags the operation depends on, over boundary value sets and seeded random cases), runs the
harness in parallel, writes one deterministic JSONL.gz shard per operation and the manifest.
Same scheme as tools/isarec/gen.py: separate files and identity.

  gen.py run      [--jobs N] [--records DIR] [--manifest FILE]   record the corpus + manifest
  gen.py fixtures                                                 rebuild the committed fixtures
  gen.py check    [--regen] [--manifest-only] [--records DIR] [--manifest FILE]
  gen.py plan     --out FILE                                      write the harness plan

Identity. corpus_identity hashes everything the records depend on: this generator, the harness
sources, the plan, the seed, the cited upstream sources, the rocjitsu build id, the compiler and
its flags. Every record carries it ("corpus"). `check` recomputes it from the working tree and
refuses a manifest, record directory or shard that does not match, including extra shard files;
`--regen` re-records into a temporary directory and compares shard digests.

Fixtures (oracle/atomic/fixtures, committed): the `core` product jobs (every operation, width,
route and swept flag combination over the core boundary values) and the small random jobs, taken
verbatim from the corpus.

Environment: RJ (pinned emulation/rocjitsu), RJB (pinned rocjitsu build), ATOMIC_BUILD (harness
build dir, default ~/rjisa-builds/atomic).
"""

import argparse
import gzip
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.realpath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(HERE, "..", "baseline"))
import build_harness as bh  # noqa: E402

HARNESS_SRC = "oracle/atomic/src"
GENERATOR = "tools/atomic/gen.py"
MANIFEST = "inventory/isa/cdna4/atomic_manifest.json"
RECORDS = "oracle/atomic/records"
FIXTURES = "oracle/atomic/fixtures"
FIXTURE_MANIFEST = "oracle/atomic/fixtures/manifest.json"
SEED = 0x61746F6D2026
SCHEMA = 1
UPSTREAM = [
    "lib/rocjitsu/src/rocjitsu/vm/amdgpu/atomic_op.h",
    "lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/fp_mode.h",
    "lib/rocjitsu/src/rocjitsu/vm/amdgpu/lds_barrier_cell.h",
    "lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp",
    "lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h",
    "lib/util/include/util/data_types.h",
]

ROUTES = ["scalar", "global", "flat_lds", "lds"]
OPS = ["NONE", "SWAP", "CONDXCHG32", "CMPSWAP", "MSKOR", "ADD", "SUB", "SUB_CLAMP", "COND_SUB",
       "WRAP", "RSUB", "SMIN", "UMIN", "SMAX", "UMAX", "AND", "OR", "XOR", "INC", "DEC",
       "FCMPSWAP", "FADD", "PK_ADD_F16", "PK_ADD_BF16", "FMIN", "FMAX", "APPEND", "CONSUME",
       "BARRIER_ARRIVE", "ORDERED_ADD"]
FP = {"FADD", "FMIN", "FMAX", "FCMPSWAP"}
PACKED = {"PK_ADD_F16", "PK_ADD_BF16"}
RANDOM_SMALL = 32
RANDOM_LARGE = {"int": 2048, "fp": 4096, "packed": 8192}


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


def die(msg):
    print(f"atomic gen.py: {msg}", file=sys.stderr)
    sys.exit(1)


# ---- value sets ----

def f32(sign, exp, man):
    return (sign << 31) | (exp << 23) | man


def f64(sign, exp, man):
    return (sign << 63) | (exp << 52) | man


def half(bf16, sign, exp, man):
    return (sign << 15) | (exp << (7 if bf16 else 10)) | man


INT4_CORE = [0, 1, 2, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff, 0x00008000,
             0x0000ffff]
INT4_FULL = sorted(set(INT4_CORE + [3, 0x7f, 0x80, 0xff, 0x7fff, 0x10000, 0x7ffffffe, 0xffff8000,
                                    0xffff0000, 0x55555555, 0xaaaaaaaa, 0x12345678, 0xfff]))
INT8_CORE = [0, 1, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff,
             0xfffffffffffffffe, 0x00000000ffffffff, 0xffffffff00000000, 0x8000000080000000,
             0x7fffffff7fffffff, 0x0000000100000fff]
INT8_FULL = sorted(set(INT8_CORE + [
    2, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0x100000000, 0x8000000000000001,
    0x7ffffffffffffffe, 0x00000001ffffffff, 0x0000000500000fff, 0x0000000700000fff,
    0x0000000700000ffe, 0xfffffffe00000001, 0x8000000100000000, 0x5555555555555555,
    0xaaaaaaaaaaaaaaaa, 0x0123456789abcdef]))


def fp_values(fmt, core):
    if fmt == 4:
        e, m, mk = 0xff, 23, f32
    else:
        e, m, mk = 0x7ff, 52, f64
    q = 1 << (m - 1)
    vals = [
        mk(0, 0, 0), mk(1, 0, 0),                  # zeros
        mk(0, 0, (1 << m) - 1), mk(1, 0, 1),       # denormals
        mk(0, e >> 1, 0), mk(1, e - 1, (1 << m) - 1),  # 1.0, -max finite
        mk(0, e, 0), mk(1, e, 0),                  # infinities
        mk(0, e, q | 1), mk(1, e, q),              # quiet NaNs
        mk(0, e, q >> 1), mk(1, e, 1),             # signaling NaNs
    ]
    if core:
        return vals
    more = [
        mk(0, 0, 1), mk(1, 0, (1 << m) - 1),       # other denormals
        mk(0, 1, 0), mk(1, 1, 0), mk(0, 1, 1),     # smallest normals
        mk(1, e >> 1, 0), mk(0, e >> 1, 1), mk(0, e >> 1, q),  # -1, 1+ulp, 1.5
        mk(0, (e >> 1) + 1, 0),                    # 2.0
        mk(0, e - 1, (1 << m) - 1), mk(0, e - 1, (1 << m) - 2),  # max finite
        mk(0, (e >> 1) - m - 1, 0),                # half ulp of 1.0
        mk(0, (e >> 1) - m, 0),                    # ulp of 1.0
        mk(1, e, q | ((1 << m) - 1) >> 1), mk(0, e, (1 << m) - 1),  # NaN payloads
        mk(1, e, q - 1), mk(0, e, q | (1 << (m - 2))),
    ]
    return sorted(set(vals + more))


def half_values(bf16, core):
    e = 0xff if bf16 else 0x1f
    m = 7 if bf16 else 10
    q = 1 << (m - 1)
    h = lambda s, x, y: half(bf16, s, x, y)  # noqa: E731
    vals = [h(0, 0, 0), h(1, 0, 0), h(0, 0, (1 << m) - 1), h(1, 0, 1), h(0, e >> 1, 0),
            h(1, e - 1, (1 << m) - 1), h(0, e, 0), h(1, e, 0), h(0, e, q | 1), h(1, e, q),
            h(0, e, q >> 1), h(1, e, 1)]
    if core:
        return vals
    more = [h(0, 0, 1), h(0, 1, 0), h(1, 1, 1), h(0, e >> 1, 1), h(0, (e >> 1) - m - 1, 0),
            h(0, (e >> 1) - m, 0), h(0, e - 1, (1 << m) - 1), h(0, e - 1, (1 << m) - 2),
            h(0, e - 5, 0), h(0, e - 5, (1 << m) - 1), h(1, e, (1 << m) - 1), h(0, e, (1 << m) - 1)]
    return sorted(set(vals + more))


def packed_words(bf16, core):
    """Words whose low halves meet every half value and whose high halves meet them shifted."""
    v = half_values(bf16, core)
    k = len(v)
    return [(v[(i * 5 + 3) % k] << 16) | v[i] for i in range(k)]


def value_sets():
    return {
        "int4.core": INT4_CORE, "int4.full": INT4_FULL,
        "int8.core": INT8_CORE, "int8.full": INT8_FULL,
        "fp4.core": fp_values(4, True), "fp4.full": fp_values(4, False),
        "fp8.core": fp_values(8, True), "fp8.full": fp_values(8, False),
        "f16.core": packed_words(False, True), "f16.full": packed_words(False, False),
        "bf16.core": packed_words(True, True), "bf16.full": packed_words(True, False),
    }


def set_family(op, esz):
    if op in FP:
        return f"fp{esz}"
    if op in PACKED and esz == 4:
        return "bf16" if op == "PK_ADD_BF16" else "f16"
    return f"int{esz}"


# ---- plan ----

class Rng:
    """splitmix64, for the irrelevant request flags of each job and the job seeds."""

    def __init__(self, seed):
        self.s = seed

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        return z ^ (z >> 31)


DEFAULT_CFG = {"denorm": 3, "lds_denorm": 3, "packed_denorm": 3, "legacy": 1, "snan_wins": 0,
               "snf": 0}


def swept(route, op):
    """The request flags the evaluator of (route, op) reads, with the values to sweep."""
    dkey = "denorm" if route == "global" else "lds_denorm"
    if route == "scalar":
        return {}
    if op == "FADD":
        return {dkey: range(4), **({"snf": range(2)} if route == "global" else {})}
    if op in ("FMIN", "FMAX"):
        return {dkey: range(4), "legacy": range(2), "snan_wins": range(2)}
    if op == "FCMPSWAP":
        return {dkey: range(4)}
    if op in PACKED:
        return {"snf": range(2)} if route == "global" else {"packed_denorm": range(4)}
    return {}


def configs(route, op, rng):
    """Every combination of the swept flags; the other flags are random per configuration (the
    evaluator must ignore them). Operations without swept flags get the defaults and one random
    configuration."""
    sw = swept(route, op)
    combos = [{}]
    for k, vals in sw.items():
        combos = [dict(c, **{k: v}) for c in combos for v in vals]
    out = []
    for c in combos:
        r = {"denorm": rng.next() % 4, "lds_denorm": rng.next() % 4,
             "packed_denorm": rng.next() % 4, "legacy": rng.next() % 2,
             "snan_wins": rng.next() % 2, "snf": rng.next() % 2}
        r.update(c)
        out.append(r)
    if not sw:
        out = [dict(DEFAULT_CFG), out[0]]
    return out


def plan_jobs():
    rng = Rng(SEED)
    jobs = []
    for op in OPS:
        for esz in (4, 8):
            fam = set_family(op, esz)
            kind = "fp" if op in FP else "packed" if fam in ("f16", "bf16") else "int"
            for route in ROUTES:
                sw = bool(swept(route, op))
                cfgs = configs(route, op, rng)
                for ci, cfg in enumerate(cfgs):
                    base = {"route": route, "op": op, "esz": esz, "cfg": cfg}
                    # Operations without swept flags: products on the default configuration,
                    # random cases on the random one.
                    if sw or ci == 0:
                        jobs.append(dict(base, kind="product", set=f"{fam}.core", seed=0,
                                         count=0, fixture=True))
                        jobs.append(dict(base, kind="product", set=f"{fam}.full", seed=0,
                                         count=0, fixture=False))
                    if sw or ci == len(cfgs) - 1:
                        jobs.append(dict(base, kind="random", set="-", seed=rng.next(),
                                         count=RANDOM_SMALL, fixture=True))
                        jobs.append(dict(base, kind="random", set="-", seed=rng.next(),
                                         count=RANDOM_LARGE[kind], fixture=False))
    for i, j in enumerate(jobs):
        j["id"] = i
    return jobs


def plan_text(jobs):
    lines = []
    for name, vals in value_sets().items():
        lines.append("\t".join(["V", name] + [format(v, "x") for v in vals]))
    for j in jobs:
        c = j["cfg"]
        lines.append("\t".join(map(str, [
            "J", j["id"], j["route"], j["op"], j["esz"], c["denorm"], c["lds_denorm"],
            c["packed_denorm"], c["legacy"], c["snan_wins"], c["snf"], j["kind"], j["set"],
            format(j["seed"], "x"), j["count"]])))
    return "\n".join(lines) + "\n"


# ---- identity ----

def build_dir():
    return os.environ.get("ATOMIC_BUILD", os.path.expanduser("~/rjisa-builds/atomic"))


def rjb_dir():
    return os.environ.get("RJB", os.path.expanduser("~/rj-arith-upstream/build-rocjitsu-e74d2436"))


def rj_dir():
    return os.environ.get("RJ", os.path.expanduser(
        "~/rj-arith-upstream/rocm-systems/emulation/rocjitsu"))


def harness_sources_digest(root):
    src = os.path.join(root, HARNESS_SRC)
    names = sorted(n for n in os.listdir(src) if n.endswith((".cpp", ".h")))
    lines = "".join(f"{n} {sha256_file(os.path.join(src, n))}\n" for n in names)
    return sha256_bytes(lines.encode())


def rocjitsu_build_id(rjb):
    _rule, objects, variables = bh.link_statement(rjb)
    libs = bh.shlex.split(variables.get("LINK_LIBRARIES", ""))
    inputs = sorted((x, bh.sha256_file(os.path.join(rjb, x)))
                    for x in objects + [l for l in libs if not l.startswith("-")]
                    if not os.path.basename(x).startswith(("libgtest", "libgmock")))
    return sha256_bytes("".join(f"{p} {h}\n" for p, h in inputs).encode())


def code_flags(rjb):
    """The compiler and the code-generation flags (include paths dropped)."""
    compiler, flags = bh.compile_flags(rjb)
    out, skip = [], False
    for f in flags:
        if skip:
            skip = False
            continue
        if f in ("-isystem", "-include"):
            skip = True
            continue
        if f.startswith(("-I", "-isystem")):
            continue
        out.append(f)
    version = subprocess.run([compiler, "--version"], capture_output=True, text=True,
                             check=True).stdout.splitlines()[0]
    return version, out


def corpus_identity(root, rjb, rj, fast_build=None):
    jobs = plan_jobs()
    src_digest = harness_sources_digest(root)
    if fast_build and fast_build.get("harness_sources_sha256") == src_digest:
        build_id = fast_build["rocjitsu_build_id"]
    else:
        build_id = rocjitsu_build_id(rjb)
    version, flags = code_flags(rjb)
    ident = {
        "schema": SCHEMA,
        "generator": {
            "gen.py": sha256_file(os.path.join(root, GENERATOR)),
            "harness_sources_sha256": src_digest,
            "plan_sha256": sha256_bytes(plan_text(jobs).encode()),
            "seed": hex(SEED),
        },
        "upstream": {p: sha256_file(os.path.join(rj, p)) for p in UPSTREAM},
        "rocjitsu_build_id": build_id,
        "toolchain": {"compiler": version, "flags": flags},
    }
    return ident, sha256_bytes(canonical(ident).encode())[:32], jobs


# ---- recording ----

def load_build(bdir, root):
    path = os.path.join(bdir, "build.json")
    if not os.path.exists(path):
        die(f"no harness build at {bdir}: run oracle/atomic/build.sh")
    b = json.load(open(path))
    if b["harness_sources_sha256"] != harness_sources_digest(root):
        die(f"stale harness build at {bdir} (sources changed): run oracle/atomic/build.sh")
    if sha256_file(os.path.join(bdir, "atomic_oracle")) != b["harness_binary_sha256"]:
        die(f"harness binary at {bdir} does not match its build.json: rebuild")
    return b


def gzip_bytes(data):
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, compresslevel=9, mtime=0) as g:
        g.write(data)
    return buf.getvalue()


def record(root, jobs_n, out_dir, manifest_path):
    rjb, rj = rjb_dir(), rj_dir()
    b = load_build(build_dir(), root)
    ident, corpus_id, jobs = corpus_identity(root, rjb, rj, b)
    exe = os.path.join(build_dir(), "atomic_oracle")
    with tempfile.TemporaryDirectory() as tmp:
        plan_path = os.path.join(tmp, "plan.tsv")
        with open(plan_path, "w") as f:
            f.write(plan_text(jobs))
        chunks = [(k, min(k + 63, len(jobs) - 1)) for k in range(0, len(jobs), 64)]

        def one(ch):
            out = os.path.join(tmp, f"c{ch[0]:06d}.jsonl")
            r = subprocess.run([exe, "--plan", plan_path, "--corpus", corpus_id, "--jobs",
                                f"{ch[0]}-{ch[1]}", "--out", out], capture_output=True, text=True)
            return None if r.returncode == 0 else f"harness failed on {ch}: {r.stderr[-2000:]}"

        with ThreadPoolExecutor(max_workers=jobs_n) as pool:
            errors = [e for e in pool.map(one, chunks) if e]
        if errors:
            die("\n".join(errors))
        lines = []
        for ch in chunks:
            with open(os.path.join(tmp, f"c{ch[0]:06d}.jsonl")) as f:
                lines.extend(f.readlines())
    if len(lines) != len(jobs):
        die(f"harness wrote {len(lines)} records for {len(jobs)} jobs")
    write_corpus(ident, corpus_id, jobs, lines, out_dir, manifest_path, select=None)


def write_corpus(ident, corpus_id, jobs, lines, out_dir, manifest_path, select):
    by_op = {}
    for j, line in zip(jobs, lines):
        if select is not None and not select(j):
            continue
        by_op.setdefault(j["op"], []).append((j, line))
    if os.path.isdir(out_dir):
        for n in os.listdir(out_dir):
            if n.endswith(".jsonl.gz"):
                os.remove(os.path.join(out_dir, n))
    os.makedirs(out_dir, exist_ok=True)
    shards, counts = [], {}
    for op in OPS:
        items = by_op.get(op, [])
        if not items:
            continue
        body = "".join(line for _j, line in items)
        cases = 0
        for j, line in items:
            n = json.loads(line)["n"]
            cases += n
            key = f"{op}/{j['esz']}/{j['route']}"
            counts[key] = counts.get(key, 0) + n
        name = f"{op}.jsonl.gz"
        data = gzip_bytes(body.encode())
        with open(os.path.join(out_dir, name), "wb") as f:
            f.write(data)
        shards.append({"path": name, "op": op, "records": len(items), "cases": cases,
                       "bytes": len(data), "sha256": sha256_bytes(data)})
    manifest = {
        "schema": SCHEMA,
        "corpus": corpus_id,
        "identity": ident,
        "records": sum(s["records"] for s in shards),
        "cases": sum(s["cases"] for s in shards),
        "shards": shards,
        "counts": dict(sorted(counts.items())),
    }
    with open(manifest_path, "w") as f:
        json.dump(manifest, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"{os.path.relpath(manifest_path, REPO)}: {manifest['records']} records, "
          f"{manifest['cases']} cases in {len(shards)} shards, "
          f"{sum(s['bytes'] for s in shards)} bytes")


def read_lines(records_dir, manifest):
    lines = []
    for s in manifest["shards"]:
        with gzip.open(os.path.join(records_dir, s["path"]), "rt") as f:
            lines.extend(f.readlines())
    return lines


# ---- checks ----

def check(root, records_dir, manifest_path, regen, manifest_only):
    if not os.path.exists(manifest_path):
        die(f"no manifest {manifest_path}")
    m = json.load(open(manifest_path))
    b = None
    bpath = os.path.join(build_dir(), "build.json")
    if os.path.exists(bpath):
        b = json.load(open(bpath))
    ident, corpus_id, _jobs = corpus_identity(root, rjb_dir(), rj_dir(), b)
    if m["identity"] != ident or m["corpus"] != corpus_id:
        diff = [k for k in ident if m["identity"].get(k) != ident[k]]
        die(f"{manifest_path}: identity does not match the tree (fields {diff}): regenerate")
    print(f"{os.path.relpath(manifest_path, root)}: identity {corpus_id} matches the tree")
    if manifest_only:
        return
    names = {n for n in os.listdir(records_dir) if n.endswith(".jsonl.gz")}
    want = {s["path"] for s in m["shards"]}
    if names != want:
        die(f"{records_dir}: shard files {sorted(names ^ want)} differ from the manifest")
    for s in m["shards"]:
        if sha256_file(os.path.join(records_dir, s["path"])) != s["sha256"]:
            die(f"{s['path']}: digest differs from the manifest")
    print(f"{os.path.relpath(records_dir, root)}: {len(want)} shards match the manifest")
    if regen:
        with tempfile.TemporaryDirectory() as tmp:
            record(root, os.cpu_count() or 4, tmp, os.path.join(tmp, "manifest.json"))
            m2 = json.load(open(os.path.join(tmp, "manifest.json")))
            if [s["sha256"] for s in m2["shards"]] != [s["sha256"] for s in m["shards"]]:
                die("re-recorded shards differ from the manifest")
        print("re-recorded corpus matches the manifest")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    r.add_argument("--records", default=RECORDS)
    r.add_argument("--manifest", default=MANIFEST)
    sub.add_parser("fixtures")
    c = sub.add_parser("check")
    c.add_argument("--regen", action="store_true")
    c.add_argument("--manifest-only", action="store_true")
    c.add_argument("--records", default=RECORDS)
    c.add_argument("--manifest", default=MANIFEST)
    p = sub.add_parser("plan")
    p.add_argument("--out", required=True)
    a = ap.parse_args()
    os.chdir(REPO)
    if a.cmd == "run":
        record(REPO, a.jobs, os.path.join(REPO, a.records), os.path.join(REPO, a.manifest))
    elif a.cmd == "fixtures":
        m = json.load(open(MANIFEST))
        b = load_build(build_dir(), REPO)
        ident, corpus_id, jobs = corpus_identity(REPO, rjb_dir(), rj_dir(), b)
        if m["corpus"] != corpus_id:
            die("the corpus manifest is stale: gen.py run first")
        lines = read_lines(RECORDS, m)
        if len(lines) != len(jobs):
            die("the corpus records do not match the plan: gen.py run first")
        write_corpus(ident, corpus_id, jobs, lines, FIXTURES, FIXTURE_MANIFEST,
                     select=lambda j: j["fixture"])
    elif a.cmd == "check":
        check(REPO, os.path.join(REPO, a.records), os.path.join(REPO, a.manifest), a.regen,
              a.manifest_only)
    elif a.cmd == "plan":
        with open(a.out, "w") as f:
            f.write(plan_text(plan_jobs()))


if __name__ == "__main__":
    main()
