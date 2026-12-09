#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Direct buffer-format oracle corpus (docs/buffmt.md): generate, manifest, check.

The oracle (oracle/buffmt/src, built by oracle/buffmt/build.sh) calls the pinned rocjitsu
buffer-format functions on generated inputs, one kind at a time; this script runs the kinds in
parallel, writes deterministic JSONL.gz shards per kind and the manifest.

  gen.py run      [--jobs N] [--records DIR] [--manifest FILE]   record the full corpus + manifest
  gen.py fixtures                                                rebuild the committed fixtures
  gen.py check    [--regen] [--manifest-only] [--records DIR] [--manifest FILE]
  gen.py check-results FILE [--manifest FILE]                    results identity vs manifest

Identity. corpus_identity hashes everything the records depend on: this generator, the oracle
sources (which hold the case generators), the seed, the kind list, the rocjitsu build id and the
compiler. Every record carries it ("corpus"). results_identity adds the ordered shard list; the
Lean replay (isatest_buffmt) writes it into its results. `check` recomputes the identity from the
working tree and refuses a manifest, record directory or shard that does not match, including
extra (stale) shard files.

Fixtures (oracle/buffmt/fixtures, committed): the boundary records ("set": "b") of the GFX9
numbering (cdna4) and of the numbering-independent kinds, and the D16 completion records of the
gfx908 CU; the exhaustive ("x") and random ("r") records and the other numberings' boundary
records are in the full corpus only (oracle/buffmt/records, gitignored).

Environment: RJB (pinned rocjitsu build), BUFFMT_BUILD (oracle build dir, default
~/rjisa-builds/buffmt).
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

ORACLE_SRC = "oracle/buffmt/src"
GENERATOR = "tools/buffmt/gen.py"
MANIFEST = "inventory/isa/cdna4/buffmt_manifest.json"
RECORDS = "oracle/buffmt/records"
FIXTURES = "oracle/buffmt/fixtures"
FIXTURE_MANIFEST = "oracle/buffmt/fixtures/manifest.json"
KINDS = ["decode", "f16", "f32to16", "unorm", "ucomp", "load", "store", "prep", "cload", "cstore"]
SEED = 0xB0FF3A7D2026
SCHEMA = 1
RECORDS_PER_SHARD = 20000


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
    print(f"gen.py: {msg}", file=sys.stderr)
    sys.exit(1)


def build_dir():
    return os.environ.get("BUFFMT_BUILD", os.path.expanduser("~/rjisa-builds/buffmt"))


def rjb_dir():
    return os.environ.get("RJB", os.path.expanduser("~/rj-arith-upstream/build-rocjitsu-e74d2436"))


def oracle_sources_digest(root):
    src = os.path.join(root, ORACLE_SRC)
    names = sorted(n for n in os.listdir(src) if n.endswith((".cpp", ".h")))
    return sha256_bytes("".join(f"{n} {sha256_file(os.path.join(src, n))}\n" for n in names).encode())


def rocjitsu_build_id(rjb):
    """Same digest as build.py: the linked rocjitsu inputs (no gtest/gmock)."""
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
    src_digest = oracle_sources_digest(root)
    if fast_build and fast_build.get("oracle_sources_sha256") == src_digest:
        build_id = fast_build["rocjitsu_build_id"]
    else:
        build_id = rocjitsu_build_id(rjb)
    ident = {
        "schema": SCHEMA,
        "generator": {"gen.py": sha256_file(os.path.join(root, GENERATOR)),
                      "oracle_sources_sha256": src_digest, "seed": hex(SEED), "kinds": KINDS},
        "rocjitsu_build_id": build_id,
        "toolchain": {"compiler": compiler_version(rjb)},
        "target": {"arch": "cdna4", "target": "gfx950", "numbering": "gfx9",
                   "also": ["rdna1", "rdna2", "gfx11 numberings", "gfx908 CU (no SRAM ECC)"]},
    }
    return ident, sha256_bytes(canonical(ident).encode())[:32]


def results_identity(corpus_id, shards):
    return sha256_bytes(canonical({"corpus": corpus_id,
                                   "shards": [[s["path"], s["sha256"]] for s in shards]}).encode())[:32]


def load_build(bdir, root):
    path = os.path.join(bdir, "build.json")
    if not os.path.exists(path):
        die(f"no oracle build at {bdir}: run oracle/buffmt/build.sh")
    b = json.load(open(path))
    if b["oracle_sources_sha256"] != oracle_sources_digest(root):
        die(f"stale oracle build at {bdir} (sources changed): run oracle/buffmt/build.sh")
    if sha256_file(os.path.join(bdir, "buffmt")) != b["oracle_binary_sha256"]:
        die(f"oracle binary at {bdir} does not match its build.json: rebuild")
    return b


def gzip_bytes(data):
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", compresslevel=6, fileobj=buf, mtime=0) as g:
        g.write(data)
    return buf.getvalue()


FIELD = re.compile(r'"k":"([a-z0-9]+)","set":"([bxr])"')


def fixture_select(line):
    """Boundary records of the GFX9 numbering and the numbering-independent kinds; the D16
    completion records of the gfx908 CU."""
    m = FIELD.search(line)
    kind, sset = m.group(1), m.group(2)
    if sset != "b":
        return False
    if kind in ("load", "store"):
        return '"enc":0,' in line
    if kind == "cload":
        return '"ovr"' not in line and ('"ecc":true' in line or '"d16":true' in line)
    return True


def record(root, out_dir, jobs, select=None):
    bdir = build_dir()
    b = load_build(bdir, root)
    ident, corpus_id = corpus_identity(root, rjb_dir(), b)
    tmp = tempfile.mkdtemp(prefix="buffmt-")
    try:
        exe = os.path.join(bdir, "buffmt")

        def one(kind):
            out = os.path.join(tmp, f"{kind}.jsonl")
            r = subprocess.run([exe, "record", "--kind", kind, "--seed", hex(SEED), "--corpus",
                                corpus_id, "--out", out], capture_output=True, text=True)
            return kind, (None if r.returncode == 0 else r.stderr[-2000:])

        t0 = time.time()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            errors = [f"{k}: {e}" for k, e in pool.map(one, KINDS) if e]
        if errors:
            die("\n".join(errors))
        elapsed = time.time() - t0
        os.makedirs(out_dir, exist_ok=True)
        for n in os.listdir(out_dir):
            if n.endswith(".jsonl.gz"):
                os.remove(os.path.join(out_dir, n))
        shards = []
        sets = collections.defaultdict(lambda: collections.Counter())
        for kind in KINDS:
            with open(os.path.join(tmp, f"{kind}.jsonl")) as f:
                lines = [l for l in f if select is None or select(l)]
            for l in lines:
                sets[kind][FIELD.search(l).group(2)] += 1
            for n in range(0, len(lines), RECORDS_PER_SHARD):
                chunk = lines[n:n + RECORDS_PER_SHARD]
                name = f"{kind}-{n // RECORDS_PER_SHARD:02d}.jsonl.gz"
                data = gzip_bytes("".join(chunk).encode())
                with open(os.path.join(out_dir, name), "wb") as f:
                    f.write(data)
                shards.append({"path": name, "kind": kind, "records": len(chunk),
                               "bytes": len(data), "sha256": sha256_bytes(data)})
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return ident, corpus_id, shards, {k: dict(sorted(v.items())) for k, v in sets.items()}, b, elapsed


def manifest_for(ident, corpus_id, shards, sets, build, note):
    return {
        "schema": SCHEMA,
        "note": note,
        "corpus_identity": corpus_id,
        "identity": ident,
        "results_identity": results_identity(corpus_id, shards),
        "oracle": {"binary_sha256": build["oracle_binary_sha256"],
                   "compiler_version": build["compiler_version"],
                   "compile_flags_sha256": sha256_bytes(canonical(build["compile_flags"]).encode())},
        "totals": {"records": sum(s["records"] for s in shards), "shards": len(shards),
                   "bytes": sum(s["bytes"] for s in shards)},
        "records_by_kind_and_set": sets,
        "shards": shards,
    }


def write_json(path, obj):
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")


def check(root, manifest_path, records_dir, regen=False, manifest_only=False, jobs=None):
    bad = []
    if not os.path.exists(manifest_path):
        return [f"missing manifest {manifest_path}"]
    m = json.load(open(manifest_path))
    bpath = os.path.join(build_dir(), "build.json")
    fast = json.load(open(bpath)) if os.path.exists(bpath) else None
    ident, corpus_id = corpus_identity(root, rjb_dir(), fast)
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
    if m.get("results_identity") != results_identity(m.get("corpus_identity"), m.get("shards", [])):
        bad.append("results_identity does not match the shard list")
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
        tmp = tempfile.mkdtemp(prefix="buffmt-regen-")
        try:
            sel = fixture_select if m.get("note", "").startswith("fixtures") else None
            _i, _c, shards, _s, _b, _e = record(root, tmp, jobs or os.cpu_count(), select=sel)
            got = [[s["path"], s["sha256"], s["records"]] for s in shards]
            want = [[s["path"], s["sha256"], s["records"]] for s in m["shards"]]
            if got != want:
                bad.append("regenerated shards differ from the manifest")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    return bad


def check_results(manifest_path, results_path):
    m = json.load(open(manifest_path))
    r = json.load(open(results_path))
    current = results_identity(m.get("corpus_identity"), m.get("shards", []))
    bad = []
    if m.get("results_identity") != current:
        bad.append("manifest results identity is stale (shards changed)")
    if r.get("results_identity") != current:
        bad.append(f"results identity {r.get('results_identity')} != current {current}")
    if r.get("mismatches", 1) != 0:
        bad.append(f"results report {r.get('mismatches')} mismatches")
    return bad


def main():
    argv = sys.argv[1:]
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["run", "check", "fixtures", "check-results"])
    ap.add_argument("results", nargs="?")
    ap.add_argument("--root", default=REPO)
    ap.add_argument("--records")
    ap.add_argument("--manifest")
    ap.add_argument("--jobs", type=int, default=len(KINDS))
    ap.add_argument("--regen", action="store_true")
    ap.add_argument("--manifest-only", action="store_true")
    a = ap.parse_args(argv)
    root = os.path.realpath(a.root)
    if a.cmd == "check-results":
        bad = check_results(a.manifest or os.path.join(root, MANIFEST), a.results)
        for b in bad:
            print(f"check-results: {b}")
        sys.exit(1 if bad else 0)
    if a.cmd in ("run", "fixtures"):
        fixtures = a.cmd == "fixtures"
        records = a.records or os.path.join(root, FIXTURES if fixtures else RECORDS)
        mpath = a.manifest or os.path.join(root, FIXTURE_MANIFEST if fixtures else MANIFEST)
        t0 = time.time()
        ident, cid, shards, sets, build, rec_time = record(
            root, records, a.jobs, select=fixture_select if fixtures else None)
        note = ("fixtures: " + fixture_select.__doc__.split(";")[0]) if fixtures else "full corpus"
        man = manifest_for(ident, cid, shards, sets, build, note)
        write_json(mpath, man)
        t = man["totals"]
        print(f"{a.cmd}: {t['records']} records in {t['shards']} shards, {t['bytes']} bytes; "
              f"recording {rec_time:.0f}s, total {time.time() - t0:.0f}s")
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
