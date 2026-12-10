#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O2 region oracle corpus (docs/machine.md, "O2 region oracle"): assemble, record, check.

  gen.py assemble                         assemble tools/region/regions.py (llvm-mc) into
                                          inventory/isa/cdna4/o2_regions.json
  gen.py cases [--fixtures] -o FILE       write the recorder's case file
  gen.py run [--fixtures]                 record the corpus (or the fixtures) and its manifest
  gen.py check [--fixtures]               the manifest matches the tree and the records match
                                          the manifest
  gen.py check-results FILE [--fixtures]  replay results: identity and every record passing

Identity. corpus_identity hashes what the records depend on: regions.py, the assembled regions,
this generator, the recorder sources (oracle/region/rec), the rocjitsu build id and the target.
Every record carries it ("corpus"); the manifest lists the shards with their sha256 and record
counts. results carry the corpus identity and the shard list (isatest_o2 --results).

Layout: the full corpus is recorded into oracle/region/records (not committed) with its manifest
inventory/isa/cdna4/o2_manifest.json; the fixtures (the first seed of every case) are committed
in oracle/region/fixtures with manifest.json.

Environment: RJB (pinned rocjitsu build), O2REC_BUILD (recorder build dir, default
~/rjisa-builds/o2rec), LLVM_MC (default /opt/rocm/llvm/bin/llvm-mc, assemble only).
"""

import argparse
import gzip
import hashlib
import importlib.util
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.realpath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(HERE, "..", "baseline"))
import build_harness as bh  # noqa: E402

REGIONS_PY = "tools/region/regions.py"
ASSEMBLED = "inventory/isa/cdna4/o2_regions.json"
GENERATOR = "tools/region/gen.py"
RECORDER_SRC = "oracle/region/rec"
MANIFEST = "inventory/isa/cdna4/o2_manifest.json"
RECORDS = "oracle/region/records"
FIXTURES = "oracle/region/fixtures"
FIXTURE_MANIFEST = "oracle/region/fixtures/manifest.json"
SCHEMA = 1
REGIONS_PER_SHARD = 6
TARGET = {
    "arch": "cdna4", "target": "gfx950", "wave": 64,
    "cu": {"num_wf_slots": 1, "sgprs_per_wf": 112, "vgprs_per_wf": 256, "lds_size_kb": 64,
           "memory_wait_diagnostics": "Off", "exec_mode": "FUNCTIONAL"},
    "code_pc": "0x100000", "trap_handler": {"tba": "0x200000", "tma": "0x300000"},
    "memory": "oracle/region/rec/rec.h (the O1 memory recorder's address space)",
}
COUNTERS = ["vmcnt", "lgkmcnt", "expcnt", "vscnt", "dscnt", "kmcnt", "tensorcnt", "asynccnt",
            "samplecnt", "bvhcnt"]


def die(msg):
    print(f"gen.py: {msg}", file=sys.stderr)
    sys.exit(1)


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    with open(path, "rb") as f:
        return sha256_bytes(f.read())


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def write_json(path, obj):
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")


def load_regions(root):
    spec = importlib.util.spec_from_file_location("o2_regions", os.path.join(root, REGIONS_PY))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---- assembling ----

def llvm_mc():
    return os.environ.get("LLVM_MC", "/opt/rocm/llvm/bin/llvm-mc")


def assemble_text(asm, tmp):
    src = os.path.join(tmp, "r.s")
    obj = os.path.join(tmp, "r.o")
    binf = os.path.join(tmp, "r.bin")
    with open(src, "w") as f:
        f.write(".text\n" + asm + "\n")
    mc = llvm_mc()
    subprocess.run([mc, "-triple=amdgcn-amd-amdhsa", "-mcpu=gfx950", "-filetype=obj", "-o", obj,
                    src], check=True)
    objcopy = os.path.join(os.path.dirname(mc), "llvm-objcopy")
    subprocess.run([objcopy, "-O", "binary", "--only-section=.text", obj, binf], check=True)
    data = open(binf, "rb").read()
    if len(data) % 4:
        die("assembled text is not a whole number of words")
    return [f"0x{int.from_bytes(data[i:i + 4], 'little'):08x}" for i in range(0, len(data), 4)]


def asm_digest(asm):
    return sha256_bytes(asm.encode())[:16]


def cmd_assemble(root):
    mod = load_regions(root)
    out = {"llvm_mc": subprocess.run([llvm_mc(), "--version"], capture_output=True, text=True,
                                     check=True).stdout.strip().splitlines()[1].strip(),
           "regions": {}, "handlers": {}}
    with tempfile.TemporaryDirectory() as tmp:
        for r in mod.REGIONS:
            out["regions"][r["name"]] = {"asm": asm_digest(r["asm"]),
                                         "words": assemble_text(r["asm"], tmp)}
        for name, asm in mod.HANDLERS.items():
            out["handlers"][name] = {"asm": asm_digest(asm), "words": assemble_text(asm, tmp)}
    write_json(os.path.join(root, ASSEMBLED), out)
    print(f"assembled {len(out['regions'])} regions, {len(out['handlers'])} handlers")


def assembled(root):
    mod = load_regions(root)
    path = os.path.join(root, ASSEMBLED)
    if not os.path.exists(path):
        die(f"{ASSEMBLED} missing: run gen.py assemble")
    a = json.load(open(path))
    for r in mod.REGIONS:
        e = a["regions"].get(r["name"])
        if not e or e["asm"] != asm_digest(r["asm"]):
            die(f"region {r['name']}: {ASSEMBLED} is stale (run gen.py assemble)")
    for name, asm in mod.HANDLERS.items():
        e = a["handlers"].get(name)
        if not e or e["asm"] != asm_digest(asm):
            die(f"handler {name}: {ASSEMBLED} is stale (run gen.py assemble)")
    if set(a["regions"]) != {r["name"] for r in mod.REGIONS} or set(a["handlers"]) != set(mod.HANDLERS):
        die(f"{ASSEMBLED} has regions or handlers regions.py does not define")
    return mod, a


# ---- cases ----

def hx(v, digits=8):
    return f"0x{v:0{digits}x}"


def make_case(mod, a, region, c, seed):
    words = a["regions"][region["name"]]["words"]
    handler = a["handlers"][c["handler"]]["words"] if c.get("handler") else []
    frame = {}
    if "exec" in c:
        frame["exec"] = hx(c["exec"], 16)
    for k in ("vcc", "flat_scratch"):
        if k in c:
            frame[k] = hx(c[k], 16)
    for k in ("m0", "status", "mode", "trapsts"):
        if k in c:
            frame[k] = hx(c[k])
    wait = [0] * 10
    for k, n in c.get("wait", {}).items():
        wait[COUNTERS.index(k)] = n
    misc = {"run": "running", "sleep_cycles": c.get("sleep", 0), "wait": wait,
            "in_trap_handler": False}
    v = {str(r): [hx(x) for x in ls] for r, ls in sorted(c.get("v", {}).items())}
    s = {str(i): hx(x) for i, x in sorted(c.get("s", {}).items())}
    return {
        "id": f"{region['name']}/{c['name']}/{seed:08x}",
        "region": region["name"],
        "seed": hx(seed, 16),
        "mode": c.get("sem", 7),
        "cfg": {"sgprs": 102, "vgprs": 512, "accum": 256},
        "words": words,
        "handler": handler,
        "trap_handler": c.get("trap_handler", True),
        "budget": c.get("budget", 400),
        "releases": [{"step": st, "counter": k} for st, k in c.get("releases", [])],
        "pre": {"frame": frame, "misc": misc, "s": s, "t": {}, "v": v},
        "mem": {"init": [{"addr": hx(ad, 16), "bytes": b} for ad, b in c.get("init", [])],
                "lds_init": [],
                "script": [{"index": i, "outcome": o} for i, o in c.get("script", [])]},
    }


def cases(root, fixtures):
    mod, a = assembled(root)
    seeds = mod.SEEDS[:1] if fixtures else mod.SEEDS
    out = []
    for r in mod.REGIONS:
        for c in r["cases"]:
            for seed in seeds:
                out.append(make_case(mod, a, r, c, seed))
    return mod, out


# ---- identity ----

def recorder_sources_digest(root):
    src = os.path.join(root, RECORDER_SRC)
    names = sorted(n for n in os.listdir(src) if n.endswith((".cpp", ".h")))
    return sha256_bytes("".join(f"{n} {sha256_file(os.path.join(src, n))}\n" for n in names).encode())


def build_dir():
    return os.environ.get("O2REC_BUILD", os.path.expanduser("~/rjisa-builds/o2rec"))


def rjb_dir():
    return os.environ.get("RJB", os.path.expanduser("~/rj-arith-upstream/build-rocjitsu-e74d2436"))


def rocjitsu_build_id(rjb):
    _rule, objects, variables = bh.link_statement(rjb)
    libs = bh.shlex.split(variables.get("LINK_LIBRARIES", ""))
    inputs = sorted((x, bh.sha256_file(os.path.join(rjb, x)))
                    for x in objects + [l for l in libs if not l.startswith("-")]
                    if not os.path.basename(x).startswith(("libgtest", "libgmock")))
    return sha256_bytes("".join(f"{p} {h}\n" for p, h in inputs).encode())


def load_build(root):
    path = os.path.join(build_dir(), "build.json")
    if not os.path.exists(path):
        return None
    b = json.load(open(path))
    return b if b.get("recorder_sources_sha256") == recorder_sources_digest(root) else None


def corpus_identity(root, fixtures):
    b = load_build(root)
    ident = {
        "schema": SCHEMA,
        "set": "fixtures" if fixtures else "full",
        "inputs": {p: sha256_file(os.path.join(root, p)) for p in (REGIONS_PY, ASSEMBLED)},
        "generator": sha256_file(os.path.join(root, GENERATOR)),
        "recorder_sources_sha256": recorder_sources_digest(root),
        "rocjitsu_build_id": b["rocjitsu_build_id"] if b else rocjitsu_build_id(rjb_dir()),
        "target": TARGET,
    }
    return ident, sha256_bytes(canonical(ident).encode())[:32]


def results_identity(corpus_id, shards):
    return sha256_bytes(canonical({"corpus": corpus_id,
                                   "shards": [[s["path"], s["sha256"]] for s in shards]}).encode())[:32]


def paths(fixtures):
    return (FIXTURES, FIXTURE_MANIFEST) if fixtures else (RECORDS, MANIFEST)


# ---- recording ----

def gzip_bytes(data):
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode="wb", mtime=0, compresslevel=9) as g:
        g.write(data)
    return buf.getvalue()


def summarize(rec):
    return rec["outcome"]


def cmd_run(root, fixtures):
    b = load_build(root)
    if not b:
        die(f"no recorder build for these sources in {build_dir()}: run oracle/region/build_rec.sh")
    mod, cs = cases(root, fixtures)
    ident, corpus_id = corpus_identity(root, fixtures)
    rec_dir, man = paths(fixtures)
    out_dir = os.path.join(root, rec_dir)
    os.makedirs(out_dir, exist_ok=True)
    for n in os.listdir(out_dir):
        if n.endswith(".jsonl.gz"):
            os.remove(os.path.join(out_dir, n))
    names = [r["name"] for r in mod.REGIONS]
    groups = [names[i:i + REGIONS_PER_SHARD] for i in range(0, len(names), REGIONS_PER_SHARD)]
    shards, outcomes = [], {}
    with tempfile.TemporaryDirectory() as tmp:
        for k, group in enumerate(groups):
            sel = [c for c in cs if c["region"] in group]
            cpath = os.path.join(tmp, f"cases-{k}.jsonl")
            rpath = os.path.join(tmp, f"rec-{k}.jsonl")
            with open(cpath, "w") as f:
                for c in sel:
                    f.write(json.dumps(c, separators=(",", ":")) + "\n")
            subprocess.run([os.path.join(build_dir(), "isarec"), cpath, "--corpus", corpus_id,
                            "-o", rpath], check=True)
            data = open(rpath, "rb").read()
            lines = [l for l in data.decode().splitlines() if l]
            if len(lines) != len(sel):
                die(f"shard {k}: {len(lines)} records for {len(sel)} cases")
            for l in lines:
                r = json.loads(l)
                outcomes[r["outcome"]] = outcomes.get(r["outcome"], 0) + 1
            gz = gzip_bytes(data)
            name = f"o2-{k:02d}.jsonl.gz"
            with open(os.path.join(out_dir, name), "wb") as f:
                f.write(gz)
            shards.append({"path": name, "regions": group, "records": len(lines),
                           "sha256": sha256_bytes(gz)})
    m = {"schema": SCHEMA, "identity": ident, "corpus_identity": corpus_id,
         "results_identity": results_identity(corpus_id, shards), "shards": shards,
         "totals": {"records": sum(s["records"] for s in shards),
                    "regions": len(names),
                    "cases": sum(len(r["cases"]) for r in mod.REGIONS),
                    "seeds": len(mod.SEEDS[:1] if fixtures else mod.SEEDS),
                    "outcomes": dict(sorted(outcomes.items()))},
         "recorder": {"build_dir": "O2REC_BUILD", "rocjitsu_build_id": b["rocjitsu_build_id"]}}
    write_json(os.path.join(root, man), m)
    print(f"recorded {m['totals']['records']} records in {len(shards)} shards: {outcomes}")


def cmd_check(root, fixtures):
    rec_dir, man = paths(fixtures)
    mpath = os.path.join(root, man)
    if not os.path.exists(mpath):
        die(f"{man} missing")
    m = json.load(open(mpath))
    ident, corpus_id = corpus_identity(root, fixtures)
    bad = []
    if m.get("identity") != ident:
        diff = [k for k in ident if m.get("identity", {}).get(k) != ident[k]]
        bad.append(f"manifest identity differs from the tree in {diff}")
    if m.get("corpus_identity") != corpus_id:
        bad.append("corpus_identity does not match the tree")
    if m.get("results_identity") != results_identity(m.get("corpus_identity"), m.get("shards", [])):
        bad.append("results_identity does not match the shard list")
    _mod, cs = cases(root, fixtures)
    if m.get("totals", {}).get("records") != len(cs):
        bad.append(f"manifest has {m.get('totals', {}).get('records')} records, the plan {len(cs)}")
    d = os.path.join(root, rec_dir)
    listed = {s["path"] for s in m.get("shards", [])}
    if os.path.isdir(d):
        extra = sorted(n for n in os.listdir(d) if n.endswith(".jsonl.gz") and n not in listed)
        if extra:
            bad.append(f"shards not in the manifest: {extra}")
    for s in m.get("shards", []):
        p = os.path.join(d, s["path"])
        if not os.path.exists(p):
            bad.append(f"missing shard {s['path']}")
            continue
        if sha256_file(p) != s["sha256"]:
            bad.append(f"shard {s['path']} digest differs")
            continue
        n = 0
        for line in gzip.decompress(open(p, "rb").read()).decode().splitlines():
            if not line:
                continue
            n += 1
            if f'"corpus":"{m["corpus_identity"]}"' not in line:
                bad.append(f"shard {s['path']}: record of another corpus")
                break
        if n != s["records"]:
            bad.append(f"shard {s['path']}: {n} records, manifest {s['records']}")
    if bad:
        die("; ".join(bad))
    print(f"ok: {man} matches the tree and its {len(m['shards'])} shards")


def cmd_check_results(root, fixtures, results):
    _rec_dir, man = paths(fixtures)
    m = json.load(open(os.path.join(root, man)))
    r = json.load(open(results))
    if r.get("results_identity") != m["results_identity"]:
        die(f"results identity {r.get('results_identity')} is not the manifest's {m['results_identity']}")
    if r.get("records") != m["totals"]["records"]:
        die(f"results cover {r.get('records')} records, the manifest {m['totals']['records']}")
    fails = r.get("fail", [])
    if r.get("pass") != m["totals"]["records"] or fails:
        die(f"{len(fails)} failing record(s): {fails[:5]}")
    print(f"ok: all {r['pass']} records pass")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("assemble")
    p = sub.add_parser("cases")
    p.add_argument("--fixtures", action="store_true")
    p.add_argument("-o", required=True)
    for n in ("run", "check"):
        p = sub.add_parser(n)
        p.add_argument("--fixtures", action="store_true")
    p = sub.add_parser("check-results")
    p.add_argument("results")
    p.add_argument("--fixtures", action="store_true")
    a = ap.parse_args()
    if a.cmd == "assemble":
        cmd_assemble(REPO)
    elif a.cmd == "cases":
        _mod, cs = cases(REPO, a.fixtures)
        with open(a.o, "w") as f:
            for c in cs:
                f.write(json.dumps(c, separators=(",", ":")) + "\n")
        print(f"{len(cs)} cases")
    elif a.cmd == "run":
        cmd_run(REPO, a.fixtures)
    elif a.cmd == "check":
        cmd_check(REPO, a.fixtures)
    else:
        cmd_check_results(REPO, a.fixtures, a.results)


if __name__ == "__main__":
    main()
