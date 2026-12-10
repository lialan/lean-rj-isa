#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O2 region oracle corpus for gfx1250 (cdna5, wave32): assemble, record, check, cross-check.
Run it through the dispatcher: `tools/region/gen.py --arch cdna5 CMD`.

  assemble                          assemble tools/region/gen_cdna5_regions.py (llvm-mc
                                    -mcpu=gfx1250) into inventory/isa/cdna5/o2_regions.json
  cases [--fixtures] -o FILE        write the recorder's case file
  run [--fixtures]                  record the corpus (or the fixtures) and its manifest
  check [--fixtures]                the manifest matches the tree and the records match it
  same [--fixtures]                 re-record every shard into a temporary directory: the same
                                    bytes as the manifest lists
  check-results FILE [--fixtures]   replay results (isatest_o2 --arch cdna5): identity, no failing
                                    record, every record a pass, a decided gap or pending
                                    (RjIsaTest/O2/Cdna5Policy.lean)
  crosscheck [--fixtures] [-j N]    run every record's pre-state on rj_region_run (the
                                    RegionExecutor) and compare (below); writes
                                    inventory/isa/cdna5/o2_crosscheck{,_fixtures}.json
  witnesses [--fixtures]            the native banking, setreg and deferred-multicast witnesses
                                    of the records; writes inventory/isa/cdna5/o2_witnesses.json
                                    (full corpus only)

Identity: corpus_identity hashes the regions module, the assembled regions, the generators
(gen_cdna4.py, whose helpers this file uses, and this file), the recorder sources
(oracle/region/rec/cdna5), the rocjitsu build id and the target. Every record carries it
("corpus"); the manifest lists the shards with their sha256 and record counts.

Layout: the full corpus is recorded into oracle/region/records/cdna5 (not committed) with its
manifest inventory/isa/cdna5/o2_manifest.json; the fixtures (the first seed of every case) are
committed in inventory/isa/cdna5/o2_fixtures with manifest.json.

Cross-check. A record's pre-state (registers v0..v255, the frame, the touched memory pages and,
for regions with DS instructions, the whole LDS) becomes an rj_region_run case (target gfx1250,
256 VGPRs, RJ_FORCE_SCALAR=1: the recorder's baseline rj-arith tier; O2_XCHECK_NATIVE_TIER=1
drops it). A region or case that names an `xcheck` reason is not compared (the reason says which
executor limit it meets; the executor still runs and its status is listed). A compared record
must end with executor status OK and agree with the record on s0..s105, VCC, EXEC, M0, SCC,
STATUS without SCC, MODE, TRAPSTS, TTMP0..15, the scratch base, the nine executor wait
counters, the in-trap flag, the sleep cycles, v0..v255 lanes 0..31 and the final global and
LDS bytes; the PC and the wave run state are not compared (the executor stops at s_endpgm
without ending the wave). A compared record must also show none of the excluded features
(VGPR banks other than 0, trap entries, injected or faulting accesses, multicast, leaving
RUNNING): that would be a policy failure.

Environment: RJB (pinned rocjitsu build), O2REC5_BUILD (recorder build dir, default
~/rjisa-builds/o2rec-cdna5), LLVM_MC (default /opt/rocm/llvm/bin/llvm-mc, assemble only),
RJ_REGION_RUN (default ~/rjisa-builds/region/tools/kernel_equiv/rj_region_run, crosscheck).
"""

import argparse
import concurrent.futures
import gzip
import importlib.util
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.realpath(os.path.join(HERE, "..", ".."))


def _load(rel, name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(REPO, rel))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


g4 = _load("tools/region/gen_cdna4.py", "o2gen_cdna4_helpers")

REGIONS_PY = "tools/region/gen_cdna5_regions.py"
ASSEMBLED = "inventory/isa/cdna5/o2_regions.json"
GENERATORS = ("tools/region/gen_cdna4.py", "tools/region/gen_cdna5.py")
RECORDER_SRC = "oracle/region/rec/cdna5"
MANIFEST = "inventory/isa/cdna5/o2_manifest.json"
RECORDS = "oracle/region/records/cdna5"
FIXTURES = "inventory/isa/cdna5/o2_fixtures"
FIXTURE_MANIFEST = "inventory/isa/cdna5/o2_fixtures/manifest.json"
CROSSCHECK = "inventory/isa/cdna5/o2_crosscheck.json"
CROSSCHECK_FIXTURES = "inventory/isa/cdna5/o2_crosscheck_fixtures.json"
WITNESSES = "inventory/isa/cdna5/o2_witnesses.json"
SCHEMA = 1
REGIONS_PER_SHARD = 6
TARGET = {
    "arch": "cdna5", "target": "gfx1250", "wave": 32,
    "cu": {"num_wf_slots": 1, "sgprs_per_wf": 128, "vgprs_per_wf": 1024, "lds_size_kb": 64,
           "memory_wait_diagnostics": "Off", "exec_mode": "FUNCTIONAL"},
    "wave_cfg": {"sgprs": 106, "vgprs": 1024, "accum": 0},
    "code_pc": "0x100000", "trap_handler": {"tba": "0x200000", "tma": "0x300000"},
    "memory": "oracle/region/rec/cdna5/rec.h (the gfx1250 O1 memory recorder's address space)",
}
COUNTERS = g4.COUNTERS
LANES = 32
SGPRS = 106
M64 = (1 << 64) - 1
MEM_KEY, LDS_KEY = 1 << 62, 1 << 63
LDS_TAG = 1 << 62
LDS_BYTES = 64 * 1024

die = g4.die
sha256_bytes, sha256_file, canonical, write_json = (g4.sha256_bytes, g4.sha256_file, g4.canonical,
                                                    g4.write_json)
hx, gzip_bytes, results_identity = g4.hx, g4.gzip_bytes, g4.results_identity


def load_regions(root):
    spec = importlib.util.spec_from_file_location("o2_regions_cdna5",
                                                  os.path.join(root, REGIONS_PY))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---- assembling ----

def assemble_text(asm, tmp):
    src = os.path.join(tmp, "r.s")
    obj = os.path.join(tmp, "r.o")
    binf = os.path.join(tmp, "r.bin")
    with open(src, "w") as f:
        f.write(".text\n" + asm + "\n")
    mc = g4.llvm_mc()
    subprocess.run([mc, "-triple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-filetype=obj", "-o", obj,
                    src], check=True)
    objcopy = os.path.join(os.path.dirname(mc), "llvm-objcopy")
    subprocess.run([objcopy, "-O", "binary", "--only-section=.text", obj, binf], check=True)
    data = open(binf, "rb").read()
    if len(data) % 4:
        die("assembled text is not a whole number of words")
    return [f"0x{int.from_bytes(data[i:i + 4], 'little'):08x}" for i in range(0, len(data), 4)]


def cmd_assemble(root):
    mod = load_regions(root)
    out = {"llvm_mc": subprocess.run([g4.llvm_mc(), "--version"], capture_output=True, text=True,
                                     check=True).stdout.strip().splitlines()[1].strip(),
           "mcpu": "gfx1250", "regions": {}, "handlers": {}}
    with tempfile.TemporaryDirectory() as tmp:
        for r in mod.REGIONS:
            out["regions"][r["name"]] = {"asm": g4.asm_digest(r["asm"]),
                                         "words": assemble_text(r["asm"], tmp)}
        for name, asm in mod.HANDLERS.items():
            out["handlers"][name] = {"asm": g4.asm_digest(asm), "words": assemble_text(asm, tmp)}
    write_json(os.path.join(root, ASSEMBLED), out)
    print(f"assembled {len(out['regions'])} regions, {len(out['handlers'])} handlers")


def assembled(root):
    mod = load_regions(root)
    path = os.path.join(root, ASSEMBLED)
    if not os.path.exists(path):
        die(f"{ASSEMBLED} missing: run gen.py --arch cdna5 assemble")
    a = json.load(open(path))
    for r in mod.REGIONS:
        e = a["regions"].get(r["name"])
        if not e or e["asm"] != g4.asm_digest(r["asm"]):
            die(f"region {r['name']}: {ASSEMBLED} is stale (run gen.py --arch cdna5 assemble)")
    for name, asm in mod.HANDLERS.items():
        e = a["handlers"].get(name)
        if not e or e["asm"] != g4.asm_digest(asm):
            die(f"handler {name}: {ASSEMBLED} is stale (run gen.py --arch cdna5 assemble)")
    if set(a["regions"]) != {r["name"] for r in mod.REGIONS} or set(a["handlers"]) != set(mod.HANDLERS):
        die(f"{ASSEMBLED} has regions or handlers the regions module does not define")
    return mod, a


# ---- cases ----

FRAME64 = ("exec", "vcc", "flat_scratch")
FRAME32 = ("m0", "status", "trapsts", "trap_ctrl", "excp_flag_user_extra", "xnack_state_priv",
           "xnack_mask", "sched_mode")


def make_case(mod, a, region, c, seed):
    words = a["regions"][region["name"]]["words"]
    handler = a["handlers"][c["handler"]]["words"] if c.get("handler") else []
    frame = {"mode": hx(c.get("mode", mod.MODE))}
    for k in FRAME64:
        if k in c:
            frame[k] = hx(c[k], 16)
    for k in FRAME32:
        if k in c:
            frame[k] = hx(c[k])
    wait = [0] * 10
    for k, n in c.get("wait", {}).items():
        wait[COUNTERS.index(k)] = n
    misc = {"run": "running", "sleep_cycles": c.get("sleep", 0), "wait": wait,
            "in_trap_handler": False, "setreg_msb_hazard": c.get("hazard", False)}
    v = {str(r): [hx(x) for x in ls] for r, ls in sorted(c.get("v", {}).items())}
    s = {str(i): hx(x) for i, x in sorted(c.get("s", {}).items())}
    out = {
        "id": f"{region['name']}/{c['name']}/{seed:08x}",
        "region": region["name"],
        "seed": hx(seed, 16),
        "mode": c.get("sem", 7),
        "cfg": dict(TARGET["wave_cfg"]),
        "words": words,
        "handler": handler,
        "trap_handler": c.get("trap_handler", True),
        "budget": c.get("budget", 400),
        "releases": [{"step": st, "counter": k} for st, k in c.get("releases", [])],
        "pre": {"frame": frame, "misc": misc, "s": s, "t": {}, "v": v},
        "mem": {"init": [{"addr": hx(ad, 16), "bytes": b} for ad, b in c.get("init", [])],
                "lds_init": [{"off": hx(o), "bytes": b} for o, b in c.get("lds_init", [])],
                "script": [{"index": i, "outcome": o} for i, o in c.get("script", [])]},
    }
    if "cluster" in c:
        out["cluster"] = dict(c["cluster"])
    return out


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
    return os.environ.get("O2REC5_BUILD", os.path.expanduser("~/rjisa-builds/o2rec-cdna5"))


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
        "generator": {p: sha256_file(os.path.join(root, p)) for p in GENERATORS},
        "recorder_sources_sha256": recorder_sources_digest(root),
        "rocjitsu_build_id": b["rocjitsu_build_id"] if b else g4.rocjitsu_build_id(g4.rjb_dir()),
        "target": TARGET,
    }
    return ident, sha256_bytes(canonical(ident).encode())[:32]


def paths(fixtures):
    return (FIXTURES, FIXTURE_MANIFEST) if fixtures else (RECORDS, MANIFEST)


# ---- recording ----

def cmd_run(root, fixtures):
    b = load_build(root)
    if not b:
        die(f"no recorder build for these sources in {build_dir()}: run "
            "oracle/region/build_rec_cdna5.sh")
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
    shards, outcomes, problems = [], {}, []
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
                if r["effects"]["load_mismatch"]:
                    problems.append(f"{r['control']}: load mismatch {r['effects']['load_mismatch']}")
            gz = gzip_bytes(data)
            name = f"o2-{k:02d}.jsonl.gz"
            with open(os.path.join(out_dir, name), "wb") as f:
                f.write(gz)
            shards.append({"path": name, "regions": group, "records": len(lines),
                           "sha256": sha256_bytes(gz)})
    if problems:
        die("; ".join(problems[:10]))
    m = {"schema": SCHEMA, "identity": ident, "corpus_identity": corpus_id,
         "results_identity": results_identity(corpus_id, shards), "shards": shards,
         "totals": {"records": sum(s["records"] for s in shards),
                    "regions": len(names),
                    "cases": sum(len(r["cases"]) for r in mod.REGIONS),
                    "seeds": len(mod.SEEDS[:1] if fixtures else mod.SEEDS),
                    "outcomes": dict(sorted(outcomes.items()))},
         "recorder": {"build_dir": "O2REC5_BUILD", "rocjitsu_build_id": b["rocjitsu_build_id"]}}
    write_json(os.path.join(root, man), m)
    print(f"recorded {m['totals']['records']} records in {len(shards)} shards: {outcomes}")


def cmd_same(root, fixtures):
    """Re-record every shard of the manifest into a temporary directory and require the same
    bytes (the gzip sha256 the manifest lists): the records are reproducible from the tree."""
    cmd_check_identity_only(root, fixtures)
    if not load_build(root):
        die(f"no recorder build for these sources in {build_dir()}")
    m = read_manifest(root, fixtures)
    _mod, cs = cases(root, fixtures)
    bad = []
    with tempfile.TemporaryDirectory() as tmp:
        for k, s in enumerate(m["shards"]):
            sel = [c for c in cs if c["region"] in s["regions"]]
            cpath = os.path.join(tmp, f"cases-{k}.jsonl")
            rpath = os.path.join(tmp, f"rec-{k}.jsonl")
            with open(cpath, "w") as f:
                for c in sel:
                    f.write(json.dumps(c, separators=(",", ":")) + "\n")
            subprocess.run([os.path.join(build_dir(), "isarec"), cpath, "--corpus",
                            m["corpus_identity"], "-o", rpath], check=True)
            if sha256_bytes(gzip_bytes(open(rpath, "rb").read())) != s["sha256"]:
                bad.append(s["path"])
    if bad:
        die(f"shards that re-record differently: {bad}")
    print(f"ok: the {len(m['shards'])} cdna5 {'fixture' if fixtures else 'corpus'} shards "
          f"({m['totals']['records']} records) re-record byte for byte")


def cmd_check_identity_only(root, fixtures):
    m = read_manifest(root, fixtures)
    ident, corpus_id = corpus_identity(root, fixtures)
    if m.get("identity") != ident or m.get("corpus_identity") != corpus_id:
        die(f"manifest identity differs from the tree in "
            f"{[k for k in ident if m.get('identity', {}).get(k) != ident[k]]}")


def read_manifest(root, fixtures):
    _rec_dir, man = paths(fixtures)
    mpath = os.path.join(root, man)
    if not os.path.exists(mpath):
        die(f"{man} missing")
    return json.load(open(mpath))


def cmd_check(root, fixtures):
    rec_dir, man = paths(fixtures)
    m = read_manifest(root, fixtures)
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
    m = read_manifest(root, fixtures)
    r = json.load(open(results))
    if r.get("results_identity") != m["results_identity"]:
        die(f"results identity {r.get('results_identity')} is not the manifest's {m['results_identity']}")
    if r.get("records") != m["totals"]["records"]:
        die(f"results cover {r.get('records')} records, the manifest {m['totals']['records']}")
    fails = r.get("fail", [])
    if fails or r.get("problems"):
        die(f"{len(fails)} failing record(s): {fails[:5]}; problems {r.get('problems', [])[:5]}")
    n, dec, pend = r.get("pass"), r.get("decided_gaps"), r.get("pending")
    if not all(isinstance(x, int) for x in (n, dec, pend)) or n + dec + pend != m["totals"]["records"]:
        die(f"pass {n} + decided gaps {dec} + pending {pend} is not the {m['totals']['records']} records")
    print(f"ok: {n} records pass, {dec} decided gaps, {pend} pending, 0 failing "
          f"(of {m['totals']['records']})")


def records(root, fixtures):
    """Every record of the manifest's shards, checked against the manifest first."""
    cmd_check(root, fixtures)
    rec_dir, _man = paths(fixtures)
    m = read_manifest(root, fixtures)
    out = []
    for s in m["shards"]:
        data = gzip.decompress(open(os.path.join(root, rec_dir, s["path"]), "rb").read())
        out += [json.loads(l) for l in data.decode().splitlines() if l]
    return m, out


# ---- full states of a record ----

def splitmix64(x):
    z = (x + 0x9e3779b97f4a7c15) & M64
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & M64
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & M64
    return z ^ (z >> 31)


def background(seed, key):
    """rec.h background(): the low 32 bits of splitmix64(seed + key)."""
    return splitmix64((seed + key) & M64) & 0xFFFFFFFF


def lanes_of(hexstr):
    return [int(hexstr[8 * l:8 * l + 8], 16) for l in range(LANES)]


def full_states(rec):
    """(pre, post) register files of a record: the seed's background (rec.h fill_background) with
    the case's locations (pre) and then the diff (post)."""
    seed = int(rec["seed"], 16)
    s = [background(seed, i) for i in range(128)]
    t = [background(seed, 0x100 + i) for i in range(16)]
    v = {}

    def vreg(r):
        if r not in v:
            v[r] = [background(seed, 0x10000 + r * LANES + l) for l in range(LANES)]
        return v[r]
    for k, x in rec["pre"]["s"].items():
        s[int(k)] = int(x, 16)
    for k, x in rec["pre"]["t"].items():
        t[int(k)] = int(x, 16)
    for k, x in rec["pre"]["v"].items():
        v[int(k)] = lanes_of(x)
    pre = {"s": list(s), "t": list(t), "v": {r: list(ls) for r, ls in v.items()}, "vreg": vreg}
    s2, t2 = list(s), list(t)
    v2 = {}
    for k, x in rec["diff"]["s"].items():
        s2[int(k)] = int(x, 16)
    for k, x in rec["diff"]["t"].items():
        t2[int(k)] = int(x, 16)
    for k, x in rec["diff"]["v"].items():
        v2[int(k)] = lanes_of(x)
    post = {"s": s2, "t": t2, "v": v2}
    return pre, post


def init_bytes(rec):
    """The record's memory overrides: global byte address -> byte, LDS offset -> byte."""
    g, l = {}, {}
    for e in rec["mem"]["init"]:
        b = bytes.fromhex(e["bytes"])
        a = int(e["addr"], 16)
        for i, x in enumerate(b):
            g[a + i] = x
    for e in rec["mem"]["lds_init"]:
        b = bytes.fromhex(e["bytes"])
        a = int(e["off"], 16)
        for i, x in enumerate(b):
            l[a + i] = x
    return g, l


def initial_word(seed, ginit, a):
    w = background(seed, MEM_KEY + (a >> 2))
    for i in range(4):
        if a + i in ginit:
            w = (w & ~(0xFF << (8 * i))) | (ginit[a + i] << (8 * i))
    return w


def initial_lds_word(seed, linit, off):
    w = background(seed, LDS_KEY + (off >> 2))
    for i in range(4):
        if off + i in linit:
            w = (w & ~(0xFF << (8 * i))) | (linit[off + i] << (8 * i))
    return w


# ---- cross-check against rj_region_run ----

def region_run():
    return os.environ.get("RJ_REGION_RUN", os.path.expanduser(
        "~/rjisa-builds/region/tools/kernel_equiv/rj_region_run"))


# The recorder caps rj-arith at the baseline tier (limit_arithmetic_cpu_level(RJ_CPU_BASELINE),
# which forces scalar dispatch); the executor gets the same tier through RJ_FORCE_SCALAR.
EXECUTOR_ENV = dict(os.environ, RJ_FORCE_SCALAR="1")
if os.environ.get("O2_XCHECK_NATIVE_TIER") == "1":
    EXECUTOR_ENV.pop("RJ_FORCE_SCALAR")


def uses_lds(asm):
    return "ds_" in asm


def executor_case(rec, region, budget):
    seed = int(rec["seed"], 16)
    pre, _post = full_states(rec)
    f = rec["pre"]["frame"]
    misc = rec["pre"]["misc"]
    status = int(f["status"], 16)
    exec_, vcc = int(f["exec"], 16), int(f["vcc"], 16)
    locs = {f"s{i}": hx(pre["s"][i]) for i in range(SGPRS)}
    locs.update({"vcc_lo": hx(vcc & 0xFFFFFFFF), "vcc_hi": hx(vcc >> 32),
                 "exec_lo": hx(exec_ & 0xFFFFFFFF), "exec_hi": hx(exec_ >> 32),
                 "m0": f["m0"], "scc": hx(status & 1)})
    frame = {"status_except_scc": hx(status & ~1 & 0xFFFFFFFF), "mode": f["mode"],
             "trapsts": f["trapsts"], "ttmp": [hx(x) for x in pre["t"]],
             "scratch_base": f["flat_scratch"], "s102": "0x0", "s103": "0x0",
             "wait_counters": misc["wait"][:9], "in_trap_handler": misc["in_trap_handler"],
             "wave_state": 0, "sleep_cycles": misc["sleep_cycles"]}
    vgprs = {f"v{r}": [hx(x) for x in pre["vreg"](r)] + ["0x0"] * 32 for r in range(256)}
    ginit, linit = init_bytes(rec)
    initial = {}
    for p in rec["pages_touched"]:
        base = int(p, 16)
        for a in range(base, base + 4096, 4):
            initial[hx(a, 16)] = hx(initial_word(seed, ginit, a))
    if uses_lds(region["asm"]):
        for off in range(0, LDS_BYTES, 4):
            initial[hx(LDS_TAG | off, 16)] = hx(initial_lds_word(seed, linit, off))
    return {"target": "gfx1250", "vgpr_count": 256, "budget": budget, "pc": "0x100000",
            "words": rec["words"],
            "state": {"locations": locs, "frame": frame, "vgprs": vgprs,
                      "memory": {"seed": hx(seed, 16), "initial": initial}}}


def excluded_features(rec):
    """Features the executor does not model, as the record shows them (policy guard)."""
    out = []
    if any(int(st["mode"], 16) & 0xFF000 for st in rec["steps"]) or \
            int(rec["pre"]["frame"]["mode"], 16) & 0xFF000:
        out.append("VGPR banks other than 0")
    if any(int(k) >= 256 for k in rec["diff"]["v"]):
        out.append("VGPRs above v255 written")
    if rec["effects"]["trap_entries"]:
        out.append("trap entries")
    if any(a["injected"] or a["outcome"] != "complete" for a in rec["accesses"]) or rec["faults"] \
            or rec["memviol"]:
        out.append("injected or faulting accesses")
    if "multicast" in rec:
        out.append("multicast")
    if rec["outcome"] != "halted" or any(st["run"] not in ("running", "halted")
                                         for st in rec["steps"]):
        out.append(f"run state left RUNNING (outcome {rec['outcome']})")
    if rec["releases"]:
        out.append("external counter releases")
    return out


def compare(rec, out):
    """Differences between the record's post-state and the executor's (list of strings)."""
    seed = int(rec["seed"], 16)
    pre, post = full_states(rec)
    f = rec["post"]["frame"]
    misc = rec["post"]["misc"]
    st = out["state"]
    L, F = st["locations"], st["frame"]
    d = []

    def eq(name, want, got):
        if want != got:
            d.append(f"{name}: record {hx(want) if isinstance(want, int) else want}, "
                     f"executor {hx(got) if isinstance(got, int) else got}")
    for i in range(SGPRS):
        eq(f"s{i}", post["s"][i], int(L[f"s{i}"], 16))
    vcc, exec_, status = int(f["vcc"], 16), int(f["exec"], 16), int(f["status"], 16)
    eq("vcc_lo", vcc & 0xFFFFFFFF, int(L["vcc_lo"], 16))
    eq("vcc_hi", vcc >> 32, int(L["vcc_hi"], 16))
    eq("exec_lo", exec_ & 0xFFFFFFFF, int(L["exec_lo"], 16))
    eq("exec_hi", exec_ >> 32, int(L["exec_hi"], 16))
    eq("m0", int(f["m0"], 16), int(L["m0"], 16))
    eq("scc", status & 1, int(L["scc"], 16))
    eq("status_except_scc", status & ~1 & 0xFFFFFFFF, int(F["status_except_scc"], 16))
    eq("mode", int(f["mode"], 16), int(F["mode"], 16))
    eq("trapsts", int(f["trapsts"], 16), int(F["trapsts"], 16))
    for i in range(16):
        eq(f"ttmp{i}", post["t"][i], int(F["ttmp"][i], 16))
    eq("scratch_base", int(f["flat_scratch"], 16), int(F["scratch_base"], 16))
    eq("wait_counters", misc["wait"][:9], F["wait_counters"])
    eq("in_trap_handler", misc["in_trap_handler"], F["in_trap_handler"])
    eq("sleep_cycles", misc["sleep_cycles"], F["sleep_cycles"])
    V = st["vgprs"]
    for r in range(256):
        want = post["v"].get(r) or pre["vreg"](r)
        got = [int(x, 16) for x in V[f"v{r}"][:LANES]]
        if want != got:
            lanes = [l for l in range(LANES) if want[l] != got[l]]
            d.append(f"v{r} lanes {lanes[:8]}: record {hx(want[lanes[0]])}, executor "
                     f"{hx(got[lanes[0]])}")
    # Final memory: the record's changed bytes against the executor's written bytes.
    ginit, linit = init_bytes(rec)

    def g_initial(a):
        return (initial_word(seed, ginit, a & ~3) >> (8 * (a & 3))) & 0xFF

    def l_initial(o):
        return (initial_lds_word(seed, linit, o & ~3) >> (8 * (o & 3))) & 0xFF
    rec_g, rec_l = {}, {}
    for e in rec["pages"]:
        a = int(e["addr"], 16)
        for i, x in enumerate(bytes.fromhex(e["bytes"])):
            rec_g[a + i] = x
    for e in rec["lds"]:
        o = int(e["off"], 16)
        for i, x in enumerate(bytes.fromhex(e["bytes"])):
            rec_l[o + i] = x
    ex_g, ex_l = {}, {}
    for k, x in st.get("memory", {}).get("written", {}).items():
        a = int(k, 16)
        if a & LDS_TAG and a >> 62 == 1:
            ex_l[a & (LDS_TAG - 1)] = int(x, 16)
        else:
            ex_g[a] = int(x, 16)
    for a in sorted(set(rec_g) | set(ex_g)):
        want = rec_g.get(a, g_initial(a))
        got = ex_g.get(a, g_initial(a))
        if want != got:
            d.append(f"memory {hx(a, 16)}: record {want:02x}, executor {got:02x}")
            break
    for o in sorted(set(rec_l) | set(ex_l)):
        want = rec_l.get(o, l_initial(o))
        got = ex_l.get(o, l_initial(o))
        if want != got:
            d.append(f"lds {hx(o)}: record {want:02x}, executor {got:02x}")
            break
    return d


def run_executor(case_json, tmp, key):
    cpath = os.path.join(tmp, f"{key}.case.json")
    opath = os.path.join(tmp, f"{key}.out.json")
    with open(cpath, "w") as f:
        json.dump(case_json, f, separators=(",", ":"))
    p = subprocess.run([region_run(), cpath, "-o", opath], capture_output=True, text=True,
                       env=EXECUTOR_ENV)
    if p.returncode != 0:
        return None, p.stderr.strip()
    out = json.load(open(opath))
    os.remove(cpath)
    os.remove(opath)
    return out, ""


def cmd_crosscheck(root, fixtures, jobs):
    mod, a = assembled(root)
    regions = {r["name"]: r for r in mod.REGIONS}
    reasons = {}
    for r in mod.REGIONS:
        for c in r["cases"]:
            reasons[(r["name"], c["name"])] = c.get("xcheck", r.get("xcheck"))
    m, recs = records(root, fixtures)
    binary = region_run()
    if not os.path.exists(binary):
        die(f"no rj_region_run at {binary} (RJ_REGION_RUN)")

    def one(i_rec):
        i, rec = i_rec
        region = regions[rec["region"]]
        case_name = rec["control"].split("/")[1]
        reason = reasons[(rec["region"], case_name)]
        budget = 4 * len(rec["executed"]) + 64
        out, err = run_executor(executor_case(rec, region, budget), tmp, str(i))
        row = {"id": rec["control"]}
        if out is None:
            row.update(status="RUN_ERROR", detail=err)
        else:
            o = out["outcome"]
            row.update(status=o["status"], executed=o["executed"],
                       recorded_steps=len(rec["executed"]))
            if o["detail"]:
                row["detail"] = o["detail"][:200]
        if reason:
            row["reason"] = reason
            if out is not None and out["outcome"]["status"] == "OK":
                diffs = compare(rec, out)
                row["informational"] = "agree" if not diffs else diffs[:3]
            return "ineligible", row
        feats = excluded_features(rec)
        if feats:
            row["policy"] = feats
            return "policy", row
        if out is None or out["outcome"]["status"] != "OK":
            return "mismatch", row
        diffs = compare(rec, out)
        if diffs:
            row["diffs"] = diffs[:12]
            return "mismatch", row
        return "agree", row

    with tempfile.TemporaryDirectory() as tmp:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            results = list(ex.map(one, enumerate(recs)))
    by = {"agree": [], "mismatch": [], "policy": [], "ineligible": []}
    for kind, row in results:
        by[kind].append(row)
    ineligible_reasons = {}
    for row in by["ineligible"]:
        k = row["reason"]
        e = ineligible_reasons.setdefault(k, {"records": 0, "executor_status": {},
                                              "informational_agree": 0})
        e["records"] += 1
        e["executor_status"][row["status"]] = e["executor_status"].get(row["status"], 0) + 1
        e["informational_agree"] += row.get("informational") == "agree"
    summary = {
        "schema": SCHEMA,
        "corpus_identity": m["corpus_identity"],
        "results_identity": m["results_identity"],
        "executor": {"binary": "RJ_REGION_RUN", "sha256": sha256_file(binary),
                     "target": "gfx1250", "vgpr_count": 256},
        "policy": __doc__[__doc__.index("Cross-check."):__doc__.index("Environment:")].strip(),
        "totals": {"records": len(recs), "compared": len(by["agree"]) + len(by["mismatch"]),
                   "agree": len(by["agree"]), "mismatch": len(by["mismatch"]),
                   "policy_failures": len(by["policy"]), "ineligible": len(by["ineligible"])},
        "compared_regions": sorted({r["id"].split("/")[0] for r in by["agree"] + by["mismatch"]}),
        "ineligible_reasons": dict(sorted(ineligible_reasons.items())),
        "mismatches": by["mismatch"],
        "policy_failures": by["policy"],
        "ineligible": [{k: r[k] for k in ("id", "reason", "status", "informational") if k in r}
                       for r in by["ineligible"]],
    }
    write_json(os.path.join(root, CROSSCHECK_FIXTURES if fixtures else CROSSCHECK), summary)
    t = summary["totals"]
    print(f"crosscheck: {t['records']} records, {t['compared']} compared, {t['agree']} agree, "
          f"{t['mismatch']} mismatch, {t['policy_failures']} policy failures, "
          f"{t['ineligible']} not compared")
    if t["mismatch"] or t["policy_failures"]:
        for row in (by["mismatch"] + by["policy"])[:10]:
            print(json.dumps(row), file=sys.stderr)
        sys.exit(1)


# ---- native witnesses ----

def witnesses(recs):
    """Per region: the native facts that make it a banking, setreg-hazard or deferred-multicast
    witness, counted over its records."""
    out = {}
    for rec in recs:
        w = out.setdefault(rec["region"], {"records": 0, "bank_modes": set(), "vgprs_above_255": 0,
                                           "hazard_steps": 0, "msb_dropped": 0,
                                           "multicast_submits": 0, "deliveries": 0,
                                           "held_at_end": 0, "outcomes": {}})
        w["records"] += 1
        w["outcomes"][rec["outcome"]] = w["outcomes"].get(rec["outcome"], 0) + 1
        prev_mode = int(rec["pre"]["frame"]["mode"], 16)
        prev_hazard = rec["pre"]["misc"]["setreg_msb_hazard"]
        execd = {e[0]: e[2] for e in rec["executed"]}
        for i, st in enumerate(rec["steps"]):
            mode = int(st["mode"], 16)
            if mode & 0xFF000:
                w["bank_modes"].add(hx((mode >> 12) & 0xFF, 2))
            if st["hazard"]:
                w["hazard_steps"] += 1
            if prev_hazard and execd.get(i, "").startswith("s_set_vgpr_msb") and mode == prev_mode:
                w["msb_dropped"] += 1
            prev_mode, prev_hazard = mode, st["hazard"]
        w["vgprs_above_255"] += sum(1 for k in rec["diff"]["v"] if int(k) >= 256)
        if "multicast" in rec:
            mc = rec["multicast"]
            w["multicast_submits"] += len(mc["submits"])
            w["deliveries"] += sum(d["delivered"] for d in mc["deliveries"])
            w["held_at_end"] += mc["held_at_end"]
    for w in out.values():
        w["bank_modes"] = sorted(w["bank_modes"])
    return {k: v for k, v in out.items()
            if v["bank_modes"] or v["hazard_steps"] or v["vgprs_above_255"]
            or v["multicast_submits"]}


def family_coverage(root, recs):
    """Per cdna5 family (inventory/isa/cdna5/families.json): the regions that executed at least
    one instruction of it (the recorder's executed mnemonics, matched to forms.jsonl by name)."""
    fam = json.load(open(os.path.join(root, "inventory/isa/cdna5/families.json")))
    by_name = {}
    for line in open(os.path.join(root, "inventory/isa/cdna5/forms.jsonl")):
        if line.strip():
            f = json.loads(line)
            by_name.setdefault(f["mnemonic"], set()).add(fam["classes"][str(f["id"])])
    cover = {k: set() for k in fam["counts"]}
    unmapped = set()
    for rec in recs:
        for _step, _pc, mn in rec["executed"]:
            if "::" in mn:
                cover["VOPD"].add(rec["region"])
                continue
            name = mn.upper()
            for suf in ("_E64_DPP", "_E32", "_E64", "_DPP", "_SDWA"):
                if name.endswith(suf) and name[:-len(suf)] in by_name:
                    name = name[:-len(suf)]
                    break
            fams = by_name.get(name)
            if not fams:
                unmapped.add(mn)
                continue
            for f in fams:
                cover[f].add(rec["region"])
    return {k: sorted(v) for k, v in sorted(cover.items())}, sorted(unmapped)


def cmd_witnesses(root, fixtures):
    m, recs = records(root, fixtures)
    w = witnesses(recs)
    cover, unmapped = family_coverage(root, recs)
    out = {"schema": SCHEMA, "corpus_identity": m["corpus_identity"], "regions": w,
           "families": cover, "unmapped_mnemonics": unmapped}
    if not fixtures:
        write_json(os.path.join(root, WITNESSES), out)
    print(json.dumps(out, indent=1, sort_keys=True))
    missing = [k for k, v in cover.items() if not v]
    if missing:
        die(f"families no region executes: {missing}")


def main():
    ap = argparse.ArgumentParser(prog="gen.py --arch cdna5", description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("assemble")
    p = sub.add_parser("cases")
    p.add_argument("--fixtures", action="store_true")
    p.add_argument("-o", required=True)
    for n in ("run", "check", "same", "witnesses"):
        p = sub.add_parser(n)
        p.add_argument("--fixtures", action="store_true")
    p = sub.add_parser("check-results")
    p.add_argument("results")
    p.add_argument("--fixtures", action="store_true")
    p = sub.add_parser("crosscheck")
    p.add_argument("--fixtures", action="store_true")
    p.add_argument("-j", type=int, default=6)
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
    elif a.cmd == "same":
        cmd_same(REPO, a.fixtures)
    elif a.cmd == "check-results":
        cmd_check_results(REPO, a.fixtures, a.results)
    elif a.cmd == "crosscheck":
        cmd_crosscheck(REPO, a.fixtures, min(a.j, 6))
    else:
        cmd_witnesses(REPO, a.fixtures)


if __name__ == "__main__":
    main()
