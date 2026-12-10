#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""gfx1250 O3 kernel oracle: recordings of the gfx1250 corpus, fixture list, manifest, checks
(docs/o3.md, "gfx1250").

Every built program of the gfx1250 corpus (tools/o3/build_corpus5.sh) runs on rjhip
(oracle/kernel/rjhip); each of its kernel launches is recorded by kernelrec5
(oracle/kernel/cdna5) as the O3 fixture `<program>#<n>` (n counts the program's launches).

Subcommands (repo root, nod):
  record [--out DIR] [--jobs N] [--scratch DIR]
      run every program three times: twice in the corpus's capture mode (CORPUS_RECORD_ONLY=1,
      corpus/semantics/gfx1250/README.md: every launch runs whatever the program's own oracle
      says), which must agree byte for byte, and once self-checking, which gives the program's
      verdict and whose launches must equal the capture run's. A program without a capture mode
      (the HipKittens runner) runs twice. A semantics program whose launches hit a rocjitsu decode
      failure is also run from its fallback build (fixtures `<program>+fallback#<n>`). Writes the
      recordings (gzip, mtime 0), the fixture list and the manifest: without --out the committed
      ones (oracle/kernel/recordings5, inventory/isa/cdna5/o3_fixtures.json,
      inventory/isa/cdna5/o3_manifest.json), else under DIR.
  check [--dir DIR] [--records DIR] [--builds]
      the corpus identity is the digest of the manifest's identity, whose tree-determined fields
      (tool, recorder sources, config, target) match the tree (with --builds: all of it matches
      the builds); the fixture list is the manifest's; every recording matches its manifest
      entry and carries the corpus identity, its fixture id and its summary
  same DIR_A DIR_B
      two recording sets (as written by record) are identical

Environment: RJ (pinned rocjitsu source), KERNELREC5_BUILD (default ~/rjisa-builds/kernelrec5:
oracle/kernel/cdna5/build.sh), CORPUS5_BUILD (default ~/rjisa-builds/corpus5), CORPUS (the
rocjitsu-test-corpus checkout, default ~/rj-arith-upstream/rocjitsu-test-corpus).
"""

import argparse
import gzip
import hashlib
import io
import json
import os
import platform
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

SETARCH = shutil.which("setarch") or "/usr/bin/setarch"

FIXTURES = "inventory/isa/cdna5/o3_fixtures.json"
MANIFEST = "inventory/isa/cdna5/o3_manifest.json"
RECORDINGS = "oracle/kernel/recordings5"
RECORDER_SRC = ("oracle/kernel/cdna5", "oracle/kernel/rjhip")
TOOL = "tools/o3/o3_cdna5.py"
CONFIG = "configs/gfx1250_mi455x.json"
SCHEMA_RECORDING = "lean-rj-isa/o3-recording/v1+cdna5"
SCHEMA_MANIFEST = "lean-rj-isa/o3-manifest/v1+cdna5"
SCHEMA_FIXTURES = "lean-rj-isa/o3-fixtures/v1+cdna5"
TARGET = {"arch": "gfx1250", "rocjitsu_arch": "cdna5", "wave": 32}
TIMEOUT = 1800
# Runner arguments: the corpus's case.json test_args (corpus/kernels/cases/...).
CASES = {
    "hipkittens_gemm_bf16fp32_gfx1250_naive":
        ("hipkittens/hipkittens_gemm_bf16fp32_gfx1250_naive",
         "corpus/kernels/cases/hipkittens/gemm_bf16fp32_gfx1250_naive/case.json"),
    "guitar_hero_cdna5":
        ("guitar_hero/guitar_hero_cdna5", "corpus/kernels/cases/guitar-hero/guitar_hero_cdna5/case.json"),
}
WARN = re.compile(r"\[rj warn\] ([a-z0-9-]+):")
DECODE = "could not decode instruction"


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    with open(path, "rb") as f:
        return sha256_bytes(f.read())


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def die(msg):
    print(f"o3_cdna5: {msg}", file=sys.stderr)
    sys.exit(1)


def env_dir(name, default):
    return os.path.expanduser(os.environ.get(name, default))


def rj_dir():
    return env_dir("RJ", "~/rj-arith-upstream/rocm-systems/emulation/rocjitsu")


def k5_dir():
    return env_dir("KERNELREC5_BUILD", "~/rjisa-builds/kernelrec5")


def c5_dir():
    return env_dir("CORPUS5_BUILD", "~/rjisa-builds/corpus5")


def corpus_dir():
    return env_dir("CORPUS", "~/rj-arith-upstream/rocjitsu-test-corpus")


def write_json(path, obj):
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")


def gzip_bytes(data):
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0, compresslevel=9) as g:
        g.write(data)
    return buf.getvalue()


def src_digest(root, d):
    names = sorted(n for n in os.listdir(os.path.join(root, d)) if n.endswith((".cpp", ".h")))
    return sha256_bytes("".join(f"{n} {sha256_file(os.path.join(root, d, n))}\n"
                                for n in names).encode())


# ---- builds and identity ------------------------------------------------------------------

def load_builds(root):
    """The recorder build, the rjhip library and the corpus build, checked against the tree."""
    k5 = json.load(open(os.path.join(k5_dir(), "bin", "build.json")))
    if k5["recorder_sources_sha256"] != src_digest(root, RECORDER_SRC[0]):
        die(f"stale kernelrec5 at {k5_dir()} (sources changed): run oracle/kernel/cdna5/build.sh")
    if sha256_file(os.path.join(k5_dir(), "bin", "kernelrec5")) != k5["recorder_binary_sha256"]:
        die(f"kernelrec5 at {k5_dir()} does not match its build.json")
    rj = json.load(open(os.path.join(k5_dir(), "lib", "rjhip.json")))
    if rj["source_sha256"] != sha256_file(os.path.join(root, RECORDER_SRC[1], "rjhip.cpp")):
        die(f"stale rjhip at {k5_dir()}: run oracle/kernel/cdna5/build.sh")
    if sha256_file(os.path.join(k5_dir(), "lib", "librjhip.a")) != rj["library_sha256"]:
        die(f"librjhip.a at {k5_dir()} does not match its rjhip.json")
    c5 = json.load(open(os.path.join(c5_dir(), "build.json")))
    if c5["rjhip_library_sha256"] != rj["library_sha256"]:
        die(f"the corpus at {c5_dir()} was linked with another rjhip: run tools/o3/build_corpus5.sh")
    return k5, rj, c5


def programs(c5):
    """The built programs: id, fixture prefix, executable (relative to the corpus build), args."""
    out = []
    for p in c5["programs"]:
        if p["status"] != "built":
            continue
        pid = p["program"]
        if pid.startswith("semantics/"):
            name = pid.split("/", 1)[1]
            out.append({"program": pid, "name": name, "exe": pid, "args": [], "capture": True})
        else:
            exe, case = CASES[pid]
            tests = json.load(open(os.path.join(corpus_dir(), case)))["tests"]
            test = sorted(tests)[0]
            out.append({"program": pid, "name": pid, "exe": exe, "test": test,
                        "args": [str(a) for a in tests[test].get("test_args", [])],
                        "capture": False})
    return out


def identity(root, k5, rj, c5):
    progs = programs(c5)
    ident = {
        "schema": SCHEMA_MANIFEST,
        "tool_sha256": sha256_file(os.path.join(root, TOOL)),
        "recorder_sources_sha256": {d: src_digest(root, d) for d in RECORDER_SRC},
        "recorder_binary_sha256": k5["recorder_binary_sha256"],
        "rjhip_library_sha256": rj["library_sha256"],
        "rocjitsu_build_id": k5["rocjitsu_build_id"],
        "config_sha256": sha256_file(os.path.join(rj_dir(), CONFIG)),
        "corpus_commit": c5["corpus_commit"],
        "toolchain": {"recorder": k5["compiler_version"], "rjhip": rj["compiler"],
                      "corpus": sorted({p["compiler"] for p in c5["programs"] if p["compiler"]} |
                                       {p["compiler"] for p in c5.get("fallback_builds", [])
                                        if p["status"] == "built"})},
        "programs": [[p["exe"], p["args"], sha256_file(os.path.join(c5_dir(), p["exe"]))]
                     for p in progs],
        "fallback_programs": [[p["program"], sha256_file(os.path.join(c5_dir(), "semantics-fallback",
                                                                      p["program"].split("/", 1)[1]))]
                              for p in c5.get("fallback_builds", []) if p["status"] == "built"],
        "target": TARGET,
    }
    return ident, sha256_bytes(canonical(ident).encode())[:32]


# ---- runs ---------------------------------------------------------------------------------

def run_program(exe, args, name, label, run, capture, corpus_id):
    """Run one program on rjhip; its launches land in run/<name>/<name>#<n>.

    A kernel argument may carry a host address (the HipKittens globals hold one), so the program
    runs without address-space randomisation (setarch -R) in a fixed environment: the working
    directory is run/<name>, and the program, the recorder and the config are reached through
    links there, so no path of this checkout or its builds is on the program's stack."""
    out = os.path.join(run, name)
    os.makedirs(out)
    for link, target in (("program", exe), ("kernelrec5", os.path.join(k5_dir(), "bin", "kernelrec5")),
                         ("config.json", os.path.join(rj_dir(), CONFIG))):
        os.symlink(target, os.path.join(out, link))
    env = {"RJHIP_OUT": ".", "RJHIP_PROGRAM": name, "RJHIP_RECORDER": "./kernelrec5",
           "RJHIP_CONFIG": "./config.json", "RJHIP_CONFIG_LABEL": CONFIG, "RJHIP_CORPUS": corpus_id,
           "RJHIP_ARTIFACT_LABEL": label}
    if capture:
        env["CORPUS_RECORD_ONLY"] = "1"
    argv = [SETARCH, platform.machine(), "-R", "./program"] + args
    try:
        p = subprocess.run(argv, cwd=out, env=env, capture_output=True, timeout=TIMEOUT)
        code, so, se = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        code, so, se = "timeout", e.stdout or b"", e.stderr or b""
    with open(os.path.join(out, "program.stdout"), "wb") as f:
        f.write(so)
    with open(os.path.join(out, "program.stderr"), "wb") as f:
        f.write(se)
    launches = sorted((d for d in os.listdir(out) if d.startswith(name + "#")),
                      key=lambda d: int(d.rsplit("#", 1)[1]))
    return {"exit": code, "launches": launches,
            "stderr_tail": se.decode(errors="replace").strip().splitlines()[-1:]}


def launch_files(run, fixture):
    d = os.path.join(run, fixture.rsplit("#", 1)[0], fixture)
    rec = open(os.path.join(d, "rec.json"), "rb").read() if os.path.exists(
        os.path.join(d, "rec.json")) else None
    fin = open(os.path.join(d, "final.bin"), "rb").read() if os.path.exists(
        os.path.join(d, "final.bin")) else None
    log = open(os.path.join(d, "recorder.log"), errors="replace").read() if os.path.exists(
        os.path.join(d, "recorder.log")) else ""
    return rec, fin, log


def warnings_of(log):
    counts = {}
    for m in WARN.finditer(log):
        counts[m.group(1)] = counts.get(m.group(1), 0) + 1
    decode = log.count(DECODE)
    if decode:
        counts["decode-failure"] = decode
    return dict(sorted(counts.items()))


def summary_of(rec):
    o = rec["outcome"]
    return {"engine": o["engine"], "exit_code": o["exit_code"], "signal_after": o["signal_after"],
            "waves": len(rec["waves"]), "waves_halted": o["waves_halted"],
            "waves_cancelled": o["waves_cancelled"], "traps": o["traps"],
            "exec_errors": o["exec_errors"]}


def run_set(jobs, items):
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        return list(ex.map(lambda it: run_program(*it), items))


def cmd_record(root, out_dir, jobs, scratch):
    k5, rj, c5 = load_builds(root)
    ident, cid = identity(root, k5, rj, c5)
    progs = programs(c5)
    scratch = scratch or os.path.join(c5_dir(), "runs")
    shutil.rmtree(scratch, ignore_errors=True)
    runs = {r: os.path.join(scratch, r) for r in ("a", "b", "check", "fallback-a", "fallback-b")}

    def items(run, capture_only):
        return [(os.path.join(c5_dir(), p["exe"]), p["args"], p["name"], p["exe"], runs[run],
                 p["capture"] and capture_only, cid) for p in progs
                if capture_only or p["capture"]]

    res_a = run_set(jobs, items("a", True))
    res_b = run_set(jobs, items("b", True))
    res_c = dict(zip([p["name"] for p in progs if p["capture"]], run_set(jobs, items("check", False))))
    problems = []
    rows, fixtures, recordings_out = [], [], []
    fallback_needed = []
    for p, ra, rb in zip(progs, res_a, res_b):
        if ra["launches"] != rb["launches"]:
            problems.append(f"{p['name']}: the capture runs launched differently")
        for fx in ra["launches"]:
            a, fa, la = launch_files(runs["a"], fx)
            b, fb, _ = launch_files(runs["b"], fx)
            if a is None or a != b or fa != fb:
                problems.append(f"{fx}: the capture runs differ")
            if DECODE in la:
                fallback_needed.append(p)
        rc = res_c.get(p["name"])
        if rc is not None:
            for fx in rc["launches"]:
                c, fc, _ = launch_files(runs["check"], fx)
                a, fa, _ = launch_files(runs["a"], fx)
                if c != a or fc != fa:
                    problems.append(f"{fx}: the self-checking run differs from the capture run")
        own = rc if rc is not None else ra
        verdict = own["exit"]
        rows.append({"program": p["program"], "fixture_prefix": p["name"], "args": p["args"],
                     "launches": len(ra["launches"]),
                     "capture_exit": ra["exit"] if p["capture"] else None,
                     "oracle": "pass" if verdict == 0 else "fail", "oracle_exit": verdict,
                     "oracle_message": own["stderr_tail"][0][:300]
                     if verdict != 0 and own["stderr_tail"] else ""})
        for fx in ra["launches"]:
            fixtures.append((fx, p["program"], runs["a"]))
    # Fallback builds for the programs whose primary code rocjitsu cannot decode.
    seen = []
    for p in fallback_needed:
        if p not in seen:
            seen.append(p)
    fb_rows = {f["program"]: f for f in c5.get("fallback_builds", [])}
    fb_items = []
    for p in seen:
        fb = fb_rows.get(p["program"])
        if not fb or fb["status"] != "built":
            continue
        exe = os.path.join(c5_dir(), "semantics-fallback", p["name"])
        fb_items.append((p, exe))
    fa_res = run_set(jobs, [(exe, [], p["name"] + "+fallback", "semantics-fallback/" + p["name"],
                             runs["fallback-a"], True, cid) for p, exe in fb_items])
    fb_res = run_set(jobs, [(exe, [], p["name"] + "+fallback", "semantics-fallback/" + p["name"],
                             runs["fallback-b"], True, cid) for p, exe in fb_items])
    fc_res = run_set(jobs, [(exe, [], p["name"] + "+fallback", "semantics-fallback/" + p["name"],
                             os.path.join(scratch, "fallback-check"), False, cid) for p, exe in fb_items])
    for (p, _exe), ra, rb, rc in zip(fb_items, fa_res, fb_res, fc_res):
        if ra["launches"] != rb["launches"]:
            problems.append(f"{p['name']}+fallback: the capture runs launched differently")
        for fx in ra["launches"]:
            a, fa, _ = launch_files(runs["fallback-a"], fx)
            b, fb, _ = launch_files(runs["fallback-b"], fx)
            if a is None or a != b or fa != fb:
                problems.append(f"{fx}: the capture runs differ")
            fixtures.append((fx, p["program"] + "+fallback", runs["fallback-a"]))
        for fx in rc["launches"]:
            c, fc, _ = launch_files(os.path.join(scratch, "fallback-check"), fx)
            a, fa, _ = launch_files(runs["fallback-a"], fx)
            if c != a or fc != fa:
                problems.append(f"{fx}: the self-checking run differs from the capture run")
        row = next(r for r in rows if r["program"] == p["program"])
        row["fallback"] = {"fixture_prefix": p["name"] + "+fallback", "compiler": fb_rows[p["program"]]["compiler"],
                           "launches": len(ra["launches"]), "oracle": "pass" if rc["exit"] == 0 else "fail",
                           "oracle_exit": rc["exit"],
                           "reason": "rocjitsu cannot decode an instruction of the primary build"}
    if problems:
        for m in problems:
            print(m, file=sys.stderr)
        die(f"{len(problems)} determinism problem(s); nothing written")

    dest = out_dir or root
    rec_dir = os.path.join(dest, RECORDINGS) if not out_dir else os.path.join(out_dir, "recordings5")
    shutil.rmtree(rec_dir, ignore_errors=True)
    os.makedirs(rec_dir)
    entries, fx_rows = [], []
    for fx, prog, run in fixtures:
        raw, _fin, log = launch_files(run, fx)
        rec = json.loads(raw)
        if rec.get("schema") != SCHEMA_RECORDING or rec.get("corpus") != cid or rec.get("fixture") != fx:
            die(f"{fx}: recording has schema/corpus/fixture {rec.get('schema')}/{rec.get('corpus')}/"
                f"{rec.get('fixture')}")
        gz = gzip_bytes(raw)
        path = fx + ".json.gz"
        with open(os.path.join(rec_dir, path), "wb") as f:
            f.write(gz)
        s = summary_of(rec)
        entries.append({"fixture": fx, "path": path, "bytes": len(gz), "sha256": sha256_bytes(gz),
                        "json_sha256": sha256_bytes(raw), "summary": s})
        launch = rec["launch"]
        fx_rows.append({"fixture": fx, "program": prog, "kernel": launch["code"]["kernel"],
                        "driver": launch["driver"], "summary": s, "rocjitsu_warnings": warnings_of(log)})
    entries.sort(key=lambda e: e["fixture"])
    fx_rows.sort(key=lambda e: e["fixture"])
    all_rows = rows + [{"program": p["program"], "status": p["status"], "reason": p["reason"]}
                       for p in c5["programs"] if p["status"] != "built"]
    for r in all_rows:
        b = next(p for p in c5["programs"] if p["program"] == r["program"])
        r["status"] = b["status"]
        r["compiler"] = b["compiler"]
        r["reason"] = b["reason"]
    all_rows.sort(key=lambda r: r["program"])
    n_fb = sum(1 for r in rows if "fallback" in r)
    denom = {
        "programs": len(c5["programs"]),
        "built": c5["counts"]["built"], "failed": c5["counts"]["failed"],
        "rejected": c5["counts"]["rejected"],
        "launched_programs": sum(1 for r in rows if r["launches"] > 0),
        "launches": sum(r["launches"] for r in rows),
        "fallback_programs": n_fb,
        "fallback_launches": sum(r["fallback"]["launches"] for r in rows if "fallback" in r),
        "fixtures": len(entries),
        "programs_passing_own_oracle": sum(1 for r in rows if r["oracle"] == "pass"),
        "fallback_programs_passing_own_oracle": sum(1 for r in rows if "fallback" in r
                                                    and r["fallback"]["oracle"] == "pass"),
        "fixtures_with_exec_errors": sum(1 for e in entries if e["summary"]["exec_errors"]),
        "fixtures_with_rocjitsu_warnings": sum(1 for f in fx_rows if f["rocjitsu_warnings"]),
    }
    fixtures_doc = {"schema": SCHEMA_FIXTURES, "target": TARGET, "corpus_commit": c5["corpus_commit"],
                    "config": CONFIG, "denominator": denom, "programs": all_rows, "fixtures": fx_rows,
                    "determinism": {"capture_runs": 2, "identical": True,
                                    "self_checking_launches_equal_capture": True}}
    manifest = {"schema": SCHEMA_MANIFEST, "identity": ident, "corpus_identity": cid,
                "fixtures_sha256": sha256_bytes((json.dumps(fixtures_doc, indent=1, sort_keys=True)
                                                 + "\n").encode()),
                "recordings": entries}
    if out_dir:
        write_json(os.path.join(out_dir, "o3_fixtures.json"), fixtures_doc)
        write_json(os.path.join(out_dir, "o3_manifest.json"), manifest)
    else:
        write_json(os.path.join(root, FIXTURES), fixtures_doc)
        write_json(os.path.join(root, MANIFEST), manifest)
    print(json.dumps(denom, sort_keys=True))
    return 0


# ---- checks -------------------------------------------------------------------------------

def cmd_check(root, d, records, builds):
    """Without --builds only what the tree determines (no rocjitsu, recorder or corpus build is
    needed: scripts/ci_o3_cdna5.sh); with --builds the whole identity, from the builds."""
    if d:
        fx_path, man_path, rec_dir = (os.path.join(d, "o3_fixtures.json"),
                                      os.path.join(d, "o3_manifest.json"), os.path.join(d, "recordings5"))
    else:
        fx_path, man_path, rec_dir = (os.path.join(root, FIXTURES), os.path.join(root, MANIFEST),
                                      os.path.join(root, RECORDINGS))
    rec_dir = records or rec_dir
    man = json.load(open(man_path))
    ident = man["identity"]
    bad = []
    if sha256_bytes(canonical(ident).encode())[:32] != man["corpus_identity"]:
        bad.append("the corpus identity is not the digest of the manifest's identity")
    tree = {"schema": SCHEMA_MANIFEST, "tool_sha256": sha256_file(os.path.join(root, TOOL)),
            "recorder_sources_sha256": {s: src_digest(root, s) for s in RECORDER_SRC},
            "config_sha256": sha256_file(os.path.join(rj_dir(), CONFIG)), "target": TARGET}
    for k, v in tree.items():
        if ident.get(k) != v:
            bad.append(f"identity {k} differs from the tree")
    if builds:
        full, _cid = identity(root, *load_builds(root))
        diff = sorted(k for k in set(full) | set(ident) if full.get(k) != ident.get(k))
        if diff:
            bad.append(f"identity differs from the builds in {diff}")
    if sha256_file(fx_path) != man["fixtures_sha256"]:
        bad.append("o3_fixtures.json does not match the manifest")
    fx_doc = json.load(open(fx_path))
    if [f["fixture"] for f in fx_doc["fixtures"]] != [e["fixture"] for e in man["recordings"]]:
        bad.append("the fixture list and the manifest's recordings differ")
    names = sorted(n for n in os.listdir(rec_dir) if n.endswith(".json.gz"))
    if names != sorted(e["path"] for e in man["recordings"]):
        bad.append("the recording files are not the manifest's")
    for e in man["recordings"]:
        p = os.path.join(rec_dir, e["path"])
        if not os.path.exists(p):
            continue
        gz = open(p, "rb").read()
        raw = gzip.decompress(gz)
        rec = json.loads(raw)
        if sha256_bytes(gz) != e["sha256"] or sha256_bytes(raw) != e["json_sha256"]:
            bad.append(f"{e['fixture']}: sha256 differs from the manifest")
        if rec["schema"] != SCHEMA_RECORDING or rec["corpus"] != man["corpus_identity"] \
                or rec["fixture"] != e["fixture"] or summary_of(rec) != e["summary"]:
            bad.append(f"{e['fixture']}: schema, corpus, fixture or summary")
    for m in bad:
        print(m, file=sys.stderr)
    if bad:
        return 1
    print(f"o3_cdna5 check: {len(man['recordings'])} recordings match the manifest "
          f"(corpus identity {man['corpus_identity']}; identity checked against the "
          f"{'tree and builds' if builds else 'tree'})")
    return 0


def cmd_same(a, b):
    fa = sorted(os.listdir(os.path.join(a, "recordings5")))
    fb = sorted(os.listdir(os.path.join(b, "recordings5")))
    bad = [] if fa == fb else ["the recording sets differ in names"]
    for n in sorted(set(fa) & set(fb)):
        if open(os.path.join(a, "recordings5", n), "rb").read() != \
                open(os.path.join(b, "recordings5", n), "rb").read():
            bad.append(n)
    for m in bad:
        print(f"differs: {m}", file=sys.stderr)
    if bad:
        return 1
    print(f"same: {len(fa)} recordings identical")
    return 0


def main():
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("record")
    r.add_argument("--out")
    r.add_argument("--jobs", type=int, default=6)
    r.add_argument("--scratch")
    c = sub.add_parser("check")
    c.add_argument("--dir")
    c.add_argument("--records")
    c.add_argument("--builds", action="store_true")
    s = sub.add_parser("same")
    s.add_argument("a")
    s.add_argument("b")
    a = ap.parse_args()
    if a.cmd == "record":
        return cmd_record(root, a.out, a.jobs, a.scratch)
    if a.cmd == "check":
        return cmd_check(root, a.dir, a.records, a.builds)
    return cmd_same(a.a, a.b)


if __name__ == "__main__":
    sys.exit(main())
