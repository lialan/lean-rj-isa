#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Run every validation case on the original and the ported RegionExecutor and compare.

  check.py --orig ORIG_DRIVER --port PORT_DRIVER [--update]

Each case runs once per driver (`rj_region_run CASE --trace`). A case passes when both outputs
(decoded region text, outcome, per-step trace and final MachineState) are identical, the case input
still has its recorded digest, and both outputs equal the recorded results in results/. A case
with "port_check": {"allow_nan_payload": true} also accepts f32 NaN results whose payloads differ
(both sides NaN, the lane tagged as an f32 result on both sides); they are listed in
comparison.json. --update records the results, comparison.json and manifest.json instead of
checking against them (only when original and port agree). Exit status 1 on any difference.
"""
import argparse
import glob
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, ".."))
ORIG_COMMIT = "9734ccdef79c035396c72035abf48031f22ab79e"
ORIG_BASE = "9d4bb68ae82892243ae474b0122fdb84ed17a4d6"
PIN = "e74d2436033fa1b00b26d3fbff0d9a7fbd70b9d3"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    return sha(open(path, "rb").read())


def tree_sha(paths):
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(os.path.relpath(p, ROOT).encode() + b"\0" + open(p, "rb").read() + b"\0")
    return h.hexdigest()


def diff(a, b, path="", out=None):
    """(path, left, right) where two JSON values differ; a missing member is None."""
    out = [] if out is None else out
    if isinstance(a, dict) and isinstance(b, dict):
        for k in list(a) + [k for k in b if k not in a]:
            if k not in a or k not in b:
                out.append(("%s.%s" % (path, k), a.get(k), b.get(k)))
            else:
                diff(a[k], b[k], "%s.%s" % (path, k), out)
    elif isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            out.append((path + ".length", len(a), len(b)))
        for i, (x, y) in enumerate(zip(a, b)):
            diff(x, y, "%s[%d]" % (path, i), out)
    elif a != b:
        out.append((path, a, b))
    return out


def fmt(d, left, right):
    return ["%s: %s %r vs %s %r" % (p, left, x, right, y) for p, x, y in d]


K_FP_F32 = 1 << 4  # FpTag kFpF32 (src/effects.h)
VLANE = re.compile(r"^\.state\.vgprs\.([va]\d+)\[(\d+)\]$")


def is_f32_nan(text):
    v = int(text, 16)
    return (v & 0x7F800000) == 0x7F800000 and (v & 0x007FFFFF) != 0


def f32_tagged(out, reg, lane):
    tags = out["state"].get("fp", {}).get("vgprs", {}).get(reg)
    return tags is not None and int(tags[2 * lane:2 * lane + 2], 16) & K_FP_F32 != 0


def split_nan_payload(d, o, p):
    """Differences that are only the payload of an f32 NaN result (both sides NaN, the lane
    tagged as an f32 floating-point result on both sides), and the rest."""
    allowed, rest = [], []
    for path, x, y in d:
        m = VLANE.match(path)
        if (m and isinstance(x, str) and isinstance(y, str) and is_f32_nan(x) and is_f32_nan(y)
                and f32_tagged(o, m.group(1), int(m.group(2)))
                and f32_tagged(p, m.group(1), int(m.group(2)))):
            allowed.append((path, x, y))
        else:
            rest.append((path, x, y))
    return allowed, rest


def run(exe, case, out):
    r = subprocess.run([exe, case, "--trace", "-o", out], capture_output=True, text=True)
    if r.returncode != 0:
        return None, "exit %d: %s" % (r.returncode, r.stderr.strip())
    return open(out, "rb").read(), None


def write_gz(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0) as g:
            g.write(data)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--orig", required=True)
    ap.add_argument("--port", required=True)
    ap.add_argument("--update", action="store_true")
    a = ap.parse_args()
    cases = sorted(glob.glob(os.path.join(HERE, "cases", "*.json")))
    if not cases:
        sys.exit("no cases under " + os.path.join(HERE, "cases"))
    manifest_path = os.path.join(HERE, "manifest.json")
    manifest = None if a.update else json.load(open(manifest_path))
    port_sources = (glob.glob(os.path.join(ROOT, "src", "*")) +
                    glob.glob(os.path.join(ROOT, "patches", "*.patch")))
    notes, failures, rows, recorded = [], 0, {}, {}
    if manifest:
        for key, now in (("orig_driver_sha256", file_sha(a.orig)),
                         ("port_driver_sha256", file_sha(a.port)),
                         ("port_source_sha256", tree_sha(port_sources))):
            if manifest[key] != now:
                notes.append("%s changed since the recorded run (%s -> %s)" %
                             (key, manifest[key][:12], now[:12]))
    with tempfile.TemporaryDirectory() as tmp:
        for path in cases:
            name = os.path.basename(path)[:-len(".json")]
            row = {}
            input_sha = file_sha(path)
            problems = []
            if manifest and manifest["cases"].get(name, {}).get("input_sha256") != input_sha:
                problems.append("input differs from the recorded case (or is new)")
            outs = {}
            for side, exe in (("orig", a.orig), ("port", a.port)):
                data, err = run(exe, path, os.path.join(tmp, "%s.%s.json" % (name, side)))
                if err:
                    problems.append("%s: %s" % (side, err))
                outs[side] = data
            if outs["orig"] is not None and outs["port"] is not None:
                o, p = json.loads(outs["orig"]), json.loads(outs["port"])
                row["status"] = o["outcome"]["status"]
                row["executed"] = o["outcome"]["executed"]
                row["exit_pc"] = o["outcome"]["exit_pc"]
                d = diff(o, p)
                allow = json.load(open(path)).get("port_check", {})
                if allow.get("allow_nan_payload"):
                    allowed, d = split_nan_payload(d, o, p)
                    if allowed:
                        row["allowed_differences"] = {"reason": allow.get("reason", ""),
                                                      "nan_payload": fmt(allowed, "orig", "port")}
                row["orig_vs_port"] = fmt(d, "orig", "port") if d else "identical"
                problems += ["orig vs port " + x for x in fmt(d, "orig", "port")]
                for side in ("orig", "port"):
                    rec = os.path.join(HERE, "results", side, name + ".json.gz")
                    if a.update:
                        continue
                    if not os.path.exists(rec):
                        problems.append("no recorded %s result" % side)
                        continue
                    old = json.loads(gzip.open(rec).read())
                    dd = diff(old, json.loads(outs[side]))
                    problems += ["%s: " % side + x for x in fmt(dd, "recorded", "now")]
                row["recorded"] = "recorded by this run" if a.update else (
                    "differs" if any(" recorded " in x for x in problems) else "identical")
            row["input_sha256"] = input_sha
            for side in ("orig", "port"):
                if outs[side] is not None:
                    row[side + "_output_sha256"] = sha(outs[side])
            if problems:
                failures += 1
                row["problems"] = problems
            rows[name] = row
            recorded[name] = outs
            flag = "ok  " if not problems else "FAIL"
            nan = len(row.get("allowed_differences", {}).get("nan_payload", []))
            print("%s %-36s %-10s executed=%-4s exit_pc=%-7s%s" %
                  (flag, name, row.get("status", "-"), row.get("executed", "-"),
                   row.get("exit_pc", "-"), "  (%d f32 NaN payload lanes differ)" % nan
                   if nan else ""))
            for x in problems[:12]:
                print("     " + x)
    for n in notes:
        print("note: " + n)
    if a.update:
        if failures:
            print("not recording: %d case(s) differ" % failures)
            return 1
        for name, outs in recorded.items():
            for side in ("orig", "port"):
                write_gz(os.path.join(HERE, "results", side, name + ".json.gz"), outs[side])
        comparison = {"original": ORIG_COMMIT, "port_pin": PIN, "cases": rows}
        with open(os.path.join(HERE, "comparison.json"), "w") as f:
            json.dump(comparison, f, indent=1)
            f.write("\n")
        man = {
            "original": {"commit": ORIG_COMMIT, "base": ORIG_BASE,
                         "build": "existing build of the original worktree (Release, g++-13)"},
            "port": {"rocm_systems": PIN, "build": "oracle/region/build.sh (Release, g++-13)"},
            "orig_driver_sha256": file_sha(a.orig),
            "port_driver_sha256": file_sha(a.port),
            "port_source_sha256": tree_sha(port_sources),
            "regions_sha256": file_sha(os.path.join(HERE, "regions.json")),
            "cases": {n: {k: v for k, v in r.items() if k.endswith("sha256")}
                      for n, r in rows.items()},
        }
        with open(manifest_path, "w") as f:
            json.dump(man, f, indent=1)
            f.write("\n")
        print("recorded %d cases" % len(rows))
        return 0
    print("%d case(s), %d failing" % (len(rows), failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
