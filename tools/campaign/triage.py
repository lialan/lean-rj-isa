#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Reproducers for the campaign's unserved paths and mismatches (docs/campaign.md, "Triage").

  triage.py [--max N] [--want K] repro SUITE UNIT CLASS
      rerun UNIT of SUITE in shadow mode with request capture (RJISA_FFI_CAPTURE, at most N
      requests per class), run the records of CLASS through Lean (rjisa_bench replay, no native
      side; chunks of the capture, bisected), keep up to K records Lean does not serve and the
      first served one, and write OUT/triage/<suite>/<class>/<unit>/repro.json: per record the
      encoding words, literal, request bytes (the Level B request: registers, lanes and memory
      replies the instruction reads) and Lean's status; plus the run's shadow-log records of
      CLASS (native vs Lean per location) and the adapter report's row of CLASS
  triage.py [--max N] [--want K] all
      repro for every unserved path (first unit of each suite, mode and class) and every
      mismatching class of OUT's runs

report.py build attaches these files to campaign.json's unserved and mismatch entries.
"""

import argparse
import json
import os
import shutil
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import runner  # noqa: E402
import suites  # noqa: E402

ROOT = suites.ROOT
MAGIC = 0x43504A52


def records(path):
    """The records of a capture file (tools/perf/README.md "Capture format")."""
    out = []
    data = open(path, "rb").read() if os.path.exists(path) else b""
    i = 0
    while i + 28 <= len(data):
        magic, ver, cls, nw = struct.unpack_from("<IIII", data, i)
        lit, size = struct.unpack_from("<QI", data, i + 16)
        if magic != MAGIC or ver != 1:
            raise SystemExit(f"triage: {path}: bad record at byte {i}")
        end = i + 28 + 4 * nw + size
        words = list(struct.unpack_from(f"<{nw}I", data, i + 28))
        out.append({"class_id": cls, "words": words, "literal": lit,
                    "raw": data[i:end], "request": data[i + 28 + 4 * nw:end]})
        i = end
    return out


def repro_path(out, suite, uid, cls):
    return os.path.join(out, "triage", suite, runner.safe(cls), runner.safe(uid), "repro.json")


def class_id(name):
    status = json.load(open(os.path.join(ROOT, "inventory/isa/cdna4/isa_status.json")))
    for c in status["classes"]:
        if c["class"] == name:
            return c["id"]
    raise SystemExit(f"triage: unknown class {name}")


def lean_statuses(bench, recs, work):
    """The set of Lean statuses of `recs` (one class), each run once through
    RjIsaFfi.Cdna4.exec by rjisa_bench replay (no native side)."""
    path = os.path.join(work, "one.bin")
    with open(path, "wb") as f:
        for r in recs:
            f.write(r["raw"])
    out = os.path.join(work, "one.json")
    # rjisa_bench replay keeps the first 32 records of a class unless told otherwise.
    p = subprocess.run([bench, "replay", path, out, "--reps", "1", "--max-records", str(len(recs))],
                       capture_output=True, text=True)
    if p.returncode != 0:
        return {f"replay failed: {p.stderr.strip()[-200:]}"}
    j = json.load(open(out))
    return set(j["per_class"][0]["status"]) if j["per_class"] else {"no record"}


def pick_records(bench, recs, work, want, chunk=256):
    """Up to `want` records whose Lean status is not `served` (bisecting chunks of the capture,
    in capture order), plus the first served record; with the number of records looked at."""
    found, served, seen = [], [], 0

    def bisect(part):
        st = lean_statuses(bench, part, work)
        if st == {"served"}:
            if not served:
                served.append((part[0], "served"))
            return
        if len(part) == 1:
            found.append((part[0], ",".join(sorted(st))))
            return
        half = len(part) // 2
        bisect(part[:half])
        if len(found) < want:
            bisect(part[half:])

    for i in range(0, len(recs), chunk):
        part = recs[i:i + chunk]
        seen += len(part)
        bisect(part)
        if len(found) >= want and served:
            break
    return found[:want] + served, seen


def repro(ctx, suite, uid, cls, cap_max, want=4):
    s = suites.SUITES[suite](ctx)
    units, _info = s.load_units()
    unit = next((u for u in units if u.id == uid), None)
    if unit is None:
        raise SystemExit(f"triage: {suite} has no unit {uid}")
    cid = class_id(cls)
    tdir = os.path.join(ctx["out"], "triage", suite, runner.safe(cls))
    env = dict(unit.env)
    env.update({"RJISA_FFI_CAPTURE": "{out}/capture.bin", "RJISA_FFI_CAPTURE_MAX": str(cap_max),
                "RJISA_SHADOW_LOG_MAX": "64"})
    u = runner.Unit(unit.id, unit.argv, unit.timeout, unit.meta, env, unit.cwd)
    res = runner.run_one(u, "shadow", tdir, ctx["lib"], ctx["leanshared"], "baseline")
    d = os.path.join(tdir, runner.safe(uid))
    bench = os.path.join(ROOT, ".lake", "build", "bin", "rjisa_bench")
    if not os.path.exists(bench):
        raise SystemExit("triage: needs rjisa_bench (lake build rjisa_bench)")
    recs = [r for r in records(os.path.join(d, "capture.bin")) if r["class_id"] == cid]
    picked, looked = pick_records(bench, recs, d, want)
    rows = [{"words": ["0x%08x" % w for w in r["words"]], "literal": "0x%x" % r["literal"],
             "request": r["request"].hex(), "lean": st} for r, st in picked]
    rep = runner.read_json(os.path.join(d, "report.json"), {})
    row = next((x for x in rep.get("per_class", []) if x["class_id"] == cid), None)
    logs = []
    if os.path.exists(os.path.join(d, "shadow.log")):
        for line in open(os.path.join(d, "shadow.log")):
            try:
                j = json.loads(line)
            except ValueError:
                continue
            if j.get("class_id") == cid:
                logs.append(j)
    out = {"suite": suite, "unit": uid, "class": cls, "class_id": cid, "exit": res["exit"],
           "argv": res["argv"], "capture_max": cap_max, "captured": len(recs), "looked_at": looked,
           "report_row": row,
           "records": rows, "shadow_log": logs[:16]}
    # Capture files hold every class's requests; keep only the class's records.
    for n in ("capture.bin", "one.bin", "one.json"):
        if os.path.exists(os.path.join(d, n)):
            os.remove(os.path.join(d, n))
    path = repro_path(ctx["out"], suite, uid, cls)
    runner.write_json(path, out)
    statuses = {}
    for r in rows:
        statuses[r["lean"]] = statuses.get(r["lean"], 0) + 1
    print(f"triage: {suite} {uid} {cls}: {len(rows)} records {statuses} -> {os.path.relpath(path, ctx['out'])}")
    return out


def repro_unit(out, u, cap_max):
    """The listed unit of an unserved path whose shadow run made the fewest calls of the class
    (preferring one within the capture limit, so every record of the class is captured)."""
    best = []
    for uid in u["units"]:
        rep = runner.read_json(os.path.join(out, u["suite"], "shadow", runner.safe(uid), "report.json"), {})
        row = next((x for x in rep.get("per_class", []) if x["class"] == u["class"]), None)
        if row:
            best.append((row["calls"] > cap_max, row["calls"], uid))
    return min(best)[2] if best else u["units"][0]


def cmd_all(ctx, cap_max, want):
    import report
    # Every reproducer is remade from the current runs.
    shutil.rmtree(os.path.join(ctx["out"], "triage"), ignore_errors=True)
    doc = report.build(ctx["out"])
    seen = set()
    todo = []
    for u in doc["unserved"]:
        if u["mode"] != "shadow" or not u["units"]:
            continue
        key = (u["suite"], repro_unit(ctx["out"], u, cap_max), u["class"])
        if key not in seen:
            seen.add(key)
            todo.append(key)
    for m in doc["mismatches"]:
        key = (m["suite"], m["unit"], m["class"])
        if key not in seen:
            seen.add(key)
            todo.append(key)
    for suite, uid, cls in todo:
        repro(ctx, suite, uid, cls, cap_max, want)


def main():
    import campaign
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", default=os.environ.get("RJISA_CAMPAIGN_OUT", "~/rjisa-builds/campaign-p5"))
    ap.add_argument("--build", default=os.environ.get("RJISA_CAMPAIGN_BUILD", "~/rjisa-builds/ffi-p5-campaign"))
    ap.add_argument("--lib", default=os.path.join(ROOT, ".lake", "build", "lib", "liblean_x2drj_x2disa_RjIsaFfi.so"))
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--max", type=int, default=20000, help="captured requests per class")
    ap.add_argument("--want", type=int, default=4, help="records kept per class whose Lean status is not served")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("repro")
    p.add_argument("suite", choices=sorted(suites.SUITES))
    p.add_argument("unit")
    p.add_argument("cls")
    sub.add_parser("all")
    a = ap.parse_args()
    ctx = campaign.context(a)
    if a.cmd == "repro":
        repro(ctx, a.suite, a.unit, a.cls, a.max, a.want)
    else:
        cmd_all(ctx, a.max, a.want)


if __name__ == "__main__":
    main()
