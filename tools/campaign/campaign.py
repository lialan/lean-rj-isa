#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Run rocjitsu's own suites in the native, shadow and lean execution backends (plan §4 Phase 5,
docs/campaign.md).

  campaign.py prepare SUITE...            plan the units of each suite (OUT/<suite>/units.json)
  campaign.py run SUITE --mode MODE       run the suite's units in one mode
                                          (OUT/<suite>/<mode>/<unit>/, OUT/<suite>/<mode>/runs.json)
  campaign.py verdicts SUITE...           judge every run (OUT/<suite>/verdicts.json)
  campaign.py identity                    the campaign's binaries, library and host
                                          (OUT/identity.json)

Suites: simd (tests/simd_correctness), kernels (tests/kernels, the O3 fixtures), fuzz
(fuzz/execution seed corpora), isadiff (rj_isa_diff fixtures), hip (rocjitsu's gfx950 HIP/HSA
tests under the CLI), cts (the rocjitsu test corpus's gfx950 CTS under the CLI). Common options:
  --out DIR     run outputs (default $RJISA_CAMPAIGN_OUT or ~/rjisa-builds/campaign-p5)
  --build DIR   patched rocjitsu build (default $RJISA_CAMPAIGN_BUILD or ~/rjisa-builds/ffi-p5-campaign)
  (the cts suite's build: $RJISA_CAMPAIGN_CTS or ~/rjisa-builds/campaign-p5-cts)
  --lib PATH    libRjIsaFfi.so (default this checkout's .lake/build/lib)
  --jobs N      parallel runs (default 16)
  --cpu TIER    baseline (default: RJ_FORCE_SCALAR=1) or detected (a separately labelled run)
  --only ID     restrict a run to these unit ids (repeatable; CI subsets and reruns: the other
                units' entries of the mode's runs.json are kept)
"""

import argparse
import json
import os
import platform
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import runner  # noqa: E402
import suites  # noqa: E402

ROOT = suites.ROOT


def context(a):
    out = os.path.abspath(os.path.expanduser(a.out))
    lean = subprocess.run(["lean", "--print-libdir"], capture_output=True, text=True, check=True)
    return {"out": out, "build": os.path.abspath(os.path.expanduser(a.build)),
            "lib": os.path.abspath(a.lib), "leanshared": os.path.join(lean.stdout.strip(), "libleanshared.so"),
            "rj": os.environ.get("RJ", os.path.expanduser("~/rj-arith-upstream/rocm-systems/emulation/rocjitsu")),
            "rjb": os.environ.get("RJB", os.path.expanduser("~/rj-arith-upstream/build-rocjitsu-e74d2436")),
            "cts": os.path.expanduser(os.environ.get("RJISA_CAMPAIGN_CTS", "~/rjisa-builds/campaign-p5-cts")),
            "jobs": a.jobs}


def require(path, what):
    if not os.path.exists(path):
        raise SystemExit(f"campaign: missing {what}: {path}")


def cmd_prepare(ctx, names):
    for n in names:
        s = suites.SUITES[n](ctx)
        units = s.prepare()
        print(f"campaign: {n}: {len(units)} units")


def cmd_run(ctx, name, mode, cpu, only):
    s = suites.SUITES[name](ctx)
    units, _info = s.load_units()
    units = s.select(units, mode)
    if only:
        units = [u for u in units if u.id in set(only)]
        missing = set(only) - {u.id for u in units}
        if missing:
            raise SystemExit(f"campaign: {name}: unknown or unselected units {sorted(missing)}")
    if mode != "native":
        require(ctx["lib"], "the Lean backend library (lake build RjIsaFfi:shared)")
        require(ctx["leanshared"], "libleanshared.so")
    for u in units[:1]:
        require(u.argv[0], f"the {name} binary")
    mode_dir = os.path.join(s.dir, mode)
    res = runner.run_units(units, mode, mode_dir, ctx["lib"], ctx["leanshared"], cpu, ctx["jobs"],
                           progress=max(1, len(units) // 10), merge=bool(only))
    bad = sum(1 for r in res if r["exit"] != 0 or r["timed_out"])
    print(f"campaign: {name} {mode}: {len(res)} runs, {bad} with a non-zero exit or a time-out")


def cmd_verdicts(ctx, names):
    for n in names:
        s = suites.SUITES[n](ctx)
        units, _info = s.load_units()
        byid = {u.id: u for u in units}
        out = {"suite": n, "modes": {}}
        for mode in runner.MODES:
            runs = runner.read_json(os.path.join(s.dir, mode, "runs.json"))
            if runs is None:
                continue
            rows = []
            for r in runs["runs"]:
                u = byid[r["unit"]]
                d = os.path.join(s.dir, mode, r["dir"])
                nd = os.path.join(s.dir, "native", r["dir"])
                if r["timed_out"] and s.time_box:
                    # Killed at the time box: no output to judge and no adapter report.
                    problems, facts = [], {"time_boxed": True}
                else:
                    problems, facts = s.verdict(u, mode, d, nd)
                    if r["timed_out"]:
                        problems = [f"timed out after {r['timeout']} s"] + problems
                    rep = runner.read_json(os.path.join(d, "report.json")) if mode != "native" else None
                    if s.report_required(mode) and rep is None:
                        problems.append("no adapter report (RJISA_FFI_REPORT)")
                rows.append({"unit": r["unit"], "dir": r["dir"], "seconds": r["seconds"],
                             "exit": r["exit"], "timed_out": r["timed_out"], "problems": problems,
                             "facts": facts})
            out["modes"][mode] = {"cpu": runs["cpu"], "runs": rows}
            bad = sum(1 for x in rows if x["problems"])
            print(f"campaign: {n} {mode}: {len(rows)} runs, {bad} failing")
        runner.write_json(os.path.join(s.dir, "verdicts.json"), out)


def cmd_identity(ctx):
    def sha(p):
        return runner.sha256_file(p) if os.path.exists(p) else None

    b = ctx["build"]
    head = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", ROOT, "status", "--porcelain", "--untracked-files=no"],
                           capture_output=True, text=True).stdout.strip() != ""
    snap = os.path.join(b, "rjisa-ffi")
    cpuinfo = {}
    try:
        for line in open("/proc/cpuinfo"):
            k, _, v = line.partition(":")
            k = k.strip()
            if k in ("model name", "flags") and k not in cpuinfo:
                cpuinfo[k] = v.strip()
    except OSError:
        pass
    flags = set(cpuinfo.get("flags", "").split())
    ident = {
        "lean_rj_isa": {"head": head, "dirty": dirty},
        "library": {"path": ctx["lib"], "sha256": sha(ctx["lib"])},
        "leanshared": {"path": ctx["leanshared"], "sha256": sha(ctx["leanshared"])},
        "build": {"dir": b, "adapter_snapshot": snap,
                  "binaries": {n: sha(os.path.join(b, n)) for n in (
                      "tests/rocjitsu_tests", "fuzz/execution/rj_execution_fuzz",
                      "tools/kernel_equiv/rj_region_run", "tools/rocjitsu-memory")}},
        "rocm_systems_pin": json.load(open(os.path.join(ROOT, "inventory", "upstream.lock.json")))["rocm_systems"]["commit"],
        "cts": runner.read_json(os.path.join(ctx["cts"], "campaign-source.json")),
        "host": {"node": platform.node(), "cpu": cpuinfo.get("model name"),
                 "avx2": "avx2" in flags, "avx512f": "avx512f" in flags,
                 "avx512_bf16": "avx512_bf16" in flags},
    }
    runner.write_json(os.path.join(ctx["out"], "identity.json"), ident)
    print(json.dumps(ident, indent=1))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", default=os.environ.get("RJISA_CAMPAIGN_OUT", "~/rjisa-builds/campaign-p5"))
    ap.add_argument("--build", default=os.environ.get("RJISA_CAMPAIGN_BUILD", "~/rjisa-builds/ffi-p5-campaign"))
    ap.add_argument("--lib", default=os.path.join(ROOT, ".lake", "build", "lib", "liblean_x2drj_x2disa_RjIsaFfi.so"))
    ap.add_argument("--jobs", type=int, default=16)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("prepare")
    p.add_argument("suites", nargs="+", choices=sorted(suites.SUITES))
    p = sub.add_parser("run")
    p.add_argument("suite", choices=sorted(suites.SUITES))
    p.add_argument("--mode", required=True, choices=runner.MODES)
    p.add_argument("--cpu", default="baseline", choices=("baseline", "detected"))
    p.add_argument("--only", action="append", default=[])
    p = sub.add_parser("verdicts")
    p.add_argument("suites", nargs="+", choices=sorted(suites.SUITES))
    sub.add_parser("identity")
    a = ap.parse_args()
    ctx = context(a)
    if a.cmd == "prepare":
        cmd_prepare(ctx, a.suites)
    elif a.cmd == "run":
        cmd_run(ctx, a.suite, a.mode, a.cpu, a.only)
    elif a.cmd == "verdicts":
        cmd_verdicts(ctx, a.suites)
    elif a.cmd == "identity":
        cmd_identity(ctx)


if __name__ == "__main__":
    main()
