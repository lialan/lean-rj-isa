#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Run the gfx950 baseline launch with an FFI-enabled harness and compare it with the native
baseline (oracle/baseline/manifest.json), bit for bit.

The run is the manifest's acceptance launch (tools/baseline/native_baseline.py: CPU baseline tier,
observers on, the pinned $RJB/kernels/matmul_tiled.o). Every value native_baseline.reduce_run
derives from it (output, final memory image and pages, changed pages, initial and final wave
state, the executed instruction stream, per-wave counts, wave arithmetic flags, errors, traps,
outcome, placement) and the initial memory image must equal the manifest's checks.

  check_ffi_launch.py --root REPO --exe HARNESS --out DIR [--label L] [--env K=V ...]
                      [--repeat N] [--json FILE] [--config FILE]

--env sets variables for the harness (RJ_EXECUTION_BACKEND, RJ_LEAN_BACKEND_LIB, ...; K= unsets
K); --repeat runs it N times and reports the fastest wall time (every run is compared);
--config launches with another config (the manifest's config plus FFI keys). Exit status 1 on
any difference. Environment: RJ, RJB (pinned source and build, as for native_baseline.py).
"""

import argparse
import json
import os
import sys
import time

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools", "baseline"))
import native_baseline as nb  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--exe", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--label", default="ffi")
    ap.add_argument("--env", action="append", default=[])
    ap.add_argument("--repeat", type=int, default=1)
    ap.add_argument("--json")
    ap.add_argument("--config", help="launch with this config instead of $RJ/" + nb.CONFIG)
    a = ap.parse_args()
    rj, rjb = os.environ.get("RJ"), os.environ.get("RJB")
    if not rj or not rjb:
        sys.exit("check_ffi_launch: RJ and RJB must be set")
    if a.config:
        nb.CONFIG = os.path.realpath(a.config)  # run_harness joins it to $RJ; absolute wins
    for kv in a.env:
        k, _, v = kv.partition("=")
        if v:
            os.environ[k] = v
        else:
            os.environ.pop(k, None)
    with open(os.path.join(a.root, nb.MANIFEST)) as f:
        want = json.load(f)["checks"]

    times, diffs = [], []
    for i in range(a.repeat):
        d = os.path.join(a.out, f"run{i}")
        t0 = time.monotonic()
        run = nb.run_harness(a.exe, rj, rjb, d, "baseline", True)
        times.append(time.monotonic() - t0)
        got = nb.reduce_run(run, d)[0]
        got["memory_initial_sha256"] = nb.sha256_file(os.path.join(d, "memory_initial.bin"))
        got["code_object_sha256"] = nb.sha256_file(os.path.join(d, "code_object.elf"))
        for k in sorted(got):
            if k not in want:
                diffs.append(f"run {i}: {k} is not a manifest check")
            elif got[k] != want[k]:
                diffs += [f"run {i}: {x}" for x in nb.compare(want[k], got[k], k + ".")]
        compared = len(got)
    for x in diffs:
        print("DIFF", x)
    summary = {"label": a.label, "env": a.env, "runs": a.repeat, "seconds_min": min(times),
               "seconds": times, "checks_compared": compared, "differences": len(diffs)}
    if a.json:
        with open(a.json, "w") as f:
            json.dump(summary, f, indent=1)
            f.write("\n")
    print(f"{a.label}: {'PASS' if not diffs else 'FAIL'}: {compared} check values x {a.repeat} "
          f"run(s) {'equal' if not diffs else 'vs'} the native baseline manifest; "
          f"wall {min(times):.3f} s (fastest of {a.repeat})")
    sys.exit(1 if diffs else 0)


if __name__ == "__main__":
    main()
