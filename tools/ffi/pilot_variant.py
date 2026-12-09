#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Run the pilot fixture (oracle/pilot) once in a variant the manifest does not describe (another
arithmetic semantics, an injection that changes NaN payloads) and compare it with a reference run
of the same variant (docs/ffi.md, "Running").

  pilot_variant.py --exe HARNESS --out DIR --label L --save FILE [--config CONFIG]
                   [--env K=V ...] [--against REF] [--lean-report REPORT]

Saves the run's check values (oracle/pilot/pilot_native.py `reduce`) and output words to FILE.
With --against REF (a saved reference run): every check value and output word must be equal (bit
identical), except that when --lean-report names a lean-mode report whose totals count served
replies with a NaN allowance (`served_allowance` > 0), output words may differ where both are
binary32 NaNs; the check values that follow from the output and final register values are then
not compared. Exit status 1 on any other difference.
"""

import argparse
import json
import os
import struct
import sys

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "oracle", "pilot"))
import pilot_native as pn  # noqa: E402

# Check values that follow from output or final register values.
VALUE_KEYS = {"output_C_sha256", "memory_final_sha256", "memory_final_pages",
              "reference_mismatch_count", "reference_mismatches", "reference_values_checked",
              "final_waves_sha256"}


def is_nan32(w):
    return (w & 0x7F800000) == 0x7F800000 and (w & 0x007FFFFF) != 0


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--exe", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--label", required=True)
    ap.add_argument("--save", required=True)
    ap.add_argument("--config")
    ap.add_argument("--env", action="append", default=[])
    ap.add_argument("--against")
    ap.add_argument("--lean-report")
    a = ap.parse_args()
    rj = os.environ["RJ"]
    pn.env_args(a.env)
    ko = os.path.join(ROOT, pn.FROZEN_DIR, "code_object.gfx950.elf")
    config = os.path.realpath(a.config) if a.config else None
    run = pn.run_pilot(os.path.realpath(a.exe), ko, rj, a.out, "baseline", True, config)
    checks, out_bytes = pn.reduce(run, a.out, ROOT)[:2]
    words = list(struct.unpack(f"<{len(out_bytes) // 4}I", out_bytes))
    doc = {"label": a.label, "env": a.env, "config": a.config, "checks": checks,
           "out_words": out_bytes.hex()}
    with open(a.save, "w") as f:
        json.dump(doc, f, indent=1)
        f.write("\n")
    nan_results = sum(map(is_nan32, words))
    if not a.against:
        print(f"{a.label}: {len(checks)} check values, {len(words)} output words "
              f"({nan_results} NaN); saved {a.save}")
        return 0
    with open(a.against) as f:
        ref = json.load(f)
    ref_words = list(struct.unpack(f"<{len(ref['out_words']) // 8}I",
                                   bytes.fromhex(ref["out_words"])))
    allowance = 0
    if a.lean_report:
        with open(a.lean_report) as f:
            allowance = json.load(f)["totals"].get("served_allowance", 0)
    bad = []
    if len(words) != len(ref_words):
        bad.append(f"{len(words)} output words, reference {len(ref_words)}")
    diff = [i for i, (x, y) in enumerate(zip(words, ref_words)) if x != y]
    nan_only = all(is_nan32(words[i]) and is_nan32(ref_words[i]) for i in diff)
    if diff and not (allowance and nan_only):
        bad += [f"output word {i}: 0x{words[i]:08x}, reference 0x{ref_words[i]:08x}"
                for i in diff[:10]]
    for k in sorted(set(checks) | set(ref["checks"])):
        if diff and k in VALUE_KEYS:
            continue
        if checks.get(k) != ref["checks"].get(k):
            bad.append(f"check value {k} differs")
    for b in bad:
        print("DIFF", b)
    what = ("bit identical" if not diff else
            f"{len(diff)} output words differ, all NaN in both ({allowance} served replies "
            f"with a NaN allowance)")
    print(f"{a.label} vs {ref['label']}: {'PASS' if not bad else 'FAIL'}: {len(checks)} check "
          f"values, {len(words)} output words ({nan_results} NaN); {what}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
