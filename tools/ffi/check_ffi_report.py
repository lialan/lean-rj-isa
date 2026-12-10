#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the counters of an FFI run report (docs/ffi.md, "Reports").

  check_ffi_report.py REPORT [EXPR...] [--all-not-covered] [--modes M,...]
                     [--class NAME:EXPR ...]

REPORT is a Level A report (RJISA_LEVELA_REPORT) or a Level B report (RJISA_FFI_REPORT). Each
EXPR compares one value of the report's `totals` with a number: `name==N`, `name>=N` or
`name>N`. --all-not-covered requires every executed class to have been answered "not covered"
or run natively by a guard (Level B). --class NAME:EXPR compares one counter of the per-class
row of class NAME (a class the run did not execute has every counter 0). --modes requires the
report's mode list. Prints the totals, a Level B summary (served, with memory requests, events,
DPP and SDWA words, fallbacks by reason, compared, allowed differences, clock allowances,
mismatches, diagnostics) and the rows of the --class classes, then the batch misses of each class
(count and first reason) and every fallback detail of each class (`fallback_details`); exit status
1 when a check fails.
"""

import argparse
import json
import re
import sys

# Level B counters (lean_backend_cdna4.cpp, kCounterNames; report schema v6).
LEVEL_B = ["calls", "guard", "not_covered", "model_gap", "batch_miss", "served",
           "effect_unsupported", "effect_memory", "served_allowance", "served_memory",
           "served_events", "served_dpp", "served_sdwa", "shadow_compared", "shadow_mismatched",
           "shadow_allowed", "shadow_allowed_words", "shadow_clock_allowed",
           "shadow_events_uncompared", "ub_lean", "shadow_ub_native", "shadow_ub_differ"]


def summary(t):
    """served, fallback by reason, compared, allowed, mismatched, diagnostics (Level B totals)."""
    if "served" not in t:
        return None
    fb = {k: t.get(k, 0) for k in ("guard", "not_covered", "model_gap", "batch_miss",
                                   "effect_unsupported", "effect_memory")}
    return (f"served {t['served']} (with allowance {t.get('served_allowance', 0)}, with memory "
            f"request {t.get('served_memory', 0)}, with events {t.get('served_events', 0)}, DPP "
            f"{t.get('served_dpp', 0)}, SDWA {t.get('served_sdwa', 0)}); fallback "
            + ", ".join(f"{k} {v}" for k, v in fb.items())
            + f"; compared {t.get('shadow_compared', 0)}, allowed {t.get('shadow_allowed', 0)} "
            f"({t.get('shadow_allowed_words', 0)} words), clock allowances "
            f"{t.get('shadow_clock_allowed', 0)}, mismatched "
            f"{t.get('shadow_mismatched', 0)}; diagnostics: Lean {t.get('ub_lean', 0)}, native "
            f"{t.get('shadow_ub_native', 0)}, calls differing {t.get('shadow_ub_differ', 0)}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("report")
    ap.add_argument("exprs", nargs="*")
    ap.add_argument("--all-not-covered", action="store_true")
    ap.add_argument("--modes")
    ap.add_argument("--class", dest="classes", action="append", default=[])
    a = ap.parse_intermixed_args()
    with open(a.report) as f:
        r = json.load(f)
    t = r["totals"]
    bad = []

    def compare(where, values, e):
        m = re.fullmatch(r"(\w+)(==|>=|>)(\d+)", e)
        if not m:
            sys.exit(f"check_ffi_report: cannot parse '{e}'")
        k, op, n = m.group(1), m.group(2), int(m.group(3))
        v = values.get(k)
        ok = v is not None and {"==": v == n, ">=": v >= n, ">": v > n}[op]
        if not ok:
            bad.append(f"{where}{k} = {v}, expected {op} {n}")

    for e in a.exprs:
        compare("", t, e)
    rows = {row["class"]: row for row in r.get("per_class", [])}
    shown = []
    for ce in a.classes:
        name, sep, e = ce.partition(":")
        if not sep:
            sys.exit(f"check_ffi_report: cannot parse --class '{ce}'")
        row = rows.get(name)
        if row is None:
            row = {"class": name, **{k: 0 for k in LEVEL_B}}
        if name not in shown:
            shown.append(name)
        compare(f"class {name}: ", row, e)
    if a.all_not_covered:
        for row in r["per_class"]:
            if row["not_covered"] + row["guard"] != row["calls"]:
                bad.append(f"class {row['class']}: {row['calls']} calls, {row['not_covered']} not "
                           f"covered, {row['guard']} guarded")
    if a.modes is not None and r.get("modes") != a.modes.split(","):
        bad.append(f"modes {r.get('modes')}, expected {a.modes.split(',')}")
    print(f"{a.report}: {json.dumps(t)}")
    if (line := summary(t)) is not None:
        print(f"  {line}")
    for name in shown:
        row = rows.get(name, {})
        print(f"  {name}: " + json.dumps({k: v for k, v in row.items()
                                          if k not in ("class", "class_id", "covered")}))
    # Batch misses per class (wire version 4: reads outside the request's register batch).
    for row in r.get("per_class", []):
        if row.get("batch_miss", 0):
            print(f"  batch_miss {row['class']}: {row['batch_miss']} of {row['calls']} calls; "
                  f"first: {row.get('first_batch_miss', '')}")
    # Every fallback detail (report schema v6): kind, calls and the detail text.
    for row in r.get("per_class", []):
        for d in row.get("fallback_details", []):
            print(f"  fallback {row['class']}: {d['kind']} {d['calls']}: {d['detail']}")
        if row.get("fallback_details_other", 0):
            print(f"  fallback {row['class']}: {row['fallback_details_other']} calls with "
                  f"further details")
    for b in bad:
        print("FAIL", b)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
