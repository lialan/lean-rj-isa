#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check isatest_o1 results for the pilot classes (docs/pilot.md).

  check_o1_pilot.py RESULTS.json...

RESULTS are `isatest_o1 --results` files (summed when several). Requires: no failure; for each
pilot class (127 s_add_u32, 265 v_mov_b32 VOP1, 551 v_add_f32 VOP2, 805 v_add_f32 VOP3), at
the callback and the issue boundary and in semantics modes 0, 1, 2, 3 and 7, at least one
passing record and no failing one; and no gap other than the DPP/SDWA modifier paths of 265 and
551. Prints the per-class pass and gap totals; exit status 1 when a check fails.
"""

import json
import sys

CLASSES = (127, 265, 551, 805)
MODES = (0, 1, 2, 3, 7)
ALLOWED_GAP = "DPP/SDWA modifier path is not modeled"


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    failures = 0
    forms, gaps = {}, {}
    for p in sys.argv[1:]:
        with open(p) as f:
            r = json.load(f)
        failures += r["failures"]
        for k, v in r.get("forms", {}).items():
            row = forms.setdefault(k, {})
            for verdict, n in v.items():
                row[verdict] = row.get(verdict, 0) + n
        for k, n in r.get("gaps", {}).items():
            gaps[k] = gaps.get(k, 0) + n
    bad = []
    if failures:
        bad.append(f"{failures} failures")
    for cls in CLASSES:
        tot = {}
        for boundary in ("callback", "issue"):
            for m in MODES:
                v = forms.get(f"{cls} {boundary} m{m}", {})
                for verdict, n in v.items():
                    tot[verdict] = tot.get(verdict, 0) + n
                if v.get("pass", 0) == 0:
                    bad.append(f"class {cls} {boundary} mode {m}: no passing record ({v})")
                if v.get("fail", 0):
                    bad.append(f"class {cls} {boundary} mode {m}: {v['fail']} failures")
        print(f"class {cls}: {json.dumps(tot, sort_keys=True)}")
    for k, n in sorted(gaps.items()):
        cls = k.split(":")[0]
        if cls in ("265", "551") and ALLOWED_GAP in k:
            print(f"gap {k}: {n}")
        elif cls in tuple(str(c) for c in CLASSES):
            bad.append(f"unexpected gap {k}: {n}")
    for b in bad:
        print("FAIL", b)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
