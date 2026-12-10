#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check an isatest_o1_cdna5 --results file for the cdna5 SALU, SCTRL and BARRIER classes.

  check_cdna5_scalar_o1.py RESULTS [--require CLASSES]

Fails when the results have a failure, when a SALU/SCTRL/BARRIER class (families from
inventory/isa/cdna5/families.json) has a record with no form or a gap whose reason no decided gap
of inventory/isa/cdna5/evidence/config/<family>.json names, or when a class listed in --require
(comma-separated ids, default: every class of the three families the results saw) has no passing
record. Prints one summary line per family.
"""
import json
import os
import re
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
FAMILIES = ('SALU', 'SCTRL', 'BARRIER')


def decided_patterns(family):
    p = os.path.join(ROOT, 'inventory', 'isa', 'cdna5', 'evidence', 'config',
                     family.lower() + '.json')
    if not os.path.exists(p):
        return []
    with open(p) as f:
        return [re.compile(g['match']) for g in json.load(f).get('decided_gaps', [])]


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    with open(argv[0]) as f:
        res = json.load(f)
    with open(os.path.join(ROOT, 'inventory', 'isa', 'cdna5', 'families.json')) as f:
        fams = {int(k): v for k, v in json.load(f)['classes'].items()}
    mine = {c: f for c, f in fams.items() if f in FAMILIES}
    pats = {f: decided_patterns(f) for f in FAMILIES}
    bad = []
    if res.get('failures'):
        bad.append(f'{res["failures"]} failing record(s)')
    for c, n in res.get('no_form', {}).items():
        if int(c) in mine:
            bad.append(f'class {c} ({mine[int(c)]}): {n} record(s) without a form')
    passes, seen = {}, set()
    for cell, verdicts in res.get('forms', {}).items():
        c = int(cell.split()[0])
        if c not in mine:
            continue
        seen.add(c)
        passes[c] = passes.get(c, 0) + verdicts.get('pass', 0)
    for key, n in res.get('gaps', {}).items():
        cls, _, reason = key.partition(': ')
        c = int(cls)
        if c not in mine:
            continue
        if not any(p.search(reason) for p in pats[mine[c]]):
            bad.append(f'class {c} ({mine[c]}): {n} open gap(s): {reason}')
    require = seen
    if len(argv) > 2 and argv[1] == '--require':
        require = {int(x) for x in argv[2].split(',') if x}
    for c in sorted(require):
        if not passes.get(c):
            bad.append(f'class {c} ({mine.get(c, "?")}): no passing record')
    for fam in FAMILIES:
        cls = [c for c in seen if mine[c] == fam]
        print(f'{fam}: {len(cls)} classes replayed, {sum(passes.get(c, 0) for c in cls)} passing '
              f'records')
    for b in bad:
        print('FAIL ' + b)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
