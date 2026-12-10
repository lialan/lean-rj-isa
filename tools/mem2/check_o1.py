#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check cdna5 O1 results (tools/o1_cdna5/o1.py run ... --out OUT, OUT/results.json) of the
p8-mem2 classes (MEM_VGLOBAL, MEM_VFLAT, MEM_VSCRATCH, VIMAGE).

  check_o1.py --list                 print the classes, comma separated
  check_o1.py RESULTS.json...        check replays restricted to those classes

A replay passes when every class of the families it holds has a form (none in `no_form`), every
verdict cell of these classes passes (callback and issue; tensor and deferred on the memory
corpus) except for gaps a decided gap of the class's family names
(inventory/isa/cdna5/evidence/config/<family>.json), each class it holds has a passing callback
record, and a replay holding tensor or deferred records has passing ones.
"""
import collections
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FAMILIES = ('MEM_VGLOBAL', 'MEM_VFLAT', 'MEM_VSCRATCH', 'VIMAGE')
CONFIG = os.path.join(ROOT, 'inventory', 'isa', 'cdna5', 'evidence', 'config')


def families():
    with open(os.path.join(ROOT, 'inventory', 'isa', 'cdna5', 'families.json')) as f:
        fams = json.load(f)['classes']
    return {int(c): fam for c, fam in fams.items() if fam in FAMILIES}


def decided(fam):
    """The decided-gap patterns of a family (o1.py `decided`)."""
    p = os.path.join(CONFIG, fam.lower() + '.json')
    if not os.path.exists(p):
        return []
    with open(p) as f:
        return [d['match'] for d in json.load(f).get('decided_gaps', [])]


def check(path, fams):
    with open(path) as f:
        res = json.load(f)
    kind = res.get('corpus_kind')
    errs = []
    no_form = sorted(int(c) for c in res.get('no_form', {}) if int(c) in fams)
    if no_form:
        errs.append(f'classes without a form: {no_form}')
    held = collections.defaultdict(collections.Counter)
    dgap = 0
    for key, v in res.get('forms', {}).items():
        cls, boundary, _mode, _path = key.split(' ')
        cls = int(cls)
        if cls not in fams:
            continue
        held[cls][boundary + ':pass'] += v.get('pass', 0)
        bad = {k: n for k, n in v.items() if k != 'pass' and n}
        reasons = res.get('cell_gaps', {}).get(key, {})
        pats = decided(fams[cls])
        named = sum(n for r, n in reasons.items() if any(re.search(p, r) for p in pats))
        if bad.get('gap', 0) and named == bad['gap'] and set(bad) == {'gap'}:
            dgap += named
            continue
        if bad:
            errs.append(f'{key}: {bad} {reasons}')
    for c in sorted(held):
        if not held[c]['callback:pass']:
            errs.append(f'class {c}: no passing callback record')
    verdicts = res.get('verdicts', {})
    for b in ('tensor', 'deferred'):
        got = {v: n for v, n in verdicts.items() if v.startswith(b + ':') and n}
        if got and set(got) != {b + ':pass'}:
            errs.append(f'{b} verdicts {got}')
    summary = ', '.join(f'{v} {n}' for v, n in sorted(verdicts.items()))
    print(f'{os.path.basename(os.path.dirname(path)) or path}: {kind} corpus, {len(held)} classes '
          f'with records, {res.get("records", 0)} records: {summary}; decided-gap records {dgap}')
    return errs


def main():
    args = sys.argv[1:]
    fams = families()
    if args == ['--list']:
        print(','.join(map(str, sorted(fams))))
        return 0
    if not args:
        sys.exit(__doc__)
    errs = []
    for p in args:
        errs += [f'{p}: {e}' for e in check(p, fams)]
    for e in errs:
        print('FAIL ' + e)
    return 1 if errs else 0


if __name__ == '__main__':
    sys.exit(main())
