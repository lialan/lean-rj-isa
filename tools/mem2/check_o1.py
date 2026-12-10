#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check cdna5 O1 results (tools/o1_cdna5/o1.py run ... --out OUT, OUT/results.json) of the
p8-mem2 classes (MEM_VGLOBAL, MEM_VFLAT, MEM_VSCRATCH, VIMAGE).

  check_o1.py --list                 print the classes, comma separated
  check_o1.py RESULTS.json...        check replays restricted to those classes

A replay passes when every class of the families it holds has a form (none in `no_form`), every
verdict cell of these classes passes (the ALU corpus: callback, issue; the memory corpus:
callback, tensor, deferred), the memory corpus's issue boundary has no failure (it is p8-mem1's;
not-started and gaps are counted, not failed), each class it holds has a passing callback record,
and a replay holding tensor or deferred records has passing ones.
"""
import collections
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FAMILIES = ('MEM_VGLOBAL', 'MEM_VFLAT', 'MEM_VSCRATCH', 'VIMAGE')


def mine():
    with open(os.path.join(ROOT, 'inventory', 'isa', 'cdna5', 'families.json')) as f:
        fams = json.load(f)['classes']
    return sorted(int(c) for c, fam in fams.items() if fam in FAMILIES)


def check(path, classes):
    with open(path) as f:
        res = json.load(f)
    kind = res.get('corpus_kind')
    errs = []
    no_form = sorted(int(c) for c in res.get('no_form', {}) if int(c) in classes)
    if no_form:
        errs.append(f'classes without a form: {no_form}')
    held = collections.defaultdict(collections.Counter)
    for key, v in res.get('forms', {}).items():
        cls, boundary, _mode, _path = key.split(' ')
        cls = int(cls)
        if cls not in classes:
            continue
        held[cls][boundary + ':pass'] += v.get('pass', 0)
        bad = {k: n for k, n in v.items() if k != 'pass' and n}
        if kind != 'alu' and boundary == 'issue':
            bad = {k: n for k, n in bad.items() if k in ('fail', 'error')}
        if bad:
            reasons = res.get('cell_gaps', {}).get(key, {})
            errs.append(f'{key}: {bad} {reasons}')
    for c in sorted(held):
        if not held[c]['callback:pass']:
            errs.append(f'class {c}: no passing callback record')
    verdicts = res.get('verdicts', {})
    for v in ('issue:fail', 'issue:error'):
        if verdicts.get(v):
            errs.append(f'{v}: {verdicts[v]}')
    for b in ('tensor', 'deferred'):
        got = {v: n for v, n in verdicts.items() if v.startswith(b + ':') and n}
        if got and set(got) != {b + ':pass'}:
            errs.append(f'{b} verdicts {got}')
    summary = ', '.join(f'{v} {n}' for v, n in sorted(verdicts.items()))
    print(f'{os.path.basename(os.path.dirname(path)) or path}: {kind} corpus, {len(held)} classes '
          f'with records, {res.get("records", 0)} records: {summary}')
    return errs


def main():
    args = sys.argv[1:]
    classes = mine()
    if args == ['--list']:
        print(','.join(map(str, classes)))
        return 0
    if not args:
        sys.exit(__doc__)
    errs = []
    for p in args:
        errs += [f'{p}: {e}' for e in check(p, set(classes))]
    for e in errs:
        print('FAIL ' + e)
    return 1 if errs else 0


if __name__ == '__main__':
    sys.exit(main())
