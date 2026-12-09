#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O1 memory verdict counts (docs/memory.md "O1 callback comparison").

Sums the per-class verdicts of `isatest_o1_mem --results` files (one per shard) and checks them:

* no record failed (a callback `fail` or `error` is a failure);
* every record of a class with a Lean form (`mem_classes`, `RjIsa.Exec.Table.memClasses`) passes
  at the callback boundary (no `gap`, `fail` or `error`); with --all-forms every such class has
  records (the full corpus);
* every other memory class is `not-started` at the callback boundary;
* every record is `not-started` at the issue boundary (until U-MEMSYS).

With --write FILE it also writes the per-class counts and statuses, which tools/isa_status.py
reports (inventory/isa/cdna4/o1_mem_verdicts.json, written by scripts/isarec_mem_full.sh from the
full corpus replay). With --expect FILE (the fixture replay in CI) the classes with a form must be
the ones that file was written for, each passing there, so a new form needs a fresh full replay.

Usage: mem_verdicts.py RESULTS.json... [--all-forms] [--write FILE] [--expect FILE]
"""
import argparse
import collections
import json
import sys


def status(counts, boundary):
    """pass | fail | gap | not-started for one class at one boundary."""
    v = {k.split(':', 1)[1]: n for k, n in counts.items() if k.startswith(boundary + ':')}
    if v.get('fail') or v.get('error'):
        return 'fail'
    if v.get('gap'):
        return 'gap'
    if v and set(v) == {'pass'}:
        return 'pass'
    return 'not-started'


def load(paths):
    classes = collections.defaultdict(collections.Counter)
    forms, failures, records = set(), 0, 0
    for p in paths:
        with open(p) as f:
            r = json.load(f)
        failures += r['failures']
        records += r['records']
        forms |= set(r.get('mem_classes', []))
        for c, v in r.get('classes', {}).items():
            classes[int(c)].update(v)
    return classes, forms, failures, records


def check(classes, forms, failures, all_forms):
    bad = []
    if failures:
        bad.append(f'{failures} failing record(s)')
    for c in sorted(forms):
        if (all_forms or c in classes) and status(classes.get(c, {}), 'callback') != 'pass':
            bad.append(f'class {c} has a form but does not pass at the callback boundary: '
                       f'{dict(classes.get(c, {}))}')
    for c in sorted(set(classes) - forms):
        if status(classes[c], 'callback') != 'not-started':
            bad.append(f'class {c} has no form but is not not-started: {dict(classes[c])}')
    for c in sorted(classes):
        if status(classes[c], 'issue') != 'not-started':
            bad.append(f'class {c} is not not-started at the issue boundary: {dict(classes[c])}')
    return bad


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('results', nargs='+')
    ap.add_argument('--all-forms', action='store_true')
    ap.add_argument('--write')
    ap.add_argument('--expect')
    a = ap.parse_args()
    classes, forms, failures, records = load(a.results)
    totals = collections.Counter()
    for v in classes.values():
        totals.update(v)
    print(f'mem_verdicts: {records} records, {len(classes)} classes, {len(forms)} with a form; '
          + json.dumps(dict(sorted(totals.items()))))
    for c in sorted(forms):
        print(f'  class {c}: {json.dumps(dict(sorted(classes.get(c, {}).items())))}')
    bad = check(classes, forms, failures, a.all_forms)
    if a.expect:
        with open(a.expect) as f:
            want = json.load(f)
        if set(want['mem_classes']) != forms:
            bad.append(f'classes with a form {sorted(forms)} != {a.expect} '
                       f'{want["mem_classes"]}; run scripts/isarec_mem_full.sh')
        for c in sorted(forms):
            if want['classes'].get(str(c), {}).get('callback') != 'pass':
                bad.append(f'class {c} does not pass at the callback boundary in {a.expect}')
    for b in bad:
        print('mem_verdicts:', b)
    if a.write:
        head = json.dumps({'format': 1, 'generated_by': 'tools/isarec/mem_verdicts.py',
                           'records': records, 'mem_classes': sorted(forms)}, indent=1)
        rows = ',\n'.join(
            f'  "{c}": ' + json.dumps({'callback': status(v, 'callback'),
                                       'issue': status(v, 'issue'),
                                       'counts': dict(sorted(v.items()))},
                                      separators=(',', ':'))
            for c, v in sorted(classes.items()))
        with open(a.write, 'w') as f:
            f.write(head[:-2] + ',\n "classes": {\n' + rows + '\n }\n}\n')
        print('wrote', a.write)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
