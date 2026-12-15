#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O1 memory verdict counts (docs/memory.md "O1 callback comparison", "Completion").

Sums the per-class verdicts of `isatest_o1_mem --results` files (one per shard) and checks them:

* no record failed (a callback `fail` or `error` is a failure);
* every record of a class with a Lean form (`mem_classes`, `RjIsa.Exec.Table.memClasses`) passes
  at the callback and at the issue boundary (no `fail` or `error`, and no `gap` except a decided
  issue gap, `DECIDED_GAPS`, which leaves the class at `gap`); with --all-forms every such class
  has records (the full corpus);
* every other memory class is `not-started` at both boundaries.

The issue verdicts are also counted per class, control variant and issue outcome (`complete`,
`retry`, `fault`, `cancel`; `RjIsaTest.O1.Mem.outcomeOf`).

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

# Issue gaps a class with a form may have (`gaps` of the results: `boundary: reason`), with why.
DECIDED_GAPS = {}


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
    outcomes = collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
    gaps = collections.defaultdict(collections.Counter)
    forms, failures, records = set(), 0, 0
    identity = None
    for p in paths:
        with open(p) as f:
            r = json.load(f)
        ids = {k: r.get(k) for k in ('corpus_identity', 'results_identity')}
        if not all(isinstance(v, str) and v for v in ids.values()) or (
                identity is not None and ids != identity):
            sys.exit(f'{p}: missing or inconsistent memory replay identity')
        identity = ids
        failures += r['failures']
        records += r['records']
        forms |= set(r.get('mem_classes', []))
        for c, v in r.get('classes', {}).items():
            classes[int(c)].update(v)
        for k, v in r.get('outcomes', {}).items():
            c, rest = k.split('/', 1)
            outcomes[int(c)][rest].update(v)
        for c, v in r.get('gaps', {}).items():
            gaps[int(c)].update(v)
    return classes, outcomes, gaps, forms, failures, records, identity


def decided(gaps):
    """Whether every gap of a class (`boundary: reason` -> records) is a decided issue gap."""
    return bool(gaps) and all(k in DECIDED_GAPS for k in gaps)


def check(classes, gaps, forms, failures, all_forms):
    bad = []
    if failures:
        bad.append(f'{failures} failing record(s)')
    for c in sorted(forms):
        for b in ('callback', 'issue'):
            st = status(classes.get(c, {}), b)
            if b == 'issue' and st == 'gap' and decided(gaps.get(c, {})):
                continue
            if (all_forms or c in classes) and st != 'pass':
                bad.append(f'class {c} has a form but does not pass at the {b} boundary: '
                           f'{dict(classes.get(c, {}))} {dict(gaps.get(c, {}))}')
    for c in sorted(set(classes) - forms):
        for b in ('callback', 'issue'):
            if status(classes[c], b) != 'not-started':
                bad.append(f'class {c} has no form but is not not-started at the {b} boundary: '
                           f'{dict(classes[c])}')
    return bad


def validate_report(report):
    """Reconcile saved labels with both boundary counts and the issue breakdown."""
    classes, gaps = {}, {}
    total = 0
    for key, row in report['classes'].items():
        c = int(key)
        counts = classes[c] = row['counts']
        gaps[c] = row.get('gaps', {})
        if not counts or any(type(n) is not int or n <= 0 for n in counts.values()):
            raise SystemExit(f'class {c}: invalid memory counts')
        for b in ('callback', 'issue'):
            if row[b] != status(counts, b):
                raise SystemExit(f'class {c}: {b} verdict contradicts memory counts')
        issue = collections.Counter()
        for variant, values in row['outcomes'].items():
            if not values or any(not k.startswith('issue:') or type(n) is not int or n <= 0
                                 for k, n in values.items()):
                raise SystemExit(f'class {c}: invalid memory outcomes for {variant}')
            issue.update(values)
        n = sum(issue.values())
        if not n or counts != {**issue, 'callback:' + row['callback']: n}:
            raise SystemExit(f'class {c}: inconsistent memory boundary or variant counts')
        total += n
    if type(report['records']) is not int or total != report['records'] or not total:
        raise SystemExit('inconsistent memory record total')
    bad = check(classes, gaps, set(report['mem_classes']), 0, True)
    if bad:
        raise SystemExit(bad[0])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('results', nargs='+')
    ap.add_argument('--all-forms', action='store_true')
    ap.add_argument('--write')
    ap.add_argument('--expect')
    a = ap.parse_args()
    classes, outcomes, gaps, forms, failures, records, identity = load(a.results)
    totals = collections.Counter()
    for v in classes.values():
        totals.update(v)
    print(f'mem_verdicts: {records} records, {len(classes)} classes, {len(forms)} with a form; '
          + json.dumps(dict(sorted(totals.items()))))
    by_outcome = collections.defaultdict(collections.Counter)
    for per in outcomes.values():
        for k, v in per.items():
            by_outcome[k.rsplit('/', 1)[1]].update(v)
    print('mem_verdicts: issue outcomes ' + json.dumps(
        {o: dict(sorted(v.items())) for o, v in sorted(by_outcome.items())}))
    for c in sorted(forms):
        print(f'  class {c}: {json.dumps(dict(sorted(classes.get(c, {}).items())))}')
    reasons = collections.Counter()
    for v in gaps.values():
        reasons.update(v)
    for k, n in sorted(reasons.items()):
        print(f'mem_verdicts: gap ({n} records) {k}' + (
            f' [decided: {DECIDED_GAPS[k]}]' if k in DECIDED_GAPS else ''))
    bad = check(classes, gaps, forms, failures, a.all_forms)
    if a.expect:
        with open(a.expect) as f:
            want = json.load(f)
        validate_report(want)
        if set(want['mem_classes']) != forms:
            bad.append(f'classes with a form {sorted(forms)} != {a.expect} '
                       f'{want["mem_classes"]}; run scripts/isarec_mem_full.sh')
        if a.all_forms and (want['records'] != records or
                            any(want.get(k) != v for k, v in identity.items()) or
                            {int(c): r['counts'] for c, r in want['classes'].items()} != classes or
                            {int(c): r['outcomes'] for c, r in want['classes'].items()} != outcomes):
            bad.append(f'full memory replay differs from {a.expect}')
    for b in bad:
        print('mem_verdicts:', b)
    if a.write and not bad:
        head = json.dumps({'format': 1, 'generated_by': 'tools/isarec/mem_verdicts.py',
                           **identity, 'records': records, 'mem_classes': sorted(forms)}, indent=1)
        rows = ',\n'.join(
            f'  "{c}": ' + json.dumps({'callback': status(v, 'callback'),
                                       'issue': status(v, 'issue'),
                                       'counts': dict(sorted(v.items())),
                                       **({'gaps': dict(sorted(gaps[c].items()))}
                                          if gaps.get(c) else {}),
                                       'outcomes': {k: dict(sorted(n.items())) for k, n
                                                    in sorted(outcomes[c].items())}},
                                      separators=(',', ':'))
            for c, v in sorted(classes.items()))
        text = head[:-2] + ',\n "classes": {\n' + rows + '\n }\n}\n'
        if a.all_forms:
            validate_report(json.loads(text))
        with open(a.write, 'w') as f:
            f.write(text)
        print('wrote', a.write)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
