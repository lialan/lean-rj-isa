#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check isatest_o1 results for the U-SALU classes (docs/units.md, acceptance "O1").

  check_salu_o1.py [--full | --fixtures] [--records DIR --evidence OUT] RESULTS.json...

RESULTS are `isatest_o1 --results` files (summed when several) of the SOP shards; the classes are
those inventory/isa/cdna4/families.json assigns to SALU. Every SALU record must pass (no failure,
gap or not-started record; the family has no decided gap), and:

  --full      (default, a full-corpus run) every SALU class has passing records at the callback
              boundary in each semantics mode 0, 1, 2, 3, 7 and at the issue boundary;
  --fixtures  (the committed fixture shards) every class with a U-SALU budget
              (tools/isarec/budgets/salu.json) has passing records at the callback boundary.

Prints the per-class pass/total counts by boundary and mode, and their sums per semantic class
(forms.jsonl `semantic_class`). With `--evidence OUT`, a passing full run also writes the
tools/isa_status.py evidence rows (one per class, boundary and mode; control case `corpus`), with
the native outcomes read from the record shards in `--records DIR` (SOP*.jsonl.gz). Exit status 1
when a check fails.
"""
import collections
import glob
import gzip
import json
import os
import sys

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
MODES = (0, 1, 2, 3, 7)
PROOFS = 'V1 RjIsa/Verify/ExecSalu.lean: classes_frame, salu_unchanged, salu_eq_slice'
SPECS = {32: 'sAndSaveexecB64_spec', 131: 'sAddcU32_spec', 137: 'sCselectB32_spec'}


def load(path):
    with open(os.path.join(REPO, path)) as f:
        return json.load(f)


def native_outcomes(records):
    """(class, boundary, mode) -> native outcomes (`success` or the execution error kind)."""
    out = collections.defaultdict(set)
    for p in sorted(glob.glob(os.path.join(records, 'SOP*.jsonl.gz'))):
        with gzip.open(p, 'rt') as f:
            for line in f:
                r = json.loads(line)
                err = r['effects']['exec_error']
                out[(r['class'], r['boundary'], r['mode'])].add('success' if err == 'none' else err)
    return out


def main(argv):
    full, records, evidence, paths = True, None, None, []
    it = iter(argv)
    for a in it:
        if a == '--full':
            full = True
        elif a == '--fixtures':
            full = False
        elif a == '--records':
            records = next(it)
        elif a == '--evidence':
            evidence = next(it)
        else:
            paths.append(a)
    if not paths or bool(evidence) != bool(records) or (evidence and not full):
        sys.exit(__doc__)
    fam = load('inventory/isa/cdna4/families.json')['classes']
    salu = sorted(int(k) for k, v in fam.items() if v == 'SALU')
    budgets = {int(k): v for k, v in load('tools/isarec/budgets/salu.json').items()}
    checked = salu if full else sorted(budgets)
    sem, names = {}, {}
    with open(os.path.join(REPO, 'inventory/isa/cdna4/forms.jsonl')) as f:
        for line in f:
            r = json.loads(line)
            sem[r['id']] = r['semantic_class'] or r['class']
            names[r['id']] = r['display'][0]

    failures, corpus = 0, set()
    forms, gaps = collections.defaultdict(collections.Counter), collections.Counter()
    for p in paths:
        with open(p) as f:
            r = json.load(f)
        failures += r['failures']
        corpus.add(r['corpus_identity'])
        for k, v in r.get('forms', {}).items():
            forms[k].update(v)
        gaps.update(r.get('gaps', {}))

    bad = [f'{failures} failures'] if failures else []
    for k, n in sorted(gaps.items()):
        if int(k.split(':')[0]) in salu:
            bad.append(f'gap {k}: {n}')
    cells = collections.defaultdict(collections.Counter)  # (class, boundary, mode) -> verdicts
    for k, cnt in forms.items():
        kc, kb, km = k.split()
        if int(kc) in salu:
            cells[(int(kc), kb, int(km[1:]))].update(cnt)
    keys = [('callback', m) for m in MODES] + [('issue', None)]
    per_sem = collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
    total = collections.Counter()
    print('class form ' + ' '.join(f'cb.m{m}' for m in MODES) + ' issue (pass/total)')
    for cls in salu:
        row = []
        for b, m in keys:
            v = collections.Counter()
            for (kc, kb, km), cnt in cells.items():
                if kc == cls and kb == b and (m is None or km == m):
                    v.update(cnt)
            n = sum(v.values())
            row.append(f'{v["pass"]}/{n}')
            per_sem[sem[cls]][(b, m)].update(v)
            total.update(v)
            where = f'class {cls} {b}' + ('' if m is None else f' mode {m}')
            if v['pass'] != n:
                bad.append(f'{where}: records that do not pass ({dict(v)})')
            elif n == 0 and cls in checked and (full or b == 'callback'):
                bad.append(f'{where}: no record')
        print(f'{cls} {names[cls]} ' + ' '.join(row))
    print()
    print('semantic class: classes; ' + ', '.join(
        b + ('' if m is None else f' m{m}') for b, m in keys) + ' (pass/total)')
    for s in sorted(per_sem):
        cnt = per_sem[s]
        print(f'{s}: {sum(1 for c in salu if sem[c] == s)}; ' + ', '.join(
            f'{cnt[k]["pass"]}/{sum(cnt[k].values())}' for k in keys))
    print(f'SALU: {len(salu)} classes, {sum(total.values())} records, verdicts {dict(total)}')

    if evidence and not bad:
        with open(os.path.join(REPO, 'inventory/upstream.lock.json')) as f:
            pin = json.load(f)['rocm_systems']['commit']
        native = native_outcomes(records)
        rows = []
        for (cls, b, mode), cnt in sorted(cells.items()):
            rows.append({
                'pin': pin, 'arch': 'cdna4', 'class_id': cls, 'path': 'execute_impl',
                'mode': mode, 'control_case': 'corpus', 'oracle_boundary': f'O1:{b}',
                'native_outcome': ','.join(sorted(native[(cls, b, mode)])),
                'coverage': {'corpus': sorted(corpus), 'budget': budgets.get(cls, [])},
                'comparison_policy': 'exact in modes 2, 3; MirrorOut allowed set in 0, 1, 7',
                'proof_status': PROOFS + (f'; spec {SPECS[cls]}' if cls in SPECS else ''),
                'status': 'passing',
                'records': sum(cnt.values()),
            })
        with open(evidence, 'w') as f:
            for row in rows:
                f.write(json.dumps(row, sort_keys=True) + '\n')
        print(f'wrote {len(rows)} evidence rows to {evidence}')

    for b in bad:
        print('FAIL', b)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
