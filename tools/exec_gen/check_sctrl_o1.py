#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check isatest_o1 results for the U-SCTRL classes (docs/units.md, acceptance "O1").

  check_sctrl_o1.py [--full | --fixtures] [--records DIR --evidence OUT] RESULTS.json...

RESULTS are `isatest_o1 --results` files (summed when several) of the shards that hold SCTRL
records (SOPP, SOP1, SOP2, SOPC, SOPK, SMEM, DS, MUBUF); the classes are those
inventory/isa/cdna4/families.json assigns to SCTRL. Every SCTRL record must pass (no failure, gap
or not-started record; the family has no decided gap), and:

  --full      (default, a full-corpus run) every SCTRL class has passing records at the callback
              boundary in each semantics mode 0, 1, 2, 3, 7 and at the issue boundary;
  --fixtures  (the committed fixture shards) every class with a U-SCTRL budget
              (tools/isarec/budgets/sctrl.json) has passing records at the callback boundary in
              each mode and at the issue boundary.

Prints the per-class pass/total counts by boundary and mode. With `--evidence OUT`, a passing full
run also writes the tools/isa_status.py evidence rows (one per class, boundary and mode; control
case `corpus`), with the native outcomes read from the record shards in `--records DIR`. Exit
status 1 when a check fails.
"""
import collections
import glob
import gzip
import json
import os
import sys

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
MODES = (0, 1, 2, 3, 7)
SHARDS = ('SOPP', 'SOP1', 'SOP2', 'SOPC', 'SOPK', 'SMEM', 'DS', 'MUBUF')
PROOFS = 'V1 RjIsa/Verify/ExecSctrl.lean: classes_frame, sctrl_unchanged, sctrl_eq_slice'
BRANCH = {76: 'issue_branch', 78: 'issue_scc0', 79: 'issue_scc1',
          80: 'issue_condBranch', 81: 'issue_condBranch', 82: 'issue_condBranch',
          83: 'issue_condBranch', 97: 'issue_condBranch', 98: 'issue_condBranch',
          99: 'issue_condBranch', 100: 'issue_condBranch'}


def load(path):
    with open(os.path.join(REPO, path)) as f:
        return json.load(f)


def native_outcomes(records, classes):
    """(class, boundary, mode) -> native outcomes (`success` or the execution error kind)."""
    out = collections.defaultdict(set)
    for shard in SHARDS:
        for p in sorted(glob.glob(os.path.join(records, f'{shard}-*.jsonl.gz'))):
            with gzip.open(p, 'rt') as f:
                for line in f:
                    r = json.loads(line)
                    if r['class'] not in classes:
                        continue
                    err = r['effects']['exec_error']
                    out[(r['class'], r['boundary'], r['mode'])].add(
                        'success' if err == 'none' else err)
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
    sctrl = sorted(int(k) for k, v in fam.items() if v == 'SCTRL')
    budgets = {int(k): v for k, v in load('tools/isarec/budgets/sctrl.json').items()}
    checked = sctrl if full else sorted(budgets)
    names = {}
    with open(os.path.join(REPO, 'inventory/isa/cdna4/forms.jsonl')) as f:
        for line in f:
            r = json.loads(line)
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
        if int(k.split(':')[0]) in sctrl:
            bad.append(f'gap {k}: {n}')
    cells = collections.defaultdict(collections.Counter)  # (class, boundary, mode) -> verdicts
    for k, cnt in forms.items():
        kc, kb, km = k.split()
        if int(kc) in sctrl:
            cells[(int(kc), kb, int(km[1:]))].update(cnt)
    keys = [('callback', m) for m in MODES] + [('issue', None)]
    total = collections.Counter()
    print('class form ' + ' '.join(f'cb.m{m}' for m in MODES) + ' issue (pass/total)')
    for cls in sctrl:
        row = []
        for b, m in keys:
            v = collections.Counter()
            for (kc, kb, km), cnt in cells.items():
                if kc == cls and kb == b and (m is None or km == m):
                    v.update(cnt)
            n = sum(v.values())
            row.append(f'{v["pass"]}/{n}')
            total.update(v)
            where = f'class {cls} {b}' + ('' if m is None else f' mode {m}')
            if v['pass'] != n:
                bad.append(f'{where}: records that do not pass ({dict(v)})')
            elif n == 0 and cls in checked:
                bad.append(f'{where}: no record')
        print(f'{cls} {names.get(cls, "?")} ' + ' '.join(row))
    print(f'SCTRL: {len(sctrl)} classes, {sum(total.values())} records, verdicts {dict(total)}')

    if evidence and not bad:
        with open(os.path.join(REPO, 'inventory/upstream.lock.json')) as f:
            pin = json.load(f)['rocm_systems']['commit']
        native = native_outcomes(records, set(sctrl))
        rows = []
        for (cls, b, mode), cnt in sorted(cells.items()):
            proof = PROOFS
            if cls in BRANCH:
                proof += f'; step RjIsa/Logic/WaveSctrl.lean: {BRANCH[cls]}'
            rows.append({
                'pin': pin, 'arch': 'cdna4', 'class_id': cls, 'path': 'execute_impl',
                'mode': mode, 'control_case': 'corpus', 'oracle_boundary': f'O1:{b}',
                'native_outcome': ','.join(sorted(native[(cls, b, mode)])),
                'coverage': {'corpus': sorted(corpus), 'budget': budgets.get(cls, [])},
                'comparison_policy': 'exact (no SCTRL class reaches rj-arith)',
                'proof_status': proof,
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
