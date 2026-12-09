#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check isatest_o1 results for the U-VINT classes (generalizes tools/pilot/check_o1_pilot.py).

  check_o1_vint.py [--require-modes] [--fixtures] [--table] [--records DIR --evidence OUT]
                   RESULTS.json...

RESULTS are `isatest_o1 --results` files (summed when several). Requires: no failure; for every
class assigned VINT in inventory/isa/cdna4/families.json, no failing record at either boundary in
any semantics mode, and no gap other than the DPP/SDWA modifier paths (unit U-DPPSDWA) of the
VOP1/VOP2/VOPC encodings. Every VINT class must have at least one passing record at both
boundaries; with --require-modes, in each of the semantics modes 0, 1, 2, 3 and 7. With
--fixtures (the committed fixture shards hold the budgeted classes only), the coverage
requirements apply to the classes of tools/isarec/budgets/vint.json.

With --evidence OUT (not with --fixtures), a passing run also writes the tools/isa_status.py
evidence rows of path `execute_impl` (one per class, boundary and mode with passing records;
control case `corpus`), with the native outcomes read from the record shards in --records DIR.
The DPP/SDWA modifier paths get no rows (unit U-DPPSDWA).

Prints per-shape totals (the class's ExecSpec shape and encoding) and, with --table, one line
per class with the pass/gap counts per boundary and mode. Exit status 1 when a check fails.
"""

import argparse
import collections
import glob
import gzip
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
INV = os.path.join(ROOT, 'inventory', 'isa', 'cdna4')
MODES = (0, 1, 2, 3, 7)
BOUNDARIES = ('callback', 'issue')
ALLOWED_GAP = 'DPP/SDWA modifier path is not modeled (U-DPPSDWA)'
GAP_ENCODINGS = {'VOP1', 'VOP2', 'VOPC'}
SHARDS = ('VOP1', 'VOP2', 'VOP3', 'VOPC', 'DS')
PROOFS = ('V1 RjIsa/Verify/ExecVint.lean: specBody_frame, vint_executeInstruction_frame, '
          'vint_inactive, vint_status_mode, vint_scalar_unchanged, vint_vcc_compare_exec, '
          'vint_vcc_compare_w64, vint_executeInstruction_eq_slice')
POLICY = 'exact (oracle/isarec/comparator.json; the NaN allowance is not enabled for VINT)'


def native_outcomes(records):
    """(class, boundary, mode) -> native outcomes (`success` or the execution error kind)."""
    out = collections.defaultdict(set)
    for enc in SHARDS:
        for p in sorted(glob.glob(os.path.join(records, f'{enc}-*.jsonl.gz'))):
            with gzip.open(p, 'rt') as f:
                for line in f:
                    r = json.loads(line)
                    err = r['effects']['exec_error']
                    out[(r['class'], r['boundary'], r['mode'])].add(
                        'success' if err == 'none' else err)
    return out


def write_evidence(path, records, cells, budget):
    """cells: (class, boundary, mode) -> (passing records, corpus identities)."""
    with open(os.path.join(ROOT, 'inventory', 'upstream.lock.json')) as f:
        pin = json.load(f)['rocm_systems']['commit']
    native = native_outcomes(records)
    with open(path, 'w') as f:
        for (cls, b, mode), (n, corpus) in sorted(cells.items()):
            f.write(json.dumps({
                'pin': pin, 'arch': 'cdna4', 'class_id': cls, 'path': 'execute_impl',
                'mode': mode, 'control_case': 'corpus', 'oracle_boundary': f'O1:{b}',
                'native_outcome': ','.join(sorted(native[(cls, b, mode)])),
                'coverage': {'corpus': sorted(corpus), 'budget': budget.get(cls, [])},
                'comparison_policy': POLICY, 'proof_status': PROOFS, 'status': 'passing',
                'records': n}, sort_keys=True) + '\n')
    print(f'wrote {len(cells)} evidence rows to {path}')


def load():
    fam = json.load(open(os.path.join(INV, 'families.json')))['classes']
    ids = sorted(int(k) for k, v in fam.items() if v == 'VINT')
    forms, shapes = {}, {}
    for line in open(os.path.join(INV, 'forms.jsonl')):
        r = json.loads(line)
        forms[r['id']] = r
    for line in open(os.path.join(INV, 'execspec.jsonl')):
        r = json.loads(line)
        if r['body'] == 'impl':
            shapes[r['id']] = r['shape'].split(':', 1)[-1]
    budget = {int(k): v for k, v in json.load(open(os.path.join(ROOT, 'tools', 'isarec',
                                                                 'budgets', 'vint.json'))).items()}
    return ids, forms, shapes, budget


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--require-modes', action='store_true')
    ap.add_argument('--fixtures', action='store_true')
    ap.add_argument('--table', action='store_true')
    ap.add_argument('--records', help='record shards for the native outcomes of --evidence')
    ap.add_argument('--evidence', help='write the isa_status.py evidence rows here')
    ap.add_argument('results', nargs='+')
    a = ap.parse_args()
    if bool(a.evidence) != bool(a.records) or (a.evidence and a.fixtures):
        ap.error('--evidence needs --records and not --fixtures')
    ids, forms, shapes, budget = load()
    failures = 0
    rows, gaps, corpus, evidence = {}, {}, collections.defaultdict(set), {}
    for p in a.results:
        r = json.load(open(p))
        failures += r['failures']
        for k, v in r.get('forms', {}).items():
            row = rows.setdefault(k, {})
            corpus[k].add(r['corpus_identity'])
            for verdict, n in v.items():
                row[verdict] = row.get(verdict, 0) + n
        for k, n in r.get('gaps', {}).items():
            gaps[k] = gaps.get(k, 0) + n
    bad = []
    if failures:
        bad.append(f'{failures} failures')
    by_shape = {}
    for cls in ids:
        enc = forms[cls]['encoding']
        key = f'{enc} {shapes[cls]}'
        tot = by_shape.setdefault(key, {'classes': 0})
        tot['classes'] += 1
        cells = []
        for b in BOUNDARIES:
            any_pass = 0
            for m in MODES:
                v = rows.get(f'{cls} {b} m{m}', {})
                for verdict, n in v.items():
                    tot[f'{b} {verdict}'] = tot.get(f'{b} {verdict}', 0) + n
                    tot[f'm{m} {verdict}'] = tot.get(f'm{m} {verdict}', 0) + n
                any_pass += v.get('pass', 0)
                if v.get('pass', 0):
                    evidence[(cls, b, m)] = (v['pass'], corpus[f'{cls} {b} m{m}'])
                if v.get('fail', 0):
                    bad.append(f'class {cls} {b} mode {m}: {v["fail"]} failures')
                if a.require_modes and cls in budget and v.get('pass', 0) == 0:
                    bad.append(f'class {cls} {b} mode {m}: no passing record ({v})')
                cells.append(f'{v.get("pass", 0)}/{v.get("gap", 0)}')
            if any_pass == 0 and (not a.fixtures or cls in budget):
                bad.append(f'class {cls} ({forms[cls]["mnemonic"]} {enc}) {b}: no passing record')
        if a.table:
            print(f'{cls:5d} {forms[cls]["mnemonic"]:28s} {enc:8s} ' + ' '.join(cells))
    vint = {str(c) for c in ids}
    for k, n in sorted(gaps.items()):
        cls = k.split(':')[0]
        if cls not in vint:
            continue
        if ALLOWED_GAP in k and forms[int(cls)]['encoding'] in GAP_ENCODINGS:
            key = 'gap ' + ALLOWED_GAP
            by_shape.setdefault(key, {})
            by_shape[key][forms[int(cls)]['encoding']] = by_shape[key].get(
                forms[int(cls)]['encoding'], 0) + n
        else:
            bad.append(f'unexpected gap {k}: {n}')
    for key, tot in sorted(by_shape.items()):
        print(f'{key}: {json.dumps(tot, sort_keys=True)}')
    if a.evidence and not bad:
        write_evidence(a.evidence, a.records, evidence, budget)
    for b in bad:
        print('FAIL', b)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
