#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O1 results of the U-VFP classes (`scripts/vfp_full.sh`, `scripts/ci_vfp.sh`).

  vfp_o1.py --shards MANIFEST
      print the manifest shards (names without `.jsonl.gz`) that hold a VFP class;
  vfp_o1.py --results RESULTS.json... [--exact EXACT.json...] [--table FILE] [--fixtures]
      sum `isatest_o1 --results` files and check the VFP classes: no failing record, every gap
      one of the decided model gaps (`GAPS`), and at each class, boundary and semantics mode
      (0, 1, 2, 3, 7) at least one passing record unless every record there is a decided gap.
      Prints the totals per glue shape and per decided gap, the callback and issue boundaries
      apart; `--table` writes the per-class/mode counts. `--exact` results (replayed with
      `--no-nan-allowance`) give the records that need the NaN allowance. `--fixtures` relaxes
      the coverage requirement (the fixtures are a sample).
  vfp_o1.py --results ... --records DIR --evidence OUT
      with a passing full run, also write the tools/isa_status.py evidence rows of the VFP classes
      (path `execute_impl`, one per class, boundary and mode; control case `corpus`): `passing`
      when the cell has passing records (`decided_gap_records` counts its decided-gap records),
      `gap` when every record of the cell is a decided gap (`gap` names the candidates). Native
      outcomes come from the record shards in DIR.

Exit status 1 when a check fails.
"""

import argparse
import glob
import gzip
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MODES = (0, 1, 2, 3, 7)
BOUNDARIES = ('callback', 'issue')

# Decided model gaps: (name, reason pattern, why).
GAPS = [
    ('modifier', r'DPP/SDWA modifier path \(execute_modifier_impl\) is not modeled',
     'DPP/SDWA src0 runs execute_modifier_impl (DPP plans, SDWA selection and placement)'),
    ('P7', r'mul_f32_compatibility_staged \(P7\) is not modeled',
     'Compatibility-mode MUL status staging with a write mask narrower than EXEC'),
    ('P14', r'rj_arith_v_(exp|log)(_legacy)?_f(16|32)_w64(_gfx9[45][02])?: .*notTranslated',
     'the Lean mirror has no translation of this exp/log entry in this mode'),
    ('alu-trap', r'ALU exception delivery is not modeled',
     'issue boundary: pending ALU causes under the MODE trap enables go to the exception handler'),
]


def vfp_classes():
    fam = json.load(open(os.path.join(ROOT, 'inventory/isa/cdna4/families.json')))['classes']
    return sorted(int(k) for k, v in fam.items() if v == 'VFP')


def shapes():
    out = {}
    for line in open(os.path.join(ROOT, 'inventory/isa/cdna4/execspec.jsonl')):
        r = json.loads(line)
        if r['body'] == 'impl':
            calls = [h.split('::')[-1] for h in r['helpers']]
            main = [h for h in calls if not h.endswith('_sdwa')] or calls
            out[r['id']] = (main[-1] if main else r['shape'], r['class'])
    return out


PROOFS = ('V1 RjIsa/Verify/ExecVfp.lean (per glue helper), ExecVfpGen*.lean (per form), '
          'ExecVfpForms.lean: formList_frame, vfp_inactive, vfp_scalar_unchanged, vfp_eq_slice')
# Where a decided gap can occur: (boundaries, modes).
GAP_CELLS = {'modifier': (BOUNDARIES, MODES), 'P7': (('callback', 'issue'), (7,)),
             'P14': (BOUNDARIES, (0, 1)), 'alu-trap': (('issue',), MODES)}


def native_outcomes(records, cset):
    """(class, boundary, mode) -> native outcomes (`success` or the execution error kind)."""
    out = {}
    for p in sorted(glob.glob(os.path.join(records, '*.jsonl.gz'))):
        with gzip.open(p, 'rt') as f:
            for line in f:
                r = json.loads(line)
                if r['class'] in cset:
                    err = r['effects']['exec_error']
                    out.setdefault((r['class'], r['boundary'], r['mode']), set()).add(
                        'success' if err == 'none' else err)
    return out


def evidence_rows(rows, per_gap, corpus, records, cset):
    """isa_status evidence rows of the per-cell counts `rows`."""
    with open(os.path.join(ROOT, 'inventory/upstream.lock.json')) as f:
        pin = json.load(f)['rocm_systems']['commit']
    with open(os.path.join(ROOT, 'tools/isarec/budgets/vfp.json')) as f:
        budgets = {int(k): v for k, v in json.load(f).items()}
    native = native_outcomes(records, cset)
    why = {name: w for name, _, w in GAPS}
    out = []
    for cls, _, _, b, md, p, f, g, nan in rows:
        if p + f + g == 0:
            continue
        row = {
            'pin': pin, 'arch': 'cdna4', 'class_id': cls, 'path': 'execute_impl', 'mode': md,
            'control_case': 'corpus', 'oracle_boundary': 'O1:%s' % b,
            'native_outcome': ','.join(sorted(native.get((cls, b, md), ()))),
            'coverage': {'corpus': sorted(corpus), 'budget': budgets.get(cls, [])},
            'comparison_policy': ('exact' if md in (2, 3) else
                                  'MirrorOut allowed set (NaN allowance: %d records)' % nan),
            'proof_status': PROOFS,
            'status': 'failing' if f else 'passing' if p else 'gap',
            'records': p + f + g,
        }
        if g:
            kinds = [k for k in sorted(per_gap) if cls in per_gap[k] and k in GAP_CELLS
                     and b in GAP_CELLS[k][0] and md in GAP_CELLS[k][1]]
            row['decided_gap_records'] = g
            if not p and not f:
                row['gap'] = '; '.join('%s: %s' % (k, why[k]) for k in kinds) or 'undecided'
        out.append(row)
    return out


def gap_kind(reason):
    for name, pat, _ in GAPS:
        if re.search(pat, reason):
            return name
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--shards')
    ap.add_argument('--results', nargs='*', default=[])
    ap.add_argument('--exact', nargs='*', default=[])
    ap.add_argument('--table')
    ap.add_argument('--fixtures', action='store_true')
    ap.add_argument('--records')
    ap.add_argument('--evidence')
    a = ap.parse_args()
    classes = vfp_classes()
    cset = set(classes)
    if a.shards:
        m = json.load(open(a.shards))
        for s in m['shards']:
            lo, hi = s['classes']
            if any(lo <= c <= hi for c in classes):
                print(s['path'][:-len('.jsonl.gz')])
        return 0
    if bool(a.records) != bool(a.evidence) or (a.evidence and a.fixtures):
        ap.error('--evidence needs --records and a full run')
    forms, gaps, failures, corpus = {}, {}, 0, set()
    for p in a.results:
        r = json.load(open(p))
        failures += r['failures']
        corpus.add(r['corpus_identity'])
        for k, v in r.get('forms', {}).items():
            row = forms.setdefault(k, {})
            for verdict, n in v.items():
                row[verdict] = row.get(verdict, 0) + n
        for k, n in r.get('gaps', {}).items():
            gaps[k] = gaps.get(k, 0) + n
    exact_fail = {}
    for p in a.exact:
        r = json.load(open(p))
        for k, v in r.get('forms', {}).items():
            exact_fail[k] = exact_fail.get(k, 0) + v.get('fail', 0)
    sh = shapes()
    bad = []
    if failures:
        bad.append('%d failing records (all classes)' % failures)
    # Gaps of VFP classes.
    per_gap = {}
    gap_cells = {}
    for k, n in gaps.items():
        cls = int(k.split(':')[0])
        if cls not in cset:
            continue
        reason = k.split(': ', 1)[1]
        kind = gap_kind(reason)
        if kind is None:
            bad.append('undecided gap %s: %d' % (k, n))
            kind = 'undecided'
        per_gap.setdefault(kind, {})
        per_gap[kind][cls] = per_gap[kind].get(cls, 0) + n
    # Per class / boundary / mode.
    rows = []
    shape_tot = {}
    tot = {b: {} for b in BOUNDARIES}
    nan_tot = {}
    for cls in classes:
        helper, name = sh.get(cls, ('?', '?'))
        for b in BOUNDARIES:
            for md in MODES:
                key = '%d %s m%d' % (cls, b, md)
                v = forms.get(key, {})
                p, f, g = v.get('pass', 0), v.get('fail', 0), v.get('gap', 0)
                nan = exact_fail.get(key, 0) - f if a.exact else 0
                rows.append((cls, name, helper, b, md, p, f, g, nan))
                st = shape_tot.setdefault((helper, b), [0, 0, 0, 0])
                st[0] += p; st[1] += f; st[2] += g; st[3] += nan
                t = tot[b].setdefault(md, [0, 0, 0, 0])
                t[0] += p; t[1] += f; t[2] += g; t[3] += nan
                if md in (2, 3) and nan:
                    bad.append('%s: %d records need the NaN allowance in exact mode %d' % (key, nan, md))
                if f:
                    bad.append('%s: %d failing records' % (key, f))
                if p == 0 and not a.fixtures and g == 0:
                    bad.append('%s: no record' % key)
    print('VFP O1: %d classes' % len(classes))
    for b in BOUNDARIES:
        for md in MODES:
            p, f, g, nan = tot[b].get(md, [0, 0, 0, 0])
            print('  %-8s m%d: pass %6d  fail %d  gap %5d  nan-allowance %d' % (b, md, p, f, g, nan))
    print('by shape (pass/fail/gap/nan-allowance):')
    for helper in sorted({h for h, _ in shape_tot}):
        cb = shape_tot.get((helper, 'callback'), [0, 0, 0, 0])
        iss = shape_tot.get((helper, 'issue'), [0, 0, 0, 0])
        ncls = len({r[0] for r in rows if r[2] == helper})
        print('  %-28s %3d classes  callback %s  issue %s' % (helper, ncls, '/'.join(map(str, cb)),
                                                             '/'.join(map(str, iss))))
    print('decided gaps:')
    for name, _, why in GAPS:
        g = per_gap.get(name, {})
        print('  %-9s %6d records, %3d classes: %s' % (name, sum(g.values()), len(g), why))
    if 'undecided' in per_gap:
        print('  undecided %6d records' % sum(per_gap['undecided'].values()))
    if a.table:
        with open(a.table, 'w') as f:
            f.write('class\tname\tshape\tboundary\tmode\tpass\tfail\tgap\tnan_allowance\n')
            for r in rows:
                f.write('\t'.join(map(str, r)) + '\n')
    if a.evidence and not bad:
        ev = evidence_rows(rows, per_gap, corpus, a.records, cset)
        with open(a.evidence, 'w') as f:
            for row in ev:
                f.write(json.dumps(row, sort_keys=True) + '\n')
        print('wrote %d evidence rows to %s' % (len(ev), a.evidence))
    for x in bad[:60]:
        print('FAIL', x)
    if len(bad) > 60:
        print('FAIL ... %d more' % (len(bad) - 60))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
