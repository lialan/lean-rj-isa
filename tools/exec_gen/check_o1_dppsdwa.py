#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O1 results of the DPP/SDWA modifier paths (unit U-DPPSDWA; scripts/dppsdwa_full.sh,
scripts/ci_dppsdwa.sh).

  check_o1_dppsdwa.py --split OUT SHARD.jsonl.gz...
      write the records of the modifier-path classes (RjIsa/Exec/Gen/Cdna4/DppSdwa.lean `paths`)
      whose `src0` selects a path (250 DPP, 249 SDWA) to OUT/dpp/SHARD.jsonl and
      OUT/sdwa/SHARD.jsonl (named like their shards, for `isatest_o1 --subset`), and their native
      outcomes to OUT/native.json.
  check_o1_dppsdwa.py --check OUT [--fixtures] [--table FILE] [--evidence FILE]
      sum the `isatest_o1 --results` files OUT/{dpp,sdwa}/*.allow.json (the comparator's NaN
      allowance in modes 0, 1 and 7) and OUT/{dpp,sdwa}/*.exact.json (`--no-nan-allowance`) and
      check every modifier path: no failing or unreplayed record, no gap other than the decided
      U-VFP gaps of the helpers the VFP tails share (`GAPS`, in their cells); modes 2 and 3 pass
      without the NaN allowance; without --fixtures (the full corpus), every path has passing
      records at the callback boundary in each semantics mode 0, 1, 2, 3 and 7 (unless every
      record there is a decided gap) and at the issue boundary. Prints
      the totals per family, path and mode (with the native rejections that matched and the
      records that need the NaN allowance); `--table` writes the per-class/path/mode counts;
      `--evidence` writes the tools/isa_status.py evidence rows (paths `modifier:dpp` and
      `modifier:sdwa`, one per class, boundary and mode; control case `corpus`).

Exit status 1 when a check fails.
"""

import argparse
import collections
import glob
import gzip
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GEN = os.path.join(ROOT, 'RjIsa', 'Exec', 'Gen', 'Cdna4', 'DppSdwa.lean')
MODES = (0, 1, 2, 3, 7)
BOUNDARIES = ('callback', 'issue')
SRC0 = {'dpp': 250, 'sdwa': 249}
PROOFS = ('V1 RjIsa/Verify/ExecDppSdwa.lean: compose_callback_modifier, '
          'modifier_executeInstruction_eq_slice, withWm_lanes, withPre_writes, sdwa_preserve, '
          'sdwa_pad, dstMerge_preserve, dstMerge_pad; off the modifier path '
          'executeInstruction_compose (ExecVint.lean vint_* restated)')
POLICY = {True: 'exact', False: 'MirrorOut allowed set (NaN allowance: %d records)'}
# Decided U-VFP gaps (tools/exec_gen/vfp_o1.py) of the helpers the VFP modifier tails share:
# (name, reason pattern, why, boundaries, modes).
GAPS = [
    ('P7', r'mul_f32_compatibility_staged \(P7\) is not modeled',
     'Compatibility-mode MUL status staging with a write mask narrower than EXEC (the DPP write '
     'mask narrows it)', BOUNDARIES, (7,)),
    ('P14', r'rj_arith_v_(exp|log)(_legacy)?_f(16|32)_w64(_gfx9[45][02])?: .*notTranslated',
     'the Lean mirror has no translation of this exp/log entry in this mode', BOUNDARIES, (0, 1)),
]


def gap_kinds(reasons):
    """class -> decided gap names of its gap reasons (None for an undecided one)."""
    out = collections.defaultdict(set)
    for k in reasons:
        cls, why = k.split(': ', 1)
        out[int(cls)].add(next((g[0] for g in GAPS if re.search(g[1], why)), None))
    return out


def paths():
    """class id -> (family, [paths]) from the generated descriptor index."""
    text = open(GEN).read()
    return {int(k): (f, p.split('+'))
            for k, f, p in re.findall(r'\((\d+), "(\w+)", "([\w+]+)"\)', text)}


def split(out, shards):
    ps = paths()
    native = collections.defaultdict(collections.Counter)
    counts = collections.Counter()
    for sh in shards:
        name = os.path.basename(sh)[:-3]
        files = {}
        with gzip.open(sh, 'rt') as f:
            for line in f:
                m = re.search(r'"class":(\d+),', line)
                cls = int(m.group(1))
                if cls not in ps:
                    continue
                r = json.loads(line)
                s0 = int(r['words'][0], 16) & 0x1FF
                kind = next((k for k in ps[cls][1] if SRC0[k] == s0), None)
                if kind is None:
                    continue
                if kind not in files:
                    os.makedirs(os.path.join(out, kind), exist_ok=True)
                    files[kind] = open(os.path.join(out, kind, name), 'w')
                files[kind].write(line)
                err = r['effects']['exec_error']
                native['%d %s %s m%d' % (cls, kind, r['boundary'], r['mode'])][
                    'success' if err == 'none' else err] += 1
                counts[(ps[cls][0], kind)] += 1
        for f in files.values():
            f.close()
    with open(os.path.join(out, 'native.json'), 'w') as f:
        json.dump(native, f, sort_keys=True)
    for (fam, kind), n in sorted(counts.items()):
        print('split: %-5s %-4s %6d records' % (fam, kind, n))


def summed(files):
    """`isatest_o1 --results` files -> ('cls boundary mN' -> verdict counts, totals)."""
    cells = collections.defaultdict(collections.Counter)
    total = collections.Counter()
    corpus = set()
    gaps = collections.Counter()
    for p in files:
        r = json.load(open(p))
        corpus.add(r['corpus_identity'])
        for k, v in r['forms'].items():
            cells[k].update(v)
        total.update(r['verdicts'])
        total['records'] += r['records']
        total['decode_ok'] += r['decode_ok']
        total['round_trip_ok'] += r['round_trip_ok']
        gaps.update(r['gaps'])
    return cells, total, corpus, gaps


def check(a):
    ps = paths()
    native = json.load(open(os.path.join(a.check, 'native.json')))
    bad = []
    table = []
    evidence = []
    fam_tot = collections.defaultdict(collections.Counter)
    with open(os.path.join(ROOT, 'inventory', 'upstream.lock.json')) as f:
        pin = json.load(f)['rocm_systems']['commit']
    gap_tot = collections.Counter()
    for kind in ('dpp', 'sdwa'):
        allow, at, corpus, greasons = summed(glob.glob(os.path.join(a.check, kind, '*.allow.json')))
        exact, et, _, _ = summed(glob.glob(os.path.join(a.check, kind, '*.exact.json')))
        kinds_of = gap_kinds(greasons)
        for k, n in greasons.items():
            gap_tot[(kind, k)] += n
        n_native = sum(sum(v.values()) for k, v in native.items() if k.split()[1] == kind)
        if at['records'] != n_native or et['records'] != n_native:
            bad.append('%s: %d records split, %d replayed (allow), %d (exact)'
                       % (kind, n_native, at['records'], et['records']))
        if at['decode_ok'] != at['records'] or at['round_trip_ok'] != at['records']:
            bad.append('%s: decode %d / round trip %d of %d records'
                       % (kind, at['decode_ok'], at['round_trip_ok'], at['records']))
        for cls, (fam, kinds) in sorted(ps.items()):
            if kind not in kinds:
                continue
            issue_pass = 0
            for b in BOUNDARIES:
                for md in MODES:
                    key = '%d %s m%d' % (cls, b, md)
                    v, e = allow.get(key, {}), exact.get(key, {})
                    nat = native.get('%d %s %s m%d' % (cls, kind, b, md), {})
                    n = sum(nat.values())
                    p = v.get('pass', 0)
                    g = v.get('gap', 0)
                    other = {k: c for k, c in v.items() if k not in ('pass', 'gap')}
                    nan = p - e.get('pass', 0)
                    rej = n - nat.get('success', 0)
                    decided = sorted(k for k in kinds_of.get(cls, ())
                                     if k and any(x[0] == k and b in x[3] and md in x[4]
                                                  for x in GAPS))
                    if other:
                        bad.append('%d %s %s m%d: %s' % (cls, kind, b, md, other))
                    if g and (not decided or None in kinds_of.get(cls, ())):
                        bad.append('%d %s %s m%d: %d undecided gaps' % (cls, kind, b, md, g))
                    if md in (2, 3) and nan:
                        bad.append('%d %s %s m%d: %d records pass only with the NaN allowance'
                                   % (cls, kind, b, md, nan))
                    if not a.fixtures and b == 'callback' and p == 0 and not (g and g == n):
                        bad.append('%d %s %s m%d: no passing record' % (cls, kind, b, md))
                    issue_pass += p if b == 'issue' else 0
                    if n == 0:
                        continue
                    t = fam_tot[(fam, kind, md)]
                    t['records'] += n
                    t['pass'] += p
                    t['rejected'] += rej
                    t['nan'] += nan
                    t['gap'] += g
                    t['classes'] += b == 'callback'
                    table.append((cls, fam, kind, b, md, n, p, rej, nan, g))
                    row = {
                        'pin': pin, 'arch': 'cdna4', 'class_id': cls, 'path': 'modifier:' + kind,
                        'mode': md, 'control_case': 'corpus', 'oracle_boundary': 'O1:' + b,
                        'native_outcome': ','.join(sorted(nat)),
                        'coverage': {'corpus': sorted(corpus), 'budget': ['dppsdwa']},
                        'comparison_policy': ('exact' if md in (2, 3) else POLICY[False] % nan),
                        'proof_status': PROOFS,
                        'status': ('failing' if other or p + g != n else
                                   'passing' if p else 'gap'),
                        'records': n,
                    }
                    if g:
                        row['decided_gap_records'] = g
                        if not p:
                            row['gap'] = '; '.join('%s: %s' % (x[0], x[2]) for x in GAPS
                                                   if x[0] in decided)
                    evidence.append(row)
            if not a.fixtures and issue_pass == 0:
                bad.append('%d %s: no passing record at the issue boundary' % (cls, kind))
    print('%-5s %-4s %4s %7s %7s %8s %5s %7s %5s' % ('fam', 'path', 'mode', 'classes',
                                                     'records', 'pass', 'nan', 'native', 'gap'))
    for (fam, kind, md), t in sorted(fam_tot.items()):
        print('%-5s %-4s m%-3d %7d %7d %8d %5d %7d %5d'
              % (fam, kind, md, t['classes'], t['records'], t['pass'], t['nan'], t['rejected'],
                 t['gap']))
    for (kind, why), n in sorted(gap_tot.items()):
        print('decided gap %-4s %5d  %s' % (kind, n, why))
    npaths = sum(len(k) for _, k in ps.values())
    seen = {(r[0], r[2]) for r in table}
    print('paths: %d, with records: %d; records %d, pass %d'
          % (npaths, len(seen), sum(r[5] for r in table), sum(r[6] for r in table)))
    if a.table:
        with open(a.table, 'w') as f:
            f.write('class\tfamily\tpath\tboundary\tmode\trecords\tpass\tnative_rejected\tnan'
                    '\tgap\n')
            for r in table:
                f.write('\t'.join(str(x) for x in r) + '\n')
    if bad:
        print('FAILED: %d checks' % len(bad))
        for x in bad[:60]:
            print('  ' + x)
        return 1
    if a.evidence:
        with open(a.evidence, 'w') as f:
            for row in sorted(evidence, key=lambda r: (r['class_id'], r['path'],
                                                       r['oracle_boundary'], r['mode'])):
                f.write(json.dumps(row, sort_keys=True) + '\n')
        print('wrote %d evidence rows to %s' % (len(evidence), a.evidence))
    print('PASSED: dppsdwa O1 (%s)' % ('fixtures' if a.fixtures else 'full corpus'))
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--split', metavar='OUT')
    ap.add_argument('--check', metavar='OUT')
    ap.add_argument('--fixtures', action='store_true')
    ap.add_argument('--table')
    ap.add_argument('--evidence')
    ap.add_argument('shards', nargs='*')
    a = ap.parse_args()
    if a.split:
        split(a.split, a.shards)
        return 0
    if a.check:
        return check(a)
    ap.error('--split or --check')


if __name__ == '__main__':
    sys.exit(main())
