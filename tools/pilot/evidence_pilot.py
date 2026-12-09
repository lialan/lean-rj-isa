#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write the tools/isa_status.py evidence rows of the four pilot classes (docs/pilot.md).

  evidence_pilot.py --records DIR [--out FILE] RESULTS.json...

RESULTS are `isatest_o1 --results` files (summed) of a full-corpus run over the shards that hold
the pilot classes (SOP2, VOP1, VOP2, VOP3 of oracle/isarec/records); DIR holds those record
shards (for the native outcomes). Requires what tools/pilot/check_o1_pilot.py requires: no
failure, every pilot class passing at the callback boundary in modes 0, 1, 2, 3, 7 and at the
issue boundary, and no gap other than the DPP/SDWA modifier paths (those belong to U-DPPSDWA and
get no row here). Writes one row per class, boundary and mode for path `execute_impl` (default
FILE inventory/isa/cdna4/evidence/pilot.jsonl). Exit status 1 when a check fails.
"""
import collections
import glob
import gzip
import json
import os
import sys

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
MODES = (0, 1, 2, 3, 7)
ALLOWED_GAP = 'DPP/SDWA modifier path is not modeled'
V1 = 'V1 RjIsa/Verify/ExecPilot.lean: '
PROOFS = {
    127: V1 + 'sAddU32Sop2_frame, executeInstruction_eq_slice; spec sAddU32Sop2_spec',
    265: V1 + 'vMovB32Vop1_frame, vMovB32Vop1_inactive, executeInstruction_eq_slice; '
              'spec vMovB32Vop1_copies',
    551: V1 + 'vAddF32Vop2_frame, vAddF32Vop2_inactive, executeInstruction_eq_slice',
    805: V1 + 'vAddF32Vop3_frame, vAddF32Vop3_inactive, executeInstruction_eq_slice',
}
SHARDS = ('SOP2', 'VOP1', 'VOP2', 'VOP3')


def main(argv):
    records, out, paths = None, 'inventory/isa/cdna4/evidence/pilot.jsonl', []
    it = iter(argv)
    for a in it:
        if a == '--records':
            records = next(it)
        elif a == '--out':
            out = next(it)
        else:
            paths.append(a)
    if not paths or not records:
        sys.exit(__doc__)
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
        cls = int(k.split(':')[0])
        if cls in PROOFS and ALLOWED_GAP not in k:
            bad.append(f'gap {k}: {n}')
    cells = {}
    for k, cnt in forms.items():
        kc, kb, km = k.split()
        if int(kc) in PROOFS:
            cells[(int(kc), kb, int(km[1:]))] = cnt
    for cls in PROOFS:
        for b, modes in (('callback', MODES), ('issue', None)):
            got = [m for (c, kb, m) in cells if c == cls and kb == b]
            for m in (modes or got or [None]):
                cnt = cells.get((cls, b, m), collections.Counter())
                if m is None or cnt['pass'] == 0:
                    bad.append(f'class {cls} {b} mode {m}: no passing record')
                if cnt['fail']:
                    bad.append(f'class {cls} {b} mode {m}: {cnt["fail"]} failing records')
    if bad:
        for b in bad:
            print('FAIL', b)
        return 1
    native = collections.defaultdict(set)
    for s in SHARDS:
        for p in sorted(glob.glob(os.path.join(records, f'{s}-*.jsonl.gz'))):
            with gzip.open(p, 'rt') as f:
                for line in f:
                    r = json.loads(line)
                    if r['class'] in PROOFS:
                        err = r['effects']['exec_error']
                        native[(r['class'], r['boundary'], r['mode'])].add(
                            'success' if err == 'none' else err)
    with open(os.path.join(REPO, 'inventory/upstream.lock.json')) as f:
        pin = json.load(f)['rocm_systems']['commit']
    rows = []
    for (cls, b, mode), cnt in sorted(cells.items()):
        rows.append({
            'pin': pin, 'arch': 'cdna4', 'class_id': cls, 'path': 'execute_impl', 'mode': mode,
            'control_case': 'corpus', 'oracle_boundary': f'O1:{b}',
            'native_outcome': ','.join(sorted(native[(cls, b, mode)])),
            'coverage': {'corpus': sorted(corpus), 'budget': ['pilot']},
            'comparison_policy': 'exact in modes 2, 3; MirrorOut allowed set in 0, 1, 7',
            'proof_status': PROOFS[cls], 'status': 'passing', 'records': cnt['pass'],
        })
    with open(os.path.join(REPO, out), 'w') as f:
        for row in rows:
            f.write(json.dumps(row, sort_keys=True) + '\n')
    print(f'wrote {len(rows)} evidence rows to {out}; ' + ', '.join(
        f'{c}: {sum(r["records"] for r in rows if r["class_id"] == c)} passing records'
        for c in PROOFS))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
