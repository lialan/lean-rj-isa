#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Per-class status of the Lean ISA model: inventory/isa/ARCH/isa_status.json and reports/isa/status.md.

Every class of inventory/isa/ARCH/forms.jsonl gets one status, `not-started | partial | passing |
gap` (plan §3 "Status tooling"), derived from its paths:

  path     `execute_impl`, plus `modifier:dpp`, `modifier:sdwa`, `modifier:dpp8` for each source kind
           with which execute_impl dispatches to execute_modifier_impl
  evidence rows keyed by (pin, arch, class id, path, mode, control case, oracle boundary), read from
           inventory/isa/ARCH/evidence.jsonl when that file exists and from the per-unit files
           inventory/isa/ARCH/evidence/*.jsonl. A row carries four separate
           results: native_outcome (success or the modeled InstructionExecutionError kind),
           coverage, comparison_policy (exact | allowed-nan-payload | ...) and proof_status, plus
           `status` (passing | failing) and record counts per oracle.
  gaps     inventory/isa/ARCH/decided_gaps.json when it exists: {"<class id>": {"reason": ...,
           "paths": [...] or null for the whole class}} and unreachable paths
           {"<class id>": {"unreachable": {"<path>": "justification"}}}.

  identity an O1 row (oracle boundary `O1:*`) names the corpus it was checked on
           (`coverage.corpus`, the `corpus_identity` of the isatest_o1 results). It counts only
           when that is the current inventory/isa/ARCH/o1_manifest.json corpus identity, or for a
           memory class (forms.jsonl kind `memory`) the o1_mem_manifest.json one (a row whose
           `coverage.corpus_kind` is `alu` or `memory` names its manifest); otherwise the
           row is `stale` (kept, marked, counted per evidence file) and its path is at most
           partial. After a merge that regenerates a corpus, scripts/evidence_refresh.sh reruns
           the family checkers and rewrites the evidence; this tool prints that command whenever
           a row is stale. CDNA4 requires complete replay evidence. The full replay scripts
           record file digests and both manifest identities in evidence/{alu,memory}_replay.json.
           A mismatch stops inventory and V6 generation until the evidence is refreshed.

  memory   inventory/isa/ARCH/o1_mem_verdicts.json when it exists (tools/isarec/mem_verdicts.py,
           from the full O1 memory replay): each memory class gets `memory.callback` and
           `memory.issue`, `pass | gap | fail | not-started` at that O1 boundary
           (docs/memory.md), and `memory.records`; classes without records are not-started.

A row with status `gap` is a decided model gap of its (mode, boundary) cell, named by its `gap`
field; any other status but `passing` (cdna5: `open-gap`, a gap no decided gap names, and
`failing`) keeps its path partial. cdna5 also rolls up per `families.json` family
(`assigned_families`), the families the wave B units own. A path is passing when it has evidence, no stale row and every other row is passing, and
gap when decided (or every row is a gap row); a class is
passing when every required (reachable, undecided) path is passing, gap when all of them are
decided, partial when some path has evidence, not-started otherwise. A family rolls up to passing
only when all its rows are passing or decided. status.md lists the classes of each family that
has evidence or decided gaps.

Usage: isa_status.py [--out DIR] [--check]   (always both arches: cdna4, cdna5)
"""
import argparse
import collections
import glob
import hashlib
import json
import os
import re
import sys
import tempfile

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
sys.path.insert(0, os.path.join(REPO, 'tools', 'isarec'))
import mem_verdicts

ARCHES = ('cdna4', 'cdna5')
STATUSES = ('not-started', 'partial', 'passing', 'gap')
MEM_STATUSES = ('pass', 'gap', 'fail', 'not-started')
MODES = (0, 1, 2, 3, 7)
ORACLES = ('O0', 'O1', 'O2', 'O3', 'O4', 'O5')
EVIDENCE_KEY = ('pin', 'arch', 'class_id', 'path', 'mode', 'control_case', 'oracle_boundary')
EVIDENCE_FIELDS = {
    'native_outcome': 'success, or the InstructionExecutionError kind the native run reported',
    'coverage': 'which inputs/controls the rows cover (boundary sweep, EXEC patterns, modifiers)',
    'comparison_policy': 'exact, or the allowed difference (e.g. allowed NaN payload per mirror)',
    'proof_status': 'Lean theorems covering the path (V1 frame/lane, V2 decoder, ...)',
}
VALU = ('VOP1', 'VOP2', 'VOPC', 'VOP3', 'VOP3P', 'VOPD')
SALU = ('SOP1', 'SOP2', 'SOPC', 'SOPK', 'SOPP')
FLOAT_TYPE = re.compile(r'(?:^|_)(?:f|bf)\d|fp8|bf8|fp6|bf6|fp4|f8|f6|f4')
FP_ATOMICS = ('FADD', 'FMIN', 'FMAX', 'FCMPSWAP', 'PK_ADD_F16', 'PK_ADD_BF16')
FAMILY_TEXT = {
    'U-SALU': 'scalar ALU reaching rj-arith',
    'U-SCTRL': 'control, program state, cache and no-op bodies',
    'U-VINT': 'VALU integer/bit/move/lane and compares',
    'U-VFP': 'VALU floating point',
    'U-MFMA': 'matrix (MFMA/SMFMAC/WMMA)',
    'U-DPPSDWA': 'execute_modifier_impl paths (DPP/SDWA/DPP8)',
    'U-ADDR': 'memory address calculation (every memory class)',
    'U-MEMSYS': 'functional memory (every memory class)',
    'U-ATOM': 'atomics',
    'U-BUFFMT': 'buffer-format conversion',
}
# Units of the cdna5 families that cdna4 does not have, listed only in the cdna5 report.
FAMILY_TEXT_ARCH = {
    'cdna5': {
        'U-VOPD': 'VOPD/VOPD3 dual issue',
        'U-BARRIER': 'named and cluster barriers (S_BARRIER_*, DS barrier-arrive atomics)',
        'U-VIMAGE': 'VIMAGE tensor load/store to LDS',
    },
}
# Corpus manifests whose `corpus_identity` an O1 evidence row must name: memory classes use the
# O1 memory corpus, every other class the O1 corpus.
CORPUS_MANIFESTS = {'alu': 'o1_manifest.json', 'memory': 'o1_mem_manifest.json'}
REFRESH = 'scripts/evidence_refresh.sh'
# Arches whose report rolls up per families.json family (the wave B work split); row statuses.
ASSIGNED_ROLLUP = ('cdna5',)
ROW_STATUSES = ('passing', 'gap', 'open-gap', 'failing')
# families.json family (tools/inventory/families.py) -> plan unit; PILOT keeps the rules below.
FAMILY_UNIT = {'SALU': 'U-SALU', 'SCTRL': 'U-SCTRL', 'VINT': 'U-VINT', 'VFP': 'U-VFP',
               'MFMA': 'U-MFMA', 'DPPSDWA': 'U-DPPSDWA', 'MEM_SMEM': 'U-MEMSYS',
               'MEM_DS': 'U-MEMSYS', 'MEM_FLAT': 'U-MEMSYS', 'MEM_BUF': 'U-MEMSYS',
               # cdna5 (inventory/isa/cdna5/families.json)
               'WMMA': 'U-MFMA', 'VOPD': 'U-VOPD', 'BARRIER': 'U-BARRIER', 'VIMAGE': 'U-VIMAGE',
               'MEM_VDS': 'U-MEMSYS', 'MEM_VFLAT': 'U-MEMSYS', 'MEM_VGLOBAL': 'U-MEMSYS',
               'MEM_VSCRATCH': 'U-MEMSYS', 'MEM_VBUFFER': 'U-MEMSYS'}


def family(r, assigned=None):
    """Primary plan unit (plan §4 Phase 2/3) of a class: its `families.json` family when the arch
    has one, else heuristic rules."""
    if assigned in FAMILY_UNIT:
        return FAMILY_UNIT[assigned]
    if r['kind'] == 'other':
        return 'U-SCTRL'
    if r['kind'] == 'memory':
        return 'U-MEMSYS'
    if r['encoding'] in SALU:
        return 'U-SALU'
    sc = r['semantic_class'] or ''
    if (r['base'] == 'Vop3pMfma' or r['class'].endswith('Vop3px2')
            or re.search(r'mfma|wmma|swmmac|smfmac', sc)):
        return 'U-MFMA'
    if sc in ('vector_cmp', 'vector_cmpx') or r['encoding'] == 'VOPC':
        return 'U-VINT'
    if FLOAT_TYPE.search(r['data_type'] or '') or re.search(r'float|fma|dot|cvt|div|trig|exp|log',
                                                           sc):
        return 'U-VFP'
    return 'U-VINT'


def units(r, assigned=None):
    out = [family(r, assigned)]
    if out == ['U-MEMSYS'] or (out == ['U-BARRIER'] and r['kind'] == 'memory'):
        # a memory class; the cdna5 DS barrier-arrive atomics also keep their BARRIER unit
        out = [u for u in out if u != 'U-MEMSYS'] + ['U-ADDR', 'U-MEMSYS']
        if r['memory']['atomic_ops']:
            out.append('U-ATOM')
        if 'FORMAT' in r['mnemonic']:
            out.append('U-BUFFMT')
    return out


def paths_of(r):
    out = ['execute_impl']
    if r['modifier_path']:
        out += [f'modifier:{k}' for k in r['modifier_path']['path'].split('+')]
    return out


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def load_optional(path, default):
    if not os.path.exists(path):
        return default
    with open(path) as f:
        if path.endswith('.jsonl'):
            return [json.loads(line) for line in f if line.strip()]
        return json.load(f)


def path_status(rows, decided, unreachable):
    if unreachable is not None:
        return 'gap'
    if decided:
        return 'gap'
    if not rows:
        return 'not-started'
    if any(e.get('stale') for e in rows):
        return 'partial'
    live = [e for e in rows if e.get('status') != 'gap']
    if not live:
        return 'gap'
    return 'passing' if all(e.get('status') == 'passing' for e in live) else 'partial'


def row_stale(e, corpus, kinds):
    """Whether an O1 evidence row names another corpus than the current manifest's (or none).
    The manifest is the row's `coverage.corpus_kind` (`alu` | `memory`) when it names one (cdna5
    rows of tools/o1_cdna5/o1.py: the VIMAGE tensor classes are in both corpora), else the
    class's kind."""
    if not e['oracle_boundary'].startswith('O1'):
        return False
    kind = (e.get('coverage') or {}).get('corpus_kind')
    if kind is not None:
        want = corpus.get(kind)
    else:
        want = corpus['memory' if kinds.get(e['class_id']) == 'memory' else 'alu']
    have = (e.get('coverage') or {}).get('corpus') or []
    if isinstance(have, str):
        have = [have]
    return want is None or set(have) != {want}


def row_gaps(prow):
    """The decided gaps of the gap rows: `gap (path, boundary modes)`, or None."""
    cells = collections.defaultdict(set)
    for p in prow:
        for e in p['evidence']:
            if e.get('status') == 'gap':
                cells[(e['gap'].split(':')[0], p['path'], e['oracle_boundary'])].add(e['mode'])
    return '; '.join(f'{k} ({b} m{",".join(map(str, sorted(m)))})'
                     for (k, _, b), m in sorted(cells.items())) or None


def cdna4_replay(inv, kind, refresh=False):
    """Bind the checked family outputs (overlapping record sets) to both O1 identities."""
    manifest = load_optional(os.path.join(inv, CORPUS_MANIFESTS[kind]), {})
    replay = {k: manifest.get(k) for k in ('corpus_identity', 'results_identity')}
    if not all(replay.values()):
        raise SystemExit(f'invalid CDNA4 O1 evidence: missing {kind} identity')
    if kind == 'alu':
        names = ['evidence/' + unit + '.jsonl' for unit in
                 ('dppsdwa', 'mfma', 'pilot', 'salu', 'sctrl', 'vfp', 'vint')]
        paths = glob.glob(os.path.join(inv, 'evidence', '*.jsonl'))
        if len(paths) != len(names) or os.path.exists(os.path.join(inv, 'evidence.jsonl')):
            raise SystemExit('invalid CDNA4 O1 evidence: unexpected family set')
    else:
        names = ['o1_mem_verdicts.json']
    cells = set()
    counts = collections.Counter()
    for name in names:
        path = os.path.join(inv, name)
        if not os.path.isfile(path):
            raise SystemExit(f'invalid CDNA4 O1 evidence: missing {name}')
        with open(path, 'rb') as f:
            data = f.read()
        item = {'sha256': hashlib.sha256(data).hexdigest()}
        if kind == 'alu':
            rows = list(map(json.loads, data.splitlines()))
            if not rows:
                raise SystemExit(f'invalid CDNA4 O1 evidence: empty {name}')
            for line, row in enumerate(rows, 1):
                cell = tuple(row.get(k) for k in EVIDENCE_KEY)
                if cell in cells:
                    raise SystemExit(f'invalid CDNA4 O1 evidence: duplicate cell {name}:{line}')
                cells.add(cell)
                n, gaps = row.get('records'), row.get('decided_gap_records', 0)
                if (type(n) is not int or n <= 0 or type(gaps) is not int or not 0 <= gaps <= n or
                        row.get('status') != ('gap' if gaps == n else 'passing') or
                        bool(row.get('gap')) != (gaps == n) or row.get('failing_records') or
                        row.get('coverage', {}).get('corpus') != [replay['corpus_identity']]):
                    raise SystemExit(f'invalid CDNA4 O1 evidence: {name}:{line}')
                # Modifier evidence covers a subset of the same records a second time.
                if row['path'] == 'execute_impl':
                    counts[row['class_id']] += n
            item.update(rows=len(rows), records=sum(r['records'] for r in rows))
        else:
            result = json.loads(data)
            mem_verdicts.validate_report(result)
            if any(result.get(k) != replay[k] for k in ('corpus_identity', 'results_identity')):
                raise SystemExit('invalid CDNA4 O1 evidence: memory replay identity')
            for cls, row in result['classes'].items():
                counts[int(cls)] = sum(v for k, v in row['counts'].items() if k.startswith('callback:'))
        replay[name] = item
    if len(counts) != manifest['totals']['classes'] or sum(counts.values()) != manifest['totals']['records']:
        raise SystemExit(f'invalid CDNA4 O1 evidence: {kind} totals differ from manifest')
    for shard in manifest['shards']:
        lo, hi = shard['classes']
        if sum(counts[c] for c in range(lo, hi + 1)) != shard['records']:
            raise SystemExit(f"invalid CDNA4 O1 evidence: record count for {shard['path']}")
    path = os.path.join(inv, 'evidence', kind + '_replay.json')
    if refresh:
        with open(path, 'w') as f:
            json.dump(replay, f, indent=1, sort_keys=True)
            f.write('\n')
    elif load_optional(path, {}) != replay:
        raise SystemExit(f'invalid CDNA4 O1 evidence: {kind} replay differs from {path}')


def build(arch, lock, src):
    inv = os.path.join(src, 'inventory', 'isa', arch)
    if arch == 'cdna4':
        for kind in CORPUS_MANIFESTS:
            cdna4_replay(inv, kind)
    forms_path = os.path.join(inv, 'forms.jsonl')
    with open(forms_path) as f:
        forms = [json.loads(line) for line in f]
    evidence = [('evidence', e) for e in load_optional(os.path.join(inv, 'evidence.jsonl'), [])]
    for p in sorted(glob.glob(os.path.join(inv, 'evidence', '*.jsonl'))):
        name = os.path.splitext(os.path.basename(p))[0]
        evidence += [(name, e) for e in load_optional(p, [])]
    gaps = load_optional(os.path.join(inv, 'decided_gaps.json'), {})
    memv = load_optional(os.path.join(inv, 'o1_mem_verdicts.json'), {})
    if memv and arch != 'cdna4':
        manifest = load_optional(os.path.join(inv, CORPUS_MANIFESTS['memory']), {})
        if any(not manifest.get(k) or memv.get(k) != manifest[k]
               for k in ('corpus_identity', 'results_identity')) or (
                memv.get('records') != manifest.get('totals', {}).get('records')):
            memv = {}
    assigned = load_optional(os.path.join(inv, 'families.json'), {}).get('classes', {})
    pin = lock['rocm_systems']['commit']
    corpus = {k: load_optional(os.path.join(inv, m), {}).get('corpus_identity')
              for k, m in CORPUS_MANIFESTS.items()}
    kinds = {r['id']: r['kind'] for r in forms}
    files = collections.OrderedDict()
    by_path = collections.defaultdict(list)
    for name, e in evidence:
        missing = [k for k in EVIDENCE_KEY if k not in e]
        if missing or e['arch'] != arch:
            raise SystemExit(f'isa_status: evidence row {e} lacks {missing} or names another arch')
        if e['pin'] != pin:
            continue  # results from another pin do not count
        f = files.setdefault(name, {'rows': 0, 'stale': 0})
        f['rows'] += 1
        if row_stale(e, corpus, kinds):
            e = dict(e, stale=True)
            f['stale'] += 1
        by_path[(e['class_id'], e['path'])].append(e)
    classes = []
    for r in forms:
        g = gaps.get(str(r['id']), {})
        decided_paths = g.get('paths') if 'reason' in g else []
        unreach = g.get('unreachable', {})
        prow = []
        for p in paths_of(r):
            rows = sorted(by_path.get((r['id'], p), []),
                          key=lambda e: tuple(str(e[k]) for k in EVIDENCE_KEY))
            decided = 'reason' in g and (decided_paths is None or p in decided_paths)
            prow.append({
                'path': p,
                'required': p not in unreach and not decided,
                'status': path_status(rows, decided, unreach.get(p)),
                'unreachable': unreach.get(p),
                'native_outcomes': sorted({e['native_outcome'] for e in rows
                                           if e.get('native_outcome')}),
                'coverage': sorted({json.dumps(e['coverage'], sort_keys=True) for e in rows
                                    if e.get('coverage')}),
                'comparison_policy': sorted({e['comparison_policy'] for e in rows
                                             if e.get('comparison_policy')}),
                'proof_status': sorted({e['proof_status'] for e in rows if e.get('proof_status')}),
                'evidence': rows,
            })
        req = [p for p in prow if p['required']]
        if not req:
            status = 'gap'
        elif all(p['status'] == 'passing' for p in req):
            status = 'passing'
        elif any(p['evidence'] for p in prow):
            status = 'partial'
        else:
            status = 'not-started'
        records = collections.Counter()
        for p in prow:
            for e in p['evidence']:
                records[e['oracle_boundary'].split(':')[0]] += e.get('records', 1)
        classes.append({
            'id': r['id'],
            'class': r['class'],
            'mnemonic': r['mnemonic'],
            'encoding': r['encoding'],
            'kind': r['kind'],
            'family': family(r, assigned.get(str(r['id']))),
            'units': units(r, assigned.get(str(r['id']))),
            'status': status,
            'records': {o: records.get(o, 0) for o in ORACLES},
            'decided_gap': g.get('reason') or row_gaps(prow),
            'paths': prow,
        })
        if r['kind'] == 'memory':
            mv = memv.get('classes', {}).get(str(r['id']), {})
            classes[-1]['memory'] = {
                'callback': mv.get('callback', 'not-started'),
                'issue': mv.get('issue', 'not-started'),
                'records': sum(mv.get('counts', {}).get(f'callback:{s}', 0)
                               for s in MEM_STATUSES + ('error',)),
            }
    fam = collections.OrderedDict((k, {'text': v, 'classes': 0, 'paths': 0,
                                       'by_status': {s: 0 for s in STATUSES}})
                                  for k, v in {**FAMILY_TEXT,
                                               **FAMILY_TEXT_ARCH.get(arch, {})}.items())
    for c in classes:
        for u in c['units']:
            fam[u]['classes'] += 1
            for p in c['paths']:
                if p['path'] == 'execute_impl':
                    fam[u]['paths'] += 1
                    fam[u]['by_status'][p['status']] += 1
        for p in c['paths']:
            if p['path'].startswith('modifier:'):
                fam['U-DPPSDWA']['paths'] += 1
                fam['U-DPPSDWA']['by_status'][p['status']] += 1
        if any(p['path'].startswith('modifier:') for p in c['paths']):
            fam['U-DPPSDWA']['classes'] += 1
    for f in fam.values():
        b = f['by_status']
        if f['paths'] == 0:
            f['status'] = 'empty'
        elif b['passing'] + b['gap'] == f['paths']:
            f['status'] = 'passing' if b['passing'] else 'gap'
        elif b['not-started'] == f['paths']:
            f['status'] = 'not-started'
        else:
            f['status'] = 'partial'
    extra = {}
    if arch in ASSIGNED_ROLLUP:
        extra['assigned_families'] = assigned_rollup(classes, assigned)
    return {
        'format': 1,
        'generated_by': 'tools/isa_status.py',
        'arch': arch,
        'pin': {'rocm_systems': pin, 'lean_rj_arith': lock['lean_rj_arith']['commit']},
        'inputs': {'forms.jsonl': sha256(forms_path),
                   'evidence.jsonl': len(evidence),
                   'decided_gaps.json': len(gaps),
                   'o1_mem_verdicts.json': memv.get('records', 0)},
        'statuses': list(STATUSES),
        'modes': list(MODES),
        'oracles': list(ORACLES),
        'evidence_key': list(EVIDENCE_KEY),
        'evidence_fields': EVIDENCE_FIELDS,
        'evidence_identity': {
            'corpus': {m: corpus[k] for k, m in CORPUS_MANIFESTS.items()},
            'rows': sum(f['rows'] for f in files.values()),
            'stale': sum(f['stale'] for f in files.values()),
            'files': files,
        },
        'summary': {
            'classes': len(classes),
            'paths': sum(len(c['paths']) for c in classes),
            'by_status': {s: sum(1 for c in classes if c['status'] == s) for s in STATUSES},
        },
        'families': fam,
        **extra,
        'classes': classes,
    }


def assigned_rollup(classes, assigned):
    """cdna5: per `families.json` family (the wave B work split), the classes by status, the
    evidence rows by row status (`passing`, `gap`, `open-gap`, `failing`) and the stale rows."""
    out = collections.OrderedDict()
    for name in sorted(set(assigned.values())):
        cs = [c for c in classes if assigned.get(str(c['id'])) == name]
        rows = [e for c in cs for p in c['paths'] for e in p['evidence']]
        by = {s: sum(1 for c in cs if c['status'] == s) for s in STATUSES}
        if by['passing'] + by['gap'] == len(cs):
            status = 'passing' if by['passing'] else 'gap'
        elif by['not-started'] == len(cs):
            status = 'not-started'
        else:
            status = 'partial'
        out[name] = {
            'classes': len(cs),
            'by_status': by,
            'rows': {s: sum(1 for e in rows if e.get('status') == s) for s in ROW_STATUSES},
            'stale': sum(1 for e in rows if e.get('stale')),
            'status': status,
        }
    return out


def perf_costs(src, arch):
    """Lean/native per-call cost of each class in `inventory/isa/ARCH/perf.json` (tools/perf),
    `{}` when there is none."""
    perf = load_optional(os.path.join(src, 'inventory', 'isa', arch, 'perf.json'), {})
    return {f['class_id']: f['ratio'] for f in perf.get('forms', [])
            if f.get('ratio') is not None}


def render(docs, costs=None):
    costs = costs or {}
    L = ['# Lean ISA model status', '',
         'Generated by `tools/isa_status.py` from `inventory/isa/<arch>/forms.jsonl` and, when '
         'present, `evidence.jsonl`, `evidence/*.jsonl` and `decided_gaps.json`; do not edit. '
         'Per-class detail: '
         '`inventory/isa/<arch>/isa_status.json`.', '',
         'Evidence is keyed by (' + ', '.join(EVIDENCE_KEY) + '); each row keeps '
         + ', '.join(f'`{k}`' for k in EVIDENCE_FIELDS) + ' as separate results. A class is '
         '`passing` only when every required path passes; a family only when all its rows pass '
         'or are decided gaps.', '']
    for d in docs:
        s = d['summary']
        L += [f'## {d["arch"]}', '',
              f'{s["classes"]} classes, {s["paths"]} paths (execute_impl plus modifier source '
              f'kinds); pin rocm-systems `{d["pin"]["rocm_systems"][:8]}`, lean-rj-arith '
              f'`{d["pin"]["lean_rj_arith"][:7]}`; evidence rows: {d["inputs"]["evidence.jsonl"]}, '
              f'decided gaps: {d["inputs"]["decided_gaps.json"]}.', '',
              '| status | classes |', '|---|---|']
        L += [f'| {k} | {v} |' for k, v in s['by_status'].items()]
        L += ['', '| family | scope | classes | rows | ' + ' | '.join(STATUSES) + ' | rollup |',
              '|---|---|---|---|' + '---|' * len(STATUSES) + '---|']
        for k, f in d['families'].items():
            L.append(f'| {k} | {f["text"]} | {f["classes"]} | {f["paths"]} | '
                     + ' | '.join(str(f['by_status'][st]) for st in STATUSES)
                     + f' | {f["status"]} |')
        if d.get('assigned_families'):
            L += ['', f'{d["arch"]} by `families.json` family (one unit each; evidence rows by '
                  'row status: `open-gap` is a gap no decided gap names, see '
                  '`tools/o1_cdna5/o1.py`):', '',
                  '| family | classes | ' + ' | '.join(STATUSES) + ' | rows '
                  + ' | '.join(ROW_STATUSES) + ' | stale | rollup |',
                  '|---|---|' + '---|' * (len(STATUSES) + len(ROW_STATUSES)) + '---|---|']
            for k, f in d['assigned_families'].items():
                L.append(f'| {k} | {f["classes"]} | '
                         + ' | '.join(str(f['by_status'][s]) for s in STATUSES) + ' | '
                         + ' | '.join(str(f['rows'][s]) for s in ROW_STATUSES)
                         + f' | {f["stale"]} | {f["status"]} |')
        ident = d['evidence_identity']
        if ident['files']:
            cur = ', '.join(f'`{m}` `{(v or "missing")[:8]}`' for m, v in ident['corpus'].items())
            L += ['', f'O1 evidence identity: a row counts only when it names the current corpus '
                  f'({cur}; the memory manifest for memory classes). {ident["stale"]} of '
                  f'{ident["rows"]} rows are stale.', '',
                  '| evidence | rows | stale |', '|---|---|---|']
            L += [f'| {k} | {f["rows"]} | {f["stale"]} |' for k, f in ident['files'].items()]
            if ident['stale']:
                L += ['', f'Stale rows: after a merge that regenerates a corpus, run `{REFRESH}`.']
        enc = collections.OrderedDict()
        for c in d['classes']:
            enc.setdefault(c['encoding'], collections.Counter())[c['status']] += 1
        L += ['', '| encoding | ' + ' | '.join(STATUSES) + ' |', '|---|' + '---|' * len(STATUSES)]
        for e, cnt in enc.items():
            L.append(f'| {e} | ' + ' | '.join(str(cnt[st]) for st in STATUSES) + ' |')
        mem = collections.OrderedDict()
        for c in d['classes']:
            if 'memory' in c:
                m = mem.setdefault(c['encoding'], collections.Counter())
                m['classes'] += 1
                m['records'] += c['memory']['records']
                m['callback ' + c['memory']['callback']] += 1
                m['issue ' + c['memory']['issue']] += 1
        if mem and d['inputs']['o1_mem_verdicts.json']:
            cols = [f'callback {s}' for s in MEM_STATUSES] + [f'issue {s}' for s in MEM_STATUSES]
            L += ['', f'Memory classes by O1 boundary (`o1_mem_verdicts.json`, '
                  f'{d["inputs"]["o1_mem_verdicts.json"]} records):', '',
                  '| encoding | classes | records | ' + ' | '.join(cols) + ' |',
                  '|---|---|---|' + '---|' * len(cols)]
            for e, m in mem.items():
                L.append(f'| {e} | {m["classes"]} | {m["records"]} | '
                         + ' | '.join(str(m[k]) for k in cols) + ' |')
        L.append('')
        cost = costs.get(d['arch'], {})
        if cost:
            L += [f'Lean/native: the per-call cost of a class in lean mode over native rocjitsu '
                  f'(`inventory/isa/{d["arch"]}/perf.json`, `reports/perf.md`); blank for classes '
                  f'that do not execute in the perf fixtures.', '']
        for k in d['families']:
            cs = [c for c in d['classes'] if k in c['units']]
            if not any(c['status'] != 'not-started' for c in cs):
                continue
            L += [f'### {d["arch"]} {k} classes', '',
                  '| id | mnemonic | encoding | status | ' + ' | '.join(ORACLES)
                  + ' | modes | decided gap |' + (' Lean/native |' if cost else ''),
                  '|---|---|---|---|' + '---|' * len(ORACLES) + '---|---|'
                  + ('---|' if cost else '')]
            for c in cs:
                modes = sorted({e['mode'] for p in c['paths'] for e in p['evidence']})
                r = cost.get(c['id'])
                L.append(f'| {c["id"]} | {c["mnemonic"]} | {c["encoding"]} | {c["status"]} | '
                         + ' | '.join(str(c['records'][o]) for o in ORACLES)
                         + f' | {" ".join(map(str, modes))} | {c["decided_gap"] or ""} |'
                         + ((f' {r:g}× |' if r is not None else ' |') if cost else ''))
            L.append('')
    return '\n'.join(L) + '\n'


def stale_hint(docs):
    """The integrator hook: name the stale evidence and the command that refreshes it."""
    for d in docs:
        ident = d['evidence_identity']
        if ident['stale']:
            per = ', '.join(f'{k} {f["stale"]}' for k, f in ident['files'].items() if f['stale'])
            print(f'isa_status: {d["arch"]}: {ident["stale"]} of {ident["rows"]} O1 evidence rows '
                  f'name another corpus than the current manifest ({per}); they do not count '
                  f'as passing.')
            print(f'  after a merge that regenerates a corpus, run on nod: {REFRESH}  (then commit '
                  f'inventory/isa/{d["arch"]}/evidence/, inventory/isa/*/isa_status.json and '
                  f'reports/isa/status.md)')


def generate(src, out, arches):
    with open(os.path.join(src, 'inventory', 'upstream.lock.json')) as f:
        lock = json.load(f)
    docs = [build(a, lock, src) for a in arches]
    stale_hint(docs)
    written = []
    for d in docs:
        p = os.path.join('inventory', 'isa', d['arch'], 'isa_status.json')
        os.makedirs(os.path.dirname(os.path.join(out, p)), exist_ok=True)
        head = json.dumps({k: v for k, v in d.items() if k != 'classes'}, indent=1)
        assert head.endswith('\n}')
        body = ',\n'.join('  ' + json.dumps(c, separators=(',', ':')) for c in d['classes'])
        with open(os.path.join(out, p), 'w') as f:
            f.write(head[:-2] + ',\n "classes": [\n' + body + '\n ]\n}\n')
        written.append(p)
    p = os.path.join('reports', 'isa', 'status.md')
    os.makedirs(os.path.dirname(os.path.join(out, p)), exist_ok=True)
    with open(os.path.join(out, p), 'w') as f:
        f.write(render(docs, {a: perf_costs(src, a) for a in arches}))
    written.append(p)
    return written


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--out')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--record-cdna4-replay', choices=CORPUS_MANIFESTS,
                    help='record outputs immediately after the corresponding full replay')
    args = ap.parse_args()
    if args.record_cdna4_replay:
        cdna4_replay(os.path.join(REPO, 'inventory/isa/cdna4'), args.record_cdna4_replay, True)
        return
    arches = list(ARCHES)
    if args.check:
        with tempfile.TemporaryDirectory() as tmp:
            written = generate(REPO, tmp, arches)
            bad = []
            for p in written:
                with open(os.path.join(tmp, p), 'rb') as a:
                    new = a.read()
                try:
                    with open(os.path.join(REPO, p), 'rb') as b:
                        old = b.read()
                except OSError:
                    old = None
                if new != old:
                    bad.append(p)
            if bad:
                print('isa_status.py --check: regenerated files differ: ' + ', '.join(bad))
                print('run: python3 -I tools/isa_status.py')
                return 1
            print(f'isa_status.py --check: {len(written)} files up to date')
            return 0
    for p in generate(REPO, args.out or REPO, arches):
        print('wrote', p)
    return 0


if __name__ == '__main__':
    sys.exit(main())
