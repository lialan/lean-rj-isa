#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""cdna5 (gfx1250) Lean O1 replay: run the Lean replay per family and write its evidence rows.

Drives `isatest_o1_cdna5` (ALU records, RjIsaTest/O1/Cdna5Main.lean) and `isatest_o1_mem_cdna5`
(memory records, RjIsaTest/O1/Cdna5MemMain.lean): one process per shard, at most --jobs at a
time; merges the per-shard results, checks their results identity
(`tools/isarec/gen.py --arch cdna5 check-results`, resp. `gen_mem.py`) and writes the
tools/isa_status.py evidence rows of a family (inventory/isa/cdna5/evidence/<family>.jsonl).

  o1.py family   FAMILY [--evidence] [--require-pass] [--records DIR] [--out DIR] [--jobs N]
                 [--no-build] [--no-check] [--record]
      the family unit's command: replay the family's classes (inventory/isa/cdna5/families.json)
      on the full corpus that holds them (memory families: the O1 memory corpus), print the
      per-class verdicts and, with --evidence, rewrite its evidence file. Exit status 1 on a
      failure; with --require-pass also when a class has no form, a cell has an open gap or a
      class with a form has no passing record.
  o1.py run      [--corpus full|fixtures|preserved|mem|mem-fixtures] [--family F]...
                 [--classes LIST] [--records DIR] [--out DIR] [--jobs N] [--seed KIND]
                 [--expect-pass LIST] [--nan-allowance] [--no-build] [--no-check] [--record]
      replay a corpus (all classes, or the listed families/classes); writes OUT/results.json.
      Each class is compared under its family's NaN policy (below); --nan-allowance applies the
      allowance hook to every class instead.
      --seed replays on a seeded faulty table (isatest_o1_cdna5 --seed) and succeeds only when
      the fault is detected: some record of the seeded class fails and nothing else does.
      --expect-pass: each listed class has a passing record and no failing one.
  o1.py evidence FAMILY --results OUT/results.json [--require-pass]
  o1.py report   OUT/results.json [--family F]... [--table]
  o1.py preserve [--records DIR]
      rewrite the preserved skeleton subset (oracle/o1_cdna5/preserved) from the full corpus.
  o1.py check-evidence
      the evidence files and configs are well formed (scripts/ci_o1_cdna5.sh).
  o1.py nan-policy [FAMILY]...
      the NaN policy each family's replay and evidence use, and where it comes from.

Corpora (`--corpus`): `full` is the full O1 corpus in --records (default $ISAREC_CDNA5_RECORDS,
else oracle/isarec/records_cdna5 (gitignored) of this checkout, else of the main checkout, which
worktrees read); it is checked against inventory/isa/cdna5/o1_manifest.json first (gen.py
check). A missing or mismatching corpus is an error naming --records; with --record it is
recorded (oracle/isarec/build_cdna5.sh, gen.py run; the committed manifest is not rewritten)
into the explicitly named records dir, with the recorder built in a private
$ISAREC_CDNA5_BUILD (never the shared ~/rjisa-builds/isarec-cdna5).
`fixtures` is oracle/isarec/fixtures/cdna5 against its manifest. `preserved` is the committed
skeleton subset of the full corpus (oracle/o1_cdna5/preserved, preserved.json): its records
carry the full corpus identity, so a regenerated corpus makes it stale (run `o1.py preserve`).
`mem` / `mem-fixtures` are the O1 memory corpus (default $ISAREC_MEM_CDNA5_RECORDS, else
oracle/isarec/records_mem_cdna5 as above; --record needs a private $ISAREC_MEM_CDNA5_BUILD) and
its fixtures.

After a corpus or comparison change, run both `run --corpus full --update-evidence`
and `run --corpus mem --update-evidence` to refresh the trusted replay digests.
Only a checked, unfiltered replay using family policies can produce these. Review
them together with the regenerated evidence files. Offline checks (including V6)
trust those digests and do not require the external records.

Evidence rows (one per cell: class, path, mode, oracle boundary
O1:callback|issue|sequence|deferred|tensor; control case `corpus`, on the memory corpus
`memory-corpus`) carry the native outcomes, coverage {corpus, corpus_kind, budget}, the
comparator coverage flags of the passing records (`witness`: VGPR-MSB, latch, EXEC/VCC upper
halves, TRAP_CTRL, UB, native execution error, sequence), the comparison policy, the proof
status and `status`:
  passing   every record passes, or the others are decided gaps (`decided_gap_records`);
  gap       every record is a decided gap (`gap`: the decided gap's `ID: reason`);
  open-gap  some record is a gap no decided gap names (`open_gaps`); the path is partial;
  failing   some record fails.
A family's decided gaps, proof status and NaN policy live in
inventory/isa/cdna5/evidence/config/<family>.json (optional):
  {"proof_status": "V1 ...", "nan_allowance": false,
   "proof_status_classes": [{"classes": [1333, 1354], "proof_status": "V1 ..."}],
   "decided_gaps": [{"match": "REGEX on the gap reason", "gap": "P140: DPP16/DPP8 ..."}]}
A class listed in `proof_status_classes` takes that entry's proof status (a family whose
classes are proved in different files, such as BARRIER's SOP and DS classes).
`family`, `evidence` and `run` take the NaN policy from the config's `nan_allowance`: true
replays with the NaN allowance hook (modes 0, 1, 7), false or a missing key compares NaNs
exactly; a missing key (or config) is warned about, naming the config, and every summary states
the policy used and its source. `run` replays every class under its own family's policy in one
pass (isatest_o1_cdna5 / isatest_o1_mem_cdna5 --nan-classes); `run --nan-allowance` applies
the hook to every class.
Classes without a form get no rows (isa_status: not-started).
"""

import argparse
import collections
import glob
import gzip
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
INV = os.path.join(ROOT, 'inventory', 'isa', 'cdna5')
EVIDENCE = os.path.join(INV, 'evidence')
CONFIG = os.path.join(EVIDENCE, 'config')
BUDGETS = os.path.join(ROOT, 'tools', 'isarec', 'budgets', 'cdna5')
PRESERVED = os.path.join(ROOT, 'oracle', 'o1_cdna5', 'preserved')
BIN = os.path.join(ROOT, '.lake', 'build', 'bin')
# The walking skeleton's classes (RjIsa/Exec/Families/Cdna5*): VOPD, s_nop, s_set_vgpr_msb,
# s_setreg_b32, s_setreg_imm32_b32, s_add_co_u32, v_mov_b32, v_add_nc_u32.
SKELETON = (0, 137, 142, 186, 187, 189, 292, 597)
SKELETON_DUAL = ('v_dual_mov_b32', 'v_dual_add_nc_u32')
BOUNDARIES = ('callback', 'issue', 'sequence', 'deferred', 'tensor')
SEEDS = ('wrong-mask', 'no-hazard-drop')


def main_checkout():
    """The main checkout of this repository (a worktree's records dirs are empty), or None."""
    r = subprocess.run(['git', '-C', ROOT, 'rev-parse', '--path-format=absolute',
                        '--git-common-dir'], capture_output=True, text=True)
    return os.path.dirname(r.stdout.strip()) if r.returncode == 0 and r.stdout.strip() else None


def full_records(records, var, rel):
    """(records dir or None, explicit) of a full corpus: --records, else $var, else `rel` in
    this checkout, else in the main checkout (read-only use)."""
    if records:
        return os.path.abspath(records), True
    if os.environ.get(var):
        return os.path.abspath(os.environ[var]), True
    for base in (ROOT, main_checkout()):
        if base and os.path.isdir(os.path.join(base, rel)):
            return os.path.join(base, rel), False
    return None, False


def corpus_spec(name, records=None):
    """(manifest, records dir, exe, comparator, gen tool, corpus kind, subset) of a corpus."""
    alu = ('inventory/isa/cdna5/o1_manifest.json', 'isatest_o1_cdna5',
           'oracle/isarec/comparator_cdna5.json', 'tools/isarec/gen.py', 'alu')
    mem = ('inventory/isa/cdna5/o1_mem_manifest.json', 'isatest_o1_mem_cdna5',
           'oracle/isarec/comparator_mem_cdna5.json', 'tools/isarec/gen_mem.py', 'memory')
    if name == 'full':
        d, explicit = full_records(records, 'ISAREC_CDNA5_RECORDS', 'oracle/isarec/records_cdna5')
        m, exe, cmp, gen, kind = alu
        return dict(name=name, manifest=m, records=d, exe=exe, comparator=cmp, gen=gen, kind=kind,
                    subset=False, explicit=explicit, records_var='ISAREC_CDNA5_RECORDS',
                    records_flag='--records')
    if name == 'fixtures':
        m, exe, cmp, gen, kind = alu
        return dict(name=name, manifest='oracle/isarec/fixtures/cdna5/manifest.json',
                    records='oracle/isarec/fixtures/cdna5', exe=exe, comparator=cmp, gen=gen,
                    kind=kind, subset=False)
    if name == 'preserved':
        m, exe, cmp, gen, kind = alu
        return dict(name=name, manifest=m, records=os.path.relpath(PRESERVED, ROOT), exe=exe,
                    comparator=cmp, gen=gen, kind=kind, subset=True)
    if name == 'mem':
        d, explicit = full_records(records, 'ISAREC_MEM_CDNA5_RECORDS',
                                   'oracle/isarec/records_mem_cdna5')
        m, exe, cmp, gen, kind = mem
        return dict(name=name, manifest=m, records=d, exe=exe, comparator=cmp, gen=gen, kind=kind,
                    subset=False, explicit=explicit, records_var='ISAREC_MEM_CDNA5_RECORDS',
                    records_flag='--mem-records')
    if name == 'mem-fixtures':
        m, exe, cmp, gen, kind = mem
        return dict(name=name, manifest='oracle/isarec/fixtures/cdna5/mem/manifest.json',
                    records='oracle/isarec/fixtures/cdna5/mem', exe=exe, comparator=cmp, gen=gen,
                    kind=kind, subset=False)
    sys.exit(f'o1.py: unknown corpus {name}')


def path(p):
    return p if os.path.isabs(p) else os.path.join(ROOT, p)


def load_json(p):
    with open(path(p)) as f:
        return json.load(f)


def env():
    e = dict(os.environ)
    home = os.path.expanduser('~')
    e['PATH'] = f'{home}/.elan/bin:{home}/.local/bin:' + e.get('PATH', '')
    e.setdefault('RJB', f'{home}/rj-arith-upstream/build-rocjitsu-e74d2436')
    return e


def sh(cmd, **kw):
    print('+ ' + ' '.join(cmd), flush=True)
    return subprocess.run(cmd, cwd=ROOT, env=env(), **kw)


def families():
    """class id -> family (inventory/isa/cdna5/families.json)."""
    return {int(k): v for k, v in load_json(os.path.join(INV, 'families.json'))['classes'].items()}


def in_corpus(form, kind):
    """Whether the O1 corpus of `kind` records a class: the ALU corpus (gen_cdna5.py) every
    class that is not `memory`, the memory corpus (gen_mem_cdna5.py) every `memory` class and
    the VIMAGE tensor-DMA classes (which both record)."""
    if kind == 'alu':
        return form['kind'] != 'memory'
    return form['kind'] == 'memory' or form['encoding'] == 'VIMAGE'


def family_classes(fams, names):
    want = set(names)
    unknown = want - set(fams.values())
    if unknown:
        sys.exit(f'o1.py: unknown families {sorted(unknown)} (inventory/isa/cdna5/families.json)')
    return sorted(c for c, f in fams.items() if f in want)


def forms_by_id():
    """class id -> forms.jsonl row."""
    out = {}
    with open(os.path.join(INV, 'forms.jsonl')) as f:
        for line in f:
            r = json.loads(line)
            out[r['id']] = r
    return out


# ---- corpus checks ----

SHARED_BUILDS = {'alu': ('ISAREC_CDNA5_BUILD', '~/rjisa-builds/isarec-cdna5'),
                 'memory': ('ISAREC_MEM_CDNA5_BUILD', '~/rjisa-builds/isarec-mem-cdna5')}


def need_records(spec):
    if spec['records'] is None:
        sys.exit(f'o1.py: no {spec["name"]} corpus: pass {spec["records_flag"]} DIR (or set '
                 f'{spec["records_var"]}) to a corpus matching {spec["manifest"]}, or record one '
                 f'with --record (see `o1.py run -h`)')
    return spec['records']


def check_corpus(spec, jobs, record=False):
    """The corpus in spec's records dir matches its manifest. A missing or mismatching full
    corpus is an error unless `record` (--record): then it is recorded into an explicit records
    dir (--records or $ISAREC_*_RECORDS) with a recorder built in a private $ISAREC_*_BUILD,
    never the shared ~/rjisa-builds one (the committed manifest is kept)."""
    gen = ['python3', '-I', spec['gen'], '--arch', 'cdna5']
    if spec['name'] == 'preserved':
        return check_preserved()
    if spec['name'] not in ('full', 'mem') or not record:
        need_records(spec)
    if spec['records'] is not None:
        check = gen + ['check', '--manifest', spec['manifest'], '--records', spec['records']]
        if sh(check).returncode == 0:
            return
        if spec['name'] not in ('full', 'mem'):
            sys.exit(f'o1.py: {spec["records"]} does not match {spec["manifest"]}')
        if not record:
            sys.exit(f'o1.py: {spec["records"]} is missing or does not match '
                     f'{spec["manifest"]}: pass {spec["records_flag"]} DIR (or set '
                     f'{spec["records_var"]}) to a matching corpus, or --record to record one')
    if not spec['explicit']:
        sys.exit(f'o1.py: --record writes the corpus: name its directory with '
                 f'{spec["records_flag"]} DIR or {spec["records_var"]}')
    var, shared = SHARED_BUILDS[spec['kind']]
    bdir = os.environ.get(var)
    if not bdir or os.path.realpath(bdir) == os.path.realpath(os.path.expanduser(shared)):
        sys.exit(f'o1.py: --record builds the recorder in ${var}: set it to a private directory '
                 f'(not the shared {shared})')
    check = gen + ['check', '--manifest', spec['manifest'], '--records', spec['records']]
    build = 'oracle/isarec/build_cdna5.sh' if spec['kind'] == 'alu' else \
        'oracle/isarec/build_mem_cdna5.sh'
    with tempfile.TemporaryDirectory() as tmp:
        if sh([build]).returncode != 0:
            sys.exit(f'o1.py: {build} failed')
        if sh(gen + ['run', '--jobs', str(jobs), '--records', spec['records'], '--manifest',
                     os.path.join(tmp, 'manifest.json')]).returncode != 0:
            sys.exit('o1.py: recording the corpus failed')
    if sh(check).returncode != 0:
        sys.exit(f'o1.py: the recorded corpus does not match {spec["manifest"]}')


def sha256_file(p):
    with open(p, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def check_preserved():
    meta = load_json(os.path.join(PRESERVED, 'preserved.json'))
    man = load_json('inventory/isa/cdna5/o1_manifest.json')
    bad = []
    if meta['corpus_identity'] != man['corpus_identity']:
        bad.append(f'preserved subset is of corpus {meta["corpus_identity"]}, the manifest is '
                   f'{man["corpus_identity"]}: run python3 -I tools/o1_cdna5/o1.py preserve')
    names = sorted(os.path.basename(p) for p in glob.glob(os.path.join(PRESERVED, '*.jsonl.gz')))
    if names != sorted(s['path'] for s in meta['shards']):
        bad.append(f'preserved shards {names} != preserved.json')
    for s in meta['shards']:
        p = os.path.join(PRESERVED, s['path'])
        if os.path.exists(p) and sha256_file(p) != s['sha256']:
            bad.append(f'{s["path"]}: sha256 differs from preserved.json')
    if bad:
        sys.exit('o1.py: ' + '; '.join(bad))
    print(f'preserved: {meta["records"]} records of corpus {meta["corpus_identity"]} ok')


# ---- replay ----

def shards_of(spec, classes):
    """The manifest shards (in the records dir) that may hold any of `classes` (None: all)."""
    records = path(need_records(spec))
    man = load_json(spec['manifest'])
    out = []
    for s in man['shards']:
        p = os.path.join(records, s['path'])
        if not os.path.exists(p):
            if spec['subset']:
                continue
            sys.exit(f'o1.py: manifest shard {p} is missing')
        lo, hi = s['classes']
        if classes is None or any(lo <= c <= hi for c in classes):
            out.append((s['path'], p))
    return out


def add(a, b):
    """Sum two results values: counts and nested count objects."""
    if isinstance(a, dict):
        out = dict(a)
        for k, v in b.items():
            out[k] = add(out[k], v) if k in out else v
        return out
    return a + b


SUMMED = ('records', 'skipped', 'decode_ok', 'round_trip_ok', 'memory_round_trip_ok', 'failures',
          'verdicts', 'forms', 'native', 'coverage', 'gaps', 'cell_gaps', 'no_form', 'families')
SAME = ('arch', 'results_identity', 'corpus_identity', 'covered_classes')


def merge(parts):
    out = {}
    for name, r in parts:
        for k in SAME:
            if k in r:
                if k in out and out[k] != r[k]:
                    sys.exit(f'o1.py: {name}: {k} {r[k]} differs from the other shards')
                out[k] = r[k]
        for k in SUMMED:
            if k in r:
                out[k] = add(out[k], r[k]) if k in out else r[k]
        if 'seed' in r:
            s = out.setdefault('seed', {'kind': r['seed']['kind'], 'hits': 0, 'other': 0})
            s['hits'] += r['seed']['hits']
            s['other'] += r['seed']['other']
    out['shards'] = sorted(n for n, _ in parts)
    return out


def replay(spec, classes, out, jobs, seed=None, nan=False, nan_classes=None):
    """Replay the shards of `classes` (None: all) with one process each; merged results. NaN
    policy: `nan_classes` (a list) the classes compared with the allowance hook, the others
    exactly; else the hook for every class when `nan`, exact when not."""
    os.makedirs(out, exist_ok=True)
    work = os.path.join(out, 'shards')
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    shards = shards_of(spec, classes)
    if not shards:
        sys.exit('o1.py: no shard holds the selected classes')
    exe = os.path.join(BIN, spec['exe'])
    procs, done, failed = [], [], []
    pending = list(shards)

    def start(name, src):
        base = name[:-len('.gz')]
        plain = os.path.join(work, base)
        with gzip.open(src, 'rb') as f, open(plain, 'wb') as g:
            shutil.copyfileobj(f, g)
        stem = os.path.join(work, base[:-len('.jsonl')])
        cmd = [exe, '--manifest', path(spec['manifest']), '--comparator', path(spec['comparator']),
               '--results', stem + '.json', '--failed', stem + '.failed.jsonl', '--partial']
        if spec['subset']:
            cmd.append('--subset')
        if classes is not None:
            cmd += ['--classes', ','.join(map(str, classes))]
        if seed:
            cmd += ['--seed', seed]
        if nan_classes is not None and nan_classes:
            cmd += ['--nan-classes', ','.join(map(str, nan_classes))]
        elif nan_classes is not None or not nan:
            cmd.append('--no-nan-allowance')
        log = open(stem + '.log', 'w')
        return (name, plain, stem, subprocess.Popen(cmd + [plain], cwd=ROOT, stdout=log,
                                                    stderr=subprocess.STDOUT), log)

    while pending or procs:
        while pending and len(procs) < jobs:
            procs.append(start(*pending.pop(0)))
        name, plain, stem, p, log = procs.pop(0)
        rc = p.wait()
        log.close()
        os.remove(plain)
        if not os.path.exists(stem + '.json'):
            failed.append(name)
            with open(stem + '.log') as f:
                print(f'{name}: no results (exit {rc}):\n' + ''.join(f.readlines()[-10:]))
            continue
        done.append((name, load_json(stem + '.json')))
    if failed:
        sys.exit(f'o1.py: {len(failed)} shard replays produced no results')
    res = merge(done)
    res['corpus'] = spec['name']
    res['corpus_kind'] = spec['kind']
    res['classes'] = classes
    with open(os.path.join(out, 'results.json'), 'w') as f:
        json.dump(res, f, indent=1, sort_keys=True)
        f.write('\n')
    failed_lines = []
    for p in sorted(glob.glob(os.path.join(work, '*.failed.jsonl'))):
        with open(p) as f:
            failed_lines += f.readlines()
    with open(os.path.join(out, 'failed.jsonl'), 'w') as f:
        f.writelines(failed_lines)
    print(f'replayed {len(done)} shards of the {spec["name"]} corpus into {out}')
    return res


def check_results(spec, out):
    gen = ['python3', '-I', spec['gen'], '--arch', 'cdna5', 'check-results',
           os.path.join(out, 'results.json'), '--manifest', spec['manifest']]
    r = sh(gen, capture_output=True, text=True)
    if r.returncode != 0 or r.stdout.strip():
        print(r.stdout + r.stderr)
        return False
    print(f'check-results: ok ({spec["manifest"]})')
    return True


# ---- verdict roll-up ----

def cells(res):
    """(class, boundary, mode, path) -> verdict counts, from the results' form keys."""
    out = {}
    for k, v in res.get('forms', {}).items():
        cls, boundary, mode, p = k.split(' ')
        out[(int(cls), boundary, int(mode[1:]), p)] = v
    return out


def config_path(family):
    return os.path.join(CONFIG, family.lower() + '.json')


def config_of(family):
    p = config_path(family)
    if not os.path.exists(p):
        return {}
    with open(p) as f:
        return json.load(f)


def proof_status_of(cfg, cls):
    """The proof status of class `cls`: its `proof_status_classes` entry, else `proof_status`."""
    for e in cfg.get('proof_status_classes', []):
        if cls in e['classes']:
            return e['proof_status']
    return cfg.get('proof_status', 'none')


NAN_POLICIES = {True: 'NaN allowance hook (modes 0, 1, 7)', False: 'exact (NaN payloads compared)'}
_nan_warned = set()


def nan_policy(family):
    """(allowance, description) of a family's NaN policy: its config's `nan_allowance` when the
    key is there, else exact comparison; a missing key is warned about once, naming the config."""
    p = os.path.relpath(config_path(family), ROOT)
    cfg = config_of(family)
    if 'nan_allowance' in cfg:
        nan = bool(cfg['nan_allowance'])
        return nan, f'{NAN_POLICIES[nan]}, from {p} "nan_allowance": {json.dumps(cfg["nan_allowance"])}'
    missing = f'{p} has no "nan_allowance" key' if os.path.exists(config_path(family)) else \
        f'{p} does not exist'
    if family not in _nan_warned:
        _nan_warned.add(family)
        print(f'warning: {missing}: {family} compares NaNs exactly (set "nan_allowance": true '
              f'or false)', file=sys.stderr, flush=True)
    return False, f'{NAN_POLICIES[False]}, default: {missing}'


def run_nan_policy(fams, classes, kind):
    """(classes compared with the NaN allowance hook, [(family, description)]) of a `run` of
    the `kind` corpus over `classes` (None: every class it records): each class takes its
    family's policy (`nan_policy`)."""
    forms = forms_by_id()
    picked = {c for c in (fams if classes is None else classes)
              if c in forms and in_corpus(forms[c], kind)}
    names = sorted({fams[c] for c in picked if c in fams})
    policy = {name: nan_policy(name) for name in names}
    nan_classes = sorted(c for c in picked if c in fams and policy[fams[c]][0])
    return nan_classes, [(name, policy[name][1]) for name in names]


def decided(cfg, reason):
    """The decided gap (`ID: reason`) naming a gap reason, or None."""
    for d in cfg.get('decided_gaps', []):
        if re.search(d['match'], reason):
            return d['gap']
    return None


def classify(res, cfg, key):
    """(status, decided gap -> records, open gap reason -> records, counts) of a cell."""
    cls, boundary, mode, p = key
    v = res['forms'][f'{cls} {boundary} m{mode} {p}']
    reasons = res.get('cell_gaps', {}).get(f'{cls} {boundary} m{mode} {p}', {})
    dec, opn = collections.Counter(), collections.Counter()
    for reason, n in reasons.items():
        g = decided(cfg, reason)
        if g:
            dec[g] += n
        else:
            opn[reason] += n
    if v.get('fail', 0) or v.get('error', 0):
        status = 'failing'
    elif opn:
        status = 'open-gap'
    elif dec and not v.get('pass', 0):
        status = 'gap'
    else:
        status = 'passing'
    return status, dec, opn, v


def class_rollup(res, cfg, classes):
    """class -> (status, records by verdict, open gap reasons, failing cells)."""
    covered = set(res.get('covered_classes', []))
    no_form = {int(k): n for k, n in res.get('no_form', {}).items()}
    by_class = collections.defaultdict(list)
    for key in cells(res):
        by_class[key[0]].append(key)
    out = {}
    for c in classes:
        tot, opn, bad = collections.Counter(), collections.Counter(), []
        sts = set()
        for key in by_class.get(c, []):
            st, _dec, o, v = classify(res, cfg, key)
            sts.add(st)
            tot.update(v)
            opn.update(o)
            if st == 'failing':
                bad.append(key)
        if c not in covered:
            status = 'no form'
            tot['gap'] += no_form.get(c, 0)
        elif not by_class.get(c):
            status = 'no records'
        elif 'failing' in sts:
            status = 'failing'
        elif 'open-gap' in sts:
            status = 'open gap'
        elif not tot.get('pass'):
            status = 'decided gap'
        else:
            status = 'passing'
        out[c] = (status, tot, opn, bad)
    return out


def report(res, fams, names=None, table=False, forms=None, classes=None):
    """Per-family verdict roll-up of `res` (restricted to `classes` when given)."""
    forms = forms or forms_by_id()
    names = names or sorted(set(fams.values()))
    if classes is not None:
        fams = {c: f for c, f in fams.items() if c in set(classes)}
    print(f'records {res.get("records", 0)}, failures {res.get("failures", 0)}, verdicts '
          f'{json.dumps(res.get("verdicts", {}), sort_keys=True)}')
    replayed = set(int(k.split(' ')[0]) for k in res.get('forms', {})) | \
        set(int(k) for k in res.get('no_form', {}))
    print(f'{"family":13} {"classes":>7} {"form":>5} {"pass":>5} {"dgap":>5} {"open":>5} '
          f'{"fail":>5} {"norec":>5} {"noform":>6}   records pass/gap/fail')
    for name in names:
        cfg = config_of(name)
        cs = [c for c, f in fams.items() if f == name]
        roll = class_rollup(res, cfg, sorted(cs))
        st = collections.Counter(s for s, *_ in roll.values())
        rec = collections.Counter()
        for _s, t, _o, _b in roll.values():
            rec.update(t)
        form = sum(1 for c in cs if c in set(res.get('covered_classes', [])))
        if not any(c in replayed for c in cs):
            continue
        print(f'{name:13} {len(cs):7} {form:5} {st["passing"]:5} {st["decided gap"]:5} '
              f'{st["open gap"]:5} {st["failing"]:5} {st["no records"]:5} '
              f'{st["no form"]:6}   {rec["pass"]}/{rec["gap"]}/{rec["fail"]}')
        if table:
            for c, (s, t, o, b) in sorted(roll.items()):
                print(f'  {c:5} {forms[c]["mnemonic"]:32} {s:12} {t.get("pass", 0)}/'
                      f'{t.get("gap", 0)}/{t.get("fail", 0)}'
                      + (f'  open: {"; ".join(f"{r} ({n})" for r, n in sorted(o.items()))}'
                         if o else '')
                      + (f'  failing: {" ".join(" ".join(map(str, k)) for k in b)}' if b else ''))


# ---- evidence ----

def budgets():
    out = collections.defaultdict(set)
    for p in sorted(glob.glob(os.path.join(BUDGETS, '*.json'))):
        name = os.path.splitext(os.path.basename(p))[0]
        with open(p) as f:
            for c in json.load(f):
                out[int(c)].add(name)
    return out


def evidence_rows(res, family, fams):
    cfg = config_of(family)
    pin = load_json('inventory/upstream.lock.json')['rocm_systems']['commit']
    bud = budgets()
    nan = bool(cfg.get('nan_allowance'))
    policy = cfg.get('comparison_policy') or (
        f'{"NaN allowance hook (modes 0, 1, 7)" if nan else "exact"} '
        f'({"oracle/isarec/comparator_cdna5.json" if res["corpus_kind"] == "alu" else "oracle/isarec/comparator_mem_cdna5.json"})')
    rows = []
    for key in sorted(cells(res)):
        cls, boundary, mode, p = key
        if fams.get(cls) != family:
            continue
        st, dec, opn, v = classify(res, cfg, key)
        fk = f'{cls} {boundary} m{mode} {p}'
        row = {
            'pin': pin, 'arch': 'cdna5', 'class_id': cls, 'path': p, 'mode': mode,
            'control_case': 'corpus' if res['corpus_kind'] == 'alu' else 'memory-corpus',
            'oracle_boundary': f'O1:{boundary}',
            'native_outcome': ','.join(sorted(res.get('native', {}).get(fk, {}))),
            'coverage': {'corpus': [res['corpus_identity']], 'corpus_kind': res['corpus_kind'],
                         'budget': sorted(bud.get(cls, ()))},
            'witness': res.get('coverage', {}).get(fk, {}),
            'comparison_policy': policy,
            'proof_status': proof_status_of(cfg, cls),
            'status': st,
            'records': sum(v.values()),
        }
        if dec:
            row['decided_gap_records'] = sum(dec.values())
        if st == 'gap':
            row['gap'] = '; '.join(sorted(dec))
        if opn:
            row['open_gaps'] = sorted(opn)
            row['open_gap_records'] = sum(opn.values())
        if v.get('fail', 0) or v.get('error', 0):
            row['failing_records'] = v.get('fail', 0) + v.get('error', 0)
        rows.append(row)
    return rows


def require_pass(res, family, fams, classes=None):
    """Problems that keep the family's classes in `res` from being done (--require-pass)."""
    cfg = config_of(family)
    if classes is None:
        classes = [c for c, f in fams.items() if f == family]
    roll = class_rollup(res, cfg, sorted(classes))
    bad = []
    for c, (s, _t, o, b) in sorted(roll.items()):
        if s == 'no form':
            bad.append(f'{c}: no form')
        elif s == 'failing':
            bad.append(f'{c}: failing cells {b}')
        elif s == 'open gap':
            bad.append(f'{c}: open gaps {sorted(o)}')
        elif s == 'decided gap':
            bad.append(f'{c}: every record is a decided gap (list the class in decided_gaps.json)')
    return bad


def write_evidence(results, family, fams, forms):
    """Rewrite the family's evidence file from full-corpus results: the ALU corpus's for the
    family's ALU-corpus classes, the memory corpus's for its memory-corpus classes."""
    rows = []
    for kind in ('alu', 'memory'):
        mine = set(c for c, f in fams.items() if f == family and in_corpus(forms[c], kind))
        rs = [r for r in results if r.get('corpus_kind') == kind]
        if not mine:
            continue
        if len(rs) != 1:
            sys.exit(f'o1.py: evidence for {family} needs one full {kind}-corpus result '
                     f'({len(rs)} given)')
        res = rs[0]
        if res.get('corpus') not in ('full', 'mem'):
            sys.exit(f'o1.py: evidence needs a full-corpus replay, not {res.get("corpus")}')
        if res.get('classes') is not None and not mine <= set(res['classes']):
            sys.exit(f'o1.py: the {kind} results do not cover every {family} class')
        rows += evidence_rows(res, family, fams)
    rows.sort(key=lambda r: (r['class_id'], r['path'], r['mode'], r['control_case'],
                             r['oracle_boundary']))
    p = os.path.join(EVIDENCE, family.lower() + '.jsonl')
    if not rows:
        if os.path.exists(p):
            os.remove(p)
        print(f'no evidence rows for {family} (no class with a form): '
              f'{os.path.relpath(p, ROOT)} not written')
        return
    os.makedirs(EVIDENCE, exist_ok=True)
    with open(p, 'w') as f:
        for r in rows:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    st = collections.Counter(r['status'] for r in rows)
    print(f'wrote {len(rows)} evidence rows to {os.path.relpath(p, ROOT)}: '
          f'{json.dumps(dict(sorted(st.items())))}; NaN policy: {nan_policy(family)[1]}')


ROW_KEYS = {'pin', 'arch', 'class_id', 'path', 'mode', 'control_case', 'oracle_boundary',
            'native_outcome', 'coverage', 'witness', 'comparison_policy', 'proof_status', 'status',
            'records'}
ROW_OPTIONAL = {'decided_gap_records', 'gap', 'open_gaps', 'open_gap_records', 'failing_records'}
CONFIG_KEYS = {'proof_status', 'proof_status_classes', 'comparison_policy', 'nan_allowance',
               'decided_gaps'}


MANIFESTS = {'alu': 'o1_manifest.json', 'memory': 'o1_mem_manifest.json'}


def replay_digest(kind, rows):
    """Bind the complete, order-independent cell set to the replay inputs and policy."""
    manifest = os.path.join(INV, MANIFESTS[kind])
    comparator = load_json(manifest)['comparator']
    configs = {fam: config_of(fam) for fam in rows}
    digest = hashlib.sha256(json.dumps(configs, sort_keys=True).encode())
    for fam, group in sorted(rows.items()):
        digest.update(fam.encode())
        for line in sorted(json.dumps(e, sort_keys=True) for e in group):
            digest.update((line + '\n').encode())
    return {'manifest_sha256': sha256_file(manifest),
            'comparator_sha256': sha256_file(path(comparator['path'])),
            'evidence_sha256': digest.hexdigest()}


def digest_path(kind):
    return os.path.join(EVIDENCE, f'{kind}_replay.json')


def update_evidence_digest(res, fams):
    kind = res['corpus_kind']
    man = load_json(os.path.join(INV, MANIFESTS[kind]))
    if res['records'] != man['totals']['records'] or res['skipped'] or \
            res['shards'] != sorted(s['path'] for s in man['shards']) or \
            any(res[k] != man[k] for k in ('corpus_identity', 'results_identity')):
        sys.exit('o1.py: incomplete or stale replay')
    rows = {fam: evidence_rows(res, fam, fams) for fam in set(fams.values())}
    digest = replay_digest(kind, {f: group for f, group in rows.items() if group})
    with open(digest_path(kind), 'w') as f:
        json.dump(digest, f, sort_keys=True, indent=2)
        f.write('\n')


def check_evidence(fams, quiet=False):
    """Validate all CDNA5 evidence, including the exact cells of the checked replays."""
    bad, n, stale = [], 0, 0
    ident = {k: load_json(os.path.join(INV, m))['corpus_identity'] for k, m in MANIFESTS.items()}
    rows = {k: collections.defaultdict(list) for k in MANIFESTS}
    if os.path.exists(os.path.join(INV, 'evidence.jsonl')):
        bad.append('unexpected evidence.jsonl outside the checked family files')
    names = set(fams.values())
    for p in sorted(glob.glob(os.path.join(EVIDENCE, '*.jsonl'))):
        fam = os.path.basename(p)[:-len('.jsonl')].upper()
        where = os.path.relpath(p, ROOT)
        if fam not in names:
            bad.append(f'{where}: {fam} is not a families.json family')
            continue
        seen = set()
        with open(p) as f:
            lines = f.readlines()
        for i, line in enumerate(lines, 1):
            n += 1
            e = json.loads(line)
            at = f'{where}:{i}'
            if line != json.dumps(e, sort_keys=True) + '\n':
                bad.append(f'{at}: not canonical (json.dumps sort_keys)')
            keys = set(e)
            if not ROW_KEYS <= keys or not keys <= ROW_KEYS | ROW_OPTIONAL:
                bad.append(f'{at}: keys {sorted(keys ^ ROW_KEYS)}')
                continue
            if e['arch'] != 'cdna5' or fams.get(e['class_id']) != fam:
                bad.append(f'{at}: class {e["class_id"]} is not a cdna5 {fam} class')
            kind = e['coverage'].get('corpus_kind')
            want_case = {'alu': 'corpus', 'memory': 'memory-corpus'}.get(kind)
            if want_case is None or e['control_case'] != want_case:
                bad.append(f'{at}: corpus_kind {kind} / control case {e["control_case"]}')
            if e['oracle_boundary'] not in [f'O1:{b}' for b in BOUNDARIES]:
                bad.append(f'{at}: boundary {e["oracle_boundary"]}')
            st = e['status']
            if st not in ('passing', 'gap', 'open-gap', 'failing') or \
                    (st == 'gap') != ('gap' in e) or (st == 'open-gap') != ('open_gaps' in e):
                bad.append(f'{at}: status {st} with fields {sorted(keys & ROW_OPTIONAL)}')
            if kind in rows:
                rows[kind][fam].append(e)
            counts = [e.get(k, 0) for k in ('records', 'failing_records', 'open_gap_records',
                                           'decided_gap_records')]
            if any(type(x) is not int or x < 0 for x in counts) or not counts[0] or \
                    sum(counts[1:]) > counts[0]:
                bad.append(f'{at}: invalid record counts {counts}')
            else:
                total, failures, opened, decided = counts
                want = 'failing' if failures else 'open-gap' if opened else (
                    'gap' if decided == total else 'passing')
                if st != want:
                    bad.append(f'{at}: {st} contradicts record counts {counts}')
            if e['coverage'].get('corpus') != [ident.get(kind)]:
                stale += 1
            cell = (e['class_id'], e['path'], e['mode'], e['control_case'], e['oracle_boundary'])
            if cell in seen:
                bad.append(f'{at}: duplicate cell {cell}')
            seen.add(cell)
    for p in sorted(glob.glob(os.path.join(CONFIG, '*.json'))):
        fam = os.path.basename(p)[:-len('.json')].upper()
        where = os.path.relpath(p, ROOT)
        cfg = load_json(p)
        if fam not in names or not set(cfg) <= CONFIG_KEYS:
            bad.append(f'{where}: family {fam}, keys {sorted(cfg)}')
            continue
        listed = []
        for e in cfg.get('proof_status_classes', []):
            if set(e) != {'classes', 'proof_status'} or not isinstance(e['proof_status'], str) or \
                    not all(fams.get(c) == fam for c in e['classes']):
                bad.append(f'{where}: proof_status_classes entry {e} needs "classes" of {fam} '
                           'and a "proof_status" string')
            else:
                listed += e['classes']
        if len(listed) != len(set(listed)):
            bad.append(f'{where}: a class is in two proof_status_classes entries')
        for d in cfg.get('decided_gaps', []):
            if set(d) != {'match', 'gap'} or not re.match(r'[A-Z]+\d+: ', d['gap']):
                bad.append(f'{where}: decided gap {d} needs "match" and "gap": "ID: reason"')
            else:
                re.compile(d['match'])
    for kind, group in rows.items():
        if not os.path.isfile(digest_path(kind)) or load_json(digest_path(kind)) != replay_digest(kind, group):
            bad.append(f'{kind} evidence differs from the checked full replay')
    if quiet and not bad:
        return 0
    for b in bad[:40]:
        print('check-evidence: ' + b)
    print(f'check-evidence: {n} rows, {stale} naming another corpus (stale), {len(bad)} problems')
    return 1 if bad else 0


# ---- preserved subset ----

def preserve(records):
    spec = corpus_spec('full', records)
    check_corpus(spec, 8)
    man = load_json(spec['manifest'])
    os.makedirs(PRESERVED, exist_ok=True)
    for p in glob.glob(os.path.join(PRESERVED, '*.jsonl.gz')):
        os.remove(p)
    shards, total = [], 0
    for s in man['shards']:
        lo, hi = s['classes']
        if not any(lo <= c <= hi for c in SKELETON):
            continue
        seen, keep = set(), []
        with gzip.open(os.path.join(path(spec['records']), s['path']), 'rt') as f:
            for line in f:
                m = re.search(r'"class":(\d+),', line)
                cls = int(m.group(1))
                if cls not in SKELETON:
                    continue
                r = json.loads(line)
                cell = (cls, r['boundary'], r['mode'], r['control'].split('/')[0])
                dual = cls == 0 and all(
                    any(h.strip().startswith(d + ' ') for d in SKELETON_DUAL)
                    for h in r['decode']['dis'].split('::'))
                if r['boundary'] == 'sequence' or dual or cell not in seen:
                    seen.add(cell)
                    keep.append(line)
        if not keep:
            continue
        data = gzip.compress(''.join(keep).encode(), mtime=0)
        with open(os.path.join(PRESERVED, s['path']), 'wb') as f:
            f.write(data)
        shards.append({'path': s['path'], 'records': len(keep),
                       'sha256': hashlib.sha256(data).hexdigest()})
        total += len(keep)
    meta = {
        'corpus_identity': man['corpus_identity'],
        'source': 'inventory/isa/cdna5/o1_manifest.json',
        'selection': 'records of the skeleton classes ' + ', '.join(map(str, SKELETON)) +
                     ': the first record of every (class, boundary, mode, control family), every '
                     'sequence record, and every VOPD record whose halves are both ' +
                     ' or '.join(SKELETON_DUAL),
        'records': total,
        'shards': shards,
    }
    with open(os.path.join(PRESERVED, 'preserved.json'), 'w') as f:
        json.dump(meta, f, indent=1, sort_keys=True)
        f.write('\n')
    print(f'preserved {total} records in {len(shards)} shards ({os.path.relpath(PRESERVED, ROOT)})')


# ---- commands ----

def build(spec):
    if sh(['lake', 'build', spec['exe']]).returncode != 0:
        sys.exit(f'o1.py: lake build {spec["exe"]} failed')


def parse_classes(s):
    return sorted(int(x) for x in s.split(',') if x.strip()) if s else None


def expect_pass(res, classes):
    roll = collections.defaultdict(collections.Counter)
    for (cls, *_rest), v in cells(res).items():
        roll[cls].update(v)
    bad = [c for c in classes if not roll[c].get('pass') or roll[c].get('fail')]
    for c in bad:
        print(f'expected a passing record and no failure for class {c}: {dict(roll[c])}')
    return not bad


def cmd_run(a, fams):
    spec = corpus_spec(a.corpus, a.mem_records if a.corpus == 'mem' else a.records)
    classes = parse_classes(a.classes)
    if a.family:
        classes = sorted(set(classes or []) | set(family_classes(fams, a.family)))
    if a.update_evidence and (a.corpus not in ('full', 'mem') or classes is not None or
                              a.no_check or a.seed or a.nan_allowance):
        sys.exit('o1.py: --update-evidence needs a checked full or mem replay with family policies')
    if not a.no_build:
        build(spec)
    if not a.no_check:
        check_corpus(spec, a.jobs, a.record)
    out = a.out or os.path.join(ROOT, 'build', 'o1_cdna5', a.corpus)
    if a.nan_allowance:
        res = replay(spec, classes, out, a.jobs, seed=a.seed, nan=True)
        print(f'NaN policy: {NAN_POLICIES[True]} for every class, from --nan-allowance')
    else:
        nan_classes, policies = run_nan_policy(fams, classes, spec['kind'])
        res = replay(spec, classes, out, a.jobs, seed=a.seed, nan_classes=nan_classes)
        print(f'NaN policy per family ({len(nan_classes)} classes with the allowance hook):')
        for name, desc in policies:
            print(f'  {name:13} {desc}')
    ok = check_results(spec, out)
    if a.seed:
        s = res.get('seed', {'hits': 0, 'other': 0})
        detected = s['hits'] > 0 and s['other'] == 0 and res['failures'] == s['hits']
        print(f'seed {a.seed}: {s["hits"]} records of the seeded fault fail, {s["other"]} other '
              f'failures, {res["failures"]} failures: ' + ('detected' if detected else
                                                           'NOT detected'))
        return 0 if ok and detected else 1
    report(res, fams, a.family)
    if a.expect_pass and not expect_pass(res, parse_classes(a.expect_pass)):
        ok = False
    for k in ('decode_ok', 'round_trip_ok'):
        if k in res and res[k] != res['records']:
            print(f'{k}: {res[k]} of {res["records"]} records')
            ok = False
    if res['failures']:
        print(f'FAILED: {res["failures"]} failures (records: {out}/failed.jsonl)')
    if a.update_evidence and ok and not res['failures']:
        update_evidence_digest(res, fams)
    return 0 if ok and not res['failures'] else 1


def cmd_family(a, fams):
    fam = a.family
    if fam not in set(fams.values()):
        sys.exit(f'o1.py: unknown family {fam}')
    forms = forms_by_id()
    base = a.out or os.path.join(ROOT, 'build', 'o1_cdna5', fam.lower())
    nan, policy = nan_policy(fam)
    ok, results = True, []
    for kind, corpus in (('alu', 'full'), ('memory', 'mem')):
        classes = [c for c in family_classes(fams, [fam]) if in_corpus(forms[c], kind)]
        if not classes:
            continue
        print(f'== {fam}: {len(classes)} classes on the {kind} corpus')
        spec = corpus_spec(corpus, a.records if kind == 'alu' else a.mem_records)
        if not a.no_build:
            build(spec)
        if not a.no_check:
            check_corpus(spec, a.jobs, a.record)
        out = os.path.join(base, kind)
        res = replay(spec, classes, out, a.jobs, nan=nan)
        ok = check_results(spec, out) and ok
        report(res, fams, [fam], table=True, forms=forms, classes=classes)
        print(f'NaN policy: {policy}')
        if res['failures']:
            print(f'FAILED: {res["failures"]} failures (records: {out}/failed.jsonl)')
            ok = False
        if a.require_pass:
            bad = require_pass(res, fam, fams, classes)
            for b in bad:
                print(f'not done ({kind} corpus): ' + b)
            ok = ok and not bad
        results.append(res)
    if a.evidence:
        write_evidence(results, fam, fams, forms)
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='cmd', required=True)

    def common(p):
        p.add_argument('--records')
        p.add_argument('--mem-records')
        p.add_argument('--out')
        p.add_argument('--jobs', type=int, default=8)
        p.add_argument('--no-build', action='store_true')
        p.add_argument('--no-check', action='store_true')
        p.add_argument('--record', action='store_true',
                       help='record a missing or mismatching full corpus into --records / '
                            '--mem-records DIR (or $ISAREC_*_RECORDS) with a recorder built in '
                            'a private $ISAREC_CDNA5_BUILD / $ISAREC_MEM_CDNA5_BUILD')

    p = sub.add_parser('run')
    common(p)
    p.add_argument('--update-evidence', action='store_true',
                   help='write the evidence digest from a complete checked replay')
    p.add_argument('--corpus', default='full',
                   choices=('full', 'fixtures', 'preserved', 'mem', 'mem-fixtures'))
    p.add_argument('--family', action='append')
    p.add_argument('--classes')
    p.add_argument('--seed', choices=SEEDS)
    p.add_argument('--nan-allowance', action='store_true')
    p.add_argument('--expect-pass')
    p = sub.add_parser('family')
    common(p)
    p.add_argument('family')
    p.add_argument('--evidence', action='store_true')
    p.add_argument('--require-pass', action='store_true')
    p = sub.add_parser('evidence')
    p.add_argument('family')
    p.add_argument('--results', action='append', required=True)
    p.add_argument('--require-pass', action='store_true')
    p = sub.add_parser('report')
    p.add_argument('results')
    p.add_argument('--family', action='append')
    p.add_argument('--table', action='store_true')
    p = sub.add_parser('preserve')
    p.add_argument('--records')
    sub.add_parser('check-evidence')
    p = sub.add_parser('nan-policy')
    p.add_argument('family', nargs='*')
    a = ap.parse_args()
    fams = families()
    if a.cmd == 'check-evidence':
        return check_evidence(fams)
    if a.cmd == 'nan-policy':
        for fam in a.family or sorted(set(fams.values())):
            if fam not in set(fams.values()):
                sys.exit(f'o1.py: unknown family {fam}')
            print(f'{fam:13} {nan_policy(fam)[1]}', flush=True)
        return 0
    if a.cmd == 'run':
        return cmd_run(a, fams)
    if a.cmd == 'family':
        return cmd_family(a, fams)
    if a.cmd == 'evidence':
        forms = forms_by_id()
        results = [load_json(p) for p in a.results]
        write_evidence(results, a.family, fams, forms)
        bad = []
        for res in results if a.require_pass else []:
            cs = [c for c, f in fams.items()
                  if f == a.family and in_corpus(forms[c], res['corpus_kind'])]
            bad += require_pass(res, a.family, fams, cs)
        for b in bad:
            print('not done: ' + b)
        return 1 if bad or any(r['failures'] for r in results) else 0
    if a.cmd == 'report':
        report(load_json(a.results), fams, a.family, table=a.table)
        return 0
    if a.cmd == 'preserve':
        preserve(a.records)
        return 0
    return 2


if __name__ == '__main__':
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)  # `o1.py report ... | head` ends quietly
    sys.exit(main())
