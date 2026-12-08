#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O0 decoder corpus: shards, manifest and replay identity.

The corpus is the native probe's output (one JSON record per input case: seed, category,
window length, words and the native observations), split by category into
oracle/o0/corpus/<category>.jsonl.gz (gzip without a timestamp, so shards are byte-stable).
manifest.json binds the corpus to everything that produced or consumes it:

  pin           rocm-systems commit and the prebuilt rocjitsu build directory name
  toolchain     lean-toolchain, the C++ compiler and Python versions
  sources       sha256 of the generator, probe, field dumper, build scripts, the amdisa
                emitter, the generated Lean tables, the hand-written Lean decoder and the
                comparator (RjIsaTest/DecodeReplay.lean)
  upstream      sha256 of the amdisa XML inputs and the rocjitsu generated cdna4 sources the
                emitter reads (paths relative to the rocm-systems root)
  kernels       the gfx950 .text sections scanned for the `kernel` category (digest, words)
  shards        per shard: records, sha256 of the uncompressed text
  identity      sha256 over all of the above (the replay identity printed by ci_decode.sh)

Usage:
  corpus.py split OUT.jsonl CORPUS_DIR
  corpus.py manifest CORPUS_DIR REPO RJ PROBE_BIN [KERNEL_DIR...]
  corpus.py check CORPUS_DIR REPO RJ             verify the manifest against the tree
  corpus.py compare CORPUS_DIR OUT.jsonl          a regenerated native run equals the shards
  corpus.py selftest CORPUS_DIR REPO RJ REPLAY   the checks and the replay reject tampering
"""
import gzip
import hashlib
import io
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile

SCHEMA = 'lean-rj-isa/o0-decoder-corpus/1'
GEN_REL = 'emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4'
UPSTREAM = [
    'shared/machine-readable-isa/isa/amdgpu_isa_cdna4.xml',
    'shared/machine-readable-isa/isa/amdgpu_isa_cdna4_legacy_math.xml',
    'emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/machine_insts_scalar.h',
    'emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/machine_insts_cdna.h',
    'emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h',
] + [f'{GEN_REL}/{f}' for f in (
    'machine_insts.h', 'operand_types.h', 'operand.cpp', 'encodings.cpp', 'encodings.h',
    'decoder.cpp', 'decode_tables.inc', 'execution_backend_exec.cpp', 'sop1.cpp', 'sopc.cpp',
    'sopp.cpp', 'sopk.cpp', 'sop2.cpp', 'smem.cpp', 'vop1.cpp', 'vopc.cpp', 'vop2.cpp', 'vop3p.cpp',
    'vop3.cpp', 'ds.cpp', 'mubuf.cpp', 'mtbuf.cpp', 'flat.cpp')]
SOURCES = [
    'oracle/o0/gen_inputs.py', 'oracle/o0/probe.cpp', 'oracle/o0/gen_fields.py',
    'oracle/o0/build_args.py', 'oracle/o0/build.sh', 'oracle/o0/corpus.py',
    'oracle/o0/make_corpus.sh', 'tools/amdisa_lean/emit.py', 'tools/amdisa_lean/cxx.py',
    'tools/amdisa_lean/lowering.py', 'RjIsaTest/DecodeReplay.lean', 'lean-toolchain',
]
SOURCE_DIRS = ['RjIsa/Decode']


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with open(path, 'rb') as f:
        return sha(f.read())


def read_shard(path):
    with gzip.open(path, 'rb') as f:
        return f.read()


def write_shard(path, data):
    with open(path, 'wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0, compresslevel=9) as f:
            f.write(data)


def split(out, corpus):
    os.makedirs(corpus, exist_ok=True)
    cats = {}
    with open(out, 'rb') as f:
        for line in f:
            if line.strip():
                cats.setdefault(json.loads(line)['cat'], []).append(line)
    for name in os.listdir(corpus):
        if name.endswith('.jsonl.gz'):
            os.remove(os.path.join(corpus, name))
    for cat, lines in sorted(cats.items()):
        write_shard(os.path.join(corpus, f'{cat}.jsonl.gz'), b''.join(lines))
    print(f'corpus: {sum(len(v) for v in cats.values())} records in {len(cats)} shards')


def source_digests(repo):
    out = {p: file_sha(os.path.join(repo, p)) for p in SOURCES}
    for d in SOURCE_DIRS:
        for dp, _dn, fn in os.walk(os.path.join(repo, d)):
            for f in sorted(fn):
                if f.endswith('.lean'):
                    p = os.path.relpath(os.path.join(dp, f), repo)
                    out[p] = file_sha(os.path.join(repo, p))
    return dict(sorted(out.items()))


def upstream_digests(rj):
    root = os.path.normpath(os.path.join(rj, '..', '..'))
    return {p: file_sha(os.path.join(root, p)) for p in UPSTREAM}


def shard_entries(corpus):
    out = []
    for name in sorted(os.listdir(corpus)):
        if name.endswith('.jsonl.gz'):
            data = read_shard(os.path.join(corpus, name))
            out.append({'name': name, 'records': data.count(b'\n'), 'sha256': sha(data)})
    return out


def identity(m):
    body = {k: v for k, v in m.items() if k != 'identity'}
    return sha(json.dumps(body, sort_keys=True).encode())


def kernel_texts(dirs):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from gen_inputs import gfx950_texts
    texts = {}
    for d in dirs:
        for dp, _dn, fn in os.walk(d):
            if '/_deps' in dp or 'CMakeFiles' in dp:
                continue
            for f in sorted(fn):
                p = os.path.join(dp, f)
                if os.path.islink(p) or not os.path.isfile(p):
                    continue
                with open(p, 'rb') as fh:
                    for t in gfx950_texts(fh.read()):
                        texts.setdefault(sha(t)[:16], len(t) // 4)
    return [{'text': k, 'words': v} for k, v in sorted(texts.items())]


def manifest(corpus, repo, rj, probe, kdirs):
    root = os.path.normpath(os.path.join(rj, '..', '..'))
    commit = subprocess.run(['git', '-C', root, 'rev-parse', 'HEAD'], capture_output=True,
                            text=True, check=True).stdout.strip()
    cxx = subprocess.run(['g++-13', '--version'], capture_output=True, text=True).stdout.split('\n')[0]
    m = {
        'schema': SCHEMA,
        'target': 'gfx950',
        'decoder': 'rocjitsu cdna4 (Decoder::decode_window, rj_code_decoder_decode)',
        'pin': {'rocm_systems': commit,
                'rocjitsu_build': os.path.basename(os.environ.get('RJB', 'build-rocjitsu-e74d2436'))},
        'toolchain': {'lean': open(os.path.join(repo, 'lean-toolchain')).read().strip(), 'cxx': cxx,
                      'python': platform.python_version()},
        'probe_binary': file_sha(probe),
        'sources': source_digests(repo),
        'upstream': upstream_digests(rj),
        'kernels': kernel_texts(kdirs),
        'shards': shard_entries(corpus),
    }
    m['records'] = sum(s['records'] for s in m['shards'])
    m['identity'] = identity(m)
    with open(os.path.join(corpus, 'manifest.json'), 'w') as f:
        json.dump(m, f, indent=1, sort_keys=True)
        f.write('\n')
    print(f"manifest: {m['records']} records, identity {m['identity']}")


def check(corpus, repo, rj, quiet=False):
    """List the differences between the manifest and the tree; empty when they agree."""
    with open(os.path.join(corpus, 'manifest.json')) as f:
        m = json.load(f)
    errs = []
    if m.get('schema') != SCHEMA:
        errs.append(f"schema {m.get('schema')}")
    if identity(m) != m.get('identity'):
        errs.append('manifest identity does not match its contents')
    for k, v in source_digests(repo).items():
        if m['sources'].get(k) != v:
            errs.append(f'source {k} changed')
    for k in m['sources']:
        if not os.path.exists(os.path.join(repo, k)):
            errs.append(f'source {k} missing')
    for k, v in upstream_digests(rj).items():
        if m['upstream'].get(k) != v:
            errs.append(f'upstream {k} changed')
    have = shard_entries(corpus)
    if have != m['shards']:
        names = {s['name'] for s in have} ^ {s['name'] for s in m['shards']}
        errs.append('shards differ' + (f' (added/removed {sorted(names)})' if names else ' (content)'))
    if not quiet:
        for e in errs:
            print(f'manifest: {e}')
    return errs


def compare(corpus, out):
    cats = {}
    with open(out, 'rb') as f:
        for line in f:
            if line.strip():
                cats.setdefault(json.loads(line)['cat'], []).append(line)
    errs = []
    names = {f'{c}.jsonl.gz' for c in cats}
    have = {n for n in os.listdir(corpus) if n.endswith('.jsonl.gz')}
    if names != have:
        errs.append(f'shard set differs: {sorted(names ^ have)}')
    for c, lines in sorted(cats.items()):
        p = os.path.join(corpus, f'{c}.jsonl.gz')
        if os.path.exists(p) and read_shard(p) != b''.join(lines):
            errs.append(f'{c}: regenerated records differ from the committed shard')
    for e in errs:
        print(f'compare: {e}')
    print(f"compare: {'regenerated native corpus equals the committed shards' if not errs else 'MISMATCH'}")
    return 1 if errs else 0


def replay(exe, files):
    r = subprocess.run([exe] + files, capture_output=True, text=True)
    return r.returncode, r.stdout


def selftest(corpus, repo, rj, exe):
    """Every tampering must be caught, by the manifest check or by the replay."""
    failures = []
    cases = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = os.path.join(tmp, 'corpus')
        shutil.copytree(corpus, work)
        with open(os.path.join(work, 'manifest.json')) as f:
            m0 = json.load(f)
        # A copy of the manifest's source files, so sources can be edited.
        src = os.path.join(tmp, 'repo')
        for rel in m0['sources']:
            os.makedirs(os.path.dirname(os.path.join(src, rel)), exist_ok=True)
            shutil.copy(os.path.join(repo, rel), os.path.join(src, rel))
        first = os.path.join(work, sorted(n for n in os.listdir(work) if n.endswith('.jsonl.gz'))[0])
        orig = read_shard(first)
        lines = [ln for ln in orig.split(b'\n') if ln.strip()]

        def restore():
            write_shard(first, orig)
            with open(os.path.join(work, 'manifest.json'), 'w') as f:
                json.dump(m0, f)

        def expect_check_fails(name, rp=src):
            nonlocal cases
            cases += 1
            if not check(work, rp, rj, quiet=True):
                failures.append(f'manifest check accepted: {name}')
            restore()

        if check(work, src, rj, quiet=True):
            failures.append('manifest check rejects the untampered corpus')
        # A record replaced (input words changed), record count unchanged.
        rec = json.loads(lines[0])
        rec['words'][0] = '0x%08x' % (int(rec['words'][0], 16) ^ 1)
        write_shard(first, b'\n'.join([json.dumps(rec).encode()] + lines[1:]) + b'\n')
        expect_check_fails('replaced record')
        # A record dropped.
        write_shard(first, b'\n'.join(lines[1:]) + b'\n')
        expect_check_fails('dropped record')
        # A shard removed.
        os.remove(first)
        expect_check_fails('removed shard')
        # A manifest field edited without recomputing the identity.
        m = json.loads(json.dumps(m0))
        m['records'] += 1
        with open(os.path.join(work, 'manifest.json'), 'w') as f:
            json.dump(m, f)
        expect_check_fails('edited manifest field')
        # A manifest field edited with a recomputed identity (pin changed).
        m = json.loads(json.dumps(m0))
        m['upstream'][UPSTREAM[0]] = '0' * 64
        m['identity'] = identity(m)
        with open(os.path.join(work, 'manifest.json'), 'w') as f:
            json.dump(m, f)
        expect_check_fails('changed upstream digest')
        # An input generator, the probe, the emitter, a decoder module or the comparator changed.
        for rel in ('oracle/o0/gen_inputs.py', 'oracle/o0/probe.cpp', 'tools/amdisa_lean/emit.py',
                    'RjIsa/Decode/Core.lean', 'RjIsaTest/DecodeReplay.lean'):
            path = os.path.join(src, rel)
            with open(path, 'rb') as f:
                keep = f.read()
            with open(path, 'ab') as f:
                f.write(b'\n')
            expect_check_fails(f'changed {rel}')
            with open(path, 'wb') as f:
                f.write(keep)

        # Each native observation the replay compares, perturbed in one record.
        ok = next(json.loads(ln) for ln in lines if b'"pub":{"ok":1' in ln and b'"win":{"ok":1' in ln
                  and b'"int":{"cls"' in ln and b'"src":[[' in ln and b'"dst":[[' in ln)
        bad = next(json.loads(ln) for ln in lines if b'"pub":{"ok":0' in ln and b'"int":{"err"' in ln)
        # A decoded record with SDWA/DPP members and one without.
        okm = next(json.loads(ln) for ln in lines if b'"int":{"cls"' in ln and b'"mods":{' in ln)
        okn = next(json.loads(ln) for ln in lines if b'"int":{"cls"' in ln and b'"mods":null' in ln)

        def setp(path, f):
            def go(r):
                d = r
                for k in path[:-1]:
                    d = d[k]
                d[path[-1]] = f(d[path[-1]])
            return go
        tamper = [
            ('pub.ok', ok, lambda r: r.__setitem__('pub', {'ok': 0})),
            ('pub.size', ok, setp(['pub', 'size'], lambda v: v + 4)),
            ('pub.mn', ok, setp(['pub', 'mn'], lambda v: v + 'x')),
            ('pub.dis', ok, setp(['pub', 'dis'], lambda v: v + ' x')),
            ('win.ok', ok, lambda r: r.__setitem__('win', {'ok': 0, 'err': 'x'})),
            ('win.size', ok, setp(['win', 'size'], lambda v: v + 4)),
            ('int.cls', ok, setp(['int', 'cls'], lambda v: v + 1)),
            ('int.pubcls', ok, setp(['int', 'pubcls'], lambda v: v + 1)),
            ('int.enc', ok, setp(['int', 'enc'], lambda v: v + 1)),
            ('int.op', ok, setp(['int', 'op'], lambda v: v + 1)),
            ('int.raw', ok, setp(['int', 'raw'], lambda v: v + ['0x00000000'])),
            ('int.dst', ok, setp(['int', 'dst'], lambda v: v + [v[0] if v else None])),
            ('int.src.type', ok, setp(['int', 'src', 0, 0], lambda v: v + 'X')),
            ('int.src.size', ok, setp(['int', 'src', 0, 1], lambda v: v + 1)),
            ('int.src.value', ok, setp(['int', 'src', 0, 2], lambda v: v + 1)),
            ('int.src.fieldless', ok, setp(['int', 'src', 0, 3], lambda v: 1 - v)),
            ('int.src.literal', ok, setp(['int', 'src', 0, 4], lambda v: '0x1')),
            ('int.src.name', ok, setp(['int', 'src', 0, 5], lambda v: v + 'x')),
            ('int.src.role', ok, setp(['int', 'src', 0, 6], lambda v: 'Src2' if v != 'Src2' else 'None')),
            ('int.dst.role', ok, setp(['int', 'dst', 0, 6], lambda v: 'Src1' if v != 'Src1' else 'Dst')),
            ('int.src.lane_format', ok, setp(['int', 'src', 0, 7], lambda v: 'BF16' if v != 'BF16' else 'F16')),
            ('int.src.byte_mask', ok, setp(['int', 'src', 0, 8], lambda v: v ^ 1)),
            ('int.dst.byte_mask', ok, setp(['int', 'dst', 0, 8], lambda v: v ^ 4)),
            ('int.dst.preserve', ok, setp(['int', 'dst', 0, 9], lambda v: 1 - v)),
            ('int.src.caps', ok, setp(['int', 'src', 0, 10], lambda v: v ^ 8)),
            ('int.src.decoded_vgpr', ok, setp(['int', 'src', 0, 11], lambda v: [0, 1] if v is None else None)),
            ('int.dst.decoded_vgpr width', ok, setp(['int', 'dst', 0, 11], lambda v: [0, 2] if v is None else [v[0], v[1] + 1])),
            ('int.mods.value', okm, setp(['int', 'mods', 'sdwa_src0_sel_'], lambda v: v + 1)),
            ('int.mods.dpp', okm, setp(['int', 'mods', 'dpp_row_mask_'], lambda v: v ^ 1)),
            ('int.mods.operand', okm, setp(['int', 'mods', 'sdwa_src0_operand_'], lambda v: v + 1)),
            ('int.mods.dpp_modifiers', okm, setp(['int', 'mods', 'dpp_modifiers_'], lambda v: [v[0] ^ 1, v[1]])),
            ('int.mods.member', okm, setp(['int', 'mods'], lambda v: dict(v, sdwa_extra_=0))),
            ('int.mods.dropped', okm, setp(['int', 'mods'], lambda v: None)),
            ('int.mods.added', okn, setp(['int', 'mods'], lambda v: {})),
            ('int.alias', ok, setp(['int', 'alias', 0], lambda v: v + 1)),
            ('int.fields.struct', ok, setp(['int', 'fields', 'struct'], lambda v: v + 'x')),
            ('int.fields.value', ok, setp(['int', 'fields', 'f', 'op'], lambda v: v + 1)),
            ('int.fields.extra', ok, setp(['int', 'fields', 'f'], lambda v: dict(v, extra=0))),
            ('pub.ok (reject)', bad, lambda r: r.__setitem__('pub', {'ok': 1, 'size': 4, 'mn': 'x', 'dis': 'x'})),
            ('win.err', bad, setp(['win', 'err'], lambda v: v + 'x')),
            ('int.err', bad, setp(['int', 'err'], lambda v: v + 'x')),
            ('input words', ok, lambda r: r.update(words=['0x%08x' % (int(r['words'][0], 16) ^ (1 << 31))] + r['words'][1:])),
        ]
        path = os.path.join(tmp, 'one.jsonl')
        for name, base, f in tamper:
            r = json.loads(json.dumps(base))
            f(r)
            with open(path, 'w') as fh:
                fh.write(json.dumps(r) + '\n')
            cases += 1
            if replay(exe, [path])[0] == 0:
                failures.append(f'replay accepted a tampered {name}')
        with open(path, 'w') as fh:
            fh.write(json.dumps(ok) + '\n' + json.dumps(bad) + '\n')
        if replay(exe, [path])[0] != 0:
            failures.append('replay rejects the untampered records')
        with open(path, 'w') as fh:
            fh.write('')
        cases += 1
        if replay(exe, [path])[0] == 0:
            failures.append('replay accepted an empty input')
    for f in failures:
        print(f'selftest: {f}')
    print(f"selftest: {'every tampering detected' if not failures else 'FAILED'} ({cases} cases)")
    return 1 if failures else 0


def main(argv):
    cmd = argv[1] if len(argv) > 1 else ''
    if cmd == 'split' and len(argv) == 4:
        split(argv[2], argv[3])
        return 0
    if cmd == 'manifest' and len(argv) >= 6:
        manifest(argv[2], argv[3], argv[4], argv[5], argv[6:])
        return 0
    if cmd == 'check' and len(argv) == 5:
        errs = check(argv[2], argv[3], argv[4])
        if not errs:
            with open(os.path.join(argv[2], 'manifest.json')) as f:
                m = json.load(f)
            print(f"manifest: ok, {m['records']} records, identity {m['identity']}")
        return 1 if errs else 0
    if cmd == 'compare' and len(argv) == 4:
        return compare(argv[2], argv[3])
    if cmd == 'selftest' and len(argv) == 6:
        return selftest(argv[2], argv[3], argv[4], argv[5])
    print(__doc__)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
