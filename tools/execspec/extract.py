#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Extract ExecSpec records from rocjitsu's generated executors (plan section 2.6).

For every class of the per-ISA callback table in `G/<arch>/execution_backend_exec.cpp` (class id
= 0-based index in that table, the key of p0-inventory's forms.jsonl; when that file exists, the
extractor checks that ids, class names and body line ranges agree with it) and every body it
defines (`execute_impl`, `execute_modifier_impl`), this writes one record to
`inventory/isa/<arch>/execspec.jsonl`:

  arch, id, class, body ("impl" | "modifier"), upstream (rocm-systems-relative path:first-last),
  noinline, shape, guards, helpers, entries, operands, roundtrip ("exact" | "hand"),
  hand (reasons, when hand), parts (shapes.py)

The bodies are found with clang's JSON AST (clang_ast.py); their statements are parsed into the
part vocabulary of shapes.py; the parts are rendered back to C++ (render_cpp.py) and compared
with the definition's tokens. A record is `exact` only when the comparison matches and no part
is outside the vocabulary.

Usage: extract.py [--arch cdna4] [--out ROOT] [--jobs N] [--ast-cache DIR] [--no-report]
Environment: RJ (rocjitsu of the pinned rocm-systems), RJB (its full build with
compile_commands.json).
"""
import argparse
import concurrent.futures
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import clang_ast  # noqa: E402
import classify  # noqa: E402
import render_cpp  # noqa: E402
import shapes  # noqa: E402
from cxx import spellings, tokenize  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(HERE))
GEN_REL = 'lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated'
RJ_PREFIX = 'emulation/rocjitsu/'


def env_paths():
    rj = os.environ.get('RJ') or os.path.expanduser(
        '~/rj-arith-upstream/rocm-systems/emulation/rocjitsu')
    rjb = os.environ.get('RJB') or os.path.expanduser(
        '~/rj-arith-upstream/build-rocjitsu-e74d2436')
    return rj, rjb


def dispatch_table(path):
    """Class names in callback-table order (index = class id)."""
    with open(path) as f:
        text = f.read()
    start = text.index('kInstructionCallbacks{{')
    end = text.index('}};', start)
    toks = spellings(tokenize(text[start:end]))
    out = []
    for i, s in enumerate(toks):
        if s == 'execute_with_backend' and toks[i + 1] == '<':
            out.append(toks[i + 2])
    return out


_EXEC_FILE = re.compile(r'\w+_exec(?:_\w+)?\.cpp')


def exec_files(gdir):
    """The generated executor sources: `<enc>_exec.cpp`, or `<enc>_exec_<part>.cpp` where an
    encoding's bodies are split (cdna5 vop3_exec_alu.cpp, ...)."""
    return sorted(os.path.join(gdir, f) for f in os.listdir(gdir)
                  if _EXEC_FILE.fullmatch(f) and f != 'execution_backend_exec.cpp')


def line_index(text):
    starts = [0]
    for i, c in enumerate(text):
        if c == '\n':
            starts.append(i + 1)
    return starts


def line_of(starts, off):
    import bisect
    return bisect.bisect_right(starts, off)


def body_record(arch, rel, text, starts, b, class_id):
    decl_line = line_of(starts, b['decl_begin'])
    def_start = starts[decl_line - 1]
    def_end = b['body_end'] + 1
    toks = tokenize(text[def_start:def_end], base=def_start)
    rec = {'arch': arch, 'id': class_id, 'class': b['class'], 'body': b['body'],
           'upstream': f'{rel}:{decl_line}-{line_of(starts, b["body_end"])}'}
    reasons = []
    noinline = bool(toks) and toks[0].s == 'RJ_NOINLINE'
    rec['noinline'] = noinline
    sig = (['RJ_NOINLINE'] if noinline else []) + \
        shapes.SIGNATURE[b['body']].format(cls=b['class']).split()
    if spellings(toks[:len(sig)]) != sig or toks[-1].s != '}':
        reasons.append('signature differs from the generated form')
        body_toks = []
    else:
        body_toks = toks[len(sig):-1]
    operands = sorted(m for m, t in b['members'].items() if t.split()[-1] == 'Operand')
    ctx = shapes.Ctx(operands, lambda off: line_of(starts, off))
    parts = shapes.parse_stmts(body_toks, ctx) if body_toks else []
    rec['parts'] = parts
    reasons += split_check(toks, b)
    reasons += classify.vocabulary_reasons(parts, operands)
    summary = classify.summarize(parts, operands)
    ast_entries = set(b['entries'])
    if set(summary['entries']) != ast_entries:
        reasons.append('rj_arith references differ from clang: parts '
                       f'{sorted(set(summary["entries"]) - ast_entries)} clang '
                       f'{sorted(ast_entries - set(summary["entries"]))}')
    rendered = shapes.render_record(rec)
    diff = render_cpp.first_difference(rendered, spellings(toks))
    if diff is not None:
        reasons.append(f'render differs at token {diff}')
    out = {k: rec[k] for k in ('arch', 'id', 'class', 'body', 'upstream', 'noinline')}
    out['shape'] = classify.shape(parts, summary, b['body']) if not reasons else 'hand'
    out.update(summary)
    out['roundtrip'] = 'hand' if reasons else 'exact'
    if reasons:
        out['hand'] = reasons
    out['parts'] = parts
    return out


def split_check(toks, b):
    """Statement boundaries of every compound statement agree with clang's."""
    by_off = {t.off: i for i, t in enumerate(toks)}
    from cxx import match_close
    for cb, children in sorted(b['compounds'].items()):
        i = by_off.get(cb)
        if i is None or toks[i].s != '{':
            return [f'clang compound statement at offset {cb} not found']
        j = match_close(toks, i)
        try:
            mine = [st[0].off for st in shapes.split_stmts(toks[i + 1:j])]
        except Exception as e:  # noqa: BLE001
            return [f'statement split failed: {e}']
        if mine != children:
            return [f'statement split disagrees with clang in the block at offset {cb}']
    return []


def extract_file(arch, rj, rjb, src, ids, cache_dir):
    base = clang_ast.clang_command(os.path.join(rjb, 'compile_commands.json'), src)
    bl = clang_ast.bodies(base, src, cache_dir)
    with open(src, encoding='utf-8') as f:
        text = f.read()
    raw = clang_ast.raw_token_spellings(base)
    mine = spellings(tokenize(text))
    if raw != mine:
        i = render_cpp.first_difference(raw, mine)
        raise RuntimeError(f'{src}: tokenizer disagrees with clang -dump-raw-tokens at token {i}: '
                           f'clang {raw[i:i + 3]} cxx.py {mine[i:i + 3]}')
    starts = line_index(text)
    rel = RJ_PREFIX + os.path.relpath(src, rj)
    recs = []
    for b in bl:
        if b['class'] not in ids:
            raise KeyError(f'{b["class"]} ({src}) is not in the callback table')
        recs.append(body_record(arch, rel, text, starts, b, ids[b['class']]))
    return recs, base


def run(arch, rj, rjb, jobs, cache_dir):
    gdir = os.path.join(rj, GEN_REL, arch)
    table = dispatch_table(os.path.join(gdir, 'execution_backend_exec.cpp'))
    ids = {c: i for i, c in enumerate(table)}
    if len(ids) != len(table):
        raise ValueError('duplicate class in the callback table')
    files = exec_files(gdir)
    recs = []
    commands = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = {ex.submit(extract_file, arch, rj, rjb, f,
                          ids, os.path.join(cache_dir, arch) if cache_dir else None): f
                for f in files}
        for fut in concurrent.futures.as_completed(futs):
            r, base = fut.result()
            recs += r
            commands[os.path.basename(futs[fut])] = base
    order = {'impl': 0, 'modifier': 1}
    recs.sort(key=lambda r: (r['id'], order[r['body']]))
    impl_ids = {r['id'] for r in recs if r['body'] == 'impl'}
    missing = [table[i] for i in range(len(table)) if i not in impl_ids]
    return table, recs, commands, missing


def check_forms(arch, root, recs):
    """Compare the records with p0-inventory's forms.jsonl (when present): the same class id,
    class name and upstream line range for every body, and no body missing. Returns the
    problems, or None without forms.jsonl."""
    path = os.path.join(root, 'inventory', 'isa', arch, 'forms.jsonl')
    if not os.path.exists(path):
        return None
    forms = {}
    with open(path) as f:
        for line in f:
            d = json.loads(line)
            forms[d['id']] = d
    problems = []
    have = set()
    for r in recs:
        d = forms.get(r['id'])
        key = 'execute_impl' if r['body'] == 'impl' else 'execute_modifier_impl'
        if d is None or d['class'] != r['class'] or d[key] != r['upstream']:
            problems.append(f'{r["id"]} {r["class"]} {r["body"]}: forms.jsonl has '
                            f'{d and d["class"]} {d and d[key]}')
        have.add((r['id'], r['body']))
    for i, d in sorted(forms.items()):
        for body, key in (('impl', 'execute_impl'), ('modifier', 'execute_modifier_impl')):
            if d[key] and (i, body) not in have:
                problems.append(f'{i} {d["class"]} {body}: in forms.jsonl, no record')
    return problems


def write_jsonl(path, recs):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        for r in recs:
            f.write(json.dumps(r, sort_keys=False, separators=(',', ':')) + '\n')


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--arch', default='cdna4')
    ap.add_argument('--out', default=ROOT, help='repository root to write into')
    ap.add_argument('--jobs', type=int, default=8)
    ap.add_argument('--ast-cache', default=None)
    ap.add_argument('--no-report', action='store_true')
    a = ap.parse_args(argv)
    rj, rjb = env_paths()
    table, recs, commands, missing = run(a.arch, rj, rjb, a.jobs, a.ast_cache)
    if missing:
        print(f'extract: {len(missing)} classes without execute_impl: {missing[:10]}',
              file=sys.stderr)
        return 1
    forms = check_forms(a.arch, ROOT, recs)
    if forms:
        print(f'extract: {len(forms)} records disagree with forms.jsonl: {forms[:5]}',
              file=sys.stderr)
        return 1
    out = os.path.join(a.out, 'inventory', 'isa', a.arch, 'execspec.jsonl')
    write_jsonl(out, recs)
    n_exact = sum(r['roundtrip'] == 'exact' for r in recs)
    print(f'extract: {a.arch}: {len(table)} classes, {len(recs)} bodies '
          f'({sum(r["body"] == "modifier" for r in recs)} modifier), {n_exact} exact, '
          f'{len(recs) - n_exact} hand -> {os.path.relpath(out, a.out)}')
    if not a.no_report:
        first = sorted(commands)[0]
        render_cpp.write_report(a.arch, recs, len(table), {first: commands[first]}, rj, a.out,
                                forms_checked=forms is not None)
    return 0


if __name__ == '__main__':
    sys.exit(main())
