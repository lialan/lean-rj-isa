# SPDX-License-Identifier: MIT
"""Find the generated bodies with clang's JSON AST.

For one `G/<arch>/*_exec.cpp`, `bodies(...)` runs clang twice with
`-fsyntax-only -Xclang -ast-dump=json -Xclang -ast-dump-filter=<F>` (F = `::execute_impl`, then
`::execute_modifier_impl`; the filter is a substring match on qualified names, so headers only
add their in-class declarations) and keeps the out-of-line definitions of the main file. For each
it returns the class (from the mangled name), the definition's and the body's offsets, the begin
offset of every statement of every compound statement in the body (for the statement split
cross-check), the rj_arith functions the body references (DeclRefExpr to a FunctionDecl), and the
members of `this` it references with their types (Operand-typed ones are the operands).

The compiler command comes from the pinned build's compile_commands.json (`clang_command`): the
g++-13 command with the driver, `-o <obj>`, `-c <src>` and `-Werror` removed, run with
/opt/rocm/llvm/bin/clang++ and `--gcc-install-dir` of gcc 13 so the same libstdc++ headers parse.
"""
import json
import os
import re
import shlex
import subprocess

CLANG = os.environ.get('EXECSPEC_CLANG', '/opt/rocm/llvm/bin/clang++')
GCC_INSTALL_DIR = os.environ.get('EXECSPEC_GCC_INSTALL_DIR', '/usr/lib/gcc/x86_64-linux-gnu/13')
FILTERS = ('::execute_impl', '::execute_modifier_impl')
KIND_OF = {'execute_impl': 'impl', 'execute_modifier_impl': 'modifier'}


def clang_command(compile_commands, src):
    """The clang argv (without the dump options) for one source file."""
    with open(compile_commands) as f:
        db = json.load(f)
    for e in db:
        if os.path.realpath(e['file']) == os.path.realpath(src):
            argv = shlex.split(e['command']) if 'command' in e else list(e['arguments'])
            break
    else:
        raise KeyError(f'{src} is not in {compile_commands}')
    out = [CLANG, f'--gcc-install-dir={GCC_INSTALL_DIR}']
    it = iter(argv[1:])
    for a in it:
        if a in ('-o', '-c'):
            next(it)
            continue
        if a == '-Werror' or a == src:
            continue
        out.append(a)
    out += ['-fsyntax-only', '-x', 'c++', src]
    return out


def dump_argv(base, flt):
    return base[:-3] + ['-Xclang', '-ast-dump=json', '-Xclang', f'-ast-dump-filter={flt}'] + base[-3:]


def raw_tokens_argv(base):
    return base[:-3] + ['-Xclang', '-dump-raw-tokens'] + base[-3:]


def _objects(text):
    dec = json.JSONDecoder()
    i = 0
    n = len(text)
    while i < n:
        while i < n and text[i] in ' \t\r\n':
            i += 1
        if i >= n:
            break
        if text[i] != '{':
            j = text.find('\n', i)
            i = n if j < 0 else j + 1
            continue
        o, i = dec.raw_decode(text, i)
        yield o


class _FileTracker:
    """The JSON dumper writes a location's file only when it differs from the previous one
    written; replay that in document order (skipping `includedFrom`)."""

    def __init__(self):
        self.cur = None

    def walk(self, node):
        if isinstance(node, dict):
            if 'file' in node:
                self.cur = node['file']
            for k, v in node.items():
                if k == 'includedFrom':
                    continue
                self.walk(v)
        elif isinstance(node, list):
            for v in node:
                self.walk(v)

    def loc_file(self, loc):
        """File of a location dict, given the current state (before walking it)."""
        if 'expansionLoc' in loc:
            loc = loc['expansionLoc']
        if 'spellingLoc' in loc and 'file' not in loc:
            pass
        return loc.get('file', self.cur)


def offset(loc):
    """Byte offset of a location in the main file (the expansion location for macros)."""
    if 'expansionLoc' in loc:
        loc = loc['expansionLoc']
    return loc.get('offset')


def _demangle_class(mangled):
    # _ZN8rocjitsu5cdna48VNopVop112execute_implERNS_6amdgpu9WavefrontE
    m = re.match(r'_ZN((?:\d+\w+?)+)E', mangled)
    names = []
    s = mangled[3:]
    while s and s[0].isdigit():
        k = 0
        while s[k].isdigit():
            k += 1
        ln = int(s[:k])
        names.append(s[k:k + ln])
        s = s[k + ln:]
    return names


def _collect(node, info):
    kind = node.get('kind')
    if kind in ('CXXDefaultArgExpr', 'CXXDefaultInitExpr'):
        return  # nodes of the callee's declaration, located in its header
    if node.get('isImplicit'):
        return  # implicit members of lambda closure types (empty bodies at the lambda)
    if kind == 'CompoundStmt':
        b = offset(node['range']['begin'])
        info['compounds'][b] = [offset(c['range']['begin']) for c in node.get('inner', [])
                                if 'range' in c]
    elif kind == 'DeclRefExpr':
        rd = node.get('referencedDecl', {})
        if rd.get('kind') == 'FunctionDecl' and rd.get('name', '').startswith('rj_arith_'):
            info['entries'].add(rd['name'])
    elif kind == 'MemberExpr':
        inner = node.get('inner', [])
        if inner and inner[0].get('kind') == 'CXXThisExpr' and inner[0].get('implicit'):
            qt = node.get('type', {}).get('qualType', '')
            info['members'][node['name']] = qt
    for c in node.get('inner', []):
        _collect(c, info)


def bodies(base_argv, src, cache_dir=None):
    """The definitions of execute_impl / execute_modifier_impl in src (see module doc)."""
    out = []
    for flt in FILTERS:
        text = None
        if cache_dir:
            cpath = os.path.join(cache_dir, os.path.basename(src) + flt.replace(':', '_') + '.json')
            if os.path.exists(cpath):
                with open(cpath) as f:
                    text = f.read()
        if text is None:
            p = subprocess.run(dump_argv(base_argv, flt), capture_output=True, text=True)
            if p.returncode != 0:
                raise RuntimeError(f'clang failed on {src} ({flt}):\n{p.stderr[-4000:]}')
            text = p.stdout
            if cache_dir:
                os.makedirs(cache_dir, exist_ok=True)
                with open(cpath, 'w') as f:
                    f.write(text)
        tracker = _FileTracker()
        for o in _objects(text):
            file_before = tracker.cur
            tracker.walk(o)
            if o.get('kind') != 'CXXMethodDecl' or o.get('name') not in KIND_OF:
                continue
            body = [c for c in o.get('inner', []) if c.get('kind') == 'CompoundStmt']
            if not body:
                continue
            loc_file = o['loc'].get('file', o['loc'].get('expansionLoc', {}).get('file',
                                                                                file_before))
            if os.path.realpath(loc_file) != os.path.realpath(src):
                continue
            names = _demangle_class(o['mangledName'])
            info = {'compounds': {}, 'entries': set(), 'members': {}}
            _collect(body[0], info)
            out.append({
                'class': names[-2],
                'namespace': names[:-2],
                'body': KIND_OF[o['name']],
                'decl_begin': offset(o['range']['begin']),
                'name_off': offset(o['loc']),
                'body_begin': offset(body[0]['range']['begin']),
                'body_end': offset(body[0]['range']['end']),
                'compounds': info['compounds'],
                'entries': sorted(info['entries']),
                'members': dict(sorted(info['members'].items())),
            })
    out.sort(key=lambda b: b['decl_begin'])
    return out


def raw_token_spellings(base_argv):
    """The spellings of clang's raw lexer tokens of the main file (`-dump-raw-tokens`, which
    prints `kind 'spelling'<TAB>flags<TAB>Loc=<...>` per token on stderr), without comments,
    white space and `eof`."""
    p = subprocess.run(raw_tokens_argv(base_argv), capture_output=True, text=True)
    out = []
    for line in p.stderr.split('\n'):
        m = re.match(r"^(\w+) '(.*)'\t", line)
        if not m:
            continue
        if m.group(1) == 'eof':
            break
        if m.group(1) != 'comment' and m.group(2).strip():
            out.append(m.group(2))
    if not out:
        raise RuntimeError(f'no raw tokens from clang: {p.stderr[-2000:]}')
    return out
