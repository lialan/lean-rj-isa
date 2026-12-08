# SPDX-License-Identifier: MIT
"""Index the hand-written glue headers and follow helper calls.

`index(dirs)` tokenizes every header in `dirs` (cxx.py) and records each function definition at
namespace or class scope: its name, file, line range and body tokens. A definition is a name
followed by a parenthesised parameter list, optional qualifiers (`const`, `noexcept`, a trailing
return type) and a `{` body, outside any other function body.

`closure(index, name)` follows, from every definition named `name`, every call of a name that has
a definition in the index (overloads and same-named functions of other namespaces are merged, so
the result over-approximates), and collects, with file:line:
  entries     `rj_arith_*` functions referenced: called, or passed as a function value (an
              identifier followed by `(`, `,`, `)`, `;`, `?` or `:`; type names are not entries)
  internal    calls into the arithmetic library's C++ namespace (`rocjitsu::arith::`)
  semantics   uses of `RJ_ARITH_SEMANTICS_*` (mode-dependent behaviour)
  wave        `wf_size() == 32` selections (wave32/wave64 entry choice)
  host_fp     host floating-point conversions (`float(`, `double(`, casts to float/double,
              `std::bit_cast<float|double>`) for review
"""
import os
import re

from cxx import is_ident, match_close, spellings, tokenize, sp

_KW = {'if', 'for', 'while', 'switch', 'return', 'sizeof', 'decltype', 'static_assert',
       'alignof', 'noexcept', 'catch', 'requires', 'operator'}


def _lines(text):
    starts = [0]
    for i, c in enumerate(text):
        if c == '\n':
            starts.append(i + 1)
    return starts


def _line(starts, off):
    import bisect
    return bisect.bisect_right(starts, off)


def index(dirs, rel_to):
    defs = {}
    for d in dirs:
        for f in sorted(os.listdir(d)):
            if not f.endswith('.h'):
                continue
            path = os.path.join(d, f)
            with open(path, encoding='utf-8') as fh:
                text = fh.read()
            text = re.sub(r'^[ \t]*#(?:[^\n]*\\\n)*[^\n]*', lambda m: re.sub(r'[^\n]', ' ', m.group()), text, flags=re.M)
            toks = tokenize(text)
            starts = _lines(text)
            rel = os.path.relpath(path, rel_to)
            _scan(toks, 0, len(toks), defs, rel, starts)
    return defs


def _scan(toks, i, end, defs, rel, starts):
    """Find function definitions in toks[i:end] (namespace/class scope)."""
    ss = toks
    while i < end:
        s = ss[i].s
        if s == '{':
            # namespace/class/struct/enum body or initializer: recurse into namespace/class
            j = match_close(ss, i)
            head = _head(ss, i)
            if head in ('namespace', 'class', 'struct', 'union'):
                _scan(ss, i + 1, j, defs, rel, starts)
            i = j + 1
            continue
        if is_ident(s) and s not in _KW and i + 1 < end and ss[i + 1].s == '(':
            try:
                c = match_close(ss, i + 1)
            except ValueError:
                i += 1
                continue
            k = c + 1
            while k < end and ss[k].s in ('const', 'noexcept', 'override', 'final', '&', '&&'):
                k += 1
            if k < end and ss[k].s == '->':
                while k < end and ss[k].s not in ('{', ';'):
                    k += 1
            if k < end and ss[k].s == ':' and _is_ctor_init(ss, k, end):
                while k < end and ss[k].s != '{':
                    if ss[k].s in ('(', '{') and ss[k].s == '(':
                        k = match_close(ss, k)
                    k += 1
            if k < end and ss[k].s == '{' and (i == 0 or ss[i - 1].s not in ('.', '->', '=')):
                e = match_close(ss, k)
                defs.setdefault(s, []).append({
                    'file': rel, 'first': _line(starts, ss[i].off),
                    'last': _line(starts, ss[e].off), 'body': ss[k + 1:e],
                    'starts': starts})
                i = e + 1
                continue
            i = c + 1
            continue
        i += 1


def _is_ctor_init(ss, k, end):
    return k + 1 < end and is_ident(ss[k + 1].s)


def _head(ss, i):
    """The keyword introducing the brace at ss[i], if any (namespace/class/struct/...)."""
    k = i - 1
    while k >= 0 and ss[k].s not in (';', '{', '}', ')'):
        if ss[k].s in ('namespace', 'class', 'struct', 'union', 'enum'):
            return ss[k].s
        k -= 1
    return None


_HOST_FP = re.compile(r'^(float|double)$')
_VALUE_NEXT = ('(', ',', ')', ';', '?', ':')


def closure(defs, name):
    seen = set()
    todo = [name]
    out = {'entries': {}, 'internal': {}, 'semantics': [], 'wave': [], 'host_fp': [],
           'functions': []}
    while todo:
        n = todo.pop()
        if n in seen or n not in defs:
            continue
        seen.add(n)
        for d in defs[n]:
            out['functions'].append(f'{n} {d["file"]}:{d["first"]}-{d["last"]}')
            body = d['body']
            ss = spellings(body)
            for k, s in enumerate(ss):
                at = f'{d["file"]}:{_line(d["starts"], body[k].off)}'
                if s.startswith('rj_arith_') and k + 1 < len(ss) and ss[k + 1] in _VALUE_NEXT:
                    out['entries'].setdefault(s, []).append(at)
                elif s == 'arith' and k >= 2 and ss[k - 1] == '::' and ss[k - 2] == 'rocjitsu' \
                        and k + 2 < len(ss) and ss[k + 1] == '::':
                    out['internal'].setdefault(ss[k + 2], []).append(at)
                elif s.startswith('RJ_ARITH_SEMANTICS_') and s != 'RJ_ARITH_SEMANTICS_MASK':
                    out['semantics'].append(f'{at} {s}')
                elif s == 'wf_size' and ss[k + 1:k + 5] == ['(', ')', '==', '32']:
                    out['wave'].append(at)
                elif _HOST_FP.match(s) and k + 1 < len(ss) and ss[k + 1] in ('(', '>'):
                    if ss[k + 1] == '(' or (k >= 2 and ss[k - 1] == '<' and
                                            ss[k - 2] in ('static_cast', 'bit_cast')):
                        out['host_fp'].append(at)
                if is_ident(s) and k + 1 < len(ss) and ss[k + 1] in ('(', '<') and s in defs \
                        and s not in seen:
                    todo.append(s)
    for k in ('functions', 'semantics', 'wave', 'host_fp'):
        out[k] = sorted(set(out[k]))
    out['entries'] = {k: sorted(set(v)) for k, v in sorted(out['entries'].items())}
    out['internal'] = {k: sorted(set(v)) for k, v in sorted(out['internal'].items())}
    return out
