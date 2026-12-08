# SPDX-License-Identifier: MIT
"""C++ tokens for the ExecSpec extractor and renderer.

`tokenize` splits C++ source into preprocessing tokens the way a C++ lexer does for the code
rocjitsu's amdisa generator emits (identifiers and keywords, pp-numbers, string and character
literals, punctuators by longest match); white space and comments are not tokens. A block
comment of the form `/*name=*/` right before a token is kept on that token as its argument name
(`Tok.name`); it never takes part in a comparison. extract.py compares the tokenizer with clang's
raw lexer (`-Xclang -dump-raw-tokens`) on every file it reads.

`pretty` joins tokens into readable text that tokenizes back to the same tokens (checked); that
is the form expressions take in execspec.jsonl.
"""
import re
from typing import NamedTuple

PUNCT = ('>>=', '<<=', '->*', '...', '::', '->', '++', '--', '<<', '>>', '<=', '>=', '==', '!=',
         '&&', '||', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '##', '.*',
         '{', '}', '[', ']', '(', ')', '<', '>', ';', ':', ',', '.', '?', '!', '~', '+', '-',
         '*', '/', '%', '&', '|', '^', '=', '#')

_TOKEN = re.compile(r'''
 (?P<ws>(?:\s|\\\n)+)
|(?P<lc>//[^\n]*)
|(?P<bc>/\*.*?\*/)
|(?P<str>(?:u8|u|U|L)?"(?:\\.|[^"\\\n])*")
|(?P<chr>(?:u8|u|U|L)?'(?:\\.|[^'\\\n])*')
|(?P<id>[A-Za-z_]\w*)
|(?P<num>\.?\d(?:[eEpP][+-]|'(?=\w)|[\w.])*)
|(?P<punct>''' + '|'.join(re.escape(p) for p in PUNCT) + r''')
''', re.S | re.X)

_ARGNAME = re.compile(r'/\*\s*(\w+)\s*=\s*\*/')


class Tok(NamedTuple):
    s: str        # token spelling
    off: int      # byte offset in the source the text came from
    name: str     # argument name from a preceding /*name=*/ comment, else ''


class TokenizeError(ValueError):
    pass


def tokenize(text, base=0):
    out = []
    pos = 0
    pending = ''
    n = len(text)
    while pos < n:
        m = _TOKEN.match(text, pos)
        if not m:
            raise TokenizeError(f'cannot tokenize {text[pos:pos + 20]!r} at offset {base + pos}')
        kind = m.lastgroup
        if kind == 'bc':
            am = _ARGNAME.fullmatch(m.group())
            pending = am.group(1) if am else ''
        elif kind == 'lc':
            pending = ''
        elif kind != 'ws':
            out.append(Tok(m.group(), base + pos, pending))
            pending = ''
        pos = m.end()
    return out


def sp(t):
    return t.s if isinstance(t, Tok) else t


def spellings(toks):
    return [sp(t) for t in toks]


def is_ident(s):
    return bool(s) and (s[0].isalpha() or s[0] == '_')


def is_number(s):
    return bool(s) and (s[0].isdigit() or (s[0] == '.' and len(s) > 1 and s[1].isdigit()))


# ---------------------------------------------------------------------------------------------
# Balanced scanning

OPEN = {'(': ')', '[': ']', '{': '}'}
CLOSE = {')', ']', '}'}


def match_close(toks, i):
    """Index of the bracket closing the one at toks[i]."""
    depth = 0
    for j in range(i, len(toks)):
        s = sp(toks[j])
        if s in OPEN:
            depth += 1
        elif s in CLOSE:
            depth -= 1
            if depth == 0:
                return j
    raise ValueError('unbalanced brackets')


def opens_template(toks, k):
    """Whether the `<` at toks[k] opens a template argument list: it follows a name and its
    matching `>` (no `;`, `&&`, `||`, `?` or unbalanced bracket in between) is followed by `(`,
    `::`, `{`, `,`, `>`, `)`, `&`, `*`, a name, or ends the sequence."""
    if k == 0 or not is_ident(sp(toks[k - 1])):
        return False
    depth = 0
    angle = 0
    for j in range(k, len(toks)):
        s = sp(toks[j])
        if s in OPEN:
            depth += 1
        elif s in CLOSE:
            depth -= 1
            if depth < 0:
                return False
        elif depth == 0 and s in (';', '&&', '||', '?', '='):
            return False
        elif depth == 0 and s == '<':
            angle += 1
        elif depth == 0 and s in ('>', '>>'):
            angle -= 1 if s == '>' else 2
            if angle <= 0:
                nxt = sp(toks[j + 1]) if j + 1 < len(toks) else ''
                return nxt in ('(', '::', '{', ',', '>', ')', '&', '*', ';', '') or is_ident(nxt)
    return False


def template_close(toks, k):
    """Index of the `>` (or `>>`) closing the template argument list opened at toks[k]."""
    angle = 0
    depth = 0
    for j in range(k, len(toks)):
        s = sp(toks[j])
        if s in OPEN:
            depth += 1
        elif s in CLOSE:
            depth -= 1
        elif depth == 0 and s == '<':
            angle += 1
        elif depth == 0 and s == '>':
            angle -= 1
            if angle == 0:
                return j
        elif depth == 0 and s == '>>':
            angle -= 2
            if angle <= 0:
                return j
    raise ValueError('unbalanced template argument list')


def split_top(toks, sep=','):
    """Split a token list at top-level separators (outside brackets and template <>)."""
    parts = []
    cur = []
    depth = 0
    angle = 0
    for k, t in enumerate(toks):
        s = sp(t)
        if s in OPEN:
            depth += 1
        elif s in CLOSE:
            depth -= 1
        elif depth == 0 and s == '<' and opens_template(toks, k):
            angle += 1
        elif depth == 0 and s == '>' and angle > 0:
            angle -= 1
        elif depth == 0 and s == '>>' and angle > 1:
            angle -= 2
        if s == sep and depth == 0 and angle == 0:
            parts.append(cur)
            cur = []
        else:
            cur.append(t)
    parts.append(cur)
    return parts


def template_brackets(toks):
    """Indices of `<` and `>` tokens that delimit template argument lists."""
    marks = set()
    for k in range(len(toks)):
        if sp(toks[k]) == '<' and opens_template(toks, k):
            marks.add(k)
            try:
                marks.add(template_close(toks, k))
            except ValueError:
                pass
    return marks


_NO_SPACE_BEFORE = {')', ']', ',', ';', '.', '->', '::'}
_NO_SPACE_AFTER = {'(', '[', '.', '->', '::', '!', '~'}
_PREFIX_CONTEXT = {'(', ',', '=', 'return', '?', ':', '[', '|', '&', '&&', '||', '+', '-', '*',
                   '<<', '>>', '|=', '&=', '+=', '==', '!=', '<', '>', '<=', '>=', '!', '~', '{'}


def pretty(tokens):
    """Readable text for a token sequence; tokenizes back to the same spellings (the function
    falls back to single spaces if its spacing would not)."""
    ss = spellings(tokens)
    tmpl = template_brackets(ss)
    out = []
    for i, s in enumerate(ss):
        if i:
            prev = ss[i - 1]
            space = True
            if s in _NO_SPACE_BEFORE or prev in _NO_SPACE_AFTER:
                space = False
            elif s == '(' and (is_ident(prev) or prev in ('>', ']', ')', '>>')):
                space = False
            elif s == '[' and (is_ident(prev) or prev in (')', ']')):
                space = False
            elif s in ('++', '--') and (is_ident(prev) or prev in (')', ']')):
                space = False
            elif prev in ('++', '--') and (i < 2 or ss[i - 2] in _PREFIX_CONTEXT):
                space = False
            elif prev in ('*', '&', '-', '+') and (i < 2 or ss[i - 2] in _PREFIX_CONTEXT):
                space = False  # unary operator
            elif (i - 1) in tmpl and prev == '<':
                space = False
            elif i in tmpl:
                space = False
            if space:
                out.append(' ')
        out.append(s)
    text = ''.join(out)
    if spellings(tokenize(text)) != ss:
        text = ' '.join(ss)
    return text


def callees(toks):
    """The calls in a token sequence, as (callee path, index of the callee's name token).

    A call is a name (optionally with template arguments) followed by `(`. The path is the
    postfix chain the name ends, with arguments and template arguments inside the chain elided:
    `wf.cu(...).arithmetic_flags`, `amdgpu::arith::execute_unary32`, `d->store_data.resize`,
    `amdgpu::RegisterAccess(...).read_vgpr`. Keywords are not callees."""
    out = []
    ss = spellings(toks)
    n = len(ss)
    for i, s in enumerate(ss):
        if not is_ident(s) or s in _KEYWORDS:
            continue
        j = i + 1
        if j < n and ss[j] == '<' and opens_template(ss, j):
            j = template_close(ss, j) + 1
        if j >= n or ss[j] != '(':
            continue
        out.append((_chain(ss, i), i))
    return out


_KEYWORDS = {'if', 'for', 'while', 'switch', 'return', 'sizeof', 'alignof', 'decltype',
             'static_assert', 'noexcept', 'catch', 'else', 'do'}


def _skip_back(ss, k, close, open_):
    depth = 0
    while k >= 0:
        if ss[k] == close:
            depth += 1
        elif ss[k] == open_:
            depth -= 1
            if depth == 0:
                return k
        k -= 1
    return k


def _chain(ss, i):
    parts = [ss[i]]
    k = i - 1
    while k >= 1 and ss[k] in ('::', '.', '->'):
        parts.append(ss[k])
        k -= 1
        if ss[k] == ')':
            k = _skip_back(ss, k, ')', '(') - 1
            parts.append('(...)')
            if k >= 0 and ss[k] == '>' :
                k = _skip_back(ss, k, '>', '<') - 1
                parts.append('<...>')
            if k >= 0 and is_ident(ss[k]):
                parts.append(ss[k])
                k -= 1
            else:
                break
        elif ss[k] == '>':
            k = _skip_back(ss, k, '>', '<') - 1
            parts.append('<...>')
            if k >= 0 and is_ident(ss[k]):
                parts.append(ss[k])
                k -= 1
            else:
                break
        elif is_ident(ss[k]):
            parts.append(ss[k])
            k -= 1
        else:
            break
    return ''.join(reversed(parts))
