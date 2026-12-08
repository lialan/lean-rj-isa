# SPDX-License-Identifier: MIT
"""Small lexical helpers for the generated and hand-written rocjitsu C++ sources.

This is not a C++ parser. It works on clang-formatted sources: comments and the contents of string
and character literals are blanked (offsets and newlines are kept), brackets are matched on the
blanked text, and function definitions are found where a `{` at namespace or class scope follows a
parenthesised parameter list. Everything built on it is cross-checked by the callers.
"""
import re

KEYWORDS = frozenset('''
    if for while switch return sizeof alignof decltype static_assert catch throw new delete
    case do else typeid noexcept requires co_return co_await co_yield static_cast
    reinterpret_cast const_cast dynamic_cast operator
'''.split())

IDENT_CALL = re.compile(
    r'(?<![\w.>:])((?:::)?(?:\w+::)*)([A-Za-z_]\w*)\s*(?:<[^;{}()]*?>)?\s*\(')
RJ_ARITH_ID = re.compile(r'\brj_arith_[a-z0-9_]+\b')
ERROR_KIND = re.compile(r'InstructionExecutionError::(\w+)')


def blank(text):
    """Return text with comments and literal contents replaced by spaces (same length)."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == '/' and i + 1 < n and text[i + 1] == '/':
            j = text.find('\n', i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = ' '
            i = j
        elif c == '/' and i + 1 < n and text[i + 1] == '*':
            j = text.find('*/', i + 2)
            j = n if j < 0 else j + 2
            for k in range(i, j):
                if out[k] != '\n':
                    out[k] = ' '
            i = j
        elif c == '\'' and _digit_separator(text, i):
            i += 1
        elif c in '"\'':
            j = i + 1
            while j < n and text[j] != c:
                j += 2 if text[j] == '\\' else 1
            for k in range(i + 1, min(j, n)):
                if out[k] != '\n':
                    out[k] = ' '
            i = j + 1
        else:
            i += 1
    return ''.join(out)


def _digit_separator(text, i):
    """True when the quote at text[i] separates digits of a number literal (0xFFFF'FFFF)."""
    if i == 0 or i + 1 >= len(text) or not text[i - 1].isalnum() or not text[i + 1].isalnum():
        return False
    j = i - 1
    while j > 0 and (text[j - 1].isalnum() or text[j - 1] in "'."):
        j -= 1
    return text[j].isdigit()


def match(text, i):
    """Index of the bracket closing the one at text[i] (on blanked text)."""
    open_c = text[i]
    close_c = {'{': '}', '(': ')', '[': ']'}[open_c]
    depth = 0
    for j in range(i, len(text)):
        c = text[j]
        if c == open_c:
            depth += 1
        elif c == close_c:
            depth -= 1
            if depth == 0:
                return j
    raise ValueError(f'unbalanced {open_c} at offset {i}')


class Source:
    """One source file: raw text, blanked text and a line index."""

    def __init__(self, path, rel):
        self.path = path
        self.rel = rel
        with open(path) as f:
            self.text = f.read()
        self.blank = blank(self.text)
        self._nl = [m.start() for m in re.finditer('\n', self.text)]

    def line(self, offset):
        lo, hi = 0, len(self._nl)
        while lo < hi:
            mid = (lo + hi) // 2
            if self._nl[mid] < offset:
                lo = mid + 1
            else:
                hi = mid
        return lo + 1

    def functions(self):
        """Yield (name, qualified_header, start, open, close) for every function definition.

        Scopes are tracked through the braces: a `{` whose header (the text since the previous
        `;`, `{` or `}` at the same depth) ends with a parameter list, optionally followed by
        qualifiers or a constructor initializer list, opens a function body when the enclosing
        scopes are all namespaces, classes or `extern` blocks.
        """
        b = self.blank
        stack = []  # 'scope' or 'body' per open brace
        stmt = 0
        paren = 0  # brace initialisers inside a parameter list do not end the statement
        i, n = 0, len(b)
        while i < n:
            c = b[i]
            if c == '(':
                paren += 1
            elif c == ')':
                paren -= 1
            elif c == '{' and paren > 0:
                i = match(b, i) + 1
                continue
            elif c == ';':
                stmt = i + 1
            elif c == '{':
                header = b[stmt:i]
                at_scope = all(k == 'scope' for k in stack)
                fn = _function_header(header) if at_scope else None
                if fn is not None:
                    close = match(b, i)
                    yield fn[0], header.strip(), stmt + (len(header) - len(header.lstrip())), i, close
                    i = close + 1
                    stmt = i
                    continue
                stack.append('scope' if at_scope and _is_scope(header) else 'body')
                stmt = i + 1
            elif c == '}':
                if stack:
                    stack.pop()
                stmt = i + 1
            i += 1


_SCOPE = re.compile(r'^(?:namespace\b[\w:\s]*|(?:class|struct|union)\b[^()]*|enum\b[^()]*|'
                    r'extern\s*"\s*"\s*)$', re.S)
_QUALIFIERS = re.compile(r'^(?:\s*(?:const|noexcept|override|final|volatile|&&|&|'
                         r'->\s*[\w:<>,\s*&]+))*\s*$')


def _strip_templates(h):
    """Drop preprocessor lines, access specifiers, leading `template <...>` clauses and
    attributes from a statement header."""
    h = '\n'.join(line for line in h.split('\n') if not line.lstrip().startswith('#')).strip()
    while True:
        h = re.sub(r'^(?:\[\[[^\]]*\]\]|(?:public|private|protected)\s*:(?!:))\s*', '', h)
        m = re.match(r'template\s*<', h)
        if not m:
            return h
        depth, j = 0, m.end() - 1
        while j < len(h):
            if h[j] == '<':
                depth += 1
            elif h[j] == '>':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        h = h[j + 1:].strip()


def _top_level(h):
    """h with the contents of every balanced parenthesis group removed."""
    out, depth = [], 0
    for c in h:
        if c == '(':
            if depth == 0:
                out.append('(')
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                out.append(')')
        elif depth == 0:
            out.append(c)
    return ''.join(out)


def _is_scope(header):
    return bool(_SCOPE.match(_strip_templates(header)))


def _function_header(header):
    """(qualified name,) when the statement header is a function definition head, else None."""
    h = _strip_templates(header)
    if '(' not in h or h.startswith('#'):
        return None
    top = _top_level(h)
    if re.search(r'(?<![=!<>])=(?!=)', top) and 'operator' not in top:
        return None
    m = re.search(r'\)\s*(?:noexcept\s*)?:(?!:)', top)
    if m:
        top = top[:m.start() + 1]  # constructor initializer list
    else:
        q = re.search(r'\)([^()]*)$', top)
        if not q or not _QUALIFIERS.match(q.group(1)):
            return None
        top = top[:q.start() + 1]
    m = re.search(r'((?:~?\w+::)*~?[A-Za-z_]\w*)\s*\(\)$', top)
    if not m:
        return None
    qual = m.group(1)
    name = qual.split('::')[-1]
    if name in KEYWORDS or 'operator' in top[:m.start()].split()[-1:]:
        return None
    before = top[:m.start()].rstrip()
    if before and not re.search(r'[\w>*&:]$', before):
        return None
    if not before and '::' not in qual:
        return None  # a bare call statement, not a definition
    return (qual,)


_EXPR_WORDS = frozenset('return else case co_return throw new delete not and or'.split())


def calls(blank_body):
    """Sorted unique (qualifier, name) pairs of non-member calls in a blanked body.

    `Type name(args)` declarations and functional casts to `*_t` types are not calls.
    """
    out = set()
    for m in IDENT_CALL.finditer(blank_body):
        qual, name = m.group(1), m.group(2)
        if name in KEYWORDS or name.endswith('_t'):
            continue
        k = m.start() - 1
        while k >= 0 and blank_body[k] in ' \t\n':
            k -= 1
        if not qual and k >= 0 and (blank_body[k].isalnum() or blank_body[k] in '_>'):
            w = re.search(r'(\w+)$', blank_body[:k + 1])
            if not w or w.group(1) not in _EXPR_WORDS:
                continue  # a declaration: the preceding token is its type
        out.add((qual.lstrip(':'), name))
    return sorted(out)


def normalize(text):
    return ' '.join(text.split())
