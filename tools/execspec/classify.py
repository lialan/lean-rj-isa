# SPDX-License-Identifier: MIT
"""Vocabulary checks, record summaries and body shapes.

A body's *shape* names what it routes to (shapes.py has the part vocabulary):

  arith:<h1>+<h2>...   one or more `amdgpu::arith` helpers (in order of appearance), the rj-arith
                       entries they run passed as arguments (most VALU bodies)
  entry:scalar         direct `rj_arith_*` calls (SALU: status check, then commits)
  mem:<vector|scalar>:<address helper|inline>[:format]
                       memory descriptor bodies: acquire a Vector/ScalarMemState, fill fields,
                       compute addresses, `set_data`; `format` when a buffer format conversion is
                       prepared or captured
  shared:<fn>          one hand-written shared executor `amdgpu::<fn>(*this, wf)`
  noop                 no effect (`(void)wf;`)
  inline               in the vocabulary, but none of the above
  hand                 not round-trip exact (see the record's `hand` reasons)

Modifier bodies (execute_modifier_impl) get the prefix `dpp+sdwa/`, `dpp/` or `sdwa/` after the
staging they perform.
"""
from cxx import callees, is_ident, spellings, tokenize
import shapes


def _callees_of(text):
    try:
        return [c for c, _ in callees(tokenize(text))]
    except ValueError:
        return ['<unparsable>']


def locals_of(parts):
    out = set()
    for p in shapes.walk(parts):
        if p['k'] == 'decl':
            out.add(p['name'])
            out.update(m['name'] for m in p.get('more', ()))
        elif p['k'] == 'modifiers' and 'decl' in p:
            out.add('modifiers')
        elif p['k'] == 'guard' and p['g'] == 'semantics_decl':
            out.add('semantics')
        elif p['k'] == 'for':
            t = spellings(tokenize(p['init']))
            if len(t) >= 2 and is_ident(t[1]):
                out.add(t[1])
        for v in shapes.values_of(p):
            if isinstance(v, dict) and v.get('t') == 'lambda' and v.get('params'):
                for prm in v['params'].split(','):
                    w = spellings(tokenize(prm))
                    if w and is_ident(w[-1]):
                        out.add(w[-1])
    return out


def all_callees(parts):
    out = []
    for p in shapes.walk(parts):
        for t in shapes.texts(p):
            out += _callees_of(t)
    return out


def vocabulary_reasons(parts, operands=()):
    """Why a body's parts are outside the vocabulary (empty when they are not)."""
    reasons = []
    local = locals_of(parts)
    for p in shapes.walk(parts):
        if p['k'] == 'raw':
            reasons.append(f'line {p["line"]}: {p["why"]}: {p["text"]}')
            continue
        for t in shapes.texts(p):
            for c in _callees_of(t):
                if not shapes.callee_ok(c, local, operands):
                    reasons.append(f'callee outside the vocabulary: {c}')
        if p['k'] == 'decl' and 'ctor' in p and p['type'] not in shapes.CTOR_TYPES:
            reasons.append(f'constructed type outside the vocabulary: {p["type"]}')
        if p['k'] == 'assign':
            root = spellings(tokenize(p['lhs']))[0]
            if root not in local:
                reasons.append(f'assignment target outside the vocabulary: {p["lhs"]}')
    out = []
    for r in reasons:
        if r not in out:
            out.append(r)
    return out


def summarize(parts, operands):
    """Derived record fields: guards (top-level, in order), helpers (arith/shared callees),
    entries (rj_arith symbols referenced), operands (instruction operands referenced)."""
    guards = [p['g'] for p in parts if p['k'] == 'guard']
    helpers = []
    entries = []
    ops = []
    opset = set(operands)
    for p in shapes.walk(parts):
        for t in shapes.texts(p):
            try:
                toks = tokenize(t)
            except ValueError:
                continue
            for c, _ in callees(toks):
                if shapes.callee_role(c) in ('arith_helper', 'shared') and c not in helpers:
                    helpers.append(c)
            for s in spellings(toks):
                if s.startswith('rj_arith_') and s not in entries:
                    entries.append(s)
                if s in opset and s not in ops:
                    ops.append(s)
    return {'guards': guards, 'helpers': helpers, 'entries': entries, 'operands': ops}


def _short(path):
    return path.split('::')[-1]


def shape(parts, summary, body):
    cs = all_callees(parts)
    staging = []
    if 'amdgpu::dpp::make_dpp_plan' in cs:
        staging.append('dpp')
    if 'amdgpu::sdwa::stage_source' in cs:
        staging.append('sdwa')
    prefix = ('+'.join(staging) or 'none') + '/' if body == 'modifier' else ''
    mem = None
    for p in shapes.walk(parts):
        if p['k'] == 'decl' and 'MemState' in p['type']:
            mem = 'scalar' if 'ScalarMemState' in p['type'] else 'vector'
            break
    if mem:
        addr = [c for c in cs if c.endswith('calculate_addresses') or
                c == 'smem_calculate_address']
        s = f'mem:{mem}:{addr[0] if addr else "inline"}'
        if any(c in ('amdgpu::prepare_buffer_format', 'amdgpu::capture_buffer_format_store')
               for c in cs):
            s += ':format'
        return prefix + s
    arith = [h for h in summary['helpers'] if shapes.callee_role(h) == 'arith_helper']
    if arith:
        return prefix + 'arith:' + '+'.join(_short(h) for h in arith)
    if any(c.startswith('rj_arith_') for c in cs):
        return prefix + 'entry:scalar'
    shared = [h for h in summary['helpers'] if shapes.callee_role(h) == 'shared']
    if shared:
        return prefix + 'shared:' + '+'.join(_short(h) for h in shared)
    effects = [c for c in cs if shapes.callee_role(c) in ('commit', 'mem', 'dpp_sdwa')]
    if not effects and all(p['k'] == 'expr' for p in parts):
        return prefix + 'noop'
    return prefix + 'inline'


# Why a hand body is hand, by the first matching marker in its reasons.
HAND_CATEGORIES = (
    ('wf.pc', 'program counter update (branch, jump, call, fork/join)'),
    ('wf.end', 'wave end'),
    ('set_wait_target', 'wait-counter target (s_waitcnt)'),
    ('set_sleep_cycles', 'sleep'),
    ('hwreg', 'hardware register access (s_getreg/s_setreg)'),
    ('l1_scalar', 'cache maintenance'),
    ('l1_vector', 'cache maintenance'),
)


def hand_category(reasons):
    text = ' '.join(reasons)
    for marker, cat in HAND_CATEGORIES:
        if marker in text:
            return cat
    return 'other'
