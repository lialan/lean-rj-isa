#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Instruction-class inventory of rocjitsu's generated AMDGPU execution bodies.

For each ARCH (cdna4, cdna5) writes, from the pinned rocm-systems checkout and lean-rj-arith:

  inventory/isa/ARCH/forms.jsonl       one record per class id (callback-table index)
  inventory/isa/ARCH/arith_join.jsonl  one record per (class id, rj_arith symbol) reference
  reports/isa/ARCH_census.md           census by encoding and kind, plan reconciliation,
                                       modifier paths and the arithmetic join

Class id = 0-based index of the class's entry in kInstructionCallbacks of
G/ARCH/execution_backend_exec.cpp (G = emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/
amdgpu/generated). Each class is joined to: its declaration in the per-encoding header that
G/ARCH/insts.h includes (encoding, C++ base), its constructor (display mnemonic, amdgpu::Operation,
selected_exec_fn id), its decode-table rows (decode_tables.inc) or decoder sites, its
execute_impl / execute_modifier_impl bodies (G/ARCH/*_exec*.cpp) and the amdisa IR (mnemonic,
opcode, operands, semantic class). Every join is cross-checked; a disagreement that is not listed
in EXPECTED_* below fails the run.

Helper reachability: called helpers are resolved against the function definitions in the
hand-written shared headers (isa/arch/amdgpu/shared), the generated shared execute header, the
arch's hand-written directory and vm/amdgpu; rj_arith_* identifiers, rocjitsu::arith:: calls and
InstructionExecutionError kinds are closed transitively over those definitions (all overloads of a
name are merged, so helper sets are over-approximations, marked as candidates).

Usage: forms.py [--arch ARCH ...] [--out DIR] [--check]
  RJ (env)            emulation/rocjitsu of the pinned checkout
                      (default ~/rj-arith-upstream/rocm-systems/emulation/rocjitsu)
  AMDISA_PYTHON (env) python of the amdisa venv (default ~/venv-amdisa-gen/bin/python3)
  --out DIR           write under DIR instead of the repository root
  --check             regenerate into a temporary directory and diff against the committed files
"""
import argparse
import collections
import glob
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cxxscan  # noqa: E402
import census  # noqa: E402

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
ARCHES = ('cdna4', 'cdna5')
G_REL = 'emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated'
S_REL = 'emulation/rocjitsu/lib/rocjitsu/src/rocjitsu'
WAVE = {'cdna4': 64, 'cdna5': 32}

# Classes the generator emits from hand-written templates rather than from an MR-ISA instruction
# (amdisa/codegen/_generator.py): their mnemonic and operands come from the constructor.
GENERATOR_SPECIAL = {
    'cdna4': {
        'VMfmaScaleF3216x16x128F8f6f4Vop3px2': 'VOP3PX2 MFMA-scale pair (v_mfma_ld_scale_b32 prefix '
                                               '+ VOP3P_MFMA suffix), decoder.cpp special case',
        'VMfmaScaleF3232x32x64F8f6f4Vop3px2': 'VOP3PX2 MFMA-scale pair (v_mfma_ld_scale_b32 prefix '
                                              '+ VOP3P_MFMA suffix), decoder.cpp special case',
    },
    'cdna5': {
        'Vopd': 'VOPD/VOPD3 dual-issue pair; the component operations are decoded at run time',
        'VWmmaScaleF32Vop3px2': 'VOP3PX2 scaled-WMMA pair; mnemonic and operation chosen at run '
                                'time by cdna5_scaled_wmma_mnemonic',
    },
}
# IR encoding names that do not map to their header family by dropping ENC_.
IR_ENCODING_FAMILY = {'VOP3_SDST_ENC': 'VOP3', 'VOP3P_MFMA': 'VOP3P'}
# Constructor display names are the mnemonic plus one of these suffixes.
DISPLAY_SUFFIXES = ('', '_e32', '_e64', '_sdwa', '_dpp')

SEMANTICS = {
    'RJ_ARITH_SEMANTICS_LOOSE': 0,
    'RJ_ARITH_SEMANTICS_BIT_EXACT_BEST_EFFORT': 1,
    'RJ_ARITH_SEMANTICS_BIT_EXACT_STRICT': 2,
    'RJ_ARITH_SEMANTICS_BIT_EXACT_STRICT_WITH_FP_STATUS': 3,
    'RJ_ARITH_SEMANTICS_COMPATIBILITY': 7,
}
MODIFIER_SOURCES = {'amdgpu::SRC_DPP': 'dpp', 'amdgpu::SRC_SDWA': 'sdwa',
                    'amdgpu::dpp::is_src_dpp8': 'dpp8'}


class InventoryError(Exception):
    pass


def fail(msg):
    raise InventoryError(msg)


def rel(root, path):
    return os.path.relpath(path, root)


# --------------------------------------------------------------------------------------------
# Generated C++ tables


def read_table(root, arch):
    gdir = os.path.join(root, G_REL, arch)
    src = cxxscan.Source(os.path.join(gdir, 'execution_backend_exec.cpp'), f'{G_REL}/{arch}/'
                         'execution_backend_exec.cpp')
    start = src.text.index('kInstructionCallbacks{{')
    end = src.text.index('}};', start)
    table = []
    for m in re.finditer(r'&execute_with_backend<(\w+)>', src.text[start:end]):
        table.append((m.group(1), f'{src.rel}:{src.line(start + m.start())}'))
    with open(os.path.join(gdir, 'execution_backend.h')) as f:
        h = f.read()
    m = re.search(r'enum class InstructionExecutionId : size_t \{(.*?)\n\s*Count,', h, re.S)
    enum = re.findall(r'(\w+),', m.group(1))
    if enum != [c for c, _ in table]:
        fail(f'{arch}: kInstructionCallbacks and InstructionExecutionId disagree')
    if len(set(enum)) != len(enum):
        fail(f'{arch}: duplicate callback-table class')
    return table


def read_headers(root, arch):
    """class -> (encoding family, base class, path:line) from the headers insts.h includes."""
    gdir = os.path.join(root, G_REL, arch)
    with open(os.path.join(gdir, 'insts.h')) as f:
        stems = re.findall(rf'#include "rocjitsu/isa/arch/amdgpu/generated/{arch}/(\w+)\.h"', f.read())
    out = {}
    for stem in stems:
        src = cxxscan.Source(os.path.join(gdir, stem + '.h'), f'{G_REL}/{arch}/{stem}.h')
        for m in re.finditer(r'^class (\w+) : public ([\w:<>]+) \{', src.text, re.M):
            if m.group(1) in out:
                fail(f'{arch}: class {m.group(1)} declared twice')
            out[m.group(1)] = (stem.upper(), m.group(2), f'{src.rel}:{src.line(m.start())}')
    return out


def _call_args(text, open_idx):
    """Raw text of the argument list whose '(' is at open_idx (text is blanked)."""
    return open_idx, cxxscan.match(text, open_idx)


def read_constructors(root, arch, classes):
    """class -> constructor facts, from the non-exec .cpp files of the arch."""
    gdir = os.path.join(root, G_REL, arch)
    out = {}
    for path in sorted(glob.glob(os.path.join(gdir, '*.cpp'))):
        name = os.path.basename(path)
        if '_exec' in name:
            continue
        src = cxxscan.Source(path, f'{G_REL}/{arch}/{name}')
        for qual, header, start, o, c in src.functions():
            parts = qual.split('::')
            if len(parts) != 2 or parts[0] != parts[1] or parts[0] not in classes:
                continue
            cls = parts[0]
            if cls in out:
                fail(f'{arch}: two constructors for {cls}')
            head_raw, head_blank = src.text[start:o], src.blank[start:o]
            m = re.search(r'\)\s*:\s*([\w:<>]+)\s*\(', head_blank)
            if not m:
                fail(f'{arch}: {cls} constructor has no base initializer')
            base = m.group(1)
            a = m.end() - 1
            b = cxxscan.match(head_blank, a)
            display = re.findall(r'"([^"]*)"', head_raw[a:b])
            exec_ids = re.findall(r'selected_exec_fn\(InstructionExecutionId::(\w+)\)', head_blank)
            ops = re.findall(r'amdgpu::Operation::(\w+)', src.blank[start:c + 1])
            members = re.findall(r'\b(\w+)\(\s*([^,()]+(?:\([^()]*\))?)\s*,\s*OperandType::(\w+)',
                                 head_blank[b:])
            out[cls] = {
                'at': f'{src.rel}:{src.line(start)}',
                'base': base,
                'display': sorted(set(display)),
                'exec_ids': exec_ids,
                'operations': sorted(set(ops)),
                'members': [(n, ' '.join(s.split()), t) for n, s, t in members],
            }
    return out


def read_bodies(root, arch, classes):
    """(class, 'execute_impl'|'execute_modifier_impl') -> (Source, start, open, close)."""
    gdir = os.path.join(root, G_REL, arch)
    out = {}
    for path in sorted(glob.glob(os.path.join(gdir, '*_exec*.cpp'))):
        name = os.path.basename(path)
        src = cxxscan.Source(path, f'{G_REL}/{arch}/{name}')
        for qual, header, start, o, c in src.functions():
            parts = qual.split('::')
            if len(parts) == 2 and parts[1] in ('execute_impl', 'execute_modifier_impl'):
                if parts[0] not in classes:
                    fail(f'{arch}: {qual} defined for a class outside the callback table')
                key = (parts[0], parts[1])
                if key in out:
                    fail(f'{arch}: {qual} defined twice')
                out[key] = (src, start, o, c)
    return out


def read_decode(root, arch, classes):
    """class -> {'rows', 'aliases', 'sites'}.

    rows: (section, index) of decode_tables.inc CASE/GAP rows naming decode<Class>, plus the rows
    of a decoder function that calls decode<Class> or constructs the class (`via`); sites: those
    calls and constructions outside decode<Class> itself, as path:line (function).
    """
    gdir = os.path.join(root, G_REL, arch)
    rows = collections.defaultdict(list)
    aliases = collections.Counter()
    with open(os.path.join(gdir, 'decode_tables.inc')) as f:
        section = None
        for line in f:
            m = re.match(r'#define RJ_(\w+?)_ROWS(?:_\d+)?\b', line)
            if m:
                section = m.group(1)
                continue
            for kind, idx, fn in re.findall(r'RJ_DECODE_(CASE|ALIAS)\((\d+), \w+, decode(\w+)\)', line):
                rows[fn].append((section, int(idx), kind))
                if kind == 'ALIAS':
                    aliases[fn] += 1
            # RJ_DECODE_GAP(first, count, ns, fn): indices first..first+count-1 decode with fn
            for first, count, fn in re.findall(r'RJ_DECODE_GAP\((\d+), (\d+), \w+, decode(\w+)\)', line):
                rows[fn] += [(section, i, 'GAP') for i in range(int(first), int(first) + int(count))]
    out = {c: {'rows': [(s, i, None) for s, i, k in rows.get(c, []) if k != 'ALIAS'],
               'aliases': aliases.get(c, 0), 'sites': []}
           for c in classes}
    for path in sorted(glob.glob(os.path.join(gdir, '*.cpp'))):
        name = os.path.basename(path)
        if '_exec' in name:
            continue
        src = cxxscan.Source(path, f'{G_REL}/{arch}/{name}')
        fns = [(o, c, q) for q, _, _, o, c in src.functions()]
        refs = [(m.start(), m.group(1)) for m in re.finditer(r'make_unique<(\w+)>\(', src.blank)]
        refs += [(m.start(), m.group(1)) for m in re.finditer(r'\bdecode(\w+)\s*\(', src.blank)]
        for pos, cls in refs:
            if cls not in out:
                continue
            owner = next((q for o, c, q in fns if o < pos < c), None)
            if owner is None or owner.split('::')[-1] == f'decode{cls}':
                continue
            site = f'{src.rel}:{src.line(pos)} ({owner})'
            if site in out[cls]['sites']:
                continue
            out[cls]['sites'].append(site)
            owner_fn = owner.split('::')[-1]
            if owner_fn.startswith('decode'):
                out[cls]['rows'] += [(s, i, owner_fn) for s, i, _ in rows.get(owner_fn[6:], [])
                                     if (s, i, owner_fn) not in out[cls]['rows']]
    return out


# --------------------------------------------------------------------------------------------
# Helper definitions


def helper_index(root, arch):
    """name -> [(path:line, rj ids, internal arith, error kinds, callee names)]."""
    s = os.path.join(root, S_REL)
    files = sorted(glob.glob(os.path.join(s, 'isa/arch/amdgpu/shared/**/*.h'), recursive=True))
    files += sorted(glob.glob(os.path.join(s, 'isa/arch/amdgpu/generated/shared/*.h')))
    for ext in ('h', 'cpp'):
        files += sorted(glob.glob(os.path.join(s, f'isa/arch/amdgpu/{arch}/*.{ext}')))
    for ext in ('h', 'cpp'):
        files += sorted(glob.glob(os.path.join(s, f'vm/amdgpu/*.{ext}')))
    index = collections.defaultdict(list)
    for path in files:
        src = cxxscan.Source(path, rel(root, path))
        for qual, header, start, o, c in src.functions():
            body_raw, body = src.text[o:c + 1], src.blank[o:c + 1]
            callees = sorted({n for q, n in cxxscan.calls(body) if not q.startswith('std::')})
            index[qual.split('::')[-1]].append((
                f'{src.rel}:{src.line(start)}',
                frozenset(cxxscan.RJ_ARITH_ID.findall(body)),
                frozenset(f'rocjitsu::arith::{n}' for q, n in cxxscan.calls(body)
                          if q == 'rocjitsu::arith::'),
                frozenset(cxxscan.ERROR_KIND.findall(body)),
                callees,
            ))
    return index


class Reach:
    """Transitive rj_arith ids / internal arith calls / error kinds of a helper name."""

    def __init__(self, index):
        self.index = index
        self.memo = {}

    def __call__(self, name):
        if name in self.memo:
            return self.memo[name]
        if name not in self.index:
            return None
        self.memo[name] = (frozenset(), frozenset(), frozenset(), ())  # cycle guard
        rj, internal, errors, defs = set(), set(), set(), []
        for at, r, i, e, callees in self.index[name]:
            defs.append(at)
            rj |= r
            internal |= i
            errors |= e
            for callee in callees:
                if callee == name:
                    continue
                sub = self(callee)
                if sub is not None:
                    rj |= sub[0]
                    internal |= sub[1]
                    errors |= sub[2]
        self.memo[name] = (frozenset(rj), frozenset(internal), frozenset(errors), tuple(defs))
        return self.memo[name]


# --------------------------------------------------------------------------------------------
# Body analysis


def if_blocks(blank):
    """[(cond, block_text, start, end)] for every `if (cond)` branch in a blanked body.

    An `else` branch is listed with the condition `!(cond)` of its `if`; an `else if` chain
    is nested in that else branch.
    """
    out = []

    def statement_end(k):
        """(start, end) offsets of the statement at k (a block, an if chain or up to `;`)."""
        while k < len(blank) and blank[k].isspace():
            k += 1
        if blank[k] == '{':
            return k, cxxscan.match(blank, k)
        m = re.match(r'if\s*(?:constexpr\s*)?\(', blank[k:])
        if m:
            b = cxxscan.match(blank, k + m.end() - 1)
            _, e = statement_end(b + 1)
            j = e + 1
            while j < len(blank) and blank[j].isspace():
                j += 1
            if re.match(r'else\b', blank[j:]):
                _, e = statement_end(j + 4)
            return k, e
        return k, blank.find(';', k)

    for m in re.finditer(r'\bif\s*(?:constexpr\s*)?\(', blank):
        a = m.end() - 1
        b = cxxscan.match(blank, a)
        cond = cxxscan.normalize(blank[a + 1:b])
        k, e = statement_end(b + 1)
        block = blank[k + 1:e] if blank[k] == '{' else blank[k:e + 1]
        out.append((cond, block, m.start(), e))
        j = e + 1
        while j < len(blank) and blank[j].isspace():
            j += 1
        if re.match(r'else\b', blank[j:]):
            k2, e2 = statement_end(j + 4)
            block2 = blank[k2 + 1:e2] if blank[k2] == '{' else blank[k2:e2 + 1]
            out.append((f'!({cond})', block2, j, e2))
    return out


def analyse_body(src, start, o, c, reach):
    body_raw, body = src.text[o:c + 1], src.blank[o:c + 1]
    calls = cxxscan.calls(body)
    arith = sorted({f'{q}{n}' for q, n in calls if q == 'amdgpu::arith::'})
    amdgpu = sorted({f'{q}{n}' for q, n in calls
                     if q.startswith('amdgpu::') and q != 'amdgpu::arith::' and n[0].islower()})
    internal = sorted({f'rocjitsu::arith::{n}' for q, n in calls if q in ('rocjitsu::arith::',)})
    local = sorted({n for q, n in calls if q == '' and n[0].islower()
                    and n not in ('execute_modifier_impl',) and not n.endswith('_cast')})
    rj = sorted(set(cxxscan.RJ_ARITH_ID.findall(body)))
    blocks = if_blocks(body)
    early = []
    errors = []
    dispatch = None
    for cond, block, bs, be in blocks:
        if cxxscan.normalize(block) == 'return;':
            early.append(cond)
        if re.search(r'\bexecute_modifier_impl\s*\(\s*wf\s*\)', block):
            dispatch = cond
    for m in re.finditer(r'report_instruction_execution_error\(\s*amdgpu::InstructionExecutionError::(\w+)',
                         body):
        enclosing = sorted((bs, cond) for cond, block, bs, be in blocks if bs < m.start() < be)
        errors.append({'kind': m.group(1), 'when': [cond for _, cond in enclosing]})
    helper_rj, helper_internal, helper_errors, helper_defs, unresolved = set(), set(), set(), {}, []
    for q, n in calls:
        if q.startswith('std::') or (q and not q.startswith(('amdgpu::', 'rocjitsu::'))):
            continue
        if q == '' and not n[0].islower():
            continue
        r = reach(n)
        if r is None:
            if q.startswith('amdgpu::') and n[0].islower():
                unresolved.append(f'{q}{n}')
            continue
        helper_rj |= r[0]
        helper_internal |= r[1]
        helper_errors |= r[2]
        if r[0] or r[1]:
            helper_defs[f'{q}{n}'] = list(r[3])
    mem = None
    acq = re.search(r'acquire_data<amdgpu::(\w+)>\(([^()]*)\)', body)
    if acq:
        mem = {
            'state': acq.group(1),
            'segment': acq.group(2).replace('amdgpu::', '') or None,
            'counters': sorted(set(re.findall(r'WaitCounterType::(\w+)', body))),
            'atomic_ops': sorted(set(re.findall(r'AtomicOp::(\w+)', body))),
            'is_load': sorted({v == 'true' for v in re.findall(r'->is_load = (true|false)', body)}),
            'address': sorted({n for q, n in calls if 'calculate_address' in n or n.endswith('_address')}),
        }
    return {
        'range': f'{src.rel}:{src.line(start)}-{src.line(c)}',
        'rj_arith': rj,
        'arith_helpers': arith,
        'amdgpu_helpers': amdgpu,
        'local_calls': local,
        'internal_arith': internal,
        'early_returns': early,
        'errors': errors,
        'dispatch': dispatch,
        'memory': mem,
        'helper_rj_arith': sorted(helper_rj - set(rj)),
        'helper_internal_arith': sorted(helper_internal),
        'helper_errors': sorted(helper_errors),
        'helper_defs': helper_defs,
        'unresolved': sorted(set(unresolved)),
        'empty': cxxscan.normalize(body[1:-1]) in ('', '(void)wf;'),
        'staging': sorted({f'{q}{n}' for q, n in calls if q in ('amdgpu::dpp::', 'amdgpu::sdwa::')}),
    }


def guards_of(impl, modifier):
    """Ordered guard tags of a class, from its bodies' early returns and error reports."""
    tags = []

    def add(t):
        if t not in tags:
            tags.append(t)

    for b in (impl, modifier):
        if b is None:
            continue
        if b['dispatch']:
            add('modifier_dispatch')
        for cond in b['early_returns']:
            if cond in ('!wf.exec()', 'wf.exec() == 0'):
                add('exec_zero_return')
            elif cond in ('!input_scc',):
                add('scc_zero_return')
            elif cond == 'wf.instruction_execution_failed()':
                add('operand_read_failed_return')
            elif re.fullmatch(r'!\w+', cond):
                add('unresolved_operand_return')
        for e in b['errors']:
            w = e['when'][0] if len(e['when']) == 1 else ' && '.join(f'({c})' for c in e['when'])
            if e['kind'] == 'UnimplementedInstruction' and w == 'inst_.gds':
                add('gds_unimplemented')
            elif 'semantics ==' in w:
                modes = sorted({SEMANTICS[k] for k in re.findall(r'\b(RJ_ARITH_SEMANTICS_\w+)\b', w)
                                if k in SEMANTICS})
                pure = re.fullmatch(r'(?:semantics == RJ_ARITH_SEMANTICS_\w+(?: \|\| )?)+', w)
                tag = ('reject_semantics:' if pure else 'reject_semantics_if:') + ','.join(map(str, modes))
                add(tag)
            elif re.fullmatch(r'\w+ != RJ_ARITH_SUCCESS', w):
                add('rj_arith_status_error')
            elif not e['when']:
                add(f'error_unconditional:{e["kind"]}')
            else:
                add(f'error_if:{e["kind"]}')
    return tags


def modifier_kind(cond):
    srcs = sorted({v for k, v in MODIFIER_SOURCES.items() if k in cond})
    if not srcs:
        fail(f'unrecognised modifier dispatch condition: {cond}')
    return '+'.join(srcs)


# --------------------------------------------------------------------------------------------
# Records


def load_ir(rj, arch):
    py = os.environ.get('AMDISA_PYTHON', os.path.expanduser('~/venv-amdisa-gen/bin/python3'))
    tool = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'amdisa_ir.py')
    out = subprocess.run([py, '-I', '-B', tool, rj, arch], check=True, capture_output=True, text=True)
    return json.loads(out.stdout)


def display_ok(display, mnemonic):
    stem = mnemonic.lower()
    return bool(display) and all(any(d == stem + s for s in DISPLAY_SUFFIXES) for d in display)


def build(rj, arch, arith_status):
    root = os.path.normpath(os.path.join(rj, '..', '..'))
    table = read_table(root, arch)
    classes = {c for c, _ in table}
    headers = read_headers(root, arch)
    ctors = read_constructors(root, arch, classes)
    bodies = read_bodies(root, arch, classes)
    decode = read_decode(root, arch, classes)
    ir = load_ir(rj, arch)
    reach = Reach(helper_index(root, arch))
    special = GENERATOR_SPECIAL[arch]
    xcheck = collections.Counter()
    notes = collections.defaultdict(list)

    for c in classes:
        if c not in headers:
            fail(f'{arch}: {c} not declared in an insts.h header')
        if c not in ctors:
            fail(f'{arch}: {c} has no constructor')
        if ctors[c]['exec_ids'] != [c]:
            fail(f'{arch}: {c} constructor selects {ctors[c]["exec_ids"]}')
        if (c, 'execute_impl') not in bodies:
            fail(f'{arch}: {c} has no execute_impl')
        if (c in ir['instructions']) == (c in special):
            fail(f'{arch}: {c} IR match does not agree with GENERATOR_SPECIAL')
        if not decode[c]['rows'] and not decode[c]['sites']:
            fail(f'{arch}: {c} is not reachable from a decode table row or decoder site')
    extra = sorted(set(ir['instructions']) - classes)
    model_only = sorted(n for n, i in ir['instructions'].items() if i['model_only'])
    if [n for n in extra if n not in model_only]:
        fail(f'{arch}: IR instructions without a callback-table class: {extra}')
    xcheck['callback table == InstructionExecutionId enum'] = len(table)
    xcheck['declared once in an insts.h header'] = len(table)
    xcheck['constructor selects its own InstructionExecutionId'] = len(table)

    records = []
    for cid, (cls, table_at) in enumerate(table):
        stem, base, decl_at = headers[cls]
        ctor = ctors[cls]
        irr = ir['instructions'].get(cls)
        impl = analyse_body(*bodies[(cls, 'execute_impl')], reach)
        mb = bodies.get((cls, 'execute_modifier_impl'))
        mod = analyse_body(*mb, reach) if mb else None
        dec = decode[cls]

        if irr is not None:
            if irr['implied_literal_encoding']:
                fam = irr['ir_encoding'].split('_')[0]  # as amdisa format_true_encoding_name
            else:
                fam = IR_ENCODING_FAMILY.get(irr['ir_encoding'], irr['ir_encoding'].replace('ENC_', ''))
            if fam != stem:
                fail(f'{arch}: {cls} IR encoding {irr["ir_encoding"]} vs header {stem}')
            xcheck['IR encoding family == declaring header'] += 1
            if not display_ok(ctor['display'], irr['mnemonic']):
                fail(f'{arch}: {cls} display {ctor["display"]} vs IR {irr["mnemonic"]}')
            xcheck['constructor display name == IR mnemonic (+ e32/e64/sdwa/dpp)'] += 1
            if ctor['operations'] == [irr['mnemonic']]:
                xcheck['amdgpu::Operation == IR mnemonic'] += 1
            else:
                notes['operation'].append((cid, cls, irr['mnemonic'], ctor['operations']))
            direct_idx = {i for s, i, v in dec['rows'] if s.startswith('SUB_DECODE_') and not v}
            via_idx = {i for s, i, v in dec['rows'] if s.startswith('SUB_DECODE_') and v}
            if direct_idx and direct_idx != {irr['opcode']}:
                fail(f'{arch}: {cls} decode rows {sorted(direct_idx)} vs IR opcode {irr["opcode"]}')
            if via_idx and irr['opcode'] not in via_idx:
                fail(f'{arch}: {cls} decoder rows {sorted(via_idx)} miss IR opcode {irr["opcode"]}')
            if direct_idx or via_idx:
                xcheck['sub-decode row index == IR opcode'] += 1
            names = {o['name'] for o in irr['operands']}
            missing = [m for m, _, _ in ctor['members'] if m not in names]
            if missing:
                notes['members'].append((cid, cls, missing))
            else:
                xcheck['constructor Operand members are IR operands'] += 1
            mnemonic = irr['mnemonic']
            operands = [{k: o[k] for k in ('name', 'dir', 'type', 'size', 'format', 'implicit')}
                        for o in irr['operands']]
            sem = irr['semantics'] or {}
        else:
            ops = ctor['operations']
            mnemonic = '|'.join(ops) if ops else ctor['display'][0].upper()
            operands = [{'name': n, 'dir': None, 'type': t, 'size': s, 'format': None, 'implicit': None}
                        for n, s, t in ctor['members']]
            sem = {}
        if dec['rows']:
            xcheck['reachable from decode_tables.inc rows'] += 1
        else:
            xcheck['reachable only from decoder sites'] += 1

        direct = sorted(set(impl['rj_arith']) | set(mod['rj_arith'] if mod else []))
        helper_rj = sorted((set(impl['helper_rj_arith']) | set(mod['helper_rj_arith'] if mod else []))
                           - set(direct))
        helper_defs = dict(impl['helper_defs'])
        if mod:
            helper_defs.update(mod['helper_defs'])
        memory = impl['memory'] or (mod['memory'] if mod else None)
        if direct:
            kind = 'rj_arith_direct'
        elif helper_rj:
            kind = 'rj_arith_helper'
        elif memory:
            kind = 'memory'
        else:
            kind = 'other'
        if kind == 'other':
            if impl['empty'] and not mod:
                sub = 'noop'
            elif any(h.startswith('amdgpu::execute_') for h in impl['amdgpu_helpers']):
                sub = 'shared_helper'
            else:
                sub = 'inline'
        else:
            sub = None
        modifier = None
        if mod:
            if not impl['dispatch']:
                fail(f'{arch}: {cls} has execute_modifier_impl but execute_impl never dispatches to it')
            modifier = {
                'path': modifier_kind(impl['dispatch']),
                'dispatch': impl['dispatch'],
                'arith_helpers': mod['arith_helpers'],
                'rj_arith': mod['rj_arith'],
                'staging': mod['staging'],
                'same_helpers_as_impl': mod['arith_helpers'] == impl['arith_helpers']
                and mod['rj_arith'] == impl['rj_arith'],
                'ir_encodings': sorted(e for e in (irr or {}).get('available_encodings', [])
                                       if e.startswith(stem + '_') and re.search(r'_(DPP|SDWA)', e)),
            }
        elif impl['dispatch']:
            fail(f'{arch}: {cls} dispatches to a missing execute_modifier_impl')

        def union(key):
            return sorted(set(impl[key]) | set(mod[key] if mod else []))

        errors = impl['errors'] + (mod['errors'] if mod else [])
        rec = {
            'arch': arch,
            'id': cid,
            'class': cls,
            'mnemonic': mnemonic,
            'encoding': stem,
            'ir_encoding': irr['ir_encoding'] if irr else None,
            'opcode': irr['opcode'] if irr else None,
            'base': base,
            'ir': 'amdisa' if irr else 'generator-special',
            'ir_note': special.get(cls),
            'source_addition': irr['source_addition'] if irr else None,
            'required_feature_mask': irr['required_feature_mask'] if irr else 0,
            'semantic_class': sem.get('semantic_class'),
            'semantic_operation': sem.get('operation'),
            'data_type': sem.get('data_type'),
            'operation': ctor['operations'],
            'display': ctor['display'],
            'operands': operands,
            'callback': table_at,
            'declaration': decl_at,
            'constructor': ctor['at'],
            'decode_rows': [f'{s}:{i}' + (f' via {v}' if v else '') for s, i, v in dec['rows']],
            'decode_aliases': dec['aliases'],
            'decode_sites': dec['sites'],
            'execute_impl': impl['range'],
            'execute_modifier_impl': mod['range'] if mod else None,
            'kind': kind,
            'other_kind': sub,
            'helper_selected': kind == 'rj_arith_helper',
            'rj_arith': direct,
            'helper_rj_arith': helper_rj,
            'arith_helpers': union('arith_helpers'),
            'amdgpu_helpers': union('amdgpu_helpers'),
            'local_calls': union('local_calls'),
            'internal_arith': union('internal_arith'),
            'helper_internal_arith': union('helper_internal_arith'),
            'helper_defs': {k: helper_defs[k] for k in sorted(helper_defs)},
            'unresolved_helpers': union('unresolved'),
            'memory': memory,
            'guards': guards_of(impl, mod),
            'early_returns': union('early_returns'),
            'errors': errors,
            'error_kinds': sorted({e['kind'] for e in errors}),
            'helper_error_kinds': union('helper_errors'),
            'modifier_path': modifier,
        }
        records.append(rec)
    meta = {
        'arch': arch,
        'ir_inputs': ir['inputs'],
        'xcheck': dict(xcheck),
        'notes': {k: v for k, v in notes.items()},
        'model_only': model_only,
        'isa_features': ir['isa_features'],
        'isa_variants': ir['isa_variants'],
    }
    return records, meta


def arith_join(records, status, mapping):
    rows = []
    for r in records:
        refs = [(s, 'direct') for s in r['rj_arith']]
        refs += [(s, 'helper_candidate') for s in r['helper_rj_arith']]
        for sym, how in refs:
            m = re.fullmatch(r'rj_arith_(\w+?)(?:_w(32|64))?(?:_(gfx\d+))?', sym)
            entry = status.get(sym)
            sm = mapping.get(sym, {})
            modes = sm.get('modes') or {}
            rows.append({
                'arch': r['arch'],
                'id': r['id'],
                'class': r['class'],
                'symbol': sym,
                'reference': how,
                'helper_selected': r['helper_selected'],
                'operation': m.group(1),
                'wave': int(m.group(2)) if m.group(2) else None,
                'arch_suffix': m.group(3),
                'registered': bool(entry and entry.get('registered')),
                'lean_status': entry.get('status') if entry else None,
                'mirror': (sm.get('lean') or {}).get('mirror'),
                'modes': {k: {'support': v.get('support'), 'gaps': v.get('gaps', []),
                              'nan_freedom': v.get('nan_freedom')}
                          for k, v in sorted(modes.items(), key=lambda kv: int(kv[0]))},
            })
    return rows


# --------------------------------------------------------------------------------------------
# Output


def dump_jsonl(path, rows):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        for row in rows:
            f.write(json.dumps(row, separators=(',', ':')) + '\n')


def load_arith(repo):
    base = os.path.join(repo, '.lake', 'packages', 'lean-rj-arith', 'inventory')
    with open(os.path.join(base, 'lean_status.json')) as f:
        status = json.load(f)
    mapping = {}
    with open(os.path.join(base, 'db', 'semantic_mapping.jsonl')) as f:
        for line in f:
            d = json.loads(line)
            mapping[d['entry']] = d
    return status, mapping


def check_pins(rj, repo):
    with open(os.path.join(repo, 'inventory', 'upstream.lock.json')) as f:
        lock = json.load(f)
    have = subprocess.run(['git', '-C', rj, 'rev-parse', 'HEAD'], check=True, capture_output=True,
                          text=True).stdout.strip()
    if have != lock['rocm_systems']['commit']:
        fail(f'RJ is at {have}, lock wants {lock["rocm_systems"]["commit"]}')
    pkg = os.path.join(repo, '.lake', 'packages', 'lean-rj-arith')
    have = subprocess.run(['git', '-C', pkg, 'rev-parse', 'HEAD'], check=True, capture_output=True,
                          text=True).stdout.strip()
    if have != lock['lean_rj_arith']['commit']:
        fail(f'lean-rj-arith package is at {have}, lock wants {lock["lean_rj_arith"]["commit"]}')
    return lock


def generate(rj, out, arches):
    lock = check_pins(rj, REPO)
    status, mapping = load_arith(REPO)
    if status.get('upstream_commit') != lock['rocm_systems']['commit']:
        fail('lean_status.json was generated at a different rocm-systems commit')
    written = []
    for arch in arches:
        records, meta = build(rj, arch, status)
        join = arith_join(records, status['entries'], mapping)
        p = os.path.join(out, 'inventory', 'isa', arch)
        dump_jsonl(os.path.join(p, 'forms.jsonl'), records)
        dump_jsonl(os.path.join(p, 'arith_join.jsonl'), join)
        report = census.render(arch, records, join, meta, lock, status)
        rp = os.path.join(out, 'reports', 'isa', f'{arch}_census.md')
        os.makedirs(os.path.dirname(rp), exist_ok=True)
        with open(rp, 'w') as f:
            f.write(report)
        written += [os.path.join('inventory', 'isa', arch, 'forms.jsonl'),
                    os.path.join('inventory', 'isa', arch, 'arith_join.jsonl'),
                    os.path.join('reports', 'isa', f'{arch}_census.md')]
    return written


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--arch', action='append', choices=ARCHES)
    ap.add_argument('--out')
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    rj = os.path.abspath(os.environ.get('RJ') or os.path.expanduser(
        '~/rj-arith-upstream/rocm-systems/emulation/rocjitsu'))
    arches = args.arch or list(ARCHES)
    try:
        if args.check:
            import tempfile
            with tempfile.TemporaryDirectory() as tmp:
                written = generate(rj, tmp, arches)
                bad = []
                for f in written:
                    with open(os.path.join(tmp, f), 'rb') as a:
                        new = a.read()
                    try:
                        with open(os.path.join(REPO, f), 'rb') as b:
                            old = b.read()
                    except OSError:
                        old = None
                    if new != old:
                        bad.append(f)
                if bad:
                    print('forms.py --check: regenerated files differ: ' + ', '.join(bad))
                    print('run: python3 -I tools/inventory/forms.py')
                    return 1
                print(f'forms.py --check: {len(written)} files up to date')
                return 0
        written = generate(rj, args.out or REPO, arches)
        for f in written:
            print('wrote', f)
        return 0
    except InventoryError as e:
        print(f'forms.py: {e}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
