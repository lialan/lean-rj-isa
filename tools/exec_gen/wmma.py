#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the cdna5 WMMA/SWMMAC forms (RjIsa/Exec/Families/Cdna5/Gen/Wmma.lean) from the ExecSpec.

Every class the family assignment gives to WMMA (inventory/isa/cdna5/families.json) whose
ExecSpec record is one of the two mechanical Wave32 shapes becomes one `Cdna5.Form`:

* `arith:exec_dense_fp_matrix` (`V_WMMA_*`): `Glue.Cdna5.Wmma.denseForm`;
* `arith:exec_sparse_matrix` (`V_SWMMAC_*`): `Glue.Cdna5.Wmma.sparseForm`.

The shared statements of the body templates (`denseBody`, `sparseBody` in
RjIsa/Glue/Cdna5/Wmma.lean: the resolved VGPR offsets, the register or constant accumulator) are
checked statement by statement against the record's parts; the statements that vary between
classes (controls, flags, the class guard, the packed constant word, the A/B register counts) must
be expressions the glue has a definition for, otherwise the generator fails. The mirror frame of
each entry (`controls` word or `instruction_flags`, operand names and register counts) is read
from the `_eq` theorem of its lean-rj-arith mirror and checked against the template arguments.
Classes whose record is `hand` (the gfx1251 FP64 form and the VOP3PX2 block-scaled forms) are not
generated: they are hand bodies (`Glue.Cdna5.Wmma.f64Body`, `scaleBody`).

The static diagnostic flags a class constructor sets (`check_static_isa_diagnostics` runs before
the callback) are not in the ExecSpec: `STATIC` lists them per class and each becomes the dense
form's `diag`. With `--rj`, every WMMA constructor (generated and hand) is read from the rocjitsu
tree and its static flag statements must be exactly `STATIC`'s.

Usage: wmma.py [--root REPO] [--rjarith DIR] [--rj ROCJITSU] [--check]
  --rj     the rocjitsu tree (emulation/rocjitsu) whose constructors `STATIC` is checked against
  --check  compare with the committed file instead of writing it (exit 1 on a difference)
"""
import argparse
import json
import os
import re
import sys

OUT = os.path.join('RjIsa', 'Exec', 'Families', 'Cdna5', 'Gen', 'Wmma.lean')
REV = 'e74d2436'
MIRRORS = ['Wmma1250.lean', 'IntegerMatrix.lean']
G = 'Glue.Cdna5.Wmma.'
# The trivial class parameters live with the model plumbing, outside the glue's provenance scope.
M = 'Exec.Cdna5.Wmma.'
MODEL = {'guardNone', 'diagNone'}


def ref(name):
    """The Lean name of a class parameter."""
    return (M if name in MODEL else G) + name


class GenError(Exception):
    pass


def offset(op, off, name):
    """`auto off = Isa::resolved_vgpr_offset(...)`, its reject guard, `uint32_t name = vb + *off`."""
    return [
        {'k': 'decl', 'type': 'auto', 'name': off,
         'init': f'Isa::resolved_vgpr_offset(wf, {op}.opr_type_, {op}.encoding_value_, '
                 f'{op}.vgpr_msb_role())'},
        {'k': 'guard', 'g': 'reject', 'v': {'if': f'!{off}', 'error': 'UnsupportedOperandValue'}},
        {'k': 'decl', 'type': 'uint32_t', 'name': name, 'init': f'vb + *{off}'}]


# The statements every template shares.
COMMON = ([{'k': 'decl', 'type': 'auto &', 'name': 'cu', 'init': 'wf.cu()'},
           {'k': 'decl', 'type': 'uint32_t', 'name': 'vb', 'init': 'wf.vgpr_alloc().base'}] +
          offset('vdst', 'dst_off', 'dst') + offset('src0', 'src0_base_off', 'src0_base') +
          offset('src1', 'src1_base_off', 'src1_base'))
DENSE_ACC = [
    {'k': 'decl', 'type': 'uint32_t', 'name': 'const_acc'},
    {'k': 'decl', 'type': 'auto', 'name': 'src2_off',
     'init': 'Isa::resolved_vgpr_offset(wf, src2.opr_type_, src2.encoding_value_, src2.vgpr_msb_role())'},
    {'k': 'decl', 'type': 'uint32_t', 'name': 's2', 'init': 'dst'},
    {'k': 'if', 'cond': 'src2_off',
     'then': [{'k': 'assign', 'lhs': 'const_acc', 'op': '=', 'rhs': 'amdgpu::ACC_FROM_VGPR'},
              {'k': 'assign', 'lhs': 's2', 'op': '=', 'rhs': 'vb + *src2_off'}],
     'else': [{'k': 'assign', 'lhs': 'const_acc', 'op': '=',
               'rhs': 'amdgpu::RegisterAccess(wf).read_scalar(src2)'}]}]
SPARSE_IDX = offset('src2', 'index_off', 'index_base')
CONST_ARG = '!src2_off ? std::optional<uint32_t>(const_acc) : std::nullopt'
ARITH = 'cu.arithmetic_flags()'
OVFL = 'cu.arithmetic_flags() | (wf.fp16_ovfl() ? RJ_ARITH_FP16_OVFL : 0)'
FLAG_OVFL = {'k': 'flag_if', 'if': 'wf.fp16_ovfl()', 'bit': 'RJ_ARITH_FP16_OVFL'}
A_FMT = {'k': 'decl', 'type': 'uint32_t', 'name': 'matrix_a_fmt', 'init': 'inst_.opsel'}
B_FMT = {'k': 'decl', 'type': 'uint32_t', 'name': 'matrix_b_fmt',
         'init': '(inst_.opsel_hi_2 << 2) | inst_.opsel_hi'}
F4_FMT = {'k': 'decl', 'type': 'uint32_t', 'name': 'matrix_a_fmt', 'init': '4, matrix_b_fmt = 4'}
REGS_FOR = {'k': 'decl', 'type': 'auto', 'name': 'registers_for',
            'init': {'t': 'lambda', 'cap': '', 'params': 'uint32_t fmt',
                     'body': [{'k': 'return', 'v': 'fmt < 2 ? 16u : fmt < 4 ? 12u : 8u'}]}}
SIGN_NEG = 'inst_.neg & 4'
SIGN_ABS = 'inst_.neg_hi & 4'

# Controls: the initial expression and the `controls |=` updates, in order.
CONTROLS = {
    ('(inst_.neg & 4) ? RJ_ARITH_WMMA_NEG_C : 0', ((SIGN_ABS, 'RJ_ARITH_WMMA_ABS_C'),)): 'ctlNegAbsC',
    ('matrix_a_fmt | (uint64_t(matrix_b_fmt) << 3)',
     ((SIGN_NEG, 'RJ_ARITH_WMMA_MIXED_NEG_C'), (SIGN_ABS, 'RJ_ARITH_WMMA_MIXED_ABS_C'))): 'ctlMixed',
    ('0', ((SIGN_NEG, 'RJ_ARITH_WMMA_MIXED_NEG_C'), (SIGN_ABS, 'RJ_ARITH_WMMA_MIXED_ABS_C'))):
        'ctlMixedSigns',
    ('(inst_.neg & 3) | ((inst_.opsel & 1u) ? RJ_ARITH_SWMMAC_INDEX_KEY_1 : 0)',
     (('inst_.clamp', 'RJ_ARITH_WMMA_CLAMP'),)): 'ctlIu8',
    ('(inst_.opsel & 1u) ? RJ_ARITH_SWMMAC_INDEX_KEY_1 : 0', ()): 'ctlIndexKey',
}
GUARDS = {
    'matrix_a_fmt > 4 || matrix_b_fmt > 4': 'guardMixed',
    '(inst_.neg | inst_.neg_hi) & 3u': 'guardHalfSigns',
}
CONST_WORD = re.compile(r'amdgpu::dot_packed16::inline_word<(true|false)>\(const_acc, inst_\.src2\)$')
CONST_WORD_COND = ('!src2_off && (cu.arithmetic_flags() & RJ_ARITH_SEMANTICS_MASK) != '
                   'RJ_ARITH_SEMANTICS_COMPATIBILITY')
REGS = {
    ('registers_for(matrix_a_fmt) * 1', 'registers_for(matrix_b_fmt)'): ('regsMixed', 16),
    ('registers_for(matrix_a_fmt) * 2', 'registers_for(matrix_b_fmt)'): ('regsF4', 32),
}
ALL32 = '0xffffffffULL'
# The flags `check_static_isa_diagnostics` tests (compute_unit.h:198-205).
STATIC_FLAGS = ('INVALID_MFMA_BROADCAST', 'INVALID_VOPD_OPERANDS', 'INVALID_IU_MODIFIERS',
                'MISALIGNED_SCALAR_DATA', 'RESERVED_CVT_SCALE_SELECTOR', 'CHECK_CVT_SCALE_OVERLAP')
# Per class: the constructor's `if (cond) { flags_ |= FLAG; }` statements and the glue's `diag`.
STATIC = {
    'VWmmaI3216x16x64Iu8Vop3p': ((('(inst_.neg & 4u) || inst_.neg_hi', 'INVALID_IU_MODIFIERS'),),
                                 'diagIuModifiers'),
}
STATIC_SET = re.compile(r'if \((.*)\) \{\n\s*flags_ \|= (\w+);\n\s*\}|flags_ \|= (\w+);')


def constructor_static(rj, form):
    """The static diagnostic statements of a class constructor (`form['constructor']`)."""
    rel, line = form['constructor'].rsplit(':', 1)
    prefix = 'emulation/rocjitsu/'
    if not rel.startswith(prefix):
        raise GenError(f'class {form["id"]}: constructor path {rel}')
    lines = open(os.path.join(rj, rel[len(prefix):])).read().split('\n')
    start = int(line) - 1
    if not lines[start].startswith(f'{form["class"]}::{form["class"]}('):
        raise GenError(f'class {form["id"]}: no constructor at {form["constructor"]}')
    end = lines.index('}', start)
    body = '\n'.join(lines[start:end + 1])
    found = []
    for m in STATIC_SET.finditer(body):
        flag = m.group(2) or m.group(3)
        if flag in STATIC_FLAGS:
            found.append((m.group(1) or '', flag))
    if sum(len(re.findall(rf'\b{f}\b', body)) for f in STATIC_FLAGS) != len(found):
        raise GenError(f'class {form["id"]}: static flag statement not recognised')
    return tuple(found)


def lean_str(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


def binders(text):
    """{name: count} of the `(names : Vector (Vgpr 32) N)` binders of a theorem statement; N is an
    integer or the parenthesised expression as text."""
    regs = {}
    for m in re.finditer(r'\(([\w ]+) : Vector \(Vgpr 32\) ', text):
        i = m.end()
        if text[i] == '(':
            depth, j = 0, i
            while True:
                if text[j] == '(':
                    depth += 1
                elif text[j] == ')':
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            count = text[i:j + 1]
        else:
            count = int(re.match(r'\d+', text[i:]).group(0))
        for n in m.group(1).split():
            regs[n] = count
    return regs


def mirror_frames(rjarith):
    """entry -> (instruction-flags frame, operand names, {operand: register count}) from the
    `_eq` theorems of the WMMA mirrors."""
    frames = {}
    thm = re.compile(r'theorem (rj_arith_\w+)_eq (.*?)(?::=|\n\n)', re.S)
    for f in MIRRORS:
        text = open(os.path.join(rjarith, 'RjArith', 'Api', f)).read()
        for m in thm.finditer(text):
            entry, body = m.group(1), m.group(2)
            fm = re.search(re.escape(entry) + r' \(\.complete flags (none|\(some \w+\)) none\s*\[(.*?)\]\)',
                           body, re.S)
            if not fm:
                continue
            names = re.findall(r'\("(\w+)", \.of\w+ ', fm.group(2))
            frames[entry] = (fm.group(1) != 'none', names, binders(body[:fm.start()]))
    return frames


def match_head(c, parts, head):
    if parts[:len(head)] != head:
        for i, (p, q) in enumerate(zip(parts, head)):
            if p != q:
                raise GenError(f'class {c}: statement {i} is not the template: {json.dumps(p)}')
        raise GenError(f'class {c}: body shorter than the template')
    return parts[len(head):]


def controls_of(c, mid, call_ctl):
    """The glue controls definition of the class: a `controls` declaration and its `|=` updates,
    or the call's controls expression."""
    if call_ctl != {'t': 'var', 'v': 'controls'}:
        key = (call_ctl['v'], ())
    else:
        decl = [p for p in mid if p['k'] == 'decl' and p['name'] == 'controls']
        if len(decl) != 1:
            raise GenError(f'class {c}: no controls declaration')
        ups = []
        for p in mid:
            if p['k'] == 'if' and any(a['lhs'] == 'controls' for a in p['then']):
                if len(p['then']) != 1 or p['then'][0]['op'] != '|=' or 'else' in p:
                    raise GenError(f'class {c}: controls update differs: {json.dumps(p)}')
                ups.append((p['cond'], p['then'][0]['rhs']))
        key = (decl[0]['init'], tuple(ups))
    name = CONTROLS.get(key)
    if name is None:
        raise GenError(f'class {c}: controls not recognised: {key}')
    return name


def guard_of(c, mid):
    gs = [p for p in mid if p['k'] == 'guard']
    if not gs:
        return 'guardNone'
    if len(gs) != 1 or gs[0]['g'] != 'reject' or gs[0]['v']['error'] != 'UnsupportedOperandValue':
        raise GenError(f'class {c}: guards differ: {json.dumps(gs)}')
    name = GUARDS.get(gs[0]['v']['if'])
    if name is None:
        raise GenError(f'class {c}: guard not recognised: {gs[0]["v"]["if"]}')
    return name


def flags_of(c, mid, arg):
    if arg == {'t': 'expr', 'v': ARITH}:
        return 'flagsPlain'
    if arg == {'t': 'expr', 'v': OVFL}:
        return 'flagsOvfl'
    if arg == {'t': 'var', 'v': 'flags'}:
        decl = [p for p in mid if p['k'] == 'decl' and p['name'] == 'flags']
        if decl != [{'k': 'decl', 'type': 'uint64_t', 'name': 'flags', 'init': ARITH}]:
            raise GenError(f'class {c}: flags declaration differs')
        ups = [p for p in mid if p['k'] == 'flag_if']
        if ups == []:
            return 'flagsPlain'
        if ups == [FLAG_OVFL]:
            return 'flagsOvfl'
    raise GenError(f'class {c}: flags not recognised: {json.dumps(arg)}')


def check_mid(c, mid, known):
    """Every middle statement is one the template knows (declarations of `known`, guards,
    controls/const updates, flag updates)."""
    for p in mid:
        if p['k'] == 'decl' and p['name'] in known:
            continue
        if p['k'] == 'guard' or p['k'] == 'flag_if':
            continue
        if p['k'] == 'if' and all(a['lhs'] in ('controls', 'const_acc') for a in p['then']):
            continue
        raise GenError(f'class {c}: unexpected statement {json.dumps(p)}')


def dense_form(c, rec, form, frames):
    parts = rec['parts']
    mid = match_head(c, parts, COMMON + DENSE_ACC)[:-1]
    call = parts[-1]
    if call['k'] != 'call' or call['fn'] != 'amdgpu::arith::exec_dense_fp_matrix':
        raise GenError(f'class {c}: last statement is not exec_dense_fp_matrix')
    args = call['args']
    if args[1]['t'] != 'entry':
        raise GenError(f'class {c}: entry called through a lambda')
    entry = args[1]['v']
    targs = call['targs']
    if len(targs) < 3 or len(targs) > 5 or targs[2] != '32':
        raise GenError(f'class {c}: template arguments {targs}')
    factor, result = int(targs[0]), int(targs[1])
    acc = int(targs[3]) if len(targs) > 3 else result
    packed = len(targs) > 4 and targs[4] == 'true'
    if len(targs) > 4 and targs[4] not in ('true', 'false'):
        raise GenError(f'class {c}: template arguments {targs}')
    if [a['v'] for a in args[4:8]] != ['dst', 'src0_base', 'src1_base', 's2'] or \
            args[0]['t'] != 'wf' or args[8] != {'t': 'expr', 'v': CONST_ARG}:
        raise GenError(f'class {c}: call arguments differ from the template')
    check_mid(c, mid, {'controls', 'flags', 'matrix_a_fmt', 'matrix_b_fmt', 'registers_for'})
    flags = flags_of(c, mid, args[2])
    controls = controls_of(c, mid, args[3])
    guard = guard_of(c, mid)
    # The packed constant word.
    const_word = 'none'
    cw = [p for p in mid if p['k'] == 'if' and any(a['lhs'] == 'const_acc' for a in p['then'])]
    if cw:
        m = CONST_WORD.match(cw[0]['then'][0]['rhs'])
        if len(cw) != 1 or cw[0]['cond'] != CONST_WORD_COND or len(cw[0]['then']) != 1 or not m:
            raise GenError(f'class {c}: constant word differs: {json.dumps(cw)}')
        if not packed:
            raise GenError(f'class {c}: constant word on an unpacked accumulator')
        const_word = f'(some {m.group(1)})'
    # Register counts and formats.
    regs, mixed_m = 'none', None
    if len(args) > 9:
        if [a['v'] for a in args[9:11]] != [ALL32, ALL32] or len(args) != 13:
            raise GenError(f'class {c}: lane-mask arguments differ')
        key = (args[11]['v'], args[12]['v'])
        if key not in REGS or REGS_FOR not in mid:
            raise GenError(f'class {c}: register counts not recognised: {key}')
        regs, mixed_m = REGS[key]
        fmts = [A_FMT, B_FMT] if mixed_m == 16 else [F4_FMT]
        if [p for p in mid if p['k'] == 'decl' and p['name'].startswith('matrix_')] != fmts:
            raise GenError(f'class {c}: format declarations differ')
        regs = f'(some {G}{regs})'
        if (controls, guard) not in (('ctlMixed', 'guardMixed'), ('ctlMixedSigns', 'guardNone')):
            raise GenError(f'class {c}: mixed-format controls/guard {controls} {guard}')
    elif len(args) != 9:
        raise GenError(f'class {c}: call arguments differ from the template')
    # The mirror frame.
    if entry not in frames:
        raise GenError(f'class {c}: no lean-rj-arith mirror {entry}')
    instr, names, counts = frames[entry]
    want = ['a', 'b', 'c'] if instr else ['controls', 'a', 'b', 'c']
    if names != want:
        raise GenError(f'class {c}: mirror frame {names}')
    if mixed_m is None:
        ok = counts.get('a') == factor and counts.get('b') == factor
    else:
        ok = (counts.get('a') == f'(mixedRegs ⟨{mixed_m}, 0⟩ controls true)' and
              counts.get('b') == f'(mixedRegs ⟨{mixed_m}, 0⟩ controls false)' and
              result == mixed_m // 2)
    cc = counts.get('c')
    if packed:
        ok = ok and isinstance(cc, str) and re.fullmatch(r'\(HalfForm\.cRegs \.\w+ inst\)', cc) is not None
    else:
        ok = ok and cc == acc
    if not ok:
        raise GenError(f'class {c}: mirror frame {names} {counts} does not match {targs}')
    if instr and controls != 'ctlNegAbsC':
        raise GenError(f'class {c}: instruction-flags frame with {controls}')
    name = form['mnemonic']
    diag = STATIC[rec['class']][1] if rec['class'] in STATIC else 'diagNone'
    lean = (f'{G}denseForm {lean_str(name)}\n    {lean_str(entry)}\n    RjArith.Api.{entry}\n'
            f'    (instr := {str(instr).lower()}) (factor := {factor}) (result := {result})'
            f' (acc := {acc}) (packed := {str(packed).lower()})\n'
            f'    {G}{flags} {G}{controls} {ref(guard)}\n'
            f'    {regs} {const_word} {ref(diag)}')
    return name, entry, lean


def sparse_form(c, rec, form, frames):
    parts = rec['parts']
    mid = match_head(c, parts, COMMON + SPARSE_IDX)[:-1]
    call = parts[-1]
    args = call['args']
    if call['k'] != 'call' or call['fn'] != 'amdgpu::arith::exec_sparse_matrix' or \
            args[1]['t'] != 'entry' or args[0]['t'] != 'wf' or \
            [a['v'] for a in args[4:]] != ['dst', 'src0_base', 'src1_base', 'index_base']:
        raise GenError(f'class {c}: sparse call differs from the template')
    if rec['class'] in STATIC:
        raise GenError(f'class {c}: the sparse template has no static diagnostic')
    targs = [int(x) for x in call['targs']]
    if len(targs) not in (5, 6) or targs[4] != 32:
        raise GenError(f'class {c}: template arguments {targs}')
    a, b, d, index = targs[:4]
    cregs = targs[5] if len(targs) == 6 else d
    check_mid(c, mid, {'controls'})
    flags = flags_of(c, mid, args[2])
    controls = controls_of(c, mid, args[3])
    guard = guard_of(c, mid)
    entry = args[1]['v']
    if entry not in frames:
        raise GenError(f'class {c}: no lean-rj-arith mirror {entry}')
    instr, names, counts = frames[entry]
    if instr or names != ['controls', 'd', 'a', 'b', 'index'] or \
            (counts.get('d'), counts.get('a'), counts.get('b'), counts.get('index')) != \
            (cregs, a, b, index):
        raise GenError(f'class {c}: mirror frame {names} {counts} does not match {targs}')
    name = form['mnemonic']
    lean = (f'{G}sparseForm {lean_str(name)}\n    {lean_str(entry)}\n    RjArith.Api.{entry}\n'
            f'    (aRegs := {a}) (bRegs := {b}) (dRegs := {d}) (idxRegs := {index})'
            f' (cRegs := {cregs})\n'
            f'    {G}{flags} {G}{controls} {ref(guard)}')
    return name, entry, lean


def generate(root, rjarith, rj=None):
    inv = os.path.join(root, 'inventory', 'isa', 'cdna5')
    fam = json.load(open(os.path.join(inv, 'families.json')))['classes']
    classes = {int(k) for k, v in fam.items() if v == 'WMMA'}
    specs, forms = {}, {}
    for line in open(os.path.join(inv, 'execspec.jsonl')):
        r = json.loads(line)
        if r['id'] in classes:
            specs[r['id']] = r
    for line in open(os.path.join(inv, 'forms.jsonl')):
        r = json.loads(line)
        if r['id'] in classes:
            forms[r['id']] = r
    frames = mirror_frames(rjarith)
    unknown = set(STATIC) - {specs[c]['class'] for c in classes}
    if unknown:
        raise GenError(f'STATIC names classes outside WMMA: {sorted(unknown)}')
    out, gen, hand = [], [], []
    for c in sorted(classes):
        rec = specs[c]
        if rj is not None:
            want = STATIC[rec['class']][0] if rec['class'] in STATIC else ()
            if constructor_static(rj, forms[c]) != want:
                raise GenError(f'class {c}: constructor static flags differ from STATIC: '
                               f'{constructor_static(rj, forms[c])}')
        if rec['shape'] == 'hand':
            if rec['class'] in STATIC:
                raise GenError(f'class {c}: hand class with a static diagnostic')
            hand.append(c)
            continue
        if rec['roundtrip'] != 'exact':
            raise GenError(f'class {c}: ExecSpec roundtrip {rec["roundtrip"]}')
        if rec['shape'] == 'arith:exec_dense_fp_matrix':
            name, entry, lean = dense_form(c, rec, forms[c], frames)
        elif rec['shape'] == 'arith:exec_sparse_matrix':
            name, entry, lean = sparse_form(c, rec, forms[c], frames)
        else:
            raise GenError(f'class {c}: shape {rec["shape"]}')
        gen.append(c)
        out.append(f'/-- `{name}` (class {c}, `{rec["class"]}`),\n`{entry}`.\n\n'
                   f'Upstream: {rec["upstream"]} @ {REV} -/\n'
                   f'def {lower_first(rec["class"])} : Form :=\n  {lean}\n')
    head = f'''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/wmma.py; do not edit (check with --check).
import RjIsa.Glue.Cdna5.Wmma

/-!
# cdna5 WMMA and SWMMAC forms (generated)

The {len(gen)} WMMA-family classes whose ExecSpec body is the Wave32 dense
(`exec_dense_fp_matrix`) or sparse (`exec_sparse_matrix`) template, each a
`Glue.Cdna5.Wmma.denseForm` or `Glue.Cdna5.Wmma.sparseForm` with the class's entry mirror and
per-class expressions. Hand bodies: {', '.join(map(str, hand))}.
-/

namespace RjIsa.Exec.Families.Cdna5.Gen.Wmma

open RjIsa.Exec RjIsa.Exec.Cdna5

'''
    table = ['/-- The generated forms by class id. -/', 'def table : Nat → Option Form']
    for c in gen:
        table.append(f'  | {c} => some {lower_first(specs[c]["class"])}')
    table.append('  | _ => none\n')
    table.append('/-- The generated class ids. -/')
    table.append('def classes : List Nat :=\n  [' + wrap(gen) + ']\n')
    tail = 'end RjIsa.Exec.Families.Cdna5.Gen.Wmma\n'
    return head + '\n'.join(out) + '\n' + '\n'.join(table) + '\n' + tail, gen, hand


def wrap(xs):
    s, line = [], ''
    for i, x in enumerate(xs):
        t = str(x) + (', ' if i + 1 < len(xs) else '')
        if len(line) + len(t) > 96:
            s.append(line.rstrip())
            line = ''
        line += t
    s.append(line)
    return '\n   '.join(s)


def lower_first(s):
    return s[0].lower() + s[1:]


def main():
    ap = argparse.ArgumentParser()
    here = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--root', default=here)
    ap.add_argument('--rjarith', default=None)
    ap.add_argument('--rj', default=None)
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    rjarith = a.rjarith or os.path.join(a.root, '.lake', 'packages', 'lean-rj-arith')
    try:
        text, gen, hand = generate(a.root, rjarith, a.rj)
    except GenError as e:
        print(f'wmma.py: {e}', file=sys.stderr)
        return 1
    path = os.path.join(a.root, OUT)
    if a.check:
        old = open(path).read() if os.path.exists(path) else ''
        if old != text:
            print(f'wmma.py: {OUT} differs from the generator output', file=sys.stderr)
            return 1
        print(f'wmma.py: {OUT} up to date ({len(gen)} generated, hand {hand})')
        return 0
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)
    print(f'wmma.py: wrote {OUT} ({len(gen)} generated, hand {hand})')
    return 0


if __name__ == '__main__':
    sys.exit(main())
