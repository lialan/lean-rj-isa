#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the cdna4 MFMA/SMFMAC forms (RjIsa/Exec/Gen/Cdna4/Mfma.lean) from the ExecSpec.

Every class the family assignment gives to MFMA (inventory/isa/cdna4/families.json) whose
ExecSpec record is one of the two mechanical shapes becomes one `Cdna4.Form`:

* `arith:exec_dense_fp_matrix` with a direct entry point (`V_MFMA_*`): `Glue.Mfma.denseForm`;
* `arith:exec_sparse_matrix` (`V_SMFMAC_*`): `Glue.Mfma.sparseForm`.

The body template (`denseBody`, `sparseBody` in RjIsa/Glue/Mfma.lean) is checked statement by
statement against the record's parts; the parts that vary between classes (flags, controls, lane
masks, register counts, the mixed-format and FP64 shapes) must be expressions the glue has a
definition for, otherwise the generator fails. The mirror frame of each entry (`controls` word
or `instruction_flags`, operand names and register counts) is read from the `_eq` theorem of
its lean-rj-arith mirror. Dense classes whose entry is called through a lambda (the block-scaled
VOP3PX2 forms) are not generated: they are hand bodies (RjIsa/Exec/Hand/Cdna4/Mfma/Scale.lean).

Usage: mfma.py [--root REPO] [--rjarith DIR] [--check]
  --check  compare with the committed file instead of writing it (exit 1 on a difference)
"""
import argparse
import glob
import json
import os
import re
import sys

OUT = os.path.join('RjIsa', 'Exec', 'Gen', 'Cdna4', 'Mfma.lean')
REV = 'e74d2436'

# Statements every template shares (normalised C++ text).
DST = ('amdgpu::apply_gpr_idx_to_mma_base(wf, vb, amdgpu::dst_base(vb, vdst.encoding_value_, '
       'inst_.acc_cd), amdgpu::VgprMsbRole::Dst)')


def src_base(op, role):
    return (f'amdgpu::apply_gpr_idx_to_mma_base(wf, vb, amdgpu::src_base(vb, {op}.encoding_value_), '
            f'amdgpu::VgprMsbRole::{role})')


RESOLVE = ('cdna4::resolve_acc(vb, dst, src2.encoding_value_, const_acc, [&] { return '
           'amdgpu::RegisterAccess(wf).read_scalar(src2); })')
S2_IDX = {'k': 'if', 'cond': 'src2.decoded_vgpr()', 'then': [
    {'k': 'assign', 'lhs': 's2', 'op': '=',
     'rhs': 'amdgpu::apply_gpr_idx_to_mma_base(wf, vb, s2, amdgpu::VgprMsbRole::Src2)'}]}
CONST_ARG = '!src2.decoded_vgpr() ? std::optional<uint32_t>(const_acc) : std::nullopt'
FLAGS = {
    'cu.arithmetic_flags() | (wf.fp16_ovfl() ? RJ_ARITH_FP16_OVFL : 0)': 'Glue.Mfma.flagsOvfl',
    'cu.arithmetic_flags() | ((wf.fp_denorm_mode_f32() & 1u) ? 0 : RJ_ARITH_FP_FLUSH_INPUT_DENORMALS)'
    ' | ((wf.fp_denorm_mode_f32() & 2u) ? 0 : RJ_ARITH_FP_FLUSH_OUTPUT_DENORMALS)':
        'Glue.Mfma.flagsF32Denorm',
    'cu.arithmetic_flags()': 'Glue.Mfma.flagsPlain',
}
CONTROLS = {
    'inst_.cbsz | (uint64_t(inst_.abid) << RJ_ARITH_MFMA_ABID_SHIFT) | '
    '(uint64_t(inst_.blgp) << RJ_ARITH_MFMA_BLGP_SHIFT)': 'Glue.Mfma.ctlMfma',
    'inst_.cbsz | (uint64_t(inst_.abid) << 3) | (uint64_t(inst_.blgp) << 7)': 'Glue.Mfma.ctlMfma',
    'inst_.cbsz | (uint64_t(inst_.blgp) << RJ_ARITH_MATRIX_FORMAT_B_SHIFT)': 'Glue.Mfma.ctlFormats',
    'inst_.blgp | (uint64_t(inst_.cbsz) << 3)': 'Glue.Mfma.ctlF64',
    'inst_.cbsz | (uint64_t(inst_.abid) << 3)': 'Glue.Mfma.ctlSparse',
}
ALL = '~uint64_t { 0 }'
PERM_A = re.compile(r'inst_\.cbsz == 0 \? ~uint64_t \{ 0 \} : amdgpu::mfma_permuted_lane_mask\('
                    r'\[&\]\(uint32_t lane\) \{ return amdgpu::permute_a_lane\(lane, inst_\.cbsz, '
                    r'inst_\.abid(?:, (\d+))?\); \}\)$')
PERM_A16 = re.compile(r'inst_\.cbsz == 0 \? ~uint64_t \{ 0 \} : amdgpu::mfma_permuted_lane_mask\('
                      r'\[&\]\(uint32_t lane\) \{ return\(inst_\.cbsz <= 4 && \(1u << inst_\.cbsz\) '
                      r'> (\d+)u\) \? \(lane % 16u\) : amdgpu::permute_a_lane\(lane, inst_\.cbsz, '
                      r'inst_\.abid, (\d+)\); \}\)$')
PERM_B = ('inst_.blgp == 0 ? ~uint64_t { 0 } : amdgpu::mfma_permuted_lane_mask([&](uint32_t lane) '
          '{ return amdgpu::permute_b_lane(lane, inst_.blgp); })')
REGS_FOR = re.compile(r'format < 2 \? 8 : format < 4 \? 6 : 4$')


class GenError(Exception):
    pass


def lanes(expr, what, c):
    if expr == ALL:
        return 'Glue.Mfma.lanesAll'
    if what == 'b' and expr == PERM_B:
        return 'Glue.Mfma.bLanesPerm'
    if what == 'a':
        m = PERM_A.match(expr)
        if m:
            return f'(Glue.Mfma.aLanesPerm {m.group(1) or 0})'
        m = PERM_A16.match(expr)
        if m:
            return f'(Glue.Mfma.aLanesPerm16 {m.group(1)} {m.group(2)})'
    raise GenError(f'class {c}: {what}_lanes expression not recognised: {expr}')


def mirror_frames(rjarith):
    """entry -> (frame flags/inst text, {operand: register count}, words) from `_eq` theorems."""
    frames = {}
    thm = re.compile(r'theorem (rj_arith_\w+)_eq (.*?):= by', re.S)
    for path in sorted(glob.glob(os.path.join(rjarith, 'RjArith', 'Api', '*.lean'))):
        text = open(path).read()
        for m in thm.finditer(text):
            entry, body = m.group(1), m.group(0)
            fm = re.search(re.escape(entry) + r' \(\.complete (\w+) (none|\(some \w+\)) none\s*\[(.*?)\]\)',
                           body, re.S)
            if not fm:
                continue
            ops = re.findall(r'\("(\w+)", \.of(\w+) (\w+)\)', fm.group(3))
            regs = {}
            for name, t in re.findall(r'\((\w+(?: \w+)*) : Vector \(Vgpr 64\) (\d+)\)', body):
                for n in name.split():
                    regs[n] = int(t)
            frames[entry] = (fm.group(2) != 'none', ops, regs, os.path.basename(path))
    return frames


def lean_str(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


def dense_form(c, rec, form, frames):
    parts = rec['parts']
    decls = {p['name']: p for p in parts if p['k'] == 'decl'}
    call = parts[-1]
    if call['k'] != 'call' or call['fn'] != 'amdgpu::arith::exec_dense_fp_matrix':
        raise GenError(f'class {c}: last part is not exec_dense_fp_matrix')
    args = call['args']
    if args[1]['t'] != 'entry':
        return None  # entry called through a lambda: hand body
    entry = args[1]['v']
    expect_head = [
        ('cu', 'wf.cu()'), ('vb', 'wf.vgpr_alloc().base'), ('dst', DST),
        ('src0_base', src_base('src0', 'Src0')), ('src1_base', src_base('src1', 'Src1')),
        ('const_acc', None), ('s2', RESOLVE)]
    for i, (n, init) in enumerate(expect_head):
        p = parts[i]
        if p['k'] != 'decl' or p['name'] != n or p.get('init') != init:
            raise GenError(f'class {c}: statement {i} is not the template ({n})')
    if parts[len(expect_head)] != S2_IDX:
        raise GenError(f'class {c}: accumulator GPR indexing differs from the template')
    rest = parts[len(expect_head) + 1:-1]
    targs = call['targs']
    factor, result = int(targs[0]), int(targs[1])
    if targs[2] != '64':
        raise GenError(f'class {c}: lanes {targs[2]}')
    mixed = 'registers_for' in decls
    f64 = 'compatibility' in decls
    if len(targs) == 6:
        if not (f64 and targs[3] == targs[1] and targs[4] == 'false' and targs[5] == 'true'):
            raise GenError(f'class {c}: template arguments {targs}')
    elif len(targs) != 3 or f64:
        raise GenError(f'class {c}: template arguments {targs}')
    if args[0]['t'] != 'wf' or [a['v'] for a in args[4:8]] != ['dst', 'src0_base', 'src1_base', 's2']:
        raise GenError(f'class {c}: call arguments differ from the template')
    flags = FLAGS.get(args[2]['v'])
    if flags is None:
        raise GenError(f'class {c}: flags expression not recognised: {args[2]["v"]}')
    ctl_arg = args[3]
    ctl_expr = decls['controls']['init'] if ctl_arg == {'t': 'var', 'v': 'controls'} else ctl_arg['v']
    controls = CONTROLS.get(ctl_expr)
    if controls is None:
        raise GenError(f'class {c}: controls expression not recognised: {ctl_expr}')
    if f64:
        want = [
            {'k': 'decl', 'type': 'const bool', 'name': 'compatibility',
             'init': '(cu.arithmetic_flags() & RJ_ARITH_SEMANTICS_MASK) == RJ_ARITH_SEMANTICS_COMPATIBILITY'},
            {'k': 'decl', 'type': 'std::optional<uint64_t>', 'name': 'inline_c'},
            {'k': 'if', 'cond': '!src2.decoded_vgpr()', 'then': [
                {'k': 'assign', 'lhs': 'inline_c', 'op': '=',
                 'rhs': 'compatibility ? std::bit_cast<uint64_t>(double(std::bit_cast<float>(const_acc))) '
                        ': amdgpu::RegisterAccess(wf).read_scalar64(src2)'}]}]
        if rest != want or len(args) != 9 or args[8] != {'t': 'var', 'v': 'inline_c'}:
            raise GenError(f'class {c}: FP64 shape differs from the template')
        a_lanes = b_lanes = 'Glue.Mfma.lanesAll'
    else:
        if args[8] != {'t': 'expr', 'v': CONST_ARG}:
            raise GenError(f'class {c}: constant accumulator argument differs')
        if mixed:
            rf = decls['registers_for']['init']
            if not (isinstance(rf, dict) and rf.get('t') == 'lambda' and
                    REGS_FOR.match(rf['body'][0]['v'])):
                raise GenError(f'class {c}: registers_for differs')
            guard = [p for p in rest if p['k'] == 'guard']
            if guard != [{'k': 'guard', 'g': 'reject', 'v': {
                    'if': 'inst_.cbsz > 4 || inst_.blgp > 4', 'error': 'UnsupportedOperandValue'}}]:
                raise GenError(f'class {c}: mixed-format guard differs')
            if [a['v'] for a in args[9:]] != [ALL, ALL, 'registers_for(inst_.cbsz)',
                                              'registers_for(inst_.blgp)']:
                raise GenError(f'class {c}: mixed-format arguments differ')
            a_lanes = b_lanes = 'Glue.Mfma.lanesAll'
        else:
            if [a['v'] for a in args[9:]] != ['a_lanes', 'b_lanes'] or rec['guards']:
                raise GenError(f'class {c}: lane-mask arguments differ')
            a_lanes = lanes(decls['a_lanes']['init'], 'a', c)
            b_lanes = lanes(decls['b_lanes']['init'], 'b', c)
        known = {'controls', 'a_lanes', 'b_lanes', 'registers_for'}
        for p in rest:
            if p['k'] == 'decl' and p['name'] not in known:
                raise GenError(f'class {c}: unexpected declaration {p["name"]}')
            if p['k'] not in ('decl', 'guard'):
                raise GenError(f'class {c}: unexpected statement {p["k"]}')
    if entry not in frames:
        raise GenError(f'class {c}: no lean-rj-arith mirror {entry}')
    instr, ops, regs, _ = frames[entry]
    names = [n for n, _, _ in ops]
    want_ops = (['a', 'b', 'c'] if instr else ['controls', 'a', 'b', 'c'])
    if names != want_ops or regs.get('a') != factor or regs.get('b') != factor or regs.get('c') != result:
        raise GenError(f'class {c}: mirror frame {names} {regs} does not match F={factor} R={result}')
    if instr and controls in ('Glue.Mfma.ctlFormats', 'Glue.Mfma.ctlF64'):
        raise GenError(f'class {c}: instruction-flags frame with {controls}')
    name = form['display'][0]
    lean = (f'Glue.Mfma.denseForm {lean_str(name)} {lean_str(entry)}\n    RjArith.Api.{entry}\n'
            f'    (instr := {str(instr).lower()}) (factor := {factor}) (result := {result})'
            f' (mixed := {str(mixed).lower()}) (f64 := {str(f64).lower()})\n'
            f'    {flags} {controls} {a_lanes} {b_lanes}')
    return name, entry, lean


def sparse_form(c, rec, form, frames):
    parts = rec['parts']
    want = [
        ('cu', 'wf.cu()'), ('vb', 'wf.vgpr_alloc().base'), ('dst', DST),
        ('s0b', src_base('src0', 'Src0')), ('s1b', src_base('src1', 'Src1')),
        ('idx', src_base('src2', 'Src2')), ('controls', 'inst_.cbsz | (uint64_t(inst_.abid) << 3)')]
    if len(parts) != len(want) + 1:
        raise GenError(f'class {c}: sparse body has {len(parts)} statements')
    for i, (n, init) in enumerate(want):
        p = parts[i]
        if p['k'] != 'decl' or p['name'] != n or p.get('init') != init:
            raise GenError(f'class {c}: statement {i} is not the template ({n})')
    call = parts[-1]
    args = call['args']
    if (call['fn'] != 'amdgpu::arith::exec_sparse_matrix' or args[1]['t'] != 'entry' or
            [a['v'] for a in args[3:]] != ['controls', 'dst', 's0b', 's1b', 'idx'] or
            args[2]['v'] != 'cu.arithmetic_flags() | (wf.fp16_ovfl() ? RJ_ARITH_FP16_OVFL : 0)'):
        raise GenError(f'class {c}: sparse call differs from the template')
    a, b, d, index, lanes_ = (int(x) for x in call['targs'])
    if lanes_ != 64:
        raise GenError(f'class {c}: lanes {lanes_}')
    entry = args[1]['v']
    if entry not in frames:
        raise GenError(f'class {c}: no lean-rj-arith mirror {entry}')
    instr, ops, regs, _ = frames[entry]
    names = [n for n, _, _ in ops]
    if instr or names != ['controls', 'd', 'a', 'b', 'index'] or \
            (regs.get('d'), regs.get('a'), regs.get('b'), regs.get('index')) != (d, a, b, index):
        raise GenError(f'class {c}: mirror frame {names} {regs} does not match {call["targs"]}')
    name = form['display'][0]
    lean = (f'Glue.Mfma.sparseForm {lean_str(name)} {lean_str(entry)}\n    RjArith.Api.{entry}\n'
            f'    (aRegs := {a}) (bRegs := {b}) (dRegs := {d}) (idxRegs := {index})')
    return name, entry, lean


def generate(root, rjarith):
    inv = os.path.join(root, 'inventory', 'isa', 'cdna4')
    fam = json.load(open(os.path.join(inv, 'families.json')))
    classes = families_classes(fam)
    specs = {}
    for line in open(os.path.join(inv, 'execspec.jsonl')):
        r = json.loads(line)
        if r['id'] in classes:
            specs[r['id']] = r
    forms = {}
    for line in open(os.path.join(inv, 'forms.jsonl')):
        r = json.loads(line)
        if r['id'] in classes:
            forms[r['id']] = r
    frames = mirror_frames(rjarith)
    out, gen, hand = [], [], []
    for c in sorted(classes):
        rec = specs[c]
        if rec['roundtrip'] != 'exact':
            raise GenError(f'class {c}: ExecSpec roundtrip {rec["roundtrip"]}')
        if rec['shape'] == 'arith:exec_dense_fp_matrix':
            r = dense_form(c, rec, forms[c], frames)
        elif rec['shape'] == 'arith:exec_sparse_matrix':
            r = sparse_form(c, rec, forms[c], frames)
        else:
            raise GenError(f'class {c}: shape {rec["shape"]}')
        if r is None:
            hand.append(c)
            continue
        name, entry, lean = r
        gen.append(c)
        up = rec['upstream']
        out.append(f'/-- `{name}` (class {c}, `{rec["class"]}`),\n`{entry}`.\n\n'
                   f'Upstream: {up} @ {REV} -/\n'
                   f'def {lower_first(rec["class"])} : Form :=\n  {lean}\n')
    head = f'''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/mfma.py; do not edit (check with --check).
import RjIsa.Glue.Mfma
import RjArith.Api.MfmaFp
import RjArith.Api.IntegerMatrix

/-!
# cdna4 MFMA and SMFMAC forms (generated)

The {len(gen)} MFMA-family classes whose ExecSpec body is the dense (`exec_dense_fp_matrix`) or
sparse (`exec_sparse_matrix`) template, each a `Glue.Mfma.denseForm` or `Glue.Mfma.sparseForm` with
the class's entry mirror and per-class expressions. Hand bodies: {', '.join(map(str, hand))}.
-/

namespace RjIsa.Exec.Gen.Cdna4.Mfma

open RjIsa.Exec RjIsa.Exec.Cdna4

'''
    table = ['/-- The generated forms by class id. -/', 'def table : Nat → Option Form']
    for c in gen:
        table.append(f'  | {c} => some {lower_first(specs[c]["class"])}')
    table.append('  | _ => none\n')
    table.append('/-- The generated class ids. -/')
    table.append('def classes : List Nat :=\n  [' + wrap(gen) + ']\n')
    tail = 'end RjIsa.Exec.Gen.Cdna4.Mfma\n'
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


def families_classes(fam):
    if isinstance(fam, dict) and 'classes' in fam:
        fam = fam['classes']
    if isinstance(fam, dict):
        return {int(k) for k, v in fam.items() if (v if isinstance(v, str) else v.get('family')) == 'MFMA'}
    return {int(e['id']) for e in fam if e.get('family') == 'MFMA'}


def main():
    ap = argparse.ArgumentParser()
    here = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--root', default=here)
    ap.add_argument('--rjarith', default=None)
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    rjarith = a.rjarith or os.path.join(a.root, '.lake', 'packages', 'lean-rj-arith')
    try:
        text, gen, hand = generate(a.root, rjarith)
    except GenError as e:
        print(f'mfma.py: {e}', file=sys.stderr)
        return 1
    path = os.path.join(a.root, OUT)
    if a.check:
        old = open(path).read() if os.path.exists(path) else ''
        if old != text:
            print(f'mfma.py: {OUT} differs from the generator output', file=sys.stderr)
            return 1
        print(f'mfma.py: {OUT} up to date ({len(gen)} generated, hand {hand})')
        return 0
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)
    print(f'mfma.py: wrote {OUT} ({len(gen)} generated, hand {hand})')
    return 0


if __name__ == '__main__':
    sys.exit(main())
