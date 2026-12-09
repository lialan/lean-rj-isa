#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the U-VINT class descriptors (`RjIsa/Exec/Gen/Cdna4/Vint*.lean`).

Every class assigned `VINT` in `inventory/isa/cdna4/families.json` is one call of a shared
rj-arith glue helper (`execute_compare`, `execute_binary32`, ...). For each class this reads its
ExecSpec record (`inventory/isa/cdna4/execspec.jsonl`, body `impl`) and emits a
`RjIsa.Exec.Vint.Spec`: the helper (`Shape`), the Wave64 entry point, the modifier
expression, the operand slots (positions in the decoder's `src_operands_`/`dst_operands_`,
parsed from the generated cdna4 constructor under `$RJ`) and the commit.

Compare entry points become `CmpMirror` descriptors, read from the lean-rj-arith definition of the
entry (`.lake/packages/lean-rj-arith/RjArith/Api/*.lean`); each comes with an `rfl` theorem that
the descriptor's mirror is that entry.

Usage:
  python3 -I tools/exec_gen/vint.py            # write the modules
  python3 -I tools/exec_gen/vint.py --check    # regenerate and compare (CI)
"""

import argparse
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
INV = os.path.join(ROOT, 'inventory', 'isa', 'cdna4')
API = os.path.join(ROOT, '.lake', 'packages', 'lean-rj-arith', 'RjArith', 'Api')
OUT = os.path.join(ROOT, 'RjIsa', 'Exec', 'Gen', 'Cdna4')
PIN = 'e74d2436'

# Generated modules: name -> predicate on (encoding, shape).
MODULES = [
    ('VintCmpVopc', lambda enc, shape: 'compare' in shape and enc == 'VOPC'),
    ('VintCmpVop3', lambda enc, shape: 'compare' in shape and enc != 'VOPC'),
    ('VintAlu', lambda enc, shape: 'compare' not in shape),
]

ALU_BITS = {
    'RJ_ARITH_ALU_CLAMP': 'aluClamp', 'RJ_ARITH_ALU_ABS_A': 'aluAbsA', 'RJ_ARITH_ALU_ABS_B': 'aluAbsB',
    'RJ_ARITH_ALU_NEG_A': 'aluNegA', 'RJ_ARITH_ALU_NEG_B': 'aluNegB', 'RJ_ARITH_ALU_HIGH_A': 'aluHighA',
    'RJ_ARITH_ALU_HIGH_B': 'aluHighB', 'RJ_ARITH_ALU_HIGH_C': 'aluHighC', 'RJ_ARITH_ALU_HIGH_D': 'aluHighD',
}
VALU_ENCODINGS = {'VOP1', 'VOP2', 'VOPC', 'VOP3', 'VOP3SDST', 'VOP3P'}
MODIFIER_ENCODINGS = {'VOP1', 'VOP2', 'VOPC'}
AF = 'wf.cu().arithmetic_flags()'
FP_FLAGS = 'wf.cu().arithmetic_flags() | (wf.dx10_clamp() ? 0 : RJ_ARITH_FP_DX10_CLAMP_OFF)'


class GenError(Exception):
    pass


def load_jsonl(path):
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def api_defs():
    """Entry name -> the text of its lean-rj-arith mirror definition (one line)."""
    defs = {}
    for fn in sorted(glob.glob(os.path.join(API, '*.lean'))):
        with open(fn) as f:
            lines = f.read().split('\n')
        i = 0
        while i < len(lines):
            m = re.match(r'^def (rj_arith_\w+) : Mirror :=(.*)$', lines[i])
            if not m:
                i += 1
                continue
            body = [m.group(2).strip()]
            j = i + 1
            while j < len(lines) and lines[j].startswith('  '):
                body.append(lines[j].strip())
                j += 1
            defs[m.group(1)] = ' '.join(b for b in body if b)
            i = j
    return defs


def constructor_slots(rj, ctor):
    """`src_operands_[k] = &name;` / `dst_operands_[k] = &name;` of a generated constructor."""
    path, line = ctor.rsplit(':', 1)
    full = os.path.join(rj, '..', '..', path)
    with open(full) as f:
        lines = f.read().split('\n')
    src, dst = {}, {}
    i = int(line) - 1
    while i < len(lines) and not lines[i].startswith('}'):
        m = re.match(r'\s*(src|dst)_operands_\[(\d+)\] = &(\w+);', lines[i])
        if m:
            (src if m.group(1) == 'src' else dst).setdefault(m.group(3), int(m.group(2)))
        i += 1
    return src, dst


class Cls:
    def __init__(self, form, spec, rj, defs):
        self.id = form['id']
        self.form = form
        self.spec = spec
        self.defs = defs
        self.src, self.dst = constructor_slots(rj, form['constructor'])
        self.env = {}
        self.theorems = []

    # -- operands --------------------------------------------------------------------------
    def slot(self, name, write=False):
        order = (self.dst, self.src) if write else (self.src, self.dst)
        for table, kind in zip(order, ('dst', 'src') if write else ('src', 'dst')):
            if name in table:
                return f'(.{kind} {table[name]})'
        raise GenError(f'{self.id}: operand {name} not in the constructor lists')

    def op(self, arg, write=False):
        if arg['t'] == 'op':
            return self.slot(arg['v'], write)
        if arg['t'] == 'expr' and re.fullmatch(r'&\w+', arg['v']):
            return self.slot(arg['v'][1:], write)
        raise GenError(f'{self.id}: not an operand: {arg}')

    # -- modifier words --------------------------------------------------------------------
    def cond(self, s):
        s = s.strip()
        if s == 'inst_.clamp':
            return '.clamp', 1
        m = re.fullmatch(r'\(inst_\.(abs|neg) & (\d+)\)', s)
        if m:
            return '.' + m.group(1), int(m.group(2))
        m = re.fullmatch(r'\((?:opsel|amdgpu::vop3_opsel\(inst_\)) & (\d+)\)', s)
        if m:
            return '.opsel', int(m.group(1))
        raise GenError(f'{self.id}: modifier condition {s!r}')

    def term(self, bit, cond):
        f, mask = self.cond(cond)
        return f'.bit {f} {mask} {ALU_BITS[bit]}'

    def terms_of_expr(self, s):
        s = s.strip()
        if s in ('0', '0u'):
            return []
        if s == 'modifiers':
            return self.env['modifiers']
        if s == '(inst_.omod << 6) | (inst_.abs << 3) | inst_.neg':
            return ['.bitop3']
        m = re.fullmatch(r'(.*) \? (RJ_ARITH_ALU_\w+) : 0u?', s)
        if m:
            c = m.group(1).strip()
            if c.startswith('(') and c.endswith(')') and c.count('(') == 1:
                pass
            return [self.term(m.group(2), c)]
        raise GenError(f'{self.id}: modifier expression {s!r}')

    def mods(self, arg):
        if arg['t'] in ('lit', 'var', 'expr'):
            return self.terms_of_expr(arg['v'])
        raise GenError(f'{self.id}: modifier argument {arg}')

    def lean_terms(self, ts):
        return '[' + ', '.join(ts) + ']'

    # -- environment -----------------------------------------------------------------------
    def scan(self):
        for p in self.spec['parts']:
            k = p['k']
            if k == 'modifiers':
                ts = []
                for t in p['terms']:
                    if 'lit' in t:
                        if t['lit'] not in ('0', '0u'):
                            raise GenError(f'{self.id}: modifier literal {t}')
                        continue
                    ts.append(self.term(t['bit'], t['if']))
                if p.get('op') == '|=':
                    self.env['modifiers'] = self.env['modifiers'] + ts
                else:
                    self.env['modifiers'] = ts
            elif k == 'decl':
                name, init = p['name'], p.get('init')
                if name == 'modifiers':
                    self.env['modifiers'] = self.terms_of_expr(init)
                else:
                    self.env[name] = init
            elif k == 'assign':
                if p['lhs'] != 'modifiers' or p['op'] != '|=':
                    raise GenError(f'{self.id}: assignment {p}')
                self.env['modifiers'] = self.env['modifiers'] + self.terms_of_expr(p['rhs'])

    def main_call(self):
        calls = [p for p in self.spec['parts'] if p['k'] == 'call']
        if not calls:
            raise GenError(f'{self.id}: no call')
        return calls[-1]

    # -- commits ---------------------------------------------------------------------------
    def commit_calls(self, lam):
        out = []
        for c in lam['body']:
            if c['k'] == 'decl':
                continue
            if c['k'] != 'call':
                raise GenError(f'{self.id}: commit part {c}')
            if c['fn'] == 'commit_result':
                out += self.commit_calls(self.env['commit_result'])
            else:
                out.append(c)
        return out

    def commit(self, arg):
        lam = arg if arg['t'] == 'lambda' else self.env[arg['v']]
        calls = self.commit_calls(lam)
        fns = [c['fn'] for c in calls]
        if fns == ['wf.set_vcc_mask']:
            return '.vcc', '(.dst 0)'
        if fns == ['wf.set_vcc_mask', 'wf.set_exec']:
            return '.vccExec', '(.dst 0)'
        if fns == ['amdgpu::write_wave_mask_scalar']:
            return '.sdst', self.op(calls[0]['args'][0], True)
        if fns == ['amdgpu::write_wave_mask_scalar', 'wf.set_exec']:
            return '.sdstExec', self.op(calls[0]['args'][0], True)
        raise GenError(f'{self.id}: commit {fns}')

    # -- helpers ---------------------------------------------------------------------------
    @staticmethod
    def entry64(args):
        es = [a['v'] for a in args if a['t'] == 'entry']
        if len(es) != 2:
            raise GenError(f'entries {es}')
        return es[1]

    def check_flags(self, arg, want):
        if arg['v'] != want:
            raise GenError(f'{self.id}: flags {arg["v"]!r}')

    def cmp_mirror(self, entry):
        d = self.defs.get(entry)
        if d is None:
            raise GenError(f'{self.id}: no lean-rj-arith mirror {entry}')
        pats = [
            (r'CompareInt\.mirrorWave64 (\.\w+) (true|false) (\.\w+)', '.int {} {} {}'),
            (r'CompareFp\.classMirrorWave64 (\.\w+)', '.cls {}'),
            (r'CompareFp\.constantMirrorWave64 (true|false) (\.\w+)', '.const {} {}'),
            (r'CompareFpArch\.gfx950MirrorWave64 (\.\w+) (\.\w+)', '.fp {} {}'),
            (r'CompareFpArch\.gfx950ConstantMirrorWave64 (true|false) (\.\w+)', '.fpConst {} {}'),
        ]
        for pat, fmt in pats:
            m = re.fullmatch(pat, d)
            if m:
                desc = '(' + fmt.format(*m.groups()) + ')'
                self.theorems.append(
                    f'theorem c{self.id}_mirror : cmpMirror {desc} = Api.{entry} := rfl')
                return desc
        raise GenError(f'{self.id}: compare mirror {d!r}')

    def bytes_arg(self, arg):
        v = arg['v']
        if v in ('0xF', '0xf'):
            return '.full'
        m = re.fullmatch(r'\(opsel & (\d+)\) \? 0xC : 0x3', v)
        if m:
            return f'(.opselHalf {m.group(1)})'
        if v == 'modifiers & RJ_ARITH_ALU_HIGH_D ? 0xC : 0xF':
            return '.highD'
        raise GenError(f'{self.id}: byte selection {v!r}')

    # -- shapes ----------------------------------------------------------------------------
    def build(self):
        self.scan()
        call = self.main_call()
        fn = call['fn'].replace('amdgpu::arith::', '').replace('amdgpu::', '')
        args = call['args']
        targs = call.get('targs', [])
        shape = self.spec['shape']
        if shape.startswith('shared:execute_v_nop'):
            return '"none"', '.nop'
        if shape.startswith('shared:execute_v_clrexcp'):
            return '"none"', '.clrexcp'
        if fn == 'execute_compare':
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            bits_a = int(targs[0])
            bits_b = int(targs[1]) if len(targs) > 1 else bits_a
            m = self.cmp_mirror(e)
            const = args[7]['v']
            if (const == 'true') != m.startswith('(.const'):
                raise GenError(f'{self.id}: constant {const} vs {m}')
            commit, sd = self.commit(args[8])
            return e, (f'.cmp {m} {bits_a} {bits_b} {self.lean_terms(self.mods(args[4]))} '
                       f'{self.op(args[5])} {self.op(args[6])} {commit} {sd}')
        if fn == 'execute_float_compare':
            e = self.entry64(args)
            self.check_flags(args[3], FP_FLAGS)
            m = self.cmp_mirror(e)
            const = args[7]['v']
            want = ('!amdgpu::arith::gfx950_constant_compare_reads_inputs(wf.cu().arithmetic_flags(), '
                    'wf.dx10_clamp())')
            if m.startswith('(.fpConst') != (const == want) or (const not in ('false', want)):
                raise GenError(f'{self.id}: float constant {const} vs {m}')
            if len(args) != 11 or args[9]['v'] != 'exec_mask' or args[10]['v'] != 'false' or \
                    self.env.get('exec_mask') != 'wf.exec()':
                raise GenError(f'{self.id}: float compare exec arguments')
            commit, sd = self.commit(args[8])
            return e, (f'.fcmp {m} {int(targs[0])} {self.lean_terms(self.mods(args[4]))} '
                       f'{self.op(args[5])} {self.op(args[6])} {commit} {sd}')
        if fn == 'execute_unary32':
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            if len(args) > 7 and args[7]['v'] not in ('0xF',):
                raise GenError(f'{self.id}: unary source bytes')
            db = self.bytes_arg(args[8]) if len(args) > 8 else '.full'
            return e, (f'.unary Api.{e} {self.lean_terms(self.mods(args[4]))} '
                       f'{self.op(args[5], True)} {self.op(args[6])} {db}')
        if fn == 'execute_move32':
            return 'rj_arith_v_mov_b32_w64', \
                f'.unary Api.rj_arith_v_mov_b32_w64 [] {self.op(args[2], True)} {self.op(args[3])} .full'
        if fn == 'execute_screen_partition':
            e = 'rj_arith_v_screen_partition_4se_b32_w64'
            return e, f'.unary Api.{e} [] {self.op(args[2], True)} {self.op(args[3])} .full'
        if fn == 'execute_binary32':
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            if len(args) != 8:
                raise GenError(f'{self.id}: binary32 extra arguments')
            return e, (f'.binary Api.{e} {self.lean_terms(self.mods(args[4]))} '
                       f'{self.op(args[5], True)} {self.op(args[6])} {self.op(args[7])}')
        if fn == 'execute_ternary32':
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            mods = self.lean_terms(self.mods(args[4]))
            ops = f'{self.op(args[5], True)} {self.op(args[6])} {self.op(args[7])} {self.op(args[8])}'
            if 'try_cdna4_perm_b32' in shape:
                return e, f'.perm {mods} {ops}'
            ab = self.bytes_arg(args[9]) if len(args) > 9 else '.full'
            bb = self.bytes_arg(args[10]) if len(args) > 10 else '.full'
            if len(args) > 11 and (args[11]['v'] != '~uint64_t { 0 }' or args[12]['v'] != '0'):
                raise GenError(f'{self.id}: ternary source mask or negations')
            cb = 'false'
            if len(args) > 13:
                if args[13]['v'] != 'amdgpu::vop3_opsel(inst_) & 3u':
                    raise GenError(f'{self.id}: count byte {args[13]}')
                cb = 'true'
            return e, f'.ternary Api.{e} {mods} {ops} {ab} {bb} {cb}'
        if fn == 'execute_integer16':
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            n = int(targs[0])
            zh = targs[1] if len(targs) > 1 else 'false'
            full = targs[2] if len(targs) > 2 else 'false'
            srcs = [self.op(a) for a in args[6:]]
            if len(srcs) != n:
                raise GenError(f'{self.id}: integer16 sources')
            srcs += ['(.src 0)'] * (3 - n)
            return e, (f'.int16 Api.{e} {self.lean_terms(self.mods(args[4]))} {n} {zh} {full} '
                       f'{self.op(args[5], True)} {" ".join(srcs)}')
        if fn == 'execute_carry32':
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            if targs[1] != 'false':
                raise GenError(f'{self.id}: MaskCarry')
            ci = self.env['input_carry']
            cin = {'0u': '.zero', 'wf.exec() ? wf.vcc() : 0u': '.vcc'}.get(ci)
            if cin is None:
                m = re.fullmatch(r'wf\.exec\(\) \? amdgpu::read_wave_mask_scalar\((\w+), wf\) : 0u', ci)
                if not m:
                    raise GenError(f'{self.id}: carry-in {ci!r}')
                cin = f'(.sgpr {self.slot(m.group(1))})'
            if (cin == '.zero') != (targs[0] == 'false'):
                raise GenError(f'{self.id}: WithCarry vs carry-in')
            commit, sd = self.commit(args[9])
            return e, (f'.carry Api.{e} {self.lean_terms(self.mods(args[4]))} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {self.op(args[7])} {cin} {commit} {sd}')
        if fn == 'execute_conditional':
            e = self.entry64(args)
            self.check_flags(args[4], AF)
            if targs != ['false'] or 'exec_zero' not in self.spec['guards']:
                raise GenError(f'{self.id}: conditional')
            cv = args[9]['v']
            if cv == 'wf.vcc_mask()':
                cond = '.vcc'
            else:
                m = re.fullmatch(r'amdgpu::read_wave_mask_scalar\((\w+), wf\)', cv)
                if not m:
                    raise GenError(f'{self.id}: condition {cv!r}')
                cond = f'(.sgpr {self.slot(m.group(1))})'
            return e, (f'.cndmask Api.{e} {self.lean_terms(self.mods(args[5]))} '
                       f'{self.op(args[6], True)} {self.op(args[7])} {self.op(args[8])} {cond}')
        if fn in ('execute_shift64', 'execute_shift_add64'):
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            ops = ' '.join([self.op(args[5], True)] + [self.op(a) for a in args[6:]])
            kind = '.shift64' if fn == 'execute_shift64' else '.shiftAdd64'
            return e, f'{kind} Api.{e} {self.lean_terms(self.mods(args[4]))} {ops}'
        if fn == 'execute_mad64':
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            commit, sd = self.commit(args[9])
            if commit != '.sdst':
                raise GenError(f'{self.id}: mad64 commit {commit}')
            return e, (f'.mad64 Api.{e} {self.lean_terms(self.mods(args[4]))} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {self.op(args[7])} {self.op(args[8])} {sd}')
        if fn == 'execute_pair_move':
            if targs != ['false'] or args[1]['v'] != '0' or args[4]['v'] != 'nullptr':
                raise GenError(f'{self.id}: pair move')
            return 'rj_arith_v_mov_b64_w64', f'.pairMove {self.op(args[2], True)} {self.op(args[3])}'
        if fn == 'execute_qsad':
            e = self.entry64(args)
            self.check_flags(args[3], AF)
            return e, (f'.qsad Api.{e} {self.lean_terms(self.mods(args[4]))} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {self.op(args[7])} {self.op(args[8])} {args[9]["v"]}')
        if fn == 'execute_read_lane':
            first = targs[0]
            if first == 'true':
                return 'rj_arith_v_readfirstlane_b32_w64', \
                    f'.readLane true {self.op(args[2], True)} {self.op(args[3])} (.src 0)'
            m = re.fullmatch(r'amdgpu::RegisterAccess\(wf\)\.read_scalar\((\w+)\)', self.env['lane'])
            if not m:
                raise GenError(f'{self.id}: lane {self.env["lane"]!r}')
            return 'rj_arith_v_readlane_b32_w64', \
                f'.readLane false {self.op(args[2], True)} {self.op(args[3])} {self.slot(m.group(1))}'
        if fn == 'execute_write_lane':
            return 'rj_arith_v_writelane_b32_w64', \
                f'.writeLane {self.op(args[2], True)} {self.op(args[3])} {self.op(args[4])}'
        if fn == 'execute_swap':
            if targs != ['false']:
                raise GenError(f'{self.id}: half swap')
            return 'rj_arith_v_swap_b32_w64', f'.swap {self.op(args[2], True)} {self.op(args[3], True)}'
        if fn == 'execute_permlane_swap':
            return f'rj_arith_v_permlane{targs[0]}_swap_b32_w64', \
                f'.permlaneSwap {targs[0]} {self.op(args[2], True)} {self.op(args[3], True)}'
        if fn == 'execute_ds_permute':
            e = self.entry64(args)
            if targs[1] != 'false' or self.env.get('offset') != 'inst_.offset0 | (inst_.offset1 << 8)':
                raise GenError(f'{self.id}: ds permute')
            if (targs[0] == 'true') != ('bpermute' in e):
                raise GenError(f'{self.id}: ds permute direction')
            return e, f'.dsPermute Api.{e} {self.op(args[4], True)} {self.op(args[5])} {self.op(args[6])}'
        if fn == 'execute_ds_swizzle':
            if self.env.get('offset') != 'inst_.offset0 | (inst_.offset1 << 8)':
                raise GenError(f'{self.id}: ds swizzle offset')
            return 'rj_arith_ds_swizzle_b32_w64', f'.dsSwizzle {self.op(args[2], True)} {self.op(args[3])}'
        raise GenError(f'{self.id}: unhandled helper {fn} ({shape})')

    def lean(self):
        entry, shape = self.build()
        f = self.form
        enc = f['encoding']
        name = f'{f["mnemonic"].lower()}_{enc.lower()}'
        mod = '.dppSdwa' if enc in MODIFIER_ENCODINGS and shape not in ('.nop', '.clrexcp') else '.plain'
        valu = 'true' if enc in VALU_ENCODINGS else 'false'
        entry = entry.strip('"')
        up = self.spec['upstream']
        doc = (f'/-- `{f["class"]}::execute_impl` ({self.spec["shape"]}).\n\n'
               f'Upstream: {up} @ {PIN} -/')
        body = (f'def c{self.id} : Spec where\n'
                f'  name := "{name}"\n  entry := "{entry}"\n  isValu := {valu}\n  vskip := true\n'
                f'  modPath := {mod}\n  shape := {shape}')
        return '\n'.join([doc, body] + self.theorems)


HEADER = '''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/vint.py from inventory/isa/cdna4/execspec.jsonl; do not edit.
import RjIsa.Exec.Hand.Cdna4.Vint.Spec

/-!
# U-VINT descriptors: {what}

{count} classes. Each `cN` is the descriptor of cdna4 class `N`
(`RjIsa.Exec.Vint.Spec`); compare descriptors come with the `rfl` proof that their
mirror is the class's Wave64 entry point. `specs` lists them for `RjIsa.Exec.Families.Vint`.
-/

namespace RjIsa.Exec.Gen.Cdna4.{module}

open RjIsa.Exec.Vint RjIsa.Glue RjArith
'''

WHAT = {
    'VintCmpVopc': 'VOPC compares',
    'VintCmpVop3': 'VOP3 compares',
    'VintAlu': 'integer, bit, move and lane-transfer forms',
}


def generate(rj):
    fam = json.load(open(os.path.join(INV, 'families.json')))['classes']
    ids = sorted(int(k) for k, v in fam.items() if v == 'VINT')
    forms = {r['id']: r for r in load_jsonl(os.path.join(INV, 'forms.jsonl'))}
    specs = {r['id']: r for r in load_jsonl(os.path.join(INV, 'execspec.jsonl')) if r['body'] == 'impl'}
    defs = api_defs()
    groups = {name: [] for name, _ in MODULES}
    for i in ids:
        f, s = forms[i], specs[i]
        cls = Cls(f, s, rj, defs)
        text = cls.lean()
        for name, pred in MODULES:
            if pred(f['encoding'], s['shape']):
                groups[name].append((i, text))
                break
    files = {}
    for name, items in groups.items():
        out = [HEADER.format(module=name, what=WHAT[name], count=len(items))]
        for _, text in items:
            out.append(text + '\n')
        out.append('/-- The descriptors of this module, by class id. -/')
        out.append('def specs : List (Nat × Spec) := [')
        out.append(',\n'.join(f'  ({i}, c{i})' for i, _ in items) + ']')
        out.append(f'\nend RjIsa.Exec.Gen.Cdna4.{name}\n')
        files[os.path.join(OUT, name + '.lean')] = '\n'.join(out)
    files[os.path.join(OUT, 'VintIndex.lean')] = index_module(groups)
    return files


INDEX_HEADER = '''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/vint.py from inventory/isa/cdna4/execspec.jsonl; do not edit.
{imports}

/-!
# U-VINT descriptor index

The descriptors of `RjIsa.Exec.Gen.Cdna4.Vint*` grouped by `class id / {width}`, so that a table
lookup walks one bucket: proofs that evaluate `RjIsa.Exec.Table.forms` (`rfl`, `decide`) pass
through this family for every class after it.
-/

namespace RjIsa.Exec.Gen.Cdna4.VintIndex

open RjIsa.Exec.Vint
'''

BUCKET = 32


def index_module(groups):
    where = {i: name for name, items in groups.items() for i, _ in items}
    buckets = {}
    for i in sorted(where):
        buckets.setdefault(i // BUCKET, []).append(i)
    out = [INDEX_HEADER.format(
        imports='\n'.join(f'import RjIsa.Exec.Gen.Cdna4.{name}' for name in groups),
        width=BUCKET)]
    out.append(f'/-- The descriptors with `class id / {BUCKET} = b`, by class id. -/')
    out.append('def bucket : Nat → List (Nat × Spec)')
    for b, ids in sorted(buckets.items()):
        out.append(f'  | {b} => [\n' + ',\n'.join(f'    ({i}, {where[i]}.c{i})' for i in ids) + ']')
    out.append('  | _ => []')
    out.append('\nend RjIsa.Exec.Gen.Cdna4.VintIndex\n')
    return '\n'.join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--check', action='store_true', help='compare instead of writing')
    ap.add_argument('--rj', default=os.environ.get(
        'RJ', os.path.expanduser('~/rj-arith-upstream/rocm-systems/emulation/rocjitsu')))
    a = ap.parse_args()
    try:
        files = generate(a.rj)
    except GenError as e:
        print(f'vint.py: {e}', file=sys.stderr)
        return 1
    bad = 0
    for path, text in files.items():
        if a.check:
            old = open(path).read() if os.path.exists(path) else None
            if old != text:
                print(f'vint.py: {os.path.relpath(path, ROOT)} is stale', file=sys.stderr)
                bad += 1
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, 'w') as f:
                f.write(text)
    if not a.check:
        print(f'vint.py: wrote {len(files)} modules')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
