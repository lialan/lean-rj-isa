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

With `--arch cdna5` it generates the gfx1250 descriptors instead
(`RjIsa/Exec/Families/Cdna5/Gen/Vint*.lean`, `RjIsa.Exec.Cdna5.Vint.Spec`): the same helper calls
with their Wave32 entry points, plus how `execute_impl` dispatches to `execute_modifier_impl`
and the static choices of that DPP16/DPP8 body (ExecSpec body `modifier`): the staged source, its
byte selection, the `apply_source_modifiers` calls and the write-mask scope. The narrowing of the
compare and carry commits in those bodies is checked, not encoded (the interpreter applies it).
A few classes have hand-written C++ bodies (`shape: hand`); their descriptors are chosen by
mnemonic after checking the body text under `$RJ`.

Usage:
  python3 -I tools/exec_gen/vint.py            # write the modules
  python3 -I tools/exec_gen/vint.py --check    # regenerate and compare (CI)
  python3 -I tools/exec_gen/vint.py --arch cdna5 [--check]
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


# == cdna5 ====================================================================================

INV5 = os.path.join(ROOT, 'inventory', 'isa', 'cdna5')
OUT5 = os.path.join(ROOT, 'RjIsa', 'Exec', 'Families', 'Cdna5', 'Gen')
NS5 = 'RjIsa.Exec.Families.Cdna5.Gen'
DISPATCH5 = {'modifier_dispatch_dpp_dpp8': '.dpp', 'modifier_dispatch_dpp': '.dpp16'}
# Fast paths a `return_if` guard may take before the helper call; each publishes what the helper
# would (checked by the O1 corpus, not here).
FAST_PATHS5 = ('amdgpu::arith::try_move_vgpr_half', 'amdgpu::arith::try_cndmask_inplace_ones',
               'amdgpu::arith::try_vop2_logic<', 'amdgpu::arith::try_add_shift2')
MOV32 = 'rj_arith_v_mov_b32_w32'
DPP_IF = 'inst_.src0 == amdgpu::SRC_DPP'
BYTE_MASK5 = r'amdgpu::true16_source_byte_mask\(amdgpu::vop3_opsel\(inst_\), (\d)\)'
FIXED_ENTRY5 = {
    'execute_pair_move': 'rj_arith_v_mov_b64_w32',
    'execute_write_lane': 'rj_arith_v_writelane_b32_w32',
    'execute_permlane_swap': 'rj_arith_v_permlane16_swap_b32_w32',
    'execute_ds_swizzle': 'rj_arith_ds_swizzle_b32_w32',
}
# Hand-written bodies: mnemonic -> (strings the C++ body must contain, shape builder).
HAND_PERM = {'V_PERMLANE_BCAST_B32': '.bcast', 'V_PERMLANE_UP_B32': '.up',
             'V_PERMLANE_DOWN_B32': '.down', 'V_PERMLANE_XOR_B32': '.xor'}


def api_modules():
    """Entry name -> the lean-rj-arith module defining its mirror."""
    mods = {}
    for fn in sorted(glob.glob(os.path.join(API, '*.lean'))):
        mod = 'RjArith.Api.' + os.path.splitext(os.path.basename(fn))[0]
        with open(fn) as f:
            for line in f:
                m = re.match(r'^def (rj_arith_\w+) : Mirror :=', line)
                if m:
                    mods.setdefault(m.group(1), mod)
    return mods


def cxx_text(rj, upstream):
    """The C++ lines `path:a-b` cites."""
    path, lines = upstream.rsplit(':', 1)
    a, b = (int(x) for x in lines.split('-'))
    with open(os.path.join(rj, '..', '..', path)) as f:
        return '\n'.join(f.read().split('\n')[a - 1:b])


def split_or(s):
    """Top-level `|` operands of a C++ expression."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        if ch == '|' and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    out.append(cur.strip())
    return out


def strip_parens(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        depth = 0
        for k, ch in enumerate(s):
            depth += ch == '('
            depth -= ch == ')'
            if depth == 0 and k < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s


def calls_in(parts):
    """The calls of a part list, `if` branches included."""
    out = []
    for p in parts:
        if p['k'] == 'call':
            out.append(p)
        elif p['k'] == 'if':
            out += calls_in(p.get('then', [])) + calls_in(p.get('else', []))
    return out


class Cls5:
    """One cdna5 VINT class: its impl (and modifier) ExecSpec records."""

    def __init__(self, form, impl, mod, rj, apis):
        self.id = form['id']
        self.form = form
        self.impl = impl
        self.mod = mod
        self.rj = rj
        self.apis = apis
        self.imports = set()
        self.src, self.dst = constructor_slots(rj, form['constructor'])
        self.env = {}

    def err(self, msg):
        return GenError(f'cdna5 {self.id} {self.form["mnemonic"]}: {msg}')

    # -- operands --------------------------------------------------------------------------
    def slot(self, name, write=False):
        order = ((self.dst, 'dst'), (self.src, 'src')) if write else ((self.src, 'src'), (self.dst, 'dst'))
        for table, kind in order:
            if name in table:
                return f'(.{kind} {table[name]})'
        raise self.err(f'operand {name} not in the constructor lists')

    def op(self, arg, write=False):
        t, v = arg['t'], arg.get('v')
        if t == 'op':
            return self.slot(v, write)
        if t == 'expr' and re.fullmatch(r'&\w+', v):
            return self.slot(v[1:], write)
        if t == 'var':
            m = re.fullmatch(r'amdgpu::e32_word_operand\((\w+)\)', str(self.env.get(v)))
            if m:
                s = self.slot(m.group(1), write)
                return s.replace('(.dst ', '(.dstWord ').replace('(.src ', '(.srcWord ')
        raise self.err(f'not an operand: {arg}')

    def mirror(self, entry):
        if entry not in self.apis:
            raise self.err(f'no lean-rj-arith mirror {entry}')
        self.imports.add(self.apis[entry])
        return f'Api.{entry}'

    # -- modifier words --------------------------------------------------------------------
    def term(self, bit, cond):
        if bit not in ALU_BITS:
            raise self.err(f'modifier bit {bit}')
        b = ALU_BITS[bit]
        c = strip_parens(cond)
        if c == 'inst_.clamp':
            return f'.bit .clamp 1 {b}'
        m = re.fullmatch(r'inst_\.(abs|neg) & (\d+)u?', c)
        if m:
            return f'.bit .{m.group(1)} {m.group(2)} {b}'
        m = re.fullmatch(r'(?:opsel|amdgpu::vop3_opsel\(inst_\)) & (\d+)u?', c)
        if m:
            return f'.bit .opsel {m.group(1)} {b}'
        m = re.fullmatch(r'amdgpu::e32_packed_vgpr_operand\((\w+)\) && \((\w+)\.encoding_value\(\) & 0x80\)', c)
        if m and m.group(1) == m.group(2):
            return f'.e32High {self.slot(m.group(1))} {b}'
        raise self.err(f'modifier condition {cond!r}')

    def terms_of_expr(self, s):
        s = s.strip()
        if s in ('0', '0u'):
            return []
        if s == 'modifiers':
            return self.env['modifiers']
        if s == '(inst_.omod << 6) | (inst_.abs << 3) | inst_.neg':
            return ['.bitop3']
        m = re.fullmatch(r'amdgpu::vop3_opsel\(inst_\) & (\d+)u?', s)
        if m:
            return [f'.opselBits {m.group(1)}']
        out = []
        for t in split_or(s):
            m = re.fullmatch(r'(.*) \? (RJ_ARITH_ALU_\w+) : 0u?', strip_parens(t))
            if not m:
                raise self.err(f'modifier expression {s!r}')
            out.append(self.term(m.group(2), m.group(1)))
        return out

    def mods(self, arg):
        if arg['t'] in ('lit', 'var', 'expr'):
            return '[' + ', '.join(self.terms_of_expr(arg['v'])) + ']'
        raise self.err(f'modifier argument {arg}')

    def bytes_arg(self, arg):
        v = arg['v']
        if v in ('0xF', '0xf'):
            return '(.const 0xF)'
        m = re.fullmatch(r'modifiers & (RJ_ARITH_ALU_\w+) \? 0xC : 0x3', v)
        if m:
            return f'(.mods {ALU_BITS[m.group(1)]} 0xC 0x3)'
        m = re.fullmatch(r'\(opsel & (\d+)\) \? 0xC : 0x3', v)
        if m:
            return f'(.opsel {m.group(1)} 0xC 0x3)'
        raise self.err(f'byte selection {v!r}')

    # -- environment -----------------------------------------------------------------------
    def scan(self, parts):
        self.env = {}
        for p in parts:
            k = p['k']
            if k == 'modifiers':
                ts = []
                for t in p['terms']:
                    if 'lit' in t:
                        if t['lit'] not in ('0', '0u'):
                            raise self.err(f'modifier literal {t}')
                        continue
                    ts.append(self.term(t['bit'], t['if']))
                self.env['modifiers'] = (self.env['modifiers'] + ts) if p.get('op') == '|=' else ts
            elif k == 'decl':
                name, init = p['name'], p.get('init')
                if name == 'modifiers':
                    self.env['modifiers'] = self.terms_of_expr(init)
                else:
                    self.env[name] = init if init is not None else p.get('ctor')
            elif k == 'assign' and p['lhs'] == 'modifiers':
                if p['op'] != '|=':
                    raise self.err(f'assignment {p}')
                self.env['modifiers'] = self.env['modifiers'] + self.terms_of_expr(p['rhs'])

    @staticmethod
    def main_call(parts):
        calls = [p for p in parts if p['k'] == 'call' and
                 (p['fn'].startswith('amdgpu::arith::') or p['fn'].startswith('amdgpu::execute_v_'))]
        return calls[-1] if calls else None

    # -- commits ---------------------------------------------------------------------------
    def commit(self, arg):
        lam = arg if arg['t'] == 'lambda' else self.env.get(arg['v'])
        if not isinstance(lam, dict) or lam.get('t') != 'lambda':
            raise self.err(f'commit {arg}')
        calls = []
        for c in lam['body']:
            if c['k'] == 'decl' or (c['k'] == 'if' and c['cond'] == DPP_IF):
                continue
            if c['k'] != 'call':
                raise self.err(f'commit part {c}')
            calls.append(c)
        fns = [c['fn'] for c in calls]
        if fns == ['wf.set_vcc_mask']:
            return '.vcc (.dst 0)'
        if fns == ['wf.set_exec']:
            return '.exec (.dst 0)'
        if fns == ['amdgpu::write_wave_mask_scalar']:
            return f'.sdst {self.op(calls[0]["args"][0], True)}'
        raise self.err(f'commit {fns}')

    # -- helpers ---------------------------------------------------------------------------
    def entry32(self, args):
        es = [a['v'] for a in args if a['t'] == 'entry']
        if len(es) != 2 or not es[0].endswith('_w32'):
            raise self.err(f'entries {es}')
        return es[0]

    def flags(self, arg):
        if arg != {'t': 'flags', 'v': AF}:
            raise self.err(f'flags {arg}')

    def nargs(self, args, *ns):
        if len(args) not in ns:
            raise self.err(f'{len(args)} arguments')

    def movrel(self, call, args):
        """`V_MOVREL*`: which operands are M0-relative and the move's modifier word."""
        names = [a['v'] for a in args if a['t'] == 'var']
        if call['fn'].endswith('execute_move32'):
            ms = '[]'
        else:
            if self.entry32(args) != MOV32 or len(args) != 7:
                raise self.err('relative move entry')
            self.flags(args[3])
            ms = self.mods(args[4])
        two = self.env.get('rel_src_offset') == 'wf.m0() & 0x3ffu' and \
            self.env.get('rel_dst_offset') == '(wf.m0() >> 16) & 0x3ffu'
        if names == ['rel_dst']:
            r = '.d'
        elif names == ['rel_src']:
            r = '.s'
        elif names == ['rel_dst', 'rel_src']:
            r = '.sd2' if two else '.sd'
        else:
            raise self.err(f'relative operands {names}')
        if (r == '.sd2') != ('_2_' in self.form['mnemonic']):
            raise self.err('MOVRELSD_2 offsets')
        if 'rel_src' in names and 'src0.opr_type_, src0.encoding_value_' not in str(self.env.get('rel_src_base')) or \
                'rel_dst' in names and 'vdst.opr_type_, vdst.encoding_value_' not in str(self.env.get('rel_dst_base')):
            raise self.err('relative operand bases')
        return MOV32, f'.movrel {r} {ms} {self.slot("vdst", True)} {self.slot("src0")}'

    # -- shapes ----------------------------------------------------------------------------
    def hand(self):
        mn = self.form['mnemonic']
        text = cxx_text(self.rj, self.impl['upstream'])

        def need(*ss):
            for s in ss:
                if s not in text:
                    raise self.err(f'hand body lacks {s!r}')
        if mn == 'V_PIPEFLUSH':
            need('amdgpu::execute_v_pipeflush_')
            return '"none"', '.nop'
        if mn == 'V_PERMLANE64_B32':
            need('amdgpu::arith::execute_permlane64(wf, wf.cu().arithmetic_flags(), vdst, src0);')
            self.mirror('rj_arith_v_permlane64_b32_w32')
            return 'rj_arith_v_permlane64_b32_w32', '.permlane64'
        if mn in HAND_PERM:
            e = mn.lower() + '_w32'
            e = 'rj_arith_' + e
            need('read_scalar(src1)', 'read_scalar(src2)', 'inst_.src2 < 256',
                 'permlane group width is not a power of two', 'execute_group_permutation<',
                 e + ', ', 'vdst, src0, selector, group_width);')
            return e, (f'.groupPerm {self.mirror(e)} {HAND_PERM[mn]} {self.slot("vdst", True)} '
                       f'{self.slot("src0")} {self.slot("src1")} {self.slot("src2")}')
        if mn == 'V_PERMLANE_IDX_GEN_B32':
            need('amdgpu::arith::execute_permlane_index(wf, wf.cu().arithmetic_flags(), vdst, src0, src1);')
            self.mirror('rj_arith_v_permlane_idx_gen_b32_w32')
            return 'rj_arith_v_permlane_idx_gen_b32_w32', \
                f'.permlaneIdx {self.slot("vdst", True)} {self.slot("src0")} {self.slot("src1")}'
        raise self.err('hand body')

    def build(self, parts):
        """The entry and shape of the helper call of `parts` (impl or modifier body)."""
        self.scan(parts)
        call = self.main_call(parts)
        if call is None:
            raise self.err('no call')
        fn = call['fn'].replace('amdgpu::arith::', '').replace('amdgpu::', '')
        args = call['args']
        targs = call.get('targs', [])
        if fn in ('execute_v_nop_vop1', 'execute_v_nop_vop3'):
            return '"none"', '.nop'
        if fn == 'execute_swap' and [a['t'] for a in args[2:]] == ['var', 'var']:
            if targs != ['false'] or [a['v'] for a in args[2:]] != ['rel_dst', 'rel_src'] or \
                    'src0.opr_type_, src0.encoding_value_' not in str(self.env.get('rel_src_base')) or \
                    'vdst.opr_type_, vdst.encoding_value_' not in str(self.env.get('rel_dst_base')) or \
                    self.env.get('rel_src_offset') != 'wf.m0() & 0x3ffu' or \
                    self.env.get('rel_dst_offset') != '(wf.m0() >> 16) & 0x3ffu':
                raise self.err('relative swap')
            return 'rj_arith_v_swap_b32_w32', f'.swaprel {self.slot("vdst", True)} {self.slot("src0")}'
        if 'rel_src' in self.env or 'rel_dst' in self.env:
            return self.movrel(call, args)
        if fn in ('execute_compare', 'execute_float_compare'):
            e = self.entry32(args)
            self.flags(args[3])
            const = args[7]['v']
            if args[7]['t'] != 'lit' or const not in ('true', 'false'):
                raise self.err(f'constant {args[7]}')
            if fn == 'execute_compare':
                self.nargs(args, 9)
                ba = int(targs[0])
                bb = int(targs[1]) if len(targs) > 1 else ba
                return e, (f'.cmp {self.mirror(e)} {ba} {bb} {const} {self.mods(args[4])} '
                           f'{self.op(args[5])} {self.op(args[6])} {self.commit(args[8])}')
            self.nargs(args, 10)
            if args[9] != {'t': 'var', 'v': 'exec_mask'} or self.env.get('exec_mask') != 'wf.exec()':
                raise self.err('float compare EXEC argument')
            return e, (f'.fcmp {self.mirror(e)} {int(targs[0])} {const} {self.mods(args[4])} '
                       f'{self.op(args[5])} {self.op(args[6])} {self.commit(args[8])}')
        if fn == 'execute_move32':
            self.nargs(args, 4)
            return MOV32, (f'.unary {self.mirror(MOV32)} [] {self.op(args[2], True)} {self.op(args[3])} '
                           '(.const 0xF) (.const 0xF)')
        if fn == 'execute_unary32':
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 7, 8, 9)
            ab = self.bytes_arg(args[7]) if len(args) > 7 else '(.const 0xF)'
            db = self.bytes_arg(args[8]) if len(args) > 8 else '(.const 0xF)'
            return e, (f'.unary {self.mirror(e)} {self.mods(args[4])} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {ab} {db}')
        if fn == 'execute_binary32':
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 8)
            return e, (f'.binary {self.mirror(e)} {self.mods(args[4])} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {self.op(args[7])} (.const 0xF) (.const 0xF) false')
        if fn == 'execute_ternary32':
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 9, 10, 11)
            ab = self.bytes_arg(args[9]) if len(args) > 9 else '(.const 0xF)'
            bb = self.bytes_arg(args[10]) if len(args) > 10 else '(.const 0xF)'
            return e, (f'.ternary {self.mirror(e)} {self.mods(args[4])} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {self.op(args[7])} {self.op(args[8])} {ab} {bb}')
        if fn == 'execute_integer16':
            e = self.entry32(args)
            self.flags(args[3])
            n = int(targs[0])
            zh = targs[1] if len(targs) > 1 else 'false'
            full = targs[2] if len(targs) > 2 else 'false'
            srcs = [self.op(a) for a in args[6:]]
            if len(srcs) != n:
                raise self.err('integer16 sources')
            srcs += ['(.src 0)'] * (3 - n)
            return e, (f'.int16 {self.mirror(e)} {self.mods(args[4])} {n} {zh} {full} '
                       f'{self.op(args[5], True)} {" ".join(srcs)}')
        if fn == 'execute_carry32':
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 10)
            if targs[1] != 'false' or args[8] != {'t': 'var', 'v': 'input_carry'}:
                raise self.err('carry arguments')
            ci = self.env['input_carry']
            cin = {'0u': '.zero', 'wf.exec() ? wf.vcc() : 0u': '.vcc'}.get(ci)
            if cin is None:
                m = re.fullmatch(r'wf\.exec\(\) \? amdgpu::read_wave_mask_scalar\((\w+), wf\) : 0u', ci)
                if not m:
                    raise self.err(f'carry-in {ci!r}')
                cin = f'(.sgpr {self.slot(m.group(1))})'
            if (cin == '.zero') != (targs[0] == 'false'):
                raise self.err('WithCarry vs carry-in')
            return e, (f'.carry {self.mirror(e)} {self.mods(args[4])} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {self.op(args[7])} {cin} {self.commit(args[9])}')
        if fn == 'execute_conditional':
            e = self.entry32(args)
            self.flags(args[4])
            self.nargs(args, 10)
            if 'exec_zero' not in self.impl['guards']:
                raise self.err('conditional without the empty-EXEC return')
            cv = args[9]['v']
            if args[9]['t'] == 'var':
                cv = self.env[cv]
            if cv == 'wf.vcc_mask()':
                cond = '.vcc'
            else:
                m = re.fullmatch(r'amdgpu::read_wave_mask_scalar\((\w+), wf\)', cv)
                if not m:
                    raise self.err(f'condition {cv!r}')
                cond = f'(.sgpr {self.slot(m.group(1))})'
            return e, (f'.cndmask {self.mirror(e)} {self.mods(args[5])} {targs[0]} '
                       f'{self.op(args[6], True)} {self.op(args[7])} {self.op(args[8])} {cond}')
        if fn in ('execute_binary64', 'execute_shift64', 'execute_shift_add64', 'execute_mad64_nc'):
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 9 if fn in ('execute_shift_add64', 'execute_mad64_nc') else 8)
            kind = {'execute_binary64': '.binary64', 'execute_shift64': '.shift64',
                    'execute_shift_add64': '.shiftAdd64', 'execute_mad64_nc': '.mad64nc'}[fn]
            ops = ' '.join([self.op(args[5], True)] + [self.op(a) for a in args[6:]])
            return e, f'{kind} {self.mirror(e)} {self.mods(args[4])} {ops}'
        if fn == 'execute_mad64':
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 10)
            commit = self.commit(args[9])
            if not commit.startswith('.sdst '):
                raise self.err(f'mad64 commit {commit}')
            return e, (f'.mad64 {self.mirror(e)} {self.mods(args[4])} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {self.op(args[7])} {self.op(args[8])} {commit[6:]}')
        if fn == 'execute_pair_move':
            if targs != ['false'] or args[1]['v'] != '0' or args[4]['v'] != 'nullptr':
                raise self.err('pair move')
            e = FIXED_ENTRY5[fn]
            self.mirror(e)
            return e, f'.pairMove {self.op(args[2], True)} {self.op(args[3])}'
        if fn == 'execute_qsad':
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 10)
            return e, (f'.qsad {self.mirror(e)} {self.mods(args[4])} {self.op(args[5], True)} '
                       f'{self.op(args[6])} {self.op(args[7])} {self.op(args[8])} {args[9]["v"]}')
        if fn == 'execute_packed_permutation':
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 8)
            return e, (f'.packedPerm {self.mirror(e)} {int(targs[0])} {self.op(args[4], True)} '
                       f'{self.op(args[5])} {self.op(args[6])} {self.op(args[7])}')
        if fn == 'execute_permlane16':
            e = self.entry32(args)
            self.flags(args[3])
            cross, var = targs
            self.nargs(args, 8 if var == 'true' else 9)
            hi = self.op(args[8]) if var == 'false' else '(.src 0)'
            return e, (f'.permlane16 {self.mirror(e)} {cross} {var} {self.mods(args[4])} '
                       f'{self.op(args[5], True)} {self.op(args[6])} {self.op(args[7])} {hi}')
        if fn == 'execute_read_lane':
            self.flags(args[1])
            if targs == ['true']:
                self.nargs(args, 4)
                e = 'rj_arith_v_readfirstlane_b32_w32'
                self.mirror(e)
                return e, f'.readLane true {self.op(args[2], True)} {self.op(args[3])} (.src 0)'
            self.nargs(args, 5)
            m = re.fullmatch(r'amdgpu::RegisterAccess\(wf\)\.read_scalar\((\w+)\)', str(self.env.get('lane')))
            if targs != ['false'] or args[4] != {'t': 'var', 'v': 'lane'} or not m:
                raise self.err('read lane selector')
            e = 'rj_arith_v_readlane_b32_w32'
            self.mirror(e)
            return e, f'.readLane false {self.op(args[2], True)} {self.op(args[3])} {self.slot(m.group(1))}'
        if fn in ('execute_write_lane', 'execute_swap', 'execute_permlane_swap', 'execute_ds_swizzle'):
            self.flags(args[1])
            if fn == 'execute_swap':
                self.nargs(args, 4)
                e = 'rj_arith_v_swap_b16_w32' if targs == ['true'] else 'rj_arith_v_swap_b32_w32'
                self.mirror(e)
                return e, f'.swap {targs[0]} {self.op(args[2], True)} {self.op(args[3], True)}'
            e = FIXED_ENTRY5[fn]
            self.mirror(e)
            if fn == 'execute_write_lane':
                self.nargs(args, 5)
                return e, f'.writeLane {self.op(args[2], True)} {self.op(args[3])} {self.op(args[4])}'
            if fn == 'execute_permlane_swap':
                self.nargs(args, 4)
                if targs != ['16']:
                    raise self.err('permlane swap width')
                return e, f'.permlaneSwap {self.op(args[2], True)} {self.op(args[3], True)}'
            self.nargs(args, 5)
            if args[4] != {'t': 'var', 'v': 'offset'} or \
                    self.env.get('offset') != 'inst_.offset0 | (inst_.offset1 << 8)':
                raise self.err('ds swizzle offset')
            return e, f'.dsSwizzle {self.op(args[2], True)} {self.op(args[3])}'
        if fn == 'execute_ds_permute':
            e = self.entry32(args)
            self.flags(args[3])
            self.nargs(args, 8)
            if args[7] != {'t': 'var', 'v': 'offset'} or \
                    self.env.get('offset') != 'inst_.offset0 | (inst_.offset1 << 8)':
                raise self.err('ds permute offset')
            if (targs[0] == 'true') != ('bpermute' in e) or (targs[1] == 'true') != ('_fi_' in e):
                raise self.err('ds permute direction')
            return e, (f'.dsPermute {self.mirror(e)} {targs[1]} {self.op(args[4], True)} '
                       f'{self.op(args[5])} {self.op(args[6])}')
        raise self.err(f'unhandled helper {fn} ({self.impl["shape"]})')

    # -- guards ----------------------------------------------------------------------------
    def check_guards(self, shape):
        for p in self.impl['parts']:
            if p['k'] != 'guard' or p['g'] in DISPATCH5:
                continue
            g = p['g']
            if g == 'exec_zero' and shape.startswith('.cndmask'):
                continue
            if g == 'return_if':
                cond = p['v']['if']
                if any(fp in cond for fp in FAST_PATHS5):
                    continue
                if shape.startswith('.movrel') and cond == '!rel_dst_valid':
                    continue
                if shape.startswith('.swaprel ') and cond.startswith('!amdgpu::relative_vgpr_index(rel_'):
                    continue
            raise self.err(f'guard {p}')

    # -- modifier path ---------------------------------------------------------------------
    def dpp(self, shape):
        """The dispatch and `Dpp.Spec` fields of the class."""
        gs = [p for p in self.impl['parts'] if p['k'] == 'guard' and p['g'] in DISPATCH5]
        if not gs:
            if self.mod is not None:
                raise self.err('modifier body without a dispatch guard')
            return '.plain', []
        if len(gs) != 1 or gs[0].get('v') != {'f': 'src0'} or self.mod is None:
            raise self.err(f'dispatch {gs}')
        dispatch = DISPATCH5[gs[0]['g']]
        if self.mod['shape'] == 'hand':
            return dispatch, self.hand_modifier(shape)
        parts = self.mod['parts']
        text = json.dumps(parts)
        entry, mshape = self.build(parts)
        if mshape != shape:
            raise self.err(f'modifier helper call differs: {mshape} vs {shape}')
        fields = []
        stages = [c for c in calls_in(parts) if c['fn'] in ('amdgpu::dpp::apply_dpp', 'amdgpu::dpp::apply_dpp8')]
        fns = sorted({c['fn'] for c in stages})
        want = ['amdgpu::dpp::apply_dpp', 'amdgpu::dpp::apply_dpp8'] if dispatch == '.dpp' else \
            ['amdgpu::dpp::apply_dpp']
        if fns != want:
            raise self.err(f'staging calls {fns} under {dispatch}')
        names = {c['args'][0]['v'] for c in stages}
        extras = {c['args'][5]['v'] if len(c['args']) > 5 else '' for c in stages}
        if len(names) != 1 or len(extras) != 1:
            raise self.err(f'staged operands {names} {extras}')
        name, extra = names.pop(), extras.pop()
        if name == 'rel_src':
            if not shape.startswith('.movrel') or shape.startswith('.movrel .d '):
                raise self.err('relative staging')
            fields.append('staged := false')
        else:
            k = self.src.get(name)
            if k is None:
                raise self.err(f'staged operand {name}')
            if k:
                fields.append(f'stage := {k}')
        if extra:
            m = re.fullmatch(BYTE_MASK5, extra)
            if not m:
                raise self.err(f'staging bytes {extra!r}')
            fields.append(f'bytes := .opsel {m.group(1)}')
        signs = []
        for c in calls_in(parts):
            if c['fn'] != 'amdgpu::dpp::apply_source_modifiers':
                continue
            a = c['args']
            if a[4]['v'] != 'dpp_modifiers_':
                raise self.err(f'source modifiers {a}')
            sign = int(a[3]['v'].rstrip('ul'))
            signs.append(f'⟨{self.src[a[0]["v"]]}, {int(a[5]["v"])}, {sign:#x}⟩')
        if signs:
            fields.append('signs := [' + ', '.join(signs) + ']')
        scope = any(c['fn'] == 'dpp_write_mask_scope_.bind' for c in calls_in(parts))
        if scope and 'wf.exec() & dpp_plan_.row_bank_mask & dpp_plan_.source_write_mask' not in text:
            raise self.err('write-mask scope')
        if not scope:
            fields.append('scope := false')
        # The narrowing the interpreter applies (`Dpp.Ctx`) must be the body's.
        cmp = shape.startswith('.cmp') or shape.startswith('.fcmp')
        if cmp != ('amdgpu::dpp::dpp_compare_result(' in text):
            raise self.err('compare result narrowing')
        fexec = '"lhs": "exec_mask", "op": "&=", "rhs": "dpp_row_bank_mask_ & dpp_source_write_mask_"'
        if shape.startswith('.fcmp') != (fexec in text):
            raise self.err('float compare EXEC narrowing')
        carry = '"lhs": "final_result", "op": "&=", "rhs": "dpp_plan_.row_bank_mask & dpp_plan_.source_write_mask"'
        if shape.startswith('.carry') != (carry in text):
            raise self.err('carry-out narrowing')
        return dispatch, fields

    def hand_modifier(self, shape):
        """The VOP3 `V_SUBREV*` modifier bodies: `src1` staged, zeros unless a decoded VGPR."""
        text = cxx_text(self.rj, self.mod['upstream'])
        for s in ('if (!src1.decoded_vgpr()) {', 'dpp_src1_.emplace(src1, wf.wf_size());',
                  'amdgpu::dpp::apply_dpp(src1, dpp_plan_, dpp_old_exec_, dpp_src1_, wf);',
                  'amdgpu::dpp::apply_dpp8(src1, dpp8_lane_sel_, dpp_fi_, dpp_src1_, wf);',
                  'ScopedOperandDelegate dpp_src1_binding_(src1, dpp_src1_ ? &*dpp_src1_ : nullptr);',
                  'wf.exec() & dpp_plan_.row_bank_mask & dpp_plan_.source_write_mask);',
                  'vdst, src0, src1'):
            if s not in text:
                raise self.err(f'hand modifier lacks {s!r}')
        if 'apply_source_modifiers' in text or 'dpp_compare_result' in text:
            raise self.err('hand modifier extras')
        carry = 'final_result &= dpp_plan_.row_bank_mask & dpp_plan_.source_write_mask;'
        if shape.startswith('.carry') != (carry in text):
            raise self.err('hand modifier carry narrowing')
        if not self.form['mnemonic'].startswith('V_SUBREV_') or self.form['encoding'] != 'VOP3':
            raise self.err('hand modifier class')
        return [f'stage := {self.src["src1"]}', 'zeroUnlessVgpr := true']

    def lean(self):
        if self.impl['shape'] == 'hand':
            entry, shape = self.hand()
        else:
            entry, shape = self.build(self.impl['parts'])
        self.check_guards(shape)
        dispatch, fields = self.dpp(shape)
        f = self.form
        enc = f['encoding']
        name = f'{f["mnemonic"].lower()}_{enc.lower()}'
        valu = 'true' if enc.startswith('VOP') else 'false'
        ups = [self.impl['upstream']] + ([self.mod['upstream']] if self.mod else [])
        what = f'`{f["class"]}::execute_impl`' + (' and `execute_modifier_impl`' if self.mod else '')
        doc = (f'/-- {what} ({self.impl["shape"]}).\n\n' +
               '\n'.join(f'Upstream: {u} @ {PIN}' for u in ups) + ' -/')
        body = [f'def c{self.id} : Spec where', f'  name := "{name}"', f'  entry := "{entry.strip(chr(34))}"',
                f'  isValu := {valu}', f'  dispatch := {dispatch}']
        if fields:
            body.append('  dpp := { ' + ', '.join(fields) + ' }')
        body.append(f'  shape := {shape}')
        return '\n'.join([doc] + body)


HEADER5 = '''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/vint.py --arch cdna5 from inventory/isa/cdna5/execspec.jsonl; do not edit.
import RjIsa.Glue.Cdna5.VintSpec
{imports}

/-!
# cdna5 VINT descriptors: {what}

{count} classes. Each `cN` is the descriptor of cdna5 class `N` (`RjIsa.Exec.Cdna5.Vint.Spec`):
its helper call with the Wave32 entry point, and the DPP16/DPP8 dispatch and modifier body.
`specs` lists them for `RjIsa.Exec.Families.Cdna5.Vint`.
-/

namespace {ns}.{module}

open RjIsa.Exec.Cdna5.Vint RjIsa.Exec.Cdna5 RjArith
'''

INDEX_HEADER5 = '''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/vint.py --arch cdna5 from inventory/isa/cdna5/execspec.jsonl; do not edit.
{imports}

/-!
# cdna5 VINT descriptor index

The descriptors of `{ns}.Vint*` grouped by `class id / {width}`, so that a table lookup walks one
bucket: proofs that evaluate the cdna5 family tables (`decide +kernel`) pass through this family
for every class they look up.
-/

namespace {ns}.VintIndex

open RjIsa.Exec.Cdna5.Vint
'''


def generate5(rj):
    fam = json.load(open(os.path.join(INV5, 'families.json')))['classes']
    ids = sorted(int(k) for k, v in fam.items() if v == 'VINT')
    forms = {r['id']: r for r in load_jsonl(os.path.join(INV5, 'forms.jsonl'))}
    recs = {}
    for r in load_jsonl(os.path.join(INV5, 'execspec.jsonl')):
        recs.setdefault(r['id'], {})[r['body']] = r
    apis = api_modules()
    groups = {name: [] for name, _ in MODULES}
    imports = {name: set() for name, _ in MODULES}
    for i in ids:
        f = forms[i]
        cls = Cls5(f, recs[i]['impl'], recs[i].get('modifier'), rj, apis)
        text = cls.lean()
        key = 'compare' if text.split('shape := ', 1)[1].startswith(('.cmp', '.fcmp')) else ''
        for name, pred in MODULES:
            if pred(f['encoding'], key):
                groups[name].append((i, text))
                imports[name] |= cls.imports
                break
    files = {}
    for name, items in groups.items():
        out = [HEADER5.format(module=name, what=WHAT[name], count=len(items), ns=NS5,
                              imports='\n'.join(f'import {m}' for m in sorted(imports[name])))]
        for _, text in items:
            out.append(text + '\n')
        out.append('/-- The descriptors of this module, by class id. -/')
        out.append('def specs : List (Nat × Spec) := [')
        out.append(',\n'.join(f'  ({i}, c{i})' for i, _ in items) + ']')
        out.append(f'\nend {NS5}.{name}\n')
        files[os.path.join(OUT5, name + '.lean')] = '\n'.join(out)
    where = {i: name for name, items in groups.items() for i, _ in items}
    buckets = {}
    for i in sorted(where):
        buckets.setdefault(i // BUCKET, []).append(i)
    out = [INDEX_HEADER5.format(ns=NS5, width=BUCKET,
                                imports='\n'.join(f'import {NS5}.{name}' for name in groups))]
    out.append(f'/-- The descriptors with `class id / {BUCKET} = b`, by class id. -/')
    out.append('def bucket : Nat → List (Nat × Spec)')
    for b, cs in sorted(buckets.items()):
        out.append(f'  | {b} => [\n' + ',\n'.join(f'    ({i}, {where[i]}.c{i})' for i in cs) + ']')
    out.append('  | _ => []')
    out.append(f'\nend {NS5}.VintIndex\n')
    files[os.path.join(OUT5, 'VintIndex.lean')] = '\n'.join(out)
    return files


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--check', action='store_true', help='compare instead of writing')
    ap.add_argument('--arch', choices=('cdna4', 'cdna5'), default='cdna4')
    ap.add_argument('--rj', default=os.environ.get(
        'RJ', os.path.expanduser('~/rj-arith-upstream/rocm-systems/emulation/rocjitsu')))
    a = ap.parse_args()
    try:
        files = generate5(a.rj) if a.arch == 'cdna5' else generate(a.rj)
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
