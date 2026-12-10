#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the SALU `entry:scalar` bodies: RjIsa/Exec/Gen/Cdna4/Salu.lean (cdna4) and
RjIsa/Exec/Families/Cdna5/Gen/Salu.lean (`--arch cdna5`).

Every SALU class (inventory/isa/cdna4/families.json) except the hand-written S_MOVREL classes
(RjIsa/Exec/Hand/Cdna4/Salu/Movrel.lean) is one `entry:scalar` body (amdisa
`codegen/execute/rj_arith_scalar.py`; ExecSpec inventory/isa/cdna4/execspec.jsonl). Each becomes
a `RjIsa.Exec.Salu.Spec` that `RjIsa.Glue.Salu.run` executes:

* `ins`: the body's locals in declaration order (`wf.read_scc()`, `registers.read_scalar*`,
  the `input_scc ?` conditional reads, `uint16_t(simm16.encoding_value())`, `wf.exec_raw()`,
  `wf.pc`, zero-initialised outputs);
* `args`: the entry's parameters after `flags` and `instruction_flags`, by C name and width
  (the prototypes of RJ_DIR/lib/arith/include/rj_arith/detail/*.h), each with the local passed;
  `exec_mask` is the frame's EXEC (`execArg`);
* `outs`: the writes after the call in body order, each naming the parameter whose output it
  writes.

Operands are the decoder's source and destination slots, read from the class constructor
(`src_operands_[k] = &member;`, `dst_operands_[k] = &member;`); `RjIsa.Exec.Salu.Entry.ops`
lists the ones the body uses, and `In`/`Out` operand numbers index that list.

cdna5 (gfx1250, inventory/isa/cdna5) has the same shape plus what `RjIsa.Exec.Cdna5.Salu.Spec`
adds (`RjIsa.Glue.Cdna5.Scalar`): the `flags` local of the scalar floating-point entries (MODE's
denormal controls, FP16_OVFL and the F32 rounding mode ORed into the CU flags), F16 sources read
through `read_scalar_f16_carrier`, and the wave32 `uint32_t(wf.exec())` / `write_exec_lo`. Its
hand-written classes are the S_MOVREL classes and S_ROUND_MODE / S_DENORM_MODE (`HAND5`,
RjIsa/Glue/Cdna5/ScalarHand.lean); there is no pilot.

Usage: salu.py RJ_DIR [--arch cdna4|cdna5] [--root REPO] [--check]
  RJ_DIR   emulation/rocjitsu of the pinned rocm-systems checkout ($RJ)
  --arch   the architecture to generate (default cdna4)
  --check  compare with the committed file instead of writing it (exit 1 on a difference)
"""
import json
import os
import re
import sys

OUT = os.path.join('RjIsa', 'Exec', 'Gen', 'Cdna4', 'Salu.lean')
HAND = {42, 43, 44, 45}  # S_MOVRELS/S_MOVRELD: RjIsa/Exec/Hand/Cdna4/Salu/Movrel.lean
PILOT = {127}
OUT5 = os.path.join('RjIsa', 'Exec', 'Families', 'Cdna5', 'Gen', 'Salu.lean')
# S_MOVRELS/S_MOVRELD/S_MOVRELSD_2 (relative_scalar_selector) and S_ROUND_MODE/S_DENORM_MODE (MODE
# read-modify-write): RjIsa/Glue/Cdna5/ScalarHand.lean
HAND5 = {56, 57, 58, 59, 60, 147, 148}
# cdna5 `flags` statements: the C condition and bit, and the `FlagRule` they become.
FLAG_BIT = {'RJ_ARITH_FP_FLUSH_INPUT_DENORMALS': 'RjArith.fpFlushInputDenormals',
            'RJ_ARITH_FP_FLUSH_OUTPUT_DENORMALS': 'RjArith.fpFlushOutputDenormals',
            'RJ_ARITH_FP16_OVFL': 'RjArith.fp16Ovfl'}
DENORM_IF = re.compile(r'!\(wf\.fp_denorm_mode_(f32|f16_f64)\(\) & ([12])u\)')
PREFIX = 'emulation/rocjitsu/'
CTYPE = {'uint16_t': 16, 'uint32_t': 32, 'uint64_t': 64}
PROTO = re.compile(r'\bint\s+(rj_arith_\w+)\s*\(([^;{]*?)\)\s*;', re.S)
PARAM = re.compile(r'^(?:const\s+)?(uint16_t|uint32_t|uint64_t)\s*(\*?)\s*(\w+)$')
SLOT = re.compile(r'\b(src|dst)_operands_\[(\d+)\]\s*=\s*&(\w+);')


class GenError(Exception):
    pass


def load_jsonl(path):
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def prototypes(rj):
    inc = os.path.join(rj, 'lib', 'arith', 'include', 'rj_arith', 'detail')
    protos = {}
    for name in sorted(os.listdir(inc)):
        if not name.endswith('.h'):
            continue
        with open(os.path.join(inc, name)) as f:
            text = re.sub(r'//[^\n]*', '', f.read())
        for m in PROTO.finditer(text):
            params = []
            for p in m.group(2).split(','):
                p = ' '.join(p.split())
                pm = PARAM.match(p)
                if pm is None:
                    params = None
                    break
                params.append((pm.group(3), CTYPE[pm.group(1)], pm.group(2) == '*'))
            if params is not None:
                protos[m.group(1)] = params
    return protos


def ctor_slots(rj, cite):
    path, line = cite.rsplit(':', 1)
    if not path.startswith(PREFIX):
        raise GenError(f'constructor {cite} is outside {PREFIX}')
    with open(os.path.join(rj, path[len(PREFIX):])) as f:
        lines = f.read().split('\n')
    first = int(line)
    last = first
    while last <= len(lines) and lines[last - 1] != '}':
        last += 1
    if last > len(lines):
        raise GenError(f'constructor {cite} has no closing brace')
    slots = {'src': {}, 'dst': {}}
    for text in lines[first - 1:last]:
        for m in SLOT.finditer(text):
            slots[m.group(1)][m.group(3)] = int(m.group(2))
    return slots, f'{path}:{first}-{last}'


def lean_name(cls):
    return cls[0].lower() + cls[1:]


class Body:
    """One `entry:scalar` body as a Spec."""

    def __init__(self, rec, slots, protos, arch='cdna4'):
        self.rec = rec
        self.arch = arch
        self.flags = None      # cdna5: the `flags` local's FlagRule literals, when declared
        self.slots = slots
        self.ops = []          # [('src'|'dst', slot)]
        self.locals = []       # [(name, bits, In-literal)]
        self.args = []         # [(param, local index, bits)]
        self.exec_arg = None
        self.outs = []
        self.scc_guard = False
        self.entry = None
        self.protos = protos
        self.parse()

    def fail(self, msg):
        raise GenError(f'class {self.rec["id"]} {self.rec["class"]}: {msg}')

    def op(self, kind, member):
        if member not in self.slots[kind]:
            self.fail(f'{member} is not a {kind} slot of the constructor')
        key = (kind, self.slots[kind][member])
        if key not in self.ops:
            self.ops.append(key)
        return self.ops.index(key)

    def local(self, name):
        for i, (n, _, _) in enumerate(self.locals):
            if n == name:
                return i
        self.fail(f'unknown local {name}')

    def scc_local(self):
        i = self.local('input_scc')
        if self.locals[i][2] != '.scc':
            self.fail('input_scc is not wf.read_scc()')

    def in_of(self, bits, init):
        m = re.fullmatch(r'wf\.read_scc\(\)', init)
        if m:
            return '.scc'
        m = re.fullmatch(r'registers\.read_scalar\((\w+)\)', init)
        if m:
            return f'.read32 {self.op("src", m.group(1))} {min(bits, 32)}'
        m = re.fullmatch(r'uint(16|32)_t\(registers\.read_scalar\((\w+)\)\)', init)
        if m:
            return f'.read32 {self.op("src", m.group(2))} {min(bits, int(m.group(1)))}'
        m = re.fullmatch(r'(?:uint64_t\()?registers\.read_scalar64\((\w+)\)\)?', init)
        if m:
            if bits != 64:
                self.fail(f'{init} into a {bits}-bit local')
            return f'.read64 {self.op("src", m.group(1))}'
        m = re.fullmatch(r'(!?)input_scc \? registers\.read_scalar(64)?\((\w+)\) : 0', init)
        if m:
            self.scc_local()
            on = 'false' if m.group(1) else 'true'
            if m.group(2):
                if bits != 64:
                    self.fail(f'{init} into a {bits}-bit local')
                return f'.sel64 {self.op("src", m.group(3))} {on}'
            if bits != 32:
                self.fail(f'{init} into a {bits}-bit local')
            return f'.sel32 {self.op("src", m.group(3))} {on}'
        m = re.fullmatch(r'uint16_t\((\w+)\.encoding_value\(\)\)', init)
        if m:
            if bits != 16:
                self.fail(f'{init} into a {bits}-bit local')
            return f'.enc16 {self.op("src", m.group(1))}'
        m = re.fullmatch(r'wf\.exec_raw\(\)', init)
        if m:
            if bits != 64:
                self.fail(f'{init} into a {bits}-bit local')
            return '.execRaw'
        if init == '0':
            return '.zero'
        if self.arch == 'cdna5':
            if init == 'uint32_t(wf.exec())':
                if bits != 32:
                    self.fail(f'{init} into a {bits}-bit local')
                return '.execLo'
            m = re.fullmatch(r'amdgpu::read_scalar_f16_carrier\((\w+), wf(, true)?\)', init)
            if m:
                if bits != 32:
                    self.fail(f'{init} into a {bits}-bit local')
                hi = 'true' if m.group(2) else 'false'
                return f'.f16 {self.op("src", m.group(1))} {hi}'
        self.fail(f'unsupported local initialiser {init!r}')

    def call(self, init):
        m = re.fullmatch(r'(rj_arith_\w+)\((.*)\)', init)
        if m is None:
            self.fail(f'unsupported status initialiser {init!r}')
        self.entry = m.group(1)
        if self.entry not in self.protos:
            self.fail(f'no prototype for {self.entry}')
        params = self.protos[self.entry]
        actual = [a.strip() for a in m.group(2).split(',')]
        flags = 'flags' if self.flags is not None else 'wf.cu().arithmetic_flags()'
        if actual[:2] != [flags, '0'] or \
                [p[0] for p in params[:2]] != ['flags', 'instruction_flags']:
            self.fail(f'{self.entry}: unexpected flags arguments')
        if len(actual) != len(params):
            self.fail(f'{self.entry}: {len(actual)} arguments for {len(params)} parameters')
        for a, (pname, pbits, ptr) in zip(actual[2:], params[2:]):
            if a == 'wf.pc':
                if ptr:
                    self.fail('wf.pc passed to a pointer')
                self.locals.append(('wf.pc', 64, '.pc'))
                k = len(self.locals) - 1
            elif re.fullmatch(r'&\w+', a):
                if not ptr:
                    self.fail(f'{a} passed to the value parameter {pname}')
                k = self.local(a[1:])
                if self.locals[k][1] != pbits:
                    self.fail(f'{a} ({self.locals[k][1]} bits) passed to {pname} ({pbits} bits)')
            elif re.fullmatch(r'\w+', a):
                if ptr:
                    self.fail(f'{a} passed to the pointer parameter {pname}')
                k = self.local(a)
            else:
                self.fail(f'unsupported argument {a!r}')
            if pname == 'exec_mask':
                self.exec_arg = k
            else:
                self.args.append((pname, k, pbits))

    def param_of(self, local):
        k = self.local(local)
        params = dict((p, ptr) for p, _, ptr in self.protos[self.entry])
        for pname, j, _ in self.args:
            if j == k and params[pname]:
                return pname, self.locals[k][1]
        self.fail(f'{local} is written but not an output of {self.entry}')

    def parse(self):
        parts = self.rec['parts']
        if self.rec['shape'] != 'entry:scalar':
            self.fail(f'shape {self.rec["shape"]}')
        called = False
        for i, p in enumerate(parts):
            k = p['k']
            if k == 'decl':
                if p['type'] == 'amdgpu::RegisterAccess':
                    continue
                if p['name'] == 'status':
                    if called:
                        self.fail('two entry calls')
                    self.call(p['init'])
                    called = True
                    continue
                if self.arch == 'cdna5' and p['name'] == 'flags':
                    if p['type'] != 'uint64_t' or p['init'] != 'wf.cu().arithmetic_flags()' or \
                            self.flags is not None or called:
                        self.fail(f'unsupported flags local {p}')
                    self.flags = []
                    continue
                ty = p['type'].replace('const ', '')
                if ty not in CTYPE:
                    self.fail(f'local type {p["type"]}')
                bits = CTYPE[ty]
                init = p['init']
                m = re.fullmatch(r'0, (\w+) = 0', init)
                if m:
                    self.locals.append((p['name'], bits, '.zero'))
                    self.locals.append((m.group(1), bits, '.zero'))
                    continue
                self.locals.append((p['name'], bits, self.in_of(bits, init)))
            elif k == 'guard':
                g = p['g']
                if g == 'return_if':
                    if p['v'] != {'if': '!input_scc'} or i != 1 or \
                            parts[0].get('name') != 'input_scc':
                        self.fail(f'unsupported guard {p}')
                    self.scc_local()
                    self.scc_guard = True
                elif g == 'execution_failed':
                    if called:
                        self.fail('execution_failed after the call')
                elif g == 'reject':
                    if not called or p['v'] != {'if': 'status != RJ_ARITH_SUCCESS',
                                                'error': 'UnsupportedOperandValue'}:
                        self.fail(f'unsupported reject {p}')
                else:
                    self.fail(f'unsupported guard {g}')
            elif k == 'call':
                if not called:
                    self.fail('write before the call')
                self.write(p)
            elif self.arch == 'cdna5' and k in ('flag_if', 'assign'):
                if self.flags is None or called:
                    self.fail(f'{k} outside the flags local')
                self.flags.append(self.flag_rule(p))
            else:
                self.fail(f'unsupported part {k}')
        guards = [p['g'] for p in parts if p['k'] == 'guard']
        if guards[-2:] != ['execution_failed', 'reject'] or not called:
            self.fail(f'guards {guards}')

    def flag_rule(self, p):
        if p['k'] == 'assign':
            if (p['lhs'], p['op'], p['rhs']) != \
                    ('flags', '|=', 'uint64_t(wf.fp_round_mode_f32()) << 24'):
                self.fail(f'unsupported flags statement {p}')
            return '.roundF32'
        bit = FLAG_BIT.get(p['bit'])
        if bit is None:
            self.fail(f'unsupported flag {p["bit"]}')
        m = DENORM_IF.fullmatch(p['if'])
        if m:
            f16f64 = 'true' if m.group(1) == 'f16_f64' else 'false'
            return f'.unlessDenorm {f16f64} {m.group(2)} {bit}'
        if p['if'] == 'wf.fp16_ovfl()':
            return f'.ifFp16Ovfl {bit}'
        self.fail(f'unsupported flags condition {p["if"]!r}')

    def write(self, p):
        fn, args = p['fn'], p['args']
        kinds = [a['t'] for a in args]
        m = re.fullmatch(r'(?:registers|amdgpu::RegisterAccess\(wf\))\.write_scalar(64)?', fn)
        if m and kinds == ['op', 'var']:
            pname, bits = self.param_of(args[1]['v'])
            want = 64 if m.group(1) else 32
            if bits != want:
                self.fail(f'{fn} of a {bits}-bit local')
            k = self.op('dst', args[0]['v'])
            self.outs.append(f'.scalar{want} {k} "{pname}"')
        elif fn == 'wf.write_exec' and kinds in (['expr'], ['var']) and \
                re.fullmatch(r'\w+', args[0]['v']):
            pname, bits = self.param_of(args[0]['v'])
            if bits != 64:
                self.fail('write_exec of a 32-bit local')
            self.outs.append(f'.exec "{pname}"')
        elif self.arch == 'cdna5' and fn == 'wf.write_exec_lo' and kinds in (['expr'], ['var']) \
                and re.fullmatch(r'\w+', args[0]['v']):
            pname, bits = self.param_of(args[0]['v'])
            if bits != 32:
                self.fail('write_exec_lo of a 64-bit local')
            self.outs.append(f'.execLo "{pname}"')
        elif fn == 'wf.write_scc' and kinds == ['var']:
            pname, _ = self.param_of(args[0]['v'])
            self.outs.append(f'.scc "{pname}"')
        else:
            self.fail(f'unsupported write {fn}({kinds})')


def salu_ids(root, arch, hand, pilot):
    """The inventory directory, the pin, and the generated SALU classes of `arch`."""
    inv = os.path.join(root, 'inventory', 'isa', arch)
    with open(os.path.join(inv, 'families.json')) as f:
        fam = json.load(f)['classes']
    with open(os.path.join(root, 'inventory', 'upstream.lock.json')) as f:
        pin = json.load(f)['rocm_systems']['commit'][:8]
    salu = sorted(int(k) for k, v in fam.items() if v == 'SALU')
    if pilot & set(salu) or not hand <= set(salu):
        raise GenError('families.json: unexpected SALU assignment of the pilot or hand classes')
    return inv, pin, [c for c in salu if c not in hand]


def bodies(rj, inv, ids, pin, arch):
    """The Spec definitions and the `entries` rows of the generated classes `ids`."""
    execspec = {r['id']: r for r in load_jsonl(os.path.join(inv, 'execspec.jsonl'))
                if r['id'] in ids}
    forms = {r['id']: r for r in load_jsonl(os.path.join(inv, 'forms.jsonl')) if r['id'] in ids}
    protos = prototypes(rj)
    mirrors = {}
    for r in load_jsonl(os.path.join(inv, 'arith_join.jsonl')):
        if r['id'] in ids:
            mirrors[(r['id'], r['symbol'])] = r.get('mirror')

    defs, entries = [], []
    for c in ids:
        rec, form = execspec.get(c), forms.get(c)
        if rec is None or form is None:
            raise GenError(f'class {c}: missing from execspec.jsonl or forms.jsonl')
        slots, ctor = ctor_slots(rj, form['constructor'])
        b = Body(rec, slots, protos, arch)
        mirror = mirrors.get((c, b.entry)) or f'RjArith.Api.{b.entry}'
        name = lean_name(rec['class'])
        lines = [
            f'/-- `{rec["class"]}::execute_impl`: `{b.entry}`.',
            '',
            f'Upstream: {rec["upstream"]} @ {pin}',
            f'Upstream: {ctor} @ {pin} -/',
            f'def {name} : Spec where',
            f'  entry := "{b.entry}"',
            f'  mirror := {mirror}',
        ]
        if b.scc_guard:
            lines.append('  sccGuard := true')
        if b.flags:
            line = f'  flags := [{", ".join(b.flags)}]'
            if len(line) > 100:
                line = '  flags := [' + ',\n    '.join(b.flags) + ']'
            lines.append(line)
        lines.append(f'  ins := [{", ".join(l[2] for l in b.locals)}]')
        lines.append('  args := [' + ', '.join(f'("{p}", {k}, {w})' for p, k, w in b.args) + ']')
        if b.exec_arg is not None:
            lines.append(f'  execArg := some {b.exec_arg}')
        lines.append(f'  outs := [{", ".join(b.outs)}]')
        defs.append('\n'.join(lines))
        ops = ', '.join(f'.{kind} {k}' for kind, k in b.ops)
        entries.append(f'  ⟨{c}, "{form["display"][0]}", {name}, [{ops}]⟩')
    return defs, entries


def table_text(entries, pin):
    """The `entries` definition."""
    return ('/-- The generated classes: class id, form name, body, and the decoder operands the '
            'body uses.\n\nUpstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/'
            f'rj_arith_scalar.py:545-626 @ {pin} -/\n'
            'def entries : List Entry := [\n' + ',\n'.join(entries) + ']\n')


def generate(rj, root):
    inv, pin, ids = salu_ids(root, 'cdna4', HAND, PILOT)
    defs, entries = bodies(rj, inv, ids, pin, 'cdna4')
    hand = ', '.join(str(c) for c in sorted(HAND))
    head = f'''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/salu.py; do not edit (scripts/ci_salu.sh checks it).
import RjIsa.Glue.Salu
import RjArith.Api.ScalarInt
import RjArith.Api.ScalarFp

/-!
# cdna4 SALU bodies (generated)

The {len(ids)} SALU classes other than the S_MOVREL classes {hand}
(`RjIsa.Exec.Hand.Cdna4.Salu`) are one `entry:scalar` body each, described as a
`RjIsa.Exec.Salu.Spec` that `RjIsa.Glue.Salu.run` executes. `entries` lists each class with its
form name and the decoder operands its body uses (`In`/`Out` operand numbers index that list).
Generated from `inventory/isa/cdna4/execspec.jsonl`, the class constructors' operand slots and the
rj-arith prototypes by `tools/exec_gen/salu.py`.
-/

namespace RjIsa.Exec.Gen.Cdna4.Salu

open RjIsa.Exec.Salu
'''
    body = '\n\n'.join(defs)
    return f'{head}\n{body}\n\n{table_text(entries, pin)}\nend RjIsa.Exec.Gen.Cdna4.Salu\n'


def generate5(rj, root):
    inv, pin, ids = salu_ids(root, 'cdna5', HAND5, set())
    defs, entries = bodies(rj, inv, ids, pin, 'cdna5')
    hand = ', '.join(str(c) for c in sorted(HAND5))
    head = f'''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/salu.py --arch cdna5; do not edit (scripts/ci_cdna5_scalar.sh
-- checks it).
import RjIsa.Glue.Cdna5.Scalar
import RjArith.Api.ScalarInt
import RjArith.Api.ScalarFp

/-!
# cdna5 SALU bodies (generated)

The {len(ids)} gfx1250 SALU classes other than the hand-written classes {hand}
(`RjIsa.Glue.Cdna5.ScalarHand`) are one `entry:scalar` body each, described as a
`RjIsa.Exec.Cdna5.Salu.Spec` that `RjIsa.Glue.Cdna5.Scalar.run` executes. `entries` lists each
class with its form name and the decoder operands its body uses (`In`/`Out` operand numbers index
that list). Generated from `inventory/isa/cdna5/execspec.jsonl`, the class constructors' operand
slots and the rj-arith prototypes by `tools/exec_gen/salu.py --arch cdna5`.
-/

namespace RjIsa.Exec.Gen.Cdna5.Salu

open RjIsa.Exec.Cdna5.Salu
'''
    body = '\n\n'.join(defs)
    return f'{head}\n{body}\n\n{table_text(entries, pin)}\nend RjIsa.Exec.Gen.Cdna5.Salu\n'


def main(argv):
    args = argv[1:]
    check = '--check' in args
    args = [a for a in args if a != '--check']
    arch = 'cdna4'
    if '--arch' in args:
        i = args.index('--arch')
        if i + 1 >= len(args) or args[i + 1] not in ('cdna4', 'cdna5'):
            print(__doc__, file=sys.stderr)
            return 2
        arch = args[i + 1]
        args = args[:i] + args[i + 2:]
    out = OUT5 if arch == 'cdna5' else OUT
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if len(args) >= 2 and args[-2] == '--root':
        root = args[-1]
        args = args[:-2]
    if len(args) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        text = (generate5 if arch == 'cdna5' else generate)(args[0], root)
    except GenError as e:
        print(f'salu.py: {e}', file=sys.stderr)
        return 1
    path = os.path.join(root, out)
    if check:
        old = open(path).read() if os.path.exists(path) else ''
        if old != text:
            print(f'salu.py: {out} differs from the generator output; rerun tools/exec_gen/salu.py',
                  file=sys.stderr)
            return 1
        print(f'salu.py: {out} is up to date')
        return 0
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)
    print(f'salu.py: wrote {out}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
