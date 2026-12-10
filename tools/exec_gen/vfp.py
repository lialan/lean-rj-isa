#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Emit the generated U-VFP forms from the cdna4 ExecSpec.

Inputs: `inventory/isa/cdna4/execspec.jsonl` (the `impl` body of every class), `forms.jsonl`
(display name, encoding, constructor site), `families.json` (the classes assigned to VFP) and the
class constructors in the pinned rocjitsu checkout (`$RJ`, `--rj`): their `src_operands_[k]` and
`dst_operands_[k]` assignments are the decoder's source and destination lists
(`DecodedInst.srcs`/`dsts`), which put a tied destination first in some VOP3 forms
(`v_fmac_f64`: `vdst, src0, src1`).

Outputs:

* `RjIsa/Exec/Gen/Cdna4/Vfp<k>.lean`: one Lean body per class, a direct translation of the
  ExecSpec parts (modifier dispatch, guards, flag and modifier computations, the helper call);
* `RjIsa/Verify/ExecVfpGen<k>.lean`: the per-form frame lemmas;
* `RjIsa/Verify/ExecVfpForms.lean`: the family frame (`buckets_frame`) and its callback-boundary
  consequences;
* `RjIsa/Exec/Families/Vfp.lean`: the family table.

Classes whose body this translator cannot express are listed in `HAND` and written by hand in
`RjIsa/Exec/Hand/Cdna4/Vfp/`.

Usage: `python3 -I tools/exec_gen/vfp.py [--check] [--rj RJ]` from the repository root. `--check`
compares the outputs with the files on disk and exits non-zero on a difference.
"""

import argparse
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ARCH = 'cdna4'
FAMILY = 'VFP'
CHUNK = 36
GEN_DIR = 'RjIsa/Exec/Gen/Cdna4'
VER_DIR = 'RjIsa/Verify'
REGISTRY = 'RjIsa/Exec/Families/Vfp.lean'
FORMS = 'RjIsa/Verify/ExecVfpForms.lean'
API_DIR = '.lake/packages/lean-rj-arith/RjArith/Api'

# Hand-written bodies (`RjIsa.Exec.Hand.Cdna4.Vfp.<def>`), by class id.
HAND = {}

# Encodings whose constructor sets VALU and VSKIP_AFFECTED.
# Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp
VALU_ENCODINGS = {'VOP1', 'VOP2', 'VOP3', 'VOP3P', 'VOPC', 'VOP3_SDST_ENC', 'VOP3B', 'VOP3SD'}


class Unsupported(Exception):
    pass


# ---------------------------------------------------------------------------------------------
# rj-arith constants

CONSTS = {
    'RJ_ARITH_SEMANTICS_MASK': 'semanticsMask',
    'RJ_ARITH_SEMANTICS_BIT_EXACT_STRICT': 'semStrict',
    'RJ_ARITH_SEMANTICS_BIT_EXACT_STRICT_WITH_FP_STATUS': 'semStrictWithFpStatus',
    'RJ_ARITH_SEMANTICS_COMPATIBILITY': 'semCompatibility',
    'RJ_ARITH_FP16_OVFL': 'fp16Ovfl',
    'RJ_ARITH_FP_FLUSH_INPUT_DENORMALS': 'fpFlushInputDenormals',
    'RJ_ARITH_FP_FLUSH_OUTPUT_DENORMALS': 'fpFlushOutputDenormals',
    'RJ_ARITH_FP_IEEE_MODE': 'fpIeeeMode',
    'RJ_ARITH_FP_DX10_CLAMP_OFF': 'fpDx10ClampOff',
    'RJ_ARITH_FP_ROUND_MASK': 'fpRoundMask',
    'RJ_ARITH_ALU_SDWA': 'aluSdwa',
    'RJ_ARITH_DOT_NEG_LO_A': 'dotNegLoA',
    'RJ_ARITH_DOT_NEG_LO_B': 'dotNegLoB',
    'RJ_ARITH_DOT_NEG_C': 'dotNegC',
    'RJ_ARITH_DOT_NEG_HI_A': 'dotNegHiA',
    'RJ_ARITH_DOT_NEG_HI_B': 'dotNegHiB',
    'RJ_ARITH_DOT_ABS_C': 'dotAbsC',
    'RJ_ARITH_DOT_CLAMP': 'dotClamp',
    'RJ_ARITH_DOT_LO_A_HIGH': 'dotLoAHigh',
    'RJ_ARITH_DOT_LO_B_HIGH': 'dotLoBHigh',
    'RJ_ARITH_DOT_HI_A_LOW': 'dotHiALow',
    'RJ_ARITH_DOT_HI_B_LOW': 'dotHiBLow',
}
for _p, _q in (('ALU_NEG_', 'aluNeg'), ('ALU_ABS_', 'aluAbs'), ('ALU_HIGH_', 'aluHigh'),
               ('MIX_F16_', 'mixF16')):
    for _x in 'ABCD':
        CONSTS['RJ_ARITH_' + _p + _x] = _q + _x
for _x in 'ABC':
    CONSTS['RJ_ARITH_PK_NEG_LO_' + _x] = 'pkNegLo' + _x
    CONSTS['RJ_ARITH_PK_NEG_HI_' + _x] = 'pkNegHi' + _x
    CONSTS['RJ_ARITH_PK_LO_%s_HIGH' % _x] = 'pkLo%sHigh' % _x
    CONSTS['RJ_ARITH_PK_HI_%s_LOW' % _x] = 'pkHi%sLow' % _x
CONSTS['RJ_ARITH_PK_CLAMP'] = 'pkClamp'
CONSTS['RJ_ARITH_ALU_OMOD_2'] = 'aluOmod2'
CONSTS['RJ_ARITH_ALU_CLAMP'] = 'aluClamp'
NAT_CONSTS = {'RJ_ARITH_ALU_OMOD_SHIFT': 'aluOmodShift'}
INT_CONSTS = {'amdgpu::SRC_DPP': 250, 'amdgpu::SRC_SDWA': 249}

# ---------------------------------------------------------------------------------------------
# C++ expressions

TOKEN = re.compile(r'\s*(?:(0[xX][0-9a-fA-F]+|\d+)[uUlL]*|([A-Za-z_]\w*(?:::[A-Za-z_]\w*)*)'
                   r'|(<<|>>|==|!=|>=|<=|&&|\|\||[-+*/%&|^~!<>?:(),.{}]))')


def tokenize(s):
    out, pos = [], 0
    s = s.strip()
    while pos < len(s):
        m = TOKEN.match(s, pos)
        if not m or m.end() == pos:
            raise Unsupported('cannot tokenize %r at %d' % (s, pos))
        pos = m.end()
        if m.group(1):
            out.append(('num', int(m.group(1), 0)))
        elif m.group(2):
            out.append(('id', m.group(2)))
        else:
            out.append(('op', m.group(3)))
    return out


BINARY = [('||',), ('&&',), ('|',), ('^',), ('&',), ('==', '!='), ('<', '>', '<=', '>='),
          ('<<', '>>'), ('+', '-'), ('*', '/', '%')]
TYPES = {'uint64_t', 'uint32_t', 'uint8_t', 'unsigned', 'int', 'bool'}


class Parser:
    def __init__(self, s):
        self.t = tokenize(s)
        self.i = 0
        self.src = s

    def peek(self, v=None):
        if self.i >= len(self.t):
            return None
        k = self.t[self.i]
        if v is None:
            return k
        return k if k[0] == 'op' and k[1] == v else None

    def take(self, v=None):
        k = self.peek(v) if v else self.peek()
        if k is None:
            raise Unsupported('parse error in %r (want %r)' % (self.src, v))
        self.i += 1
        return k

    def parse(self):
        e = self.ternary()
        if self.i != len(self.t):
            raise Unsupported('trailing tokens in %r' % self.src)
        return e

    def ternary(self):
        c = self.binary(0)
        if self.peek('?'):
            self.take('?')
            a = self.ternary()
            self.take(':')
            b = self.ternary()
            return ('?', c, a, b)
        return c

    def binary(self, lvl):
        if lvl == len(BINARY):
            return self.unary()
        e = self.binary(lvl + 1)
        while True:
            k = self.peek()
            if k and k[0] == 'op' and k[1] in BINARY[lvl]:
                self.take()
                e = ('bin', k[1], e, self.binary(lvl + 1))
            else:
                return e

    def unary(self):
        k = self.peek()
        if k and k[0] == 'op' and k[1] in ('!', '~', '-', '&', '*'):
            self.take()
            return ('un', k[1], self.unary())
        return self.postfix()

    def postfix(self):
        k = self.take()
        if k[0] == 'num':
            e = ('num', k[1])
        elif k[0] == 'id':
            e = ('id', k[1])
        elif k[1] == '(':
            e = self.ternary()
            self.take(')')
        else:
            raise Unsupported('unexpected %r in %r' % (k, self.src))
        while True:
            if self.peek('.'):
                self.take('.')
                e = ('mem', e, self.take()[1])
            elif self.peek('('):
                self.take('(')
                args = []
                while not self.peek(')'):
                    args.append(self.ternary())
                    if self.peek(','):
                        self.take(',')
                self.take(')')
                e = ('call', e, args)
            elif self.peek('{') and e[0] == 'id':
                self.take('{')
                args = []
                while not self.peek('}'):
                    args.append(self.ternary())
                    if self.peek(','):
                        self.take(',')
                self.take('}')
                e = ('brace', e[1], args)
            else:
                return e


def path(e):
    """The dotted spelling of an identifier/member/no-argument call chain, or None."""
    if e[0] == 'id':
        return e[1]
    if e[0] == 'mem':
        p = path(e[1])
        return p and p + '.' + e[2]
    if e[0] == 'call' and not e[2]:
        p = path(e[1])
        return p and p + '()'
    return None


class V:
    """A translated value: Lean text and a type (bv, bool, int, op, optop, opt, nat, writer,
    commit)."""

    def __init__(self, ty, s, val=None):
        self.ty, self.s, self.val = ty, s, val
        self.commit = val if ty == 'commit' else None

    def __repr__(self):
        return 'V(%s, %s)' % (self.ty, self.s)


def lit(n):
    return V('int', None, n)


def bv(v):
    if v.ty == 'int':
        return '(%s : BitVec 64)' % (hex(v.val) if v.val > 9 else str(v.val))
    if v.ty == 'bv':
        return v.s
    if v.ty == 'bool':
        return '(if %s then (1 : BitVec 64) else 0)' % v.s
    raise Unsupported('not an integer: %r' % v)


def boolean(v):
    if v.ty == 'bool':
        return v.s
    if v.ty == 'int':
        return 'true' if v.val else 'false'
    if v.ty == 'bv':
        return '(%s != 0)' % v.s
    if v.ty == 'opt':
        return '%s.isSome' % v.s
    raise Unsupported('not a condition: %r' % v)


def const_bool(v):
    """The Python value of a compile-time condition, else None."""
    if v.ty == 'int':
        return bool(v.val)
    if v.ty == 'bool' and v.s in ('true', 'false'):
        return v.s == 'true'
    return None


class Env:
    def __init__(self, ops):
        self.ops = ops          # operand name -> Lean term
        self.vars = {}          # C++ local -> V
        self.dpp_gone = False   # SRC_DPP excluded by the modifier dispatch
        self.sdwa_gone = False  # SRC_SDWA excluded by the modifier dispatch
        self.uses = set()       # state reads used: exec, wm, gmode
        self.commit = None      # the scalar destination DIV_SCALE commits to


def field(name):
    return '(fld i "%s")' % name


def tr(e, env):
    k = e[0]
    if k == 'num':
        return lit(e[1])
    p = path(e)
    if p is not None:
        return tr_path(p, env)
    if k == 'un':
        op, x = e[1], e[2]
        if op == '&':
            v = tr(x, env)
            if v.ty == 'op5':
                return V('optop5', None, v.val)
            if v.ty != 'op':
                raise Unsupported('address of %r' % v)
            return V('optop', '(some %s)' % v.s)
        if op == '*':
            v = tr(x, env)
            if v.ty != 'opt':
                raise Unsupported('dereference of %r' % v)
            return V('nat', '(%s.getD 0)' % v.s)
        v = tr(x, env)
        if op == '!':
            cb = const_bool(v)
            if cb is not None:
                return V('bool', 'false' if cb else 'true')
            if v.ty == 'opt':
                return V('bool', '%s.isNone' % v.s)
            if v.ty == 'bool':
                return V('bool', '(!%s)' % v.s)
            return V('bool', '(%s == 0)' % bv(v))
        if op == '~':
            if v.ty == 'int':
                return V('bv', '(~~~%s)' % bv(v))
            return V('bv', '(~~~%s)' % bv(v))
        if op == '-':
            if v.ty == 'int':
                return lit(-v.val)
            return V('bv', '(-%s)' % bv(v))
    if k == 'bin':
        return tr_bin(e[1], e[2], e[3], env)
    if k == '?':
        c = tr(e[1], env)
        cb = const_bool(c)
        if cb is True:
            return tr(e[2], env)
        if cb is False:
            return tr(e[3], env)
        a, b = tr(e[2], env), tr(e[3], env)
        if a.ty == 'bool' and b.ty == 'bool':
            return V('bool', '(if %s then %s else %s)' % (boolean(c), a.s, b.s))
        return V('bv', '(if %s then %s else %s)' % (boolean(c), bv(a), bv(b)))
    if k == 'call':
        return tr_call(e, env)
    if k == 'brace':
        if e[1] in TYPES and len(e[2]) == 1:
            return cast(e[1], tr(e[2][0], env))
        if e[1] == 'amdgpu::arith::HalfUnaryWriter' and len(e[2]) == 1:
            v = tr(e[2][0], env)
            return V('writer', boolean(v))
        raise Unsupported('brace init %r' % (e,))
    raise Unsupported('expression %r' % (e,))


def cast(ty, v):
    if ty == 'uint64_t' or ty == 'int':
        if v.ty == 'int':
            return v
        return V('bv', bv(v))
    if ty == 'bool':
        return V('bool', boolean(v))
    mask = {'uint8_t': 0xFF, 'uint32_t': 0xFFFFFFFF, 'unsigned': 0xFFFFFFFF}[ty]
    if v.ty == 'int':
        return lit(v.val & mask)
    return V('bv', '(%s %s)' % ('u8' if mask == 0xFF else 'u32', bv(v)))


STATE_CALLS = {
    'wf.cu().arithmetic_flags()': ('bv', 'c.arithmeticFlags', None),
    'cu.arithmetic_flags()': ('bv', 'c.arithmeticFlags', None),
    'wf.ieee_mode()': ('bool', '(modeIeee gmode)', 'gmode'),
    'wf.dx10_clamp()': ('bool', '(modeDx10Clamp gmode)', 'gmode'),
    'wf.fp16_ovfl()': ('bool', '(modeFp16Ovfl gmode)', 'gmode'),
    'wf.fp_denorm_mode_f32()': ('bv', '(modeDenormF32 gmode)', 'gmode'),
    'wf.fp_denorm_mode_f16_f64()': ('bv', '(modeDenormF16F64 gmode)', 'gmode'),
    'wf.fp_round_mode_f32()': ('bv', '(modeRoundF32 gmode)', 'gmode'),
    'wf.fp_round_mode_f16_f64()': ('bv', '(modeRoundF16F64 gmode)', 'gmode'),
    'wf.exec()': ('bv', 'exec', 'exec'),
    'wf.vgpr_write_mask()': ('bv', 'wm', 'wm'),
    'nullptr': ('optop', 'none', None),
    'true': ('bool', 'true', None),
    'false': ('bool', 'false', None),
}


def tr_path(p, env):
    if p in env.vars:
        return env.vars[p]
    if getattr(env, 'c5', False):
        return tr_path5(p, env)
    if p in env.ops:
        return V('op', env.ops[p])
    if p in STATE_CALLS:
        ty, s, use = STATE_CALLS[p]
        if use:
            env.uses.add(use)
        return V(ty, s)
    if p in CONSTS:
        return V('bv', CONSTS[p])
    if p in NAT_CONSTS:
        return V('natc', NAT_CONSTS[p])
    if p in INT_CONSTS:
        return lit(INT_CONSTS[p])
    if p.startswith('inst_.') and p.count('.') == 1:
        return V('bv', field(p[6:]))
    raise Unsupported('identifier %s' % p)


def src_field(e):
    p = path(e)
    if not p or not p.startswith('inst_.'):
        raise Unsupported('source field %r' % (e,))
    return '(Cdna4.fieldOf i "%s")' % p[6:]


def tr_call(e, env):
    fn = path(e[1])
    args = e[2]
    if getattr(env, 'c5', False):
        v = tr_call5(fn, args, e, env)
        if v is not None:
            return v
    if fn in ('uint64_t', 'uint32_t', 'uint8_t', 'unsigned', 'bool') and len(args) == 1:
        return cast(fn, tr(args[0], env))
    if fn in ('amdgpu::arith::float32_flags', 'amdgpu::arith::float16_flags',
              'amdgpu::arith::float16_f64_flags'):
        if len(args) != 3 or path(args[0]) != 'wf':
            raise Unsupported('flags call %r' % (e,))
        env.uses.add('gmode')
        lean = {'amdgpu::arith::float32_flags': 'RjIsa.Glue.float32Flags',
                'amdgpu::arith::float16_flags': 'float16Flags',
                'amdgpu::arith::float16_f64_flags': 'float16F64Flags'}[fn]
        return V('bv', '(%s gmode %s %s)' % (lean, bv(tr(args[1], env)),
                                             boolean(tr(args[2], env))))
    if fn == 'amdgpu::vop3_opsel' and len(args) == 1 and path(args[0]) == 'inst_':
        return V('bv', field('op_sel'))
    if fn == 'amdgpu::packed_integer_negations' and len(args) == 2:
        if path(args[0]) != 'wf.cu().arch()' or path(args[1]) != 'inst_':
            raise Unsupported('packed_integer_negations %r' % (e,))
        return V('bv', '((packedIntegerNegations c.family (Cdna4.fieldOf i "neg") '
                       '(Cdna4.fieldOf i "neg_hi")).setWidth 64)')
    if fn == 'amdgpu::pk16_src_needs_narrowing' and len(args) == 2:
        sz = path(args[1])
        if not sz or not sz.endswith('.size_bits()') or sz[:-12] not in env.ops:
            raise Unsupported('pk16 size %r' % (e,))
        return V('bool', '(pk16SrcNeedsNarrowing %s %s.size)' % (src_field(args[0]),
                                                                env.ops[sz[:-12]]))
    if fn == 'amdgpu::is_inline_float_src' and len(args) == 1:
        return V('bool', '(inlineFloatSrc %s)' % src_field(args[0]))
    if fn == 'amdgpu::dot2_src_needs_half_replication' and len(args) == 1:
        return V('bool', '(dot2SrcNeedsHalfReplication %s)' % src_field(args[0]))
    if fn == 'Isa::resolved_vgpr_offset' and len(args) == 2:
        a, b = path(args[0]), path(args[1])
        if not a or not b or not a.endswith('.opr_type_') or not b.endswith('.encoding_value_'):
            raise Unsupported('resolved_vgpr_offset %r' % (e,))
        o = a.rsplit('.', 1)[0]
        if o != b.rsplit('.', 1)[0] or o not in env.ops:
            raise Unsupported('resolved_vgpr_offset %r' % (e,))
        return V('opt', '(resolvedVgprOffset %s.type %s.ev)' % (env.ops[o], env.ops[o]))
    if fn == 'amdgpu::arith::sdwa_half_math_writer':
        # The non-SDWA branch is `HalfUnaryWriter{true}`; SDWA never reaches the body.
        if not env.sdwa_gone:
            raise Unsupported('sdwa_half_math_writer without the SDWA dispatch')
        return V('writer', 'true')
    raise Unsupported('call %s' % fn)


def tr_bin(op, a, b, env):
    # `inst_.src0 == SRC_DPP/SRC_SDWA` is false once the modifier dispatch has run.
    if op in ('==', '!=') and path(a) == 'inst_.src0' and path(b) in INT_CONSTS:
        gone = env.dpp_gone if path(b) == 'amdgpu::SRC_DPP' else env.sdwa_gone
        if gone:
            return V('bool', 'false' if op == '==' else 'true')
    if op in ('&&', '||'):
        x = tr(a, env)
        cx = const_bool(x)
        if op == '&&' and cx is False:
            return V('bool', 'false')
        if op == '||' and cx is True:
            return V('bool', 'true')
        y = tr(b, env)
        cy = const_bool(y)
        if cx is not None:
            return y if y.ty == 'bool' else V('bool', boolean(y))
        if op == '&&' and cy is False:
            return V('bool', 'false')
        if op == '||' and cy is False:
            return V('bool', boolean(x))
        if op == '&&' and cy is True:
            return V('bool', boolean(x))
        return V('bool', '(%s %s %s)' % (boolean(x), op, boolean(y)))
    x, y = tr(a, env), tr(b, env)
    if x.ty == 'int' and y.ty == 'int':
        f = {'|': lambda p, q: p | q, '&': lambda p, q: p & q, '^': lambda p, q: p ^ q,
             '<<': lambda p, q: (p << q) & (2**64 - 1), '>>': lambda p, q: p >> q,
             '+': lambda p, q: p + q, '-': lambda p, q: p - q, '*': lambda p, q: p * q}
        if op in f:
            return lit(f[op](x.val, y.val))
        if op in ('==', '!='):
            return V('bool', 'true' if (x.val == y.val) == (op == '==') else 'false')
    if op in ('==', '!='):
        if x.ty == 'bool' and y.ty == 'bool':
            return V('bool', '(%s %s %s)' % (x.s, op, y.s))
        return V('bool', '(%s %s %s)' % (bv(x), op, bv(y)))
    if op in ('&', '|', '^'):
        if op == '&' and (x.ty == 'int' and x.val == 0 or y.ty == 'int' and y.val == 0):
            return lit(0)
        if op == '|' and x.ty == 'int' and x.val == 0:
            return y if y.ty in ('bv', 'int') else V('bv', bv(y))
        if op == '|' and y.ty == 'int' and y.val == 0:
            return x if x.ty in ('bv', 'int') else V('bv', bv(x))
        lop = {'&': '&&&', '|': '|||', '^': '^^^'}[op]
        return V('bv', '(%s %s %s)' % (bv(x), lop, bv(y)))
    if op in ('<<', '>>'):
        lop = '<<<' if op == '<<' else '>>>'
        if y.ty == 'int':
            amt = str(y.val)
        elif y.ty == 'natc':
            amt = y.s
        else:
            amt = '(%s).toNat' % bv(y)
        return V('bv', '(%s %s %s)' % (bv(x), lop, amt))
    if op in ('+', '-', '*'):
        return V('bv', '(%s %s %s)' % (bv(x), op, bv(y)))
    raise Unsupported('operator %s' % op)


# ---------------------------------------------------------------------------------------------
# Helpers: the C++ parameters after `(inst,) wave` as (Lean name, kind, Lean default); `None`
# for a parameter without a C++ default. Every parameter is passed by name, defaults included.

E = ('e', 'entry', None)
X = (None, 'skip', None)
F = ('flags', 'u64', None)
M = ('mods', 'u64', None)
BM = '(0xF : BitVec 4)'


def o(name):
    return (name, 'op', None)


def b(name, default=None):
    return (name, 'bool', default)


HELPERS = {
    'execute_float_conversion': ('floatConversion', [X, E, F, M, o('dst'), o('src'),
        b('fromDouble'), b('toDouble'), ('srcBytes', 'bm', BM), ('dstBytes', 'bm', BM)], []),
    'execute_unary32': ('unary32', [X, E, F, M, o('dst'), o('src'), ('srcBytes', 'bm', BM),
        ('dstBytes', 'bm', BM)], []),
    'execute_binary32': ('binary32', [X, E, F, M, o('dst'), o('a'), o('b'),
        ('dstBytes', 'bm', BM), ('negations', 'u32', '(0 : BitVec 32)'), ('aBytes', 'bm', BM),
        b('preserve', 'false')], []),
    'execute_ternary32': ('ternary32', [X, E, F, M, o('dst'), o('a'), o('b'), o('cc'),
        ('aBytes', 'bm', BM), ('bBytes', 'bm', BM), ('srcExec', 'u64', '(BitVec.allOnes 64)'),
        ('negations', 'u32', '(0 : BitVec 32)'), ('countByte', 'nat', '0')], []),
    'execute_float_unary32': ('floatUnary32', [X, E, F, M, o('dst'), o('src'), b('rdna3'),
        b('guestRounding', 'false'), b('compatAllExec', 'false')], []),
    # Without SDWA: `execute_float_unary32`.
    'execute_cdna_float_unary': ('floatUnary32', [X, E, F, M, o('dst'), o('src'), b('rdna3'),
        b('guestRounding'), b('compatAllExec', 'false')], 'ignore'),
    'execute_cdna_integral_unary': ('cdnaIntegralUnary', [X, E, F, M, o('dst'), o('src')],
        [b('half'), b('oldCdna')]),
    'execute_float_unary64': ('floatUnary64', [X, E, F, M, o('dst'), o('src'), b('rdna3'),
        b('integerResult', 'false')], []),
    'execute_float_binary64': ('floatBinary64', [X, E, F, M, o('dst'), o('a'), o('b'),
        b('rdna3')], []),
    'execute_float64_word': ('float64Word', [X, E, F, M, o('dst'), o('a'), o('b'), b('rdna3'),
        b('ldexp'), b('preopRounding', 'false')], []),
    'execute_float_pack': ('floatPack', [X, E, F, M, o('dst'), o('a'), o('b'),
        b('halfSources')], []),
    'execute_float_binary32': ('floatBinary32', [X, E, F, M, o('dst'), o('a'), o('b'),
        b('rdna3'), b('compatMul', 'false')], []),
    # Without SDWA: `execute_float_binary32`.
    'execute_sdwa_binary32': ('floatBinary32', [X, E, F, M, o('dst'), o('a'), o('b'),
        b('rdna3'), b('compatMul')], []),
    'execute_float_fma32': ('floatFma32', [X, E, F, M, o('dst'), o('a'), o('b'), o('cc'),
        b('rdna3')], [b('dx9')]),
    'execute_mixed_fma': ('mixedFma', [X, E, F, M, o('dst'), o('a'), o('b'), o('cc'),
        ('narrow', 'nat', None), ('dstBytes', 'bm', None), b('rdna3'),
        b('preserveHalfDenormals', 'false'), b('gfx908', 'false')], []),
    'execute_byte_pack': ('bytePack', [X, E, F, M, o('dst'), o('a'), o('b'), o('cc')], []),
    'execute_dot2_f32': ('dot2F32', [X, E, F, M, o('dst'), o('a'), o('b'), o('cc'), b('bf16'),
        ('narrow', 'nat', None), ('replicate', 'nat', None)], []),
    'execute_float_unary16': ('floatUnary16', [X, E, F, M, o('dst'), o('src'), b('rdna3'),
        b('guestRounding', 'false'), b('zeroExtendLow', 'false'),
        ('lowZeroesHigh', 'writer', 'false')], []),
    'execute_float_binary16': ('floatBinary16', [X, E, F, M, o('dst'), o('a'), o('b'),
        b('rdna3'), b('zeroExtendLow', 'false')], []),
    'execute_float_ternary64': ('floatTernary64', [X, E, F, M, o('dst'), o('a'), o('b'),
        o('cc'), b('rdna3')], []),
    'execute_float_ternary32': ('floatTernary32', [X, E, F, M, o('dst'), o('a'), o('b'),
        o('cc'), b('rdna3')], []),
    'execute_float_ternary16': ('floatTernary16', [X, E, F, M, o('dst'), o('a'), o('b'),
        o('cc'), b('rdna3'), b('zeroExtendLow', 'false')], []),
    'execute_packed_binary16': ('packedBinary16', [X, E, F, M, o('dst'), o('a'), o('b'),
        b('rdna3'), ('narrow', 'nat', None)], []),
    'execute_packed_fma16': ('packedFma16', [X, E, F, M, o('dst'), o('a'), o('b'), o('cc'),
        b('rdna3'), ('narrow', 'nat', None), ('replicate', 'nat', None)], [b('accumulate')]),
    'execute_packed_fma32': ('packedFma32', [X, E, F, M, o('dst'), o('a'), o('b'), o('cc'),
        b('oldCdna')], []),
    'execute_packed_binary32': ('packedBinary32', [X, E, F, M, o('dst'), o('a'), o('b'),
        b('oldCdna')], []),
    'execute_fmac64': ('fmac64', [M, o('dst'), o('a'), o('b')], [b('oldCdna')]),
    'execute_pair_move': ('pairMove', [M, o('dst'), o('a'), ('b', 'optop', None)],
        [b('packed')]),
    'execute_widen32_to_pair': ('widen32ToPair', [X, E, F, M, o('dst'), o('src'),
        ('srcBytes', 'bm', None)], []),
    'execute_scaled_conversion': ('scaledConversion', [X, E, F, M, o('dst'), o('srcA'),
        ('srcB', 'optop', None), o('scale'), ('srcBytes', 'bm', None), ('dstBytes', 'bm', None)],
        [b('narrow'), b('ternary'), b('pairA', 'false'), b('pairD', 'false'),
         b('signedSpecialScale', 'false'), b('seedB', 'false')]),
    'execute_wide_scaled_widen': ('wideScaledWiden', [X, E, F, ('dst', 'base', None),
        ('src', 'base', None), o('scale'), ('outputWords', 'nat', None),
        ('mode', 'u64', '(0 : BitVec 64)'), ('inputWords', 'nat', '6')],
        [(None, 'false', 'false')]),
    'execute_wide_scaled_narrow': ('wideScaledNarrow', [X, E, F, ('dst', 'base', None),
        ('srcA', 'base', None), ('srcB', 'base', None), ('inputWords', 'nat', None),
        b('interleaved'), ('seed', 'optop', None), o('scale')], [b('ternary')]),
    'execute_division': ('division', [X, E, F, M, o('dst'), o('a'), o('b'), o('cc'), b('rdna3'),
        ('sdst', 'commit', 'none'), b('preserveInactive', 'false')],
        [('width', 'nat', None), ('op', 'divop', None)]),
}
# `execute_sdwa_selection<Bits>` without SDWA.
SELECTION = {
    '16': ('floatBinary16', [X, E, F, M, o('dst'), o('a'), o('b'), b('rdna3'),
           b('zeroExtendLow', 'false')], []),
    '32': ('floatBinary32', [X, E, F, M, o('dst'), o('a'), o('b'), b('rdna3'),
           (None, 'skip', None), ('compatMul', 'fixed', 'false')], []),
}
DIVOPS = {'amdgpu::arith::DivisionOperation::Scale': '.scale',
          'amdgpu::arith::DivisionOperation::Fmas': '.fmas',
          'amdgpu::arith::DivisionOperation::Fixup': '.fixup'}


def conv_arg(kind, v):
    if kind == 'u64':
        return bv(v)
    if kind == 'bool':
        return boolean(v)
    if kind == 'bm':
        if v.ty == 'int':
            return '(%s : BitVec 4)' % (hex(v.val) if v.val > 9 else str(v.val))
        return '(%s).setWidth 4' % bv(v)
    if kind == 'u32':
        if v.ty == 'int':
            return '(%d : BitVec 32)' % v.val
        return '(%s).setWidth 32' % bv(v)
    if kind == 'nat':
        if v.ty == 'int':
            return str(v.val)
        return '(%s).toNat' % bv(v)
    if kind == 'op':
        if v.ty != 'op':
            raise Unsupported('operand argument %r' % v)
        return v.s
    if kind == 'optop':
        if v.ty == 'op':
            return '(some %s)' % v.s
        if v.ty == 'optop':
            return v.s
        raise Unsupported('optional operand argument %r' % v)
    if kind == 'base':
        if v.ty == 'nat':
            return v.s
        if v.ty == 'int':
            return str(v.val)
        raise Unsupported('base argument %r' % v)
    if kind == 'writer':
        if v.ty != 'writer':
            raise Unsupported('writer argument %r' % v)
        return v.s
    if kind == 'commit':
        if v.ty == 'commit':
            return v.s
        if v.ty == 'optop' and v.s == 'none':
            return 'none'
        raise Unsupported('commit argument %r' % v)
    raise Unsupported('argument kind %s' % kind)


def arg_value(a, env):
    t = a['t']
    if t == 'op':
        if a['v'] not in env.ops:
            raise Unsupported('operand %s' % a['v'])
        return V('op', env.ops[a['v']])
    if t == 'var':
        if a['v'] not in env.vars:
            raise Unsupported('variable %s' % a['v'])
        return env.vars[a['v']]
    if t in ('lit', 'expr', 'flags'):
        return tr(Parser(a['v']).parse(), env)
    raise Unsupported('argument type %s' % t)


def entry_of(name, mirrors):
    if name not in mirrors:
        raise Unsupported('no Lean mirror for %s' % name)
    mod, full = mirrors[name]
    return '⟨"%s", %s⟩' % (name, full), mod


def tr_helper_call(p, env, mirrors, imports):
    fn = p['fn'].split('::')[-1]
    targs = p.get('targs') or []
    args = [a for a in p['args'] if a['t'] not in ('wf', 'this')]
    if fn == 'execute_move32':
        if len(args) != 2:
            raise Unsupported('execute_move32 arguments')
        d, s = (conv_arg('op', arg_value(a, env)) for a in args)
        # VOP3P has no SDWA destination selector (`requires { inst.sdwa_dst_sel_; }` fails).
        return 'executeMove32 c false %s %s' % (d, s)
    if fn == 'execute_sdwa_selection':
        if not env.sdwa_gone or len(targs) != 1 or targs[0] not in SELECTION:
            raise Unsupported('execute_sdwa_selection %r' % targs)
        lean, params, tparams = SELECTION[targs[0]]
        targs = []
    elif fn in HELPERS:
        lean, params, tparams = HELPERS[fn]
        if fn in ('execute_cdna_float_unary', 'execute_sdwa_binary32') and not env.sdwa_gone:
            raise Unsupported('%s without the SDWA dispatch' % fn)
        if tparams == 'ignore':
            tparams, targs = [], []
    else:
        raise Unsupported('helper %s' % fn)
    if len(args) > len([q for q in params if q[1] != 'fixed']):
        raise Unsupported('%s: too many arguments' % fn)
    out = []
    ai = 0
    for name, kind, default in params:
        if kind == 'fixed':
            out.append('(%s := %s)' % (name, default))
            continue
        a = args[ai] if ai < len(args) else None
        ai += 1
        if kind == 'skip':
            continue
        if a is None:
            if default is None:
                raise Unsupported('%s: missing argument %s' % (fn, name))
            out.append('(%s := %s)' % (name, default))
            continue
        if kind == 'entry':
            if a['t'] != 'entry' or '_w64' not in a['v']:
                raise Unsupported('%s: wave64 entry expected' % fn)
            s, mod = entry_of(a['v'], mirrors)
            imports.add(mod)
            out.append(s)
            continue
        if a['t'] == 'entry':
            raise Unsupported('%s: unexpected entry' % fn)
        v = arg_value(a, env)
        if kind == 'commit' and v.ty == 'commit':
            env.commit = v.commit
        out.append('(%s := %s)' % (name, conv_arg(kind, v)))
    if len(targs) > len(tparams):
        raise Unsupported('%s: template arguments %r' % (fn, targs))
    for j, (name, kind, default) in enumerate(tparams):
        t = targs[j] if j < len(targs) else None
        if kind == 'false':
            if t not in (None, 'false'):
                raise Unsupported('template argument %s' % t)
            continue
        if t is None:
            if default is None:
                raise Unsupported('%s: missing template argument %s' % (fn, name))
            out.append('(%s := %s)' % (name, default))
        elif kind == 'bool':
            if t not in ('true', 'false'):
                raise Unsupported('template argument %s' % t)
            out.append('(%s := %s)' % (name, t))
        elif kind == 'nat':
            out.append('(%s := %d)' % (name, int(t)))
        elif kind == 'divop':
            out.append('(%s := %s)' % (name, DIVOPS[t]))
        else:
            raise Unsupported('template kind %s' % kind)
    return '%s c %s' % (lean, ' '.join(out))


# ---------------------------------------------------------------------------------------------
# Statements

DECL_TYPES = {'uint64_t': 'uint64_t', 'const uint64_t': 'uint64_t', 'const uint8_t': 'uint8_t',
              'uint8_t': 'uint8_t', 'const unsigned': 'unsigned', 'unsigned': 'unsigned',
              'const uint32_t': 'uint32_t', 'uint32_t': 'uint32_t'}
BASE_DECL = re.compile(r'^wf\.vgpr_alloc\(\)\.base \+ amdgpu::apply_gpr_idx\(wf, \*(\w+), '
                       r'(\w+)\.vgpr_msb_role\(\)\)$')


class Body:
    """Lean binders (`let`/bind/guard lines) and the final expression."""

    def __init__(self):
        self.lines = []   # (kind, name or None, text, deps text)
        self.final = None


def bind_let(body, env, name, v, decl_ty):
    mask = {'uint8_t': 0xFF, 'unsigned': 0xFFFFFFFF, 'uint32_t': 0xFFFFFFFF}.get(decl_ty)
    if v.ty == 'int':
        v = V('bv', bv(lit(v.val & mask if mask else v.val)))
    elif v.ty == 'bv' and mask:
        v = V('bv', '%s (%s)' % ('u8' if mask == 0xFF else 'u32', v.s))
    if v.ty == 'bv':
        body.lines.append(('let', name, 'let %s : BitVec 64 := %s' % (name, v.s)))
        env.vars[name] = V('bv', name)
    elif v.ty == 'bool':
        body.lines.append(('let', name, 'let %s : Bool := %s' % (name, v.s)))
        env.vars[name] = V('bool', name)
    elif v.ty == 'opt':
        body.lines.append(('let', name, 'let %s : Option Nat := %s' % (name, v.s)))
        env.vars[name] = V('opt', name)
    else:
        raise Unsupported('declaration of %r' % v)


def emit_parts(parts, body, env, mirrors, imports):
    for idx, p in enumerate(parts):
        k = p['k']
        if body.final is not None:
            if k == 'return':
                continue
            raise Unsupported('statement after the helper call: %r' % k)
        if k == 'guard':
            g = p['g']
            if g in ('modifier_dispatch_dpp_sdwa', 'modifier_dispatch_dpp'):
                if p.get('v', {}).get('f') != 'src0':
                    raise Unsupported('modifier dispatch field')
                sdwa = g == 'modifier_dispatch_dpp_sdwa'
                body.lines.append(('stmt', None, 'modifierGap true %s (Cdna4.fieldOf i "src0") '
                                   '>>= fun _ =>' % ('true' if sdwa else 'false')))
                env.dpp_gone = True
                env.sdwa_gone = env.sdwa_gone or sdwa
            elif g == 'exec_zero':
                env.uses.add('exec')
                body.lines.append(('stmt', None, 'if exec == 0 then noOp else'))
            elif g == 'semantics_decl':
                body.lines.append(('let', 'semantics',
                                   'let semantics : BitVec 64 := c.arithmeticFlags &&& '
                                   'semanticsMask'))
                env.vars['semantics'] = V('bv', 'semantics')
            elif g == 'reject':
                if p['v'].get('error') != 'UnsupportedOperandValue':
                    raise Unsupported('reject error %r' % p['v'])
                cv = tr(Parser(p['v']['if']).parse(), env)
                cb = const_bool(cv)
                if cb is False:
                    continue
                if cb is True:
                    body.final = 'rejectUnsupported'
                    continue
                body.lines.append(('stmt', None, 'if %s then rejectUnsupported else' % boolean(cv)))
            else:
                raise Unsupported('guard %s' % g)
        elif k == 'if':
            cv = tr(Parser(p['cond']).parse(), env)
            cb = const_bool(cv)
            if cb is False:
                if p.get('else'):
                    emit_parts(p['else'], body, env, mirrors, imports)
                continue
            if cb is True:
                emit_parts(p['then'], body, env, mirrors, imports)
                continue
            raise Unsupported('runtime if %s' % p['cond'])
        elif k == 'decl':
            name, ty, init = p['name'], p['type'], p.get('init')
            if isinstance(init, dict) and init.get('t') == 'lambda':
                b = init.get('body') or []
                ok = (len(b) == 2 and b[0].get('k') == 'decl' and b[1].get('k') == 'call'
                      and b[1]['fn'] == 'amdgpu::write_wave_mask_scalar'
                      and b[1]['args'][0]['t'] == 'op'
                      and b[1]['args'][2] == {'t': 'var', 'v': b[0]['name']}
                      and b[0].get('init') == init.get('params', '').split()[-1])
                if not ok:
                    raise Unsupported('lambda %r' % init)
                sd = b[1]['args'][0]['v']
                env.vars[name] = V('commit', '(some %s)' % env.ops[sd], sd)
                continue
            if ty == 'auto &' and init == 'wf.cu()':
                continue
            if init is None or p.get('ctor'):
                raise Unsupported('declaration %s %s' % (ty, name))
            m = BASE_DECL.match(init)
            if m:
                off, o = m.group(1), m.group(2)
                if env.vars.get(off, V('x', '')).ty != 'opt' or o not in env.ops:
                    raise Unsupported('base %s' % init)
                body.lines.append(('bind', name, 'liftRd (applyGprIdxP c (%s.getD 0) %s.role) >>= '
                                   'fun %s =>' % (off, env.ops[o], name)))
                env.vars[name] = V('nat', name)
                continue
            v = tr(Parser(init).parse(), env)
            if ty == 'auto':
                bind_let(body, env, name, v, 'auto')
            elif ty in DECL_TYPES:
                bind_let(body, env, name, v, DECL_TYPES[ty])
            else:
                raise Unsupported('declaration type %s' % ty)
        elif k == 'flag_if':
            cv = tr(Parser(p['if']).parse(), env)
            bit = CONSTS.get(p['bit'])
            if not bit or 'flags' not in env.vars:
                raise Unsupported('flag_if %r' % p)
            body.lines.append(('let', 'flags', 'let flags : BitVec 64 := if %s then flags ||| %s '
                               'else flags' % (boolean(cv), bit)))
        elif k == 'assign':
            lhs, op = p['lhs'], p['op']
            if lhs not in env.vars or env.vars[lhs].ty != 'bv':
                raise Unsupported('assignment to %s' % lhs)
            v = tr(Parser(p['rhs']).parse(), env)
            if op == '|=':
                text = '%s ||| %s' % (lhs, bv(v))
            elif op == '=':
                text = bv(v)
            else:
                raise Unsupported('assignment %s' % op)
            body.lines.append(('let', lhs, 'let %s : BitVec 64 := %s' % (lhs, text)))
        elif k == 'modifiers':
            terms = []
            for t in p['terms']:
                if 'lit' in t:
                    v = tr(Parser(t['lit']).parse(), env)
                    terms.append(v)
                elif 'if' in t:
                    cv = tr(Parser(t['if']).parse(), env)
                    cb = const_bool(cv)
                    if cb is False:
                        continue
                    b = V('bv', CONSTS[t['bit']])
                    terms.append(b if cb else V('bv', '(if %s then %s else 0)'
                                                % (boolean(cv), b.s)))
                elif 'times' in t:
                    tv = tr(Parser(t['times']).parse(), env)
                    terms.append(V('bv', '(%s * %s)' % (bv(tv), CONSTS[t['bit']])))
                else:
                    raise Unsupported('modifier term %r' % t)
            terms = [t for t in terms if not (t.ty == 'int' and t.val == 0)]
            text = ' ||| '.join(bv(t) for t in terms) if terms else '0'
            if p.get('op') == '|=':
                text = 'modifiers ||| ' + (text if len(terms) <= 1 else '(%s)' % text)
            elif p.get('op') not in (None, '='):
                raise Unsupported('modifiers op %r' % p.get('op'))
            body.lines.append(('let', 'modifiers', 'let modifiers : BitVec 64 := %s' % text))
            env.vars['modifiers'] = V('bv', 'modifiers')
        elif k == 'call':
            body.final = tr_helper_call(p, env, mirrors, imports)
        elif k == 'return':
            if body.final is None:
                body.final = 'noOp'
        else:
            raise Unsupported('part %s' % k)


IDENT = re.compile(r'[A-Za-z_][A-Za-z_0-9]*')


def prune(body, keep):
    """Drop `let`/bind lines whose name the rest of the body does not use."""
    used = set(IDENT.findall(body.final)) | set(keep)
    out = []
    for kind, name, text in reversed(body.lines):
        if kind in ('let', 'bind') and name not in used:
            continue
        rhs = text.split(':=', 1)[1] if kind == 'let' else text
        if kind == 'let':
            used.discard(name)
        used |= set(IDENT.findall(rhs))
        out.append((kind, name, text))
    body.lines = list(reversed(out))
    return used


# ---------------------------------------------------------------------------------------------
# Forms

def camel(cls):
    return cls[0].lower() + cls[1:]


def load(root):
    fam = json.load(open(os.path.join(root, 'inventory/isa', ARCH, 'families.json')))['classes']
    ids = sorted(int(k) for k, v in fam.items() if v == FAMILY)
    forms, spec = {}, {}
    for line in open(os.path.join(root, 'inventory/isa', ARCH, 'forms.jsonl')):
        r = json.loads(line)
        forms[r['id']] = r
    for line in open(os.path.join(root, 'inventory/isa', ARCH, 'execspec.jsonl')):
        r = json.loads(line)
        if r['body'] == 'impl':
            spec[r['id']] = r
    mirrors = {}
    api = os.path.join(root, API_DIR)
    for fn in sorted(os.listdir(api)):
        if not fn.endswith('.lean'):
            continue
        mod = 'RjArith.Api.' + fn[:-5]
        ns = []
        for line in open(os.path.join(api, fn)):
            m = re.match(r'namespace (\S+)', line)
            if m:
                ns.append(m.group(1))
                continue
            m = re.match(r'end (\S+)', line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop()
                continue
            m = re.match(r'def (rj_arith_\w+)\b', line)
            if m:
                mirrors.setdefault(m.group(1), (mod, '.'.join(ns + [m.group(1)])))
    return ids, forms, spec, mirrors


SLOT = re.compile(r'^\s*(src|dst)_operands_\[(\d+)\] = &(\w+);$')
COUNT = re.compile(r'^\s*num_(src|dst)_ = (\d+);$')


def ctor_slots(rj, form, cache={}):
    """The constructor's operand lists: `src_operands_[k] = &name` and `dst_operands_[k] = &name`
    at the top level of the body, `k` = 0 .. `num_src_`/`num_dst_` - 1. Any other slot action is
    refused."""
    path, line = form['constructor'].rsplit(':', 1)
    full = os.path.join(os.path.dirname(os.path.dirname(rj)), path)
    if full not in cache:
        cache[full] = open(full).read().split('\n')
    text = cache[full]
    k = int(line) - 1
    while not text[k].rstrip().endswith('{'):
        k += 1
    depth, body = 0, []
    while True:
        ln = text[k]
        depth += ln.count('{') - ln.count('}')
        body.append((depth, ln))
        k += 1
        if depth == 0:
            break
    slots = {'src': {}, 'dst': {}}
    counts = {}
    for d, ln in body:
        m = SLOT.match(ln)
        if m:
            if d != 1:
                raise Unsupported('guarded operand slot: %s' % ln.strip())
            slots[m.group(1)][int(m.group(2))] = m.group(3)
            continue
        m = COUNT.match(ln)
        if m and d == 1:
            counts[m.group(1)] = int(m.group(2))
            continue
        if '_operands_' in ln or 'num_src_' in ln or 'num_dst_' in ln:
            raise Unsupported('operand slot action: %s' % ln.strip())
    out = {}
    for kind in ('src', 'dst'):
        n = counts.get(kind, 0)
        if sorted(slots[kind]) != list(range(n)):
            raise Unsupported('%s slots %s, count %d' % (kind, slots[kind], n))
        out[kind] = [slots[kind][j] for j in range(n)]
    return out['src'], out['dst']


def operand_env(form, rj):
    srcs, dsts = ctor_slots(rj, form)
    declared = {o['name'] for o in form['operands']}
    for n in srcs + dsts:
        if n not in declared:
            raise Unsupported('constructor slot %s is not a declared operand' % n)
    # A tied destination is also a source: it is named as the destination.
    srcs = [None if n in dsts else n for n in srcs]
    ops = {}
    lines = []
    for j, n in enumerate(srcs):
        if n is None:
            continue
        ops[n] = n
        lines.append((n, 'let %s := Cdna4.opnd srcs %d' % (n, j)))
    for j, n in enumerate(dsts):
        ops[n] = n
        lines.append((n, 'let %s := Cdna4.opnd dsts %d' % (n, j)))
    return ops, lines, dsts


def gen_form(cls, form, rec, mirrors, rj):
    if form['encoding'] not in VALU_ENCODINGS:
        raise Unsupported('encoding %s' % form['encoding'])
    ops, oplines, dsts = operand_env(form, rj)
    env = Env(ops)
    body = Body()
    imports = set()
    emit_parts(rec['parts'], body, env, mirrors, imports)
    if body.final is None:
        raise Unsupported('no helper call')
    used = prune(body, [])
    pre = []
    for name, text in oplines:
        if name in used:
            pre.append(text)
    reads = [('exec', 'liftRd (execMaskP c) >>= fun exec =>'),
             ('wm', 'liftRd (vgprWriteMaskP c) >>= fun wm =>'),
             ('gmode', 'liftRd (getCell .mode) >>= fun gmode =>')]
    lines = list(pre)
    # Guards first in ExecSpec order; state reads after the modifier dispatch.
    rest = [t for _, _, t in body.lines]
    head = []
    while rest and rest[0].startswith('modifierGap'):
        head.append(rest.pop(0))
    lines += head
    for name, text in reads:
        if name in used:
            lines.append(text)
    lines += rest
    defname = camel(rec['class'])
    uses = set()
    for ln in lines + [body.final]:
        uses |= set(IDENT.findall(ln))
    doc = rec['class'] + '::execute_impl'
    text = ['/-- `%s` (%s, class %d): %s.' % (doc, form['display'][0] if form.get('display')
                                                else form['mnemonic'], cls, rec['shape']),
            '',
            'Upstream: %s @ e74d2436 -/' % rec['upstream'],
            'def %s (c : WaveConfig) (%s : Decode.DecodedInst) (%s %s : List Opnd) : Body :='
            % (defname, 'i' if 'i' in uses else '_i', 'srcs' if 'srcs' in uses else '_srcs',
               'dsts' if 'dsts' in uses else '_dsts')]
    for ln in lines:
        text.append('  ' + ln)
    text.append('  ' + body.final)
    sd = 'none'
    if env.commit:
        sd = '(some (Cdna4.opnd dsts %d))' % dsts.index(env.commit)
    return defname, '\n'.join(text), imports, sd


HEADER = """-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/vfp.py from inventory/isa/cdna4/execspec.jsonl; do not edit.
"""


def module_text(k, forms_text, imports):
    imp = ['import RjIsa.Exec.Hand.Cdna4.Vfp.Common'] + ['import ' + m for m in sorted(imports)]
    return (HEADER + '\n'.join(imp) + '\n\n/-!\n# Generated U-VFP forms (part %d)\n\nThe `execute_impl` '
            'bodies of the cdna4 VFP classes, translated from their ExecSpec parts '
            '(`tools/exec_gen/vfp.py`). Each body runs the modifier dispatch (DPP/SDWA: a model '
            'gap, `modifierGap`), the guards, the flag and modifier computations and one glue '
            'helper (`RjIsa.Glue.Vfp`).\n-/\n\nnamespace RjIsa.Exec.Gen.Cdna4.Vfp\n\nopen '
            'RjIsa.Operand RjIsa.Exec RjIsa.Glue RjIsa.Glue.Vfp RjIsa.Exec.Hand.Cdna4.Vfp '
            'RjArith\nopen RjIsa.Exec.Vfp\n\n' % k
            + '\n\n'.join(forms_text) + '\n\nend RjIsa.Exec.Gen.Cdna4.Vfp\n')


def verify_text(k, defs):
    lines = [HEADER.rstrip('\n'), 'import RjIsa.Verify.ExecVfp',
             'import RjIsa.Exec.Gen.Cdna4.Vfp%d' % k, '',
             '/-!', '# Frames of the generated U-VFP forms (part %d)' % k, '',
             'Every form writes only VGPR words of lanes of `EXEC & vgpr_write_mask`, TRAPSTS and '
             'the declared',
             'scalar destination of DIV_SCALE (`VfpFrame`), by the combinator lemmas of '
             '`RjIsa.Verify.ExecVfp`.', '-/', '',
             'namespace RjIsa.Exec.Gen.Cdna4.Vfp', '',
             'open RjIsa.Operand RjIsa.Exec RjIsa.Exec.VfpVerify', '']
    for d, sd in defs:
        lines.append('theorem %s_frame (c : WaveConfig) (i : Decode.DecodedInst) '
                     '(srcs dsts : List Opnd) (g : Loc → BitVec 64) :' % d)
        lines.append('    FrameOK g (VfpFrame c g %s) (%s c i srcs dsts) := by' % (sd, d))
        lines.append('  unfold %s; vfp_form' % d)
        lines.append('')
    lines.append('end RjIsa.Exec.Gen.Cdna4.Vfp')
    return '\n'.join(lines) + '\n'


def forms_text(chunks, groups, frames, sds):
    """The family frame over `buckets` (`groups`: the registry's buckets; `frames`: the frame
    lemma of each entry, in order) and the callback-boundary theorems. `sds`: class id ->
    destination index of the declared scalar destination."""
    out = [HEADER.rstrip('\n')]
    out += ['import RjIsa.Verify.ExecVfpGen%d' % k for k in range(chunks)]
    out += ['import RjIsa.Exec.Families.Vfp', '', '/-!', '# Frames of the U-VFP family (V1)', '',
            '`buckets_frame`: every form of `Families.Vfp.buckets` is non-SALU, and its class '
            'callback writes',
            'only VGPR words of lanes of `EXEC & vgpr_write_mask`, TRAPSTS and the declared scalar',
            'destination of DIV_SCALE (`scalarDst`), by the per-form lemmas of '
            '`RjIsa.Verify.ExecVfpGen*`; `bucket_frame` and `formList_frame` follow.', '',
            'At the callback boundary of an execution table that runs the family\'s form (as '
            '`Table.forms` does',
            'for every VFP class):', '',
            '* `vfp_inactive`: a lane outside `EXEC & vgpr_write_mask` keeps its value in every '
            'VGPR;',
            '* `vfp_scalar_unchanged`: SCC, VCC and EXEC are unchanged unless a scalar destination '
            'is declared;',
            '* `vfp_eq_slice`: the post-state is the slice execution of the locked body '
            '(`exec_eq_slice`).', '-/', '',
            'namespace RjIsa.Exec.Families.Vfp', '',
            'open RjIsa.Operand RjIsa.Exec RjIsa.Exec.VfpVerify', '',
            '/-- The declared scalar destination of a class (DIV_SCALE\'s SDST). -/',
            'def scalarDst : Nat → List Opnd → Option Opnd']
    for cls in sorted(sds):
        out.append('  | %d, dsts => some (Cdna4.opnd dsts %d)' % (cls, sds[cls]))
    out += ['  | _, _ => none', '',
            '/-- Every form of the family writes within `VfpFrame` with its declared scalar '
            'destination. -/',
            'theorem buckets_frame : BucketsFrame scalarDst buckets := by',
            '  unfold buckets']
    it = iter(frames)
    for _, es in groups:
        out.append('  refine .cons ?_ ?_')
        for j in range(len(es)):
            out.append(('  · ' if j == 0 else '    ') + 'refine .cons rfl (fun c i g => %s c i '
                       '(srcOperandsMeta i) (dstOperandsMeta i) g) ?_' % next(it))
        out.append('    exact .nil')
    out += ['  exact .nil', '',
            '/-- The forms of every bucket of the family. -/',
            'theorem bucket_frame (b : Nat) : FormsFrame scalarDst (bucket b) := '
            'buckets_frame.lookup b', '',
            '/-- Every form of the family. -/',
            'theorem formList_frame : FormsFrame scalarDst formList := buckets_frame.flatMap', '',
            'variable {c : WaveConfig} {tbl : Nat → Option Cdna4.Form} {i : Decode.DecodedInst}',
            '  {s t : WaveState c} {e : Effects} {al : List Allow} {f : Cdna4.Form}', '',
            '/-- A VFP class at the callback boundary: a lane outside `EXEC & vgpr_write_mask` '
            'keeps its value',
            'in every VGPR. -/',
            'theorem vfp_inactive (ht : tbl i.cls = some f) (hv : Vfp.table i.cls = some f)',
            '    (h : Step.executeInstruction c i s tbl = .done t e al) {lane : Nat}',
            '    (hl : ((execMaskP c).run (readLoc s) &&& (vgprWriteMaskP c).run (readLoc s)).'
            'getLsbD lane = false)',
            '    (reg : Nat) : t.readCell (.vgpr reg lane) = s.readCell (.vgpr reg lane) :=',
            '  (bucket_frame (i.cls / 32)).inactive ht hv h hl reg', '',
            '/-- A VFP class without a declared scalar destination at the callback boundary: '
            'SCC (STATUS),',
            'VCC and EXEC are unchanged. -/',
            'theorem vfp_scalar_unchanged (ht : tbl i.cls = some f) (hv : Vfp.table i.cls = '
            'some f)',
            '    (hsd : scalarDst i.cls (dstOperandsMeta i) = none)',
            '    (h : Step.executeInstruction c i s tbl = .done t e al) :',
            '    t.readCell .status = s.readCell .status ∧',
            '      t.readCell (c.vccCell false) = s.readCell (c.vccCell false) ∧',
            '      t.readCell (c.vccCell true) = s.readCell (c.vccCell true) ∧',
            '      t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell '
            '.execHi :=',
            '  (bucket_frame (i.cls / 32)).scalar_unchanged ht hv hsd h', '',
            '/-- A VFP class at the callback boundary: the post-state is the slice execution of '
            'the family\'s',
            'locked body, with the reported ALU causes raised and the events applied '
            '(`Step.afterBody`). -/',
            'theorem vfp_eq_slice (ht : tbl i.cls = some f)',
            '    (h : Step.executeInstruction c i s tbl = .done t e al) :',
            '    ∃ r : Result, t = Step.afterBody (applyWrites s (execSlice '
            '(Step.lockedBody c f i).eff',
            '      (project s (Step.lockedBody c f i).eff))) r := by',
            "  obtain ⟨f', r, hf, rfl⟩ := executeInstruction_eq_slice_with h",
            '  rw [ht, Option.some.injEq] at hf',
            '  subst hf',
            '  exact ⟨r, rfl⟩', '',
            'end RjIsa.Exec.Families.Vfp']
    return '\n'.join(out) + '\n'


def bucket_groups(entries):
    """`entries` (sorted by class id) grouped by `class id // 32`: [(bucket, entries)]."""
    groups = []
    for e in entries:
        if groups and groups[-1][0] == e[0] // 32:
            groups[-1][1].append(e)
        else:
            groups.append((e[0] // 32, [e]))
    return groups


def registry_text(entries, chunks):
    imp = ['import RjIsa.Exec.Gen.Cdna4.Vfp%d' % k for k in range(chunks)]
    hand_mods = sorted({'RjIsa.Exec.Hand.Cdna4.Vfp.' + m for m, _ in HAND.values()})
    imp += ['import ' + m for m in hand_mods]
    out = [HEADER.rstrip('\n')] + imp + ['', '/-!',
           '# Family U-VFP (plan §4 Phase 2): VALU FP16/32/64, packed VOP3P, mixed FMA, dot, '
           'division and scaled conversions', '',
           'Owned by the U-VFP unit. `table` maps a cdna4 class id to its form '
           '(`RjIsa.Exec.Cdna4.Form`);',
           '`classes` lists exactly the ids `table` covers, all assigned to VFP in',
           '`inventory/isa/cdna4/families.json`. Generated forms live in '
           '`RjIsa.Exec.Gen.Cdna4.Vfp*`, hand-written',
           'ones in `RjIsa.Exec.Hand.Cdna4.Vfp.*`; their O1 budgets in '
           '`tools/isarec/budgets/vfp.json`.', '',
           'Every class is a VALU instruction affected by MODE.VSKIP (its encoding constructor '
           'sets `VALU`',
           'and `VSKIP_AFFECTED`, `encodings.cpp`).', '-/', '',
           'namespace RjIsa.Exec.Families.Vfp', '',
           'open RjIsa.Operand RjIsa.Exec', '',
           '/-- A VALU, VSKIP-affected form. -/',
           'def valu (name : String) (body : (c : WaveConfig) → Decode.DecodedInst → List Opnd → '
           'List Opnd → Body) :',
           '    Cdna4.Form :=',
           '  { name, isValu := true, isSalu := false, vskip := true, body }', '',
           '/-- The forms of this family grouped by `class id / 32` (key, forms by class id), '
           'so that a table',
           'lookup walks one bucket: proofs that evaluate `RjIsa.Exec.Table.forms` (`rfl`, '
           '`decide`) pass',
           'through this family for every class after it. -/',
           'def buckets : List (Nat × List (Nat × Cdna4.Form)) := [']
    groups = bucket_groups(entries)
    for g, (b, es) in enumerate(groups):
        out.append('  (%d, [' % b)
        for j, (cls, name, qual) in enumerate(es):
            sep = ',' if j + 1 < len(es) else '])' + (',' if g + 1 < len(groups) else ']')
            out.append('    (%d, valu "%s" %s)%s' % (cls, name, qual, sep))
    out += ['', '/-- The forms of bucket `b` (`class id / 32`). -/',
            'def bucket (b : Nat) : List (Nat × Cdna4.Form) := (buckets.lookup b).getD []', '',
            '/-- The forms of this family, by class id. -/',
            'def formList : List (Nat × Cdna4.Form) := buckets.flatMap (·.2)', '',
            '/-- The forms of this family: the form in the class\'s bucket. -/',
            'def table (cls : Nat) : Option Cdna4.Form := (bucket (cls / 32)).lookup cls', '',
            '/-- The class ids `table` covers. -/',
            'def classes : List Nat := formList.map (·.1)', '',
            '-- Every form sits in the bucket of its class id.',
            '#guard buckets.all fun (b, l) => l.all fun (k, _) => k / 32 == b', '',
            'end RjIsa.Exec.Families.Vfp']
    return '\n'.join(out) + '\n'


def generate(root, rj):
    ids, forms, spec, mirrors = load(root)
    outputs = {}
    entries = []
    gen = []
    failed = []
    for cls in ids:
        form = forms[cls]
        name = form['display'][0] if form.get('display') else form['mnemonic'].lower()
        if cls in HAND:
            mod, d = HAND[cls]
            entries.append((cls, name, 'Hand.Cdna4.Vfp.%s' % d))
            continue
        try:
            d, text, imports, sd = gen_form(cls, form, spec[cls], mirrors, rj)
        except Unsupported as ex:
            failed.append((cls, form['class'], str(ex)))
            continue
        gen.append((cls, d, text, imports, sd))
        entries.append((cls, name, 'Gen.Cdna4.Vfp.%s' % d))
    if failed:
        for f in failed:
            print('unsupported: %d %s: %s' % f, file=sys.stderr)
        raise SystemExit('%d classes need hand bodies (add them to HAND)' % len(failed))
    chunks = [gen[k:k + CHUNK] for k in range(0, len(gen), CHUNK)]
    for k, ch in enumerate(chunks):
        imports = set()
        for _, _, _, im, _ in ch:
            imports |= im
        outputs['%s/Vfp%d.lean' % (GEN_DIR, k)] = module_text(k, [t for _, _, t, _, _ in ch], imports)
        outputs['%s/ExecVfpGen%d.lean' % (VER_DIR, k)] = verify_text(k, [(d, sd) for _, d, _, _, sd in ch])
    outputs[REGISTRY] = registry_text(entries, len(chunks))
    if HAND:
        raise SystemExit('hand bodies need frame lemmas in RjIsa/Verify/ExecVfpForms.lean')
    sds = {cls: int(sd.split()[-1].rstrip('))')) for cls, _, _, _, sd in gen if sd != 'none'}
    frames = ['Gen.Cdna4.Vfp.%s_frame' % d for _, d, _, _, _ in gen]
    outputs[FORMS] = forms_text(len(chunks), bucket_groups(entries), frames, sds)
    return outputs, len(gen), len(HAND)


# ---------------------------------------------------------------------------------------------
# cdna5 (gfx1250, Wave32): `--arch cdna5`
#
# Every class body is a tail `(c : WaveConfig) (i : Inst) (x : Dpp.Ctx) (ss : List Src) : Body`
# in `RjIsa/Exec/Families/Cdna5/Gen/Vfp<k>.lean`; the registry
# (`RjIsa/Exec/Families/Cdna5/Vfp.lean`) runs it through `RjIsa.Glue.Cdna5.Vfp.kernelOf`, which
# takes the modifier dispatch of `execute_impl` (none, DPP16, DPP16/DPP8) into
# `execute_modifier_impl` (`RjIsa.Exec.Families.Cdna5.Dpp`: the staging read from the class's
# modifier ExecSpec body) and arms the constructor's static ISA diagnostics. The tail is the
# modifier body after its DPP preamble, which equals `execute_impl` after the dispatch (checked);
# sources are `Src` (with the staged delegate), destinations `Opnd`.

GEN_DIR5 = 'RjIsa/Exec/Families/Cdna5/Gen'
REGISTRY5 = 'RjIsa/Exec/Families/Cdna5/Vfp.lean'
VALU_ENCODINGS5 = {'VOP1', 'VOP2', 'VOP3', 'VOP3P'}

CONSTS5 = dict(CONSTS)
CONSTS5.update({'RJ_ARITH_MIX_BF16_A': 'mixBf16A', 'RJ_ARITH_MIX_BF16_B': 'mixBf16B',
                'RJ_ARITH_MIX_BF16_C': 'mixBf16C', 'RJ_ARITH_DOT_SIGNED_A': 'Int.dotSignedA',
                'RJ_ARITH_DOT_SIGNED_B': 'Int.dotSignedB'})


def src5(env, n):
    """The `Src` of operand `n` (a destination read as a source is undelegated)."""
    o = env.ops5[n]
    if o.get('src'):
        return o['src']
    return '({ o := %s } : Src)' % o['dst']


def dst5(env, n):
    o = env.ops5[n]
    if not o.get('dst'):
        raise Unsupported('operand %s is not a destination' % n)
    return o['dst']


def opnd5(env, n):
    o = env.ops5[n]
    return o['dst'] if o.get('dst') else '%s.o' % o['src']


def src_field5(e, env):
    p = path(e)
    if not p or not p.startswith('inst_.') or p.count('.') != 1:
        raise Unsupported('source field %r' % (e,))
    env.uses.add('d')
    return '(d.get "%s")' % p[6:]


def tr_path5(p, env):
    if p in env.ops5:
        return V('op5', None, p)
    if p.endswith('.encoding_value()') and p[:-17] in env.ops5:
        return V('bv', '(BitVec.ofNat 64 %s.ev)' % opnd5(env, p[:-17]))
    if p in STATE_CALLS:
        ty, s, use = STATE_CALLS[p]
        if use:
            env.uses.add(use)
        return V(ty, s)
    if p in CONSTS5:
        return V('bv', CONSTS5[p])
    if p in NAT_CONSTS:
        return V('natc', NAT_CONSTS[p])
    if p in INT_CONSTS:
        return lit(INT_CONSTS[p])
    if p.startswith('inst_.') and p.count('.') == 1:
        env.uses.add('d')
        return V('bv', '(fld d "%s")' % p[6:])
    raise Unsupported('identifier %s' % p)


def tr_call5(fn, args, e, env):
    """The cdna5 calls; None for the shared ones (casts, flag translations)."""
    if fn == 'amdgpu::vop3_opsel' and len(args) == 1 and path(args[0]) == 'inst_':
        env.uses.add('d')
        return V('bv', '(fld d "opsel")')
    if fn == 'amdgpu::packed_integer_negations' and len(args) == 2:
        if path(args[0]) != 'wf.cu().arch()' or path(args[1]) != 'inst_':
            raise Unsupported('packed_integer_negations %r' % (e,))
        env.uses.add('d')
        return V('bv', '((packedIntegerNegations c.family (d.get "neg") (d.get "neg_hi")).setWidth 64)')
    if fn == 'amdgpu::pk16_src_needs_narrowing' and len(args) == 2:
        sz = path(args[1])
        if not sz or not sz.endswith('.size_bits()') or sz[:-12] not in env.ops5:
            raise Unsupported('pk16 size %r' % (e,))
        return V('bool', '(pk16SrcNeedsNarrowing %s %s.size)' % (src_field5(args[0], env),
                                                                opnd5(env, sz[:-12])))
    if fn == 'amdgpu::is_inline_float_src' and len(args) == 1:
        return V('bool', '(inlineFloatSrc %s)' % src_field5(args[0], env))
    if fn == 'amdgpu::dot2_src_needs_half_replication' and len(args) == 1:
        return V('bool', '(dot2SrcNeedsHalfReplication %s)' % src_field5(args[0], env))
    if fn == 'Isa::resolved_vgpr_offset' and len(args) == 4 and path(args[0]) == 'wf':
        a, b, r = path(args[1]), path(args[2]), path(args[3])
        o = a.rsplit('.', 1)[0] if a else None
        if (not a or not b or not r or not a.endswith('.opr_type_')
                or b != o + '.encoding_value_' or r != o + '.vgpr_msb_role()' or o not in env.ops5):
            raise Unsupported('resolved_vgpr_offset %r' % (e,))
        return V('roff', None, o)
    if fn == 'amdgpu::e32_word_operand' and len(args) == 1:
        n = path(args[0])
        if n not in env.ops5:
            raise Unsupported('e32_word_operand %r' % (e,))
        return V('e32w', None, n)
    if fn == 'amdgpu::e32_packed_vgpr_operand' and len(args) == 1:
        n = path(args[0])
        if n not in env.ops5:
            raise Unsupported('e32_packed_vgpr_operand %r' % (e,))
        return V('bool', '(e32Packed %s)' % src5(env, n))
    if fn in ('amdgpu::CvtScaleSelection::f4_f6', 'amdgpu::CvtScaleSelection::f8') and len(args) == 1:
        v = tr(args[0], env)
        lean = 'ScaleSel.f4f6' if fn.endswith('f4_f6') else 'ScaleSel.f8'
        return V('sel', '(%s (%s).toNat)' % (lean, bv(v)))
    return None


E5 = ('e', 'entry', None)


def s5(name, default=None):
    return (name, 'src', default)


def d5(name):
    return (name, 'dst', None)


HELPERS5 = {
    'execute_float_conversion': ('floatConversion', [E5, X, F, M, d5('dst'), s5('src'),
        b('fromDouble'), b('toDouble'), ('srcBytes', 'bm', BM), ('dstBytes', 'bm', BM)], []),
    'execute_unary32': ('unary32', [E5, X, F, M, d5('dst'), s5('src'), ('srcBytes', 'bm', BM),
        ('dstBytes', 'bm', BM)], []),
    'execute_binary32': ('binary32', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        ('dstBytes', 'bm', BM), ('negations', 'u32', '(0 : BitVec 32)'), ('aBytes', 'bm', BM),
        b('preserve', 'false')], []),
    'execute_ternary32': ('ternary32', [E5, X, F, M, d5('dst'), s5('a'), s5('b'), s5('cc'),
        ('aBytes', 'bm', BM), ('bBytes', 'bm', BM), ('srcExec', 'u64', '(BitVec.allOnes 64)'),
        ('negations', 'u32', '(0 : BitVec 32)'), ('countByte', 'nat', '0')], []),
    'execute_float_unary32': ('floatUnary32', [E5, X, F, M, d5('dst'), s5('src'), b('rdna3'),
        b('guestRounding', 'false'), b('compatAllExec', 'false')], []),
    'execute_exponent_sdwa': ('exponentSdwa', [E5, X, F, d5('dst'), s5('src')], []),
    'execute_cdna_integral_unary': ('cdnaIntegralUnary', [E5, X, F, M, d5('dst'), s5('src')],
        [b('half'), b('oldCdna')]),
    'execute_float_unary64': ('floatUnary64', [E5, X, F, M, d5('dst'), s5('src'), b('rdna3'),
        b('integerResult', 'false')], []),
    'execute_float_binary64': ('floatBinary64', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        b('rdna3')], []),
    'execute_float64_word': ('float64Word', [E5, X, F, M, d5('dst'), s5('a'), s5('b'), b('rdna3'),
        b('ldexp'), b('preopRounding', 'false')], []),
    'execute_float_pack': ('floatPack', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        b('halfSources')], []),
    'execute_float_binary32': ('floatBinary32', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        b('rdna3'), b('compatMul', 'false')], []),
    'execute_float_fma32': ('floatFma32', [E5, X, F, M, d5('dst'), s5('a'), s5('b'), s5('cc'),
        b('rdna3')], [b('dx9')]),
    'execute_mixed_fma': ('mixedFma', [E5, X, F, M, d5('dst'), s5('a'), s5('b'), s5('cc'),
        ('narrow', 'nat', None), ('dstBytes', 'bm', None), b('rdna3'),
        b('preserveHalfDenormals', 'false'), b('gfx908', 'false')], []),
    'execute_mixed_bf16': ('mixedBf16', [E5, F, M, d5('dst'), s5('a'), s5('b'), s5('cc'),
        ('dstBytes', 'bm', None)], []),
    'execute_packed_bf16': ('packedBf16', [E5, M, d5('dst'), s5('a'), s5('b'),
        ('cc', 'optsrc', None)], [b('ternary')]),
    'execute_byte_pack': ('bytePack', [E5, X, F, M, d5('dst'), s5('a'), s5('b'), s5('cc')], []),
    'execute_float_unary16': ('floatUnary16', [E5, X, F, M, d5('dst'), s5('src'), b('rdna3'),
        b('guestRounding', 'false'), b('zeroExtendLow', 'false'),
        ('lowZeroesHigh', 'writer', 'false')], []),
    'execute_float_binary16': ('floatBinary16', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        b('rdna3'), b('zeroExtendLow', 'false')], []),
    'execute_float_ternary64': ('floatTernary64', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        s5('cc'), b('rdna3')], []),
    'execute_float_ternary32': ('floatTernary32', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        s5('cc'), b('rdna3')], []),
    'execute_float_ternary16': ('floatTernary16', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        s5('cc'), b('rdna3'), b('zeroExtendLow', 'false')], []),
    'execute_packed_binary16': ('packedBinary16', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        b('rdna3'), ('narrow', 'nat', None)], []),
    'execute_packed_fma16': ('packedFma16', [E5, X, F, M, d5('dst'), s5('a'), s5('b'), s5('cc'),
        b('rdna3'), ('narrow', 'nat', None), ('replicate', 'nat', None)], [b('accumulate')]),
    'execute_packed_fma32': ('packedFma32', [E5, X, F, M, d5('dst'), s5('a'), s5('b'), s5('cc'),
        b('oldCdna')], []),
    'execute_packed_binary32': ('packedBinary32', [E5, X, F, M, d5('dst'), s5('a'), s5('b'),
        b('oldCdna')], []),
    'execute_fmac64': ('fmac64', [M, d5('dst'), s5('a'), s5('b')], [(None, 'false', 'false')]),
    'execute_literal_fma64': ('literalFma64', [d5('dst'), s5('a'), s5('b'), s5('literal')],
        [b('multiply')]),
    'execute_widen32_to_pair': ('widen32ToPair', [E5, X, F, M, d5('dst'), s5('src'),
        ('srcBytes', 'bm', None)], []),
    'execute_pseudo_scalar': ('pseudoScalar', [E5, F, M, d5('dst'), s5('src'), b('half')], []),
    'execute_wide_scaled_widen': ('wideScaledWidenByte', [E5, X, F, ('dst', 'base', None),
        ('src', 'base', None), s5('scale'), ('outputWords', 'nat', None),
        ('mode', 'u64', '(0 : BitVec 64)'), ('inputWords', 'nat', '3'), ('sel', 'sel', None)],
        [(None, 'true', 'true')]),
    'execute_wide_scaled_narrow': ('wideScaledNarrow', [E5, X, F, ('dst', 'base', None),
        ('srcA', 'base', None), ('srcB', 'base', None), ('inputWords', 'nat', None),
        b('interleaved'), ('seed', 'optsrc', None), s5('scale')],
        [b('ternary'), (None, 'true', 'true'), ('outputWords', 'nat', '3')]),
    'execute_division': ('division', [E5, X, F, M, d5('dst'), s5('a'), s5('b'), s5('cc'),
        b('rdna3'), ('sdst', 'commit', 'none'), b('preserveInactive', 'false')],
        [('width', 'nat', None), ('op', 'divop', None)]),
    'execute_packed_f64': ('packedF64', [E5, M, d5('dst'), s5('a'), s5('b'),
        ('cc', 'optsrc', 'none')], [b('fma')]),
    'execute_packed_u64': ('packedU64', [E5, M, d5('dst'), s5('a'), s5('b'),
        ('cc', 'optsrc', 'none')], [b('shiftAdd')]),
}


def conv_arg5(kind, v, env):
    if kind == 'src':
        if v.ty != 'op5':
            raise Unsupported('source argument %r' % v)
        return src5(env, v.val)
    if kind == 'dst':
        if v.ty != 'op5':
            raise Unsupported('destination argument %r' % v)
        return dst5(env, v.val)
    if kind == 'optsrc':
        if v.ty in ('op5', 'optop5'):
            return '(some %s)' % src5(env, v.val)
        if v.ty == 'optop' and v.s == 'none':
            return 'none'
        raise Unsupported('optional source argument %r' % v)
    if kind == 'sel':
        if v.ty != 'sel':
            raise Unsupported('scale selection argument %r' % v)
        return v.s
    if kind == 'op':
        raise Unsupported('cdna4 operand kind')
    return conv_arg(kind, v)


def arg_value5(a, env):
    t = a['t']
    if t == 'op':
        if a['v'] not in env.ops5:
            raise Unsupported('operand %s' % a['v'])
        return V('op5', None, a['v'])
    if t == 'var':
        if a['v'] in env.ops5:
            return V('op5', None, a['v'])
        if a['v'] not in env.vars:
            raise Unsupported('variable %s' % a['v'])
        return env.vars[a['v']]
    if t in ('lit', 'expr', 'flags'):
        return tr(Parser(a['v']).parse(), env)
    raise Unsupported('argument type %s' % t)


def tr_helper_call5(p, env, mirrors, imports):
    fn = p['fn'].split('::')[-1]
    targs = p.get('targs') or []
    args = [a for a in p['args'] if a['t'] not in ('wf', 'this')]
    if fn not in HELPERS5:
        raise Unsupported('helper %s' % fn)
    lean, params, tparams = HELPERS5[fn]
    if len(args) > len(params):
        raise Unsupported('%s: too many arguments' % fn)
    out = []
    for j, (name, kind, default) in enumerate(params):
        a = args[j] if j < len(args) else None
        if kind == 'skip':
            if a is not None and a['t'] == 'entry' and '_w64' not in a['v']:
                raise Unsupported('%s: Wave64 entry expected, got %s' % (fn, a['v']))
            continue
        if a is None:
            if default is None:
                raise Unsupported('%s: missing argument %s' % (fn, name))
            out.append('(%s := %s)' % (name, default))
            continue
        if kind == 'entry':
            if a['t'] != 'entry' or '_w64' in a['v']:
                raise Unsupported('%s: Wave32 entry expected' % fn)
            s, mod = entry_of(a['v'], mirrors)
            imports.add(mod)
            out.append(s)
            continue
        if a['t'] == 'entry':
            raise Unsupported('%s: unexpected entry' % fn)
        v = arg_value5(a, env)
        if kind == 'commit' and v.ty == 'commit':
            env.commit = v.commit
        out.append('(%s := %s)' % (name, conv_arg5(kind, v, env)))
    if len(targs) > len(tparams):
        raise Unsupported('%s: template arguments %r' % (fn, targs))
    for j, (name, kind, default) in enumerate(tparams):
        t = targs[j] if j < len(targs) else None
        if kind in ('false', 'true'):
            if t not in (None, kind):
                raise Unsupported('template argument %s' % t)
            continue
        if t is None:
            if default is None:
                raise Unsupported('%s: missing template argument %s' % (fn, name))
            out.append('(%s := %s)' % (name, default))
        elif kind == 'bool':
            if t not in ('true', 'false'):
                raise Unsupported('template argument %s' % t)
            out.append('(%s := %s)' % (name, t))
        elif kind == 'nat':
            out.append('(%s := %d)' % (name, int(t)))
        elif kind == 'divop':
            out.append('(%s := %s)' % (name, DIVOPS[t]))
        else:
            raise Unsupported('template kind %s' % kind)
    if env.suppress:
        if fn != 'execute_division':
            raise Unsupported('suppressed commit outside execute_division')
        out.append('(x := x)')
    return '%s c %s' % (lean, ' '.join(out))


BASE5 = re.compile(r'^wf\.vgpr_alloc\(\)\.base \+ \*(\w+)$')
SUPPRESS5 = ('amdgpu::dpp::dpp_source_suppressed_result(raw_result, dpp_old_secondary_dst_, '
             'dpp_old_exec_, dpp_source_write_mask_)')


def commit_lambda5(init, env):
    """A DIV_SCALE `commit_result` lambda: `write_wave_mask_scalar(sdst, wf, r)` of the raw
    result, possibly through `final_result` and, in a modifier body, the DPP16 source-write
    suppression. Returns (sdst, suppress)."""
    prm = init.get('params', '').split()[-1]
    b = init.get('body') or []
    if not b or b[-1].get('k') != 'call' or b[-1]['fn'] != 'amdgpu::write_wave_mask_scalar':
        raise Unsupported('lambda %r' % init)
    call = b[-1]
    if call['args'][0]['t'] != 'op' or call['args'][1]['t'] != 'wf':
        raise Unsupported('lambda %r' % init)
    sd = call['args'][0]['v']
    var = call['args'][2]
    if len(b) == 1 and var == {'t': 'var', 'v': prm}:
        return sd, False
    if (len(b) >= 2 and b[0] == {'k': 'decl', 'type': 'uint64_t', 'name': 'final_result',
                                 'init': prm} and var == {'t': 'var', 'v': 'final_result'}):
        if len(b) == 2:
            return sd, False
        if (len(b) == 3 and b[1].get('k') == 'if' and b[1]['cond'] == 'inst_.src0 == amdgpu::SRC_DPP'
                and not b[1].get('else')
                and b[1]['then'] == [{'k': 'assign', 'lhs': 'final_result', 'op': '=',
                                      'rhs': SUPPRESS5}]):
            return sd, True
    raise Unsupported('lambda %r' % init)


def emit_parts5(parts, body, env, mirrors, imports):
    pending = None
    for p in parts:
        k = p['k']
        if body.final is not None:
            if k == 'return':
                continue
            raise Unsupported('statement after the helper call: %r' % k)
        if k == 'guard':
            g = p['g']
            if g == 'exec_zero':
                env.uses.add('exec')
                body.lines.append(('stmt', None, 'if exec == 0 then noOp else'))
            elif g == 'semantics_decl':
                body.lines.append(('let', 'semantics',
                                   'let semantics : BitVec 64 := c.arithmeticFlags &&& '
                                   'semanticsMask'))
                env.vars['semantics'] = V('bv', 'semantics')
            elif g == 'reject':
                if p['v'].get('error') != 'UnsupportedOperandValue':
                    raise Unsupported('reject error %r' % p['v'])
                cv = tr(Parser(p['v']['if']).parse(), env)
                cb = const_bool(cv)
                if cb is False:
                    continue
                if cb is True:
                    body.final = 'rejectUnsupported'
                    continue
                body.lines.append(('stmt', None, 'if %s then rejectUnsupported else' % boolean(cv)))
            else:
                raise Unsupported('guard %s' % g)
        elif k == 'if':
            cv = tr(Parser(p['cond']).parse(), env)
            cb = const_bool(cv)
            if cb is False:
                if p.get('else'):
                    emit_parts5(p['else'], body, env, mirrors, imports)
                continue
            if cb is True:
                emit_parts5(p['then'], body, env, mirrors, imports)
                continue
            # A runtime branch whose `then` is one helper call and a return: the rest of the
            # body is the `else`.
            th = p['then']
            if pending or p.get('else') or not th or th[0]['k'] != 'call' or \
                    any(q['k'] != 'return' for q in th[1:]):
                raise Unsupported('runtime if %s' % p['cond'])
            pending = (boolean(cv), tr_helper_call5(th[0], env, mirrors, imports))
        elif k == 'decl':
            name, ty, init = p['name'], p['type'], p.get('init')
            if isinstance(init, dict) and init.get('t') == 'lambda':
                sd, sup = commit_lambda5(init, env)
                if sd not in env.ops5:
                    raise Unsupported('commit destination %s' % sd)
                env.vars[name] = V('commit', '(some %s)' % dst5(env, sd), sd)
                env.suppress = sup
                if sup:
                    env.uses.add('x')
                continue
            if ty == 'auto &' and init == 'wf.cu()':
                continue
            if init is None or p.get('ctor'):
                raise Unsupported('declaration %s %s' % (ty, name))
            m = BASE5.match(init)
            if m:
                off = m.group(1)
                if env.vars.get(off, V('x', '')).ty != 'opt':
                    raise Unsupported('base %s' % init)
                body.lines.append(('let', name, 'let %s : Nat := %s.getD 0' % (name, off)))
                env.vars[name] = V('nat', name)
                continue
            v = tr(Parser(init).parse(), env)
            if v.ty == 'roff':
                o = opnd5(env, v.val)
                body.lines.append(('bind', name, 'liftRd (resolvedVgprOffsetP %s.type %s.ev %s.role) '
                                   '>>= fun %s =>' % (o, o, o, name)))
                env.vars[name] = V('opt', name)
                continue
            if v.ty == 'e32w':
                n = v.val
                if env.ops5[n].get('src'):
                    body.lines.append(('let', name, 'let %s := e32Word %s' % (name, src5(env, n))))
                    env.ops5[name] = {'src': name}
                else:
                    body.lines.append(('let', name, 'let %s := e32WordDst %s' % (name, dst5(env, n))))
                    env.ops5[name] = {'dst': name}
                continue
            if v.ty == 'sel':
                body.lines.append(('let', name, 'let %s := %s' % (name, v.s)))
                env.vars[name] = V('sel', name)
                continue
            if ty == 'auto':
                bind_let(body, env, name, v, 'auto')
            elif ty in DECL_TYPES:
                bind_let(body, env, name, v, DECL_TYPES[ty])
            else:
                raise Unsupported('declaration type %s' % ty)
        elif k == 'flag_if':
            cv = tr(Parser(p['if']).parse(), env)
            bit = CONSTS5.get(p['bit'])
            if not bit or 'flags' not in env.vars:
                raise Unsupported('flag_if %r' % p)
            body.lines.append(('let', 'flags', 'let flags : BitVec 64 := if %s then flags ||| %s '
                               'else flags' % (boolean(cv), bit)))
        elif k == 'assign':
            lhs, op = p['lhs'], p['op']
            if lhs not in env.vars or env.vars[lhs].ty != 'bv':
                raise Unsupported('assignment to %s' % lhs)
            v = tr(Parser(p['rhs']).parse(), env)
            if op == '|=':
                text = '%s ||| %s' % (lhs, bv(v))
            elif op == '=':
                text = bv(v)
            else:
                raise Unsupported('assignment %s' % op)
            body.lines.append(('let', lhs, 'let %s : BitVec 64 := %s' % (lhs, text)))
        elif k == 'modifiers':
            terms = []
            for t in p['terms']:
                if 'lit' in t:
                    terms.append(tr(Parser(t['lit']).parse(), env))
                elif 'if' in t:
                    cv = tr(Parser(t['if']).parse(), env)
                    cb = const_bool(cv)
                    if cb is False:
                        continue
                    bt = V('bv', CONSTS5[t['bit']])
                    terms.append(bt if cb else V('bv', '(if %s then %s else 0)'
                                                 % (boolean(cv), bt.s)))
                elif 'times' in t:
                    tv = tr(Parser(t['times']).parse(), env)
                    terms.append(V('bv', '(%s * %s)' % (bv(tv), CONSTS5[t['bit']])))
                else:
                    raise Unsupported('modifier term %r' % t)
            terms = [t for t in terms if not (t.ty == 'int' and t.val == 0)]
            text = ' ||| '.join(bv(t) for t in terms) if terms else '0'
            if p.get('op') == '|=':
                text = 'modifiers ||| ' + (text if len(terms) <= 1 else '(%s)' % text)
            elif p.get('op') not in (None, '='):
                raise Unsupported('modifiers op %r' % p.get('op'))
            body.lines.append(('let', 'modifiers', 'let modifiers : BitVec 64 := %s' % text))
            env.vars['modifiers'] = V('bv', 'modifiers')
        elif k == 'call':
            body.final = tr_helper_call5(p, env, mirrors, imports)
        elif k == 'return':
            if body.final is None:
                body.final = 'noOp'
        else:
            raise Unsupported('part %s' % k)
    if pending:
        if body.final is None:
            raise Unsupported('runtime if without an else call')
        body.final = 'if %s then %s\n  else %s' % (pending[0], pending[1], body.final)


# The modifier body's DPP preamble (`execute_modifier_impl` before the shared tail).
PLAN5 = ('amdgpu::dpp::make_dpp_plan(wf.wf_size(), dpp_ctrl_, dpp_row_mask_, dpp_bank_mask_, '
         'dpp_bound_ctrl_, dpp_fi_, wf.exec(), true)')
BIND5 = 'wf.exec() & dpp_plan_.row_bank_mask & dpp_plan_.source_write_mask'
BYTES5 = re.compile(r'^amdgpu::true16_source_byte_mask\(amdgpu::vop3_opsel\(inst_\), (\d)\)$')
DPP16 = 'inst_.src0 == amdgpu::SRC_DPP'
DPP8 = 'amdgpu::dpp::is_src_dpp8(inst_.src0)'
SECONDARY5 = [
    {'k': 'decl', 'type': 'uint64_t', 'name': 'dpp_source_write_mask_', 'init': '~0ULL'},
    {'k': 'if', 'cond': DPP16, 'then': [{'k': 'assign', 'lhs': 'dpp_source_write_mask_',
                                         'op': '=', 'rhs': 'dpp_plan_.source_write_mask'}]},
    {'k': 'decl', 'type': 'uint64_t', 'name': 'dpp_old_secondary_dst_', 'init': '0'},
]


def staging5(call, srcs):
    """(source position, bytes) of an `apply_dpp`/`apply_dpp8` call."""
    a = call['args']
    if a[0]['t'] != 'op' or a[0]['v'] not in srcs:
        raise Unsupported('staged operand %r' % a[0])
    pos = srcs.index(a[0]['v'])
    by = None
    if len(a) == 6:
        m = BYTES5.match(a[5].get('v', '')) if a[5]['t'] == 'expr' else None
        if not m:
            raise Unsupported('staging bytes %r' % a[5])
        by = int(m.group(1))
    elif len(a) != 5:
        raise Unsupported('staging arguments %r' % a)
    return pos, by


def modifier_spec5(parts, srcs, disp):
    """The `Dpp.Spec` of a modifier body, whether it reads the old secondary destination, and
    its tail."""
    stage = by = None
    dpp8 = False
    signs = []
    scope = False
    secondary = False
    j = 0
    while j < len(parts):
        p = parts[j]
        k = p['k']
        if k == 'decl' and p['type'] in ('std::optional<StagedOperand>', 'amdgpu::dpp::DppPlan',
                                         'amdgpu::dpp::ScopedVgprWriteMask') and 'init' not in p:
            pass
        elif k == 'decl' and p['type'] == 'ScopedOperandDelegate':
            pass
        elif k == 'decl' and p['name'] == 'dpp_old_exec_' and p.get('init') == 'wf.exec()':
            pass
        elif parts[j:j + 3] == SECONDARY5:
            q = parts[j + 3] if j + 3 < len(parts) else {}
            want = {'k': 'if', 'cond': DPP16 + ' && (dpp_old_exec_ & ~dpp_source_write_mask_)',
                    'then': [{'k': 'assign', 'lhs': 'dpp_old_secondary_dst_', 'op': '=',
                              'rhs': 'amdgpu::read_wave_mask_scalar(sdst, wf)'}]}
            if q != want:
                raise Unsupported('secondary destination preamble %r' % q)
            secondary = True
            j += 4
            continue
        elif k == 'if' and p['cond'] in (DPP16, DPP8) and not p.get('else') and len(p['then']) == 1:
            t = p['then'][0]
            if p['cond'] == DPP16 and t == {'k': 'assign', 'lhs': 'dpp_plan_', 'op': '=',
                                            'rhs': PLAN5}:
                pass
            elif p['cond'] == DPP16 and t.get('k') == 'call' and t['fn'] == 'amdgpu::dpp::apply_dpp':
                stage, by = staging5(t, srcs)
            elif p['cond'] == DPP8 and t.get('k') == 'call' and t['fn'] == 'amdgpu::dpp::apply_dpp8':
                pos, b8 = staging5(t, srcs)
                if (pos, b8) != (stage, by):
                    raise Unsupported('DPP8 staging differs from DPP16')
                dpp8 = True
            elif (p['cond'] == DPP16 and t.get('k') == 'call'
                  and t['fn'] == 'dpp_write_mask_scope_.bind'
                  and [a.get('v') for a in t['args']] == ['wf', BIND5]):
                scope = True
            else:
                break
        elif k == 'call' and p['fn'] == 'amdgpu::dpp::apply_source_modifiers':
            a = p['args']
            if (len(a) != 6 or a[0]['t'] != 'op' or a[0]['v'] not in srcs or a[3]['t'] != 'lit'
                    or a[4] != {'t': 'expr', 'v': 'dpp_modifiers_'} or a[5]['t'] != 'lit'):
                raise Unsupported('apply_source_modifiers %r' % a)
            sign = int(a[3]['v'].rstrip('uUlL'), 0)
            signs.append((srcs.index(a[0]['v']), int(a[5]['v']), sign))
        else:
            break
        j += 1
    tail = parts[j:]
    if tail and tail[-1] == {'k': 'call', 'fn': 'dpp_write_mask_scope_.restore', 'args': []}:
        tail = tail[:-1]
    if stage is None or not scope or dpp8 != (disp == 'dual'):
        raise Unsupported('modifier preamble (stage %r, scope %r, dpp8 %r)' % (stage, scope, dpp8))
    fields = []
    if stage:
        fields.append('stage := %d' % stage)
    if by is not None:
        fields.append('bytes := .opsel %d' % by)
    if signs:
        fields.append('signs := [%s]' % ', '.join(
            '{ pos := %d, idx := %d, sign := %s }' % (q, i, hex(s)) for q, i, s in signs))
    spec = '{ %s }' % ', '.join(fields) if fields else '{}'
    return spec, secondary, tail


def ctor_body5(rj, form):
    """The constructor body lines (depth, text) of a cdna5 class."""
    path_, line = form['constructor'].rsplit(':', 1)
    full = os.path.join(os.path.dirname(os.path.dirname(rj)), path_)
    text = open(full).read().split('\n')
    k = int(line) - 1
    while not text[k].rstrip().endswith('{'):
        k += 1
    depth, body = 0, []
    while True:
        ln = text[k]
        depth += ln.count('{') - ln.count('}')
        body.append((depth, ln))
        k += 1
        if depth == 0:
            break
    return body


# The static diagnostics a cdna5 constructor arms, and the encoding conditions it arms them on.
STATIC_FLAGS5 = {'INVALID_IU_MODIFIERS': 'iu', 'RESERVED_CVT_SCALE_SELECTOR': 'reserved',
                 'CHECK_CVT_SCALE_OVERLAP': 'overlap'}
OTHER_DIAG5 = ('INVALID_MFMA_BROADCAST', 'INVALID_VOPD_OPERANDS', 'MISALIGNED_SCALAR_DATA')
STATIC_CONDS5 = {'inst_.opsel >= 12': 'fun d => 12 ≤ d.get "opsel"',
                 '(inst_.neg & 4u) || inst_.neg_hi':
                     'fun d => d.get "neg" &&& 4 != 0 || d.get "neg_hi" != 0'}
FLAG_SET5 = re.compile(r'^\s*flags_ \|= (\w+);$')
IF_OPEN5 = re.compile(r'^\s*if \((.*)\) \{$')


def static_ub5(rj, form):
    """The `kernelOf` arguments of the constructor's static diagnostic flags."""
    out = []
    lines = ctor_body5(rj, form)
    for j, (d, ln) in enumerate(lines):
        if any(f in ln for f in OTHER_DIAG5):
            raise Unsupported('static diagnostic %s' % ln.strip())
        m = FLAG_SET5.match(ln)
        if not m or m.group(1) not in STATIC_FLAGS5:
            if any(f in ln for f in STATIC_FLAGS5):
                raise Unsupported('static diagnostic %s' % ln.strip())
            continue
        name = STATIC_FLAGS5[m.group(1)]
        if d == 1:
            out.append('(%s := %s)' % (name, 'true' if name == 'overlap' else 'fun _ => true'))
            continue
        c = IF_OPEN5.match(lines[j - 1][1]) if j else None
        if d != 2 or not c or c.group(1) not in STATIC_CONDS5 or name == 'overlap':
            raise Unsupported('guarded static diagnostic %s' % ln.strip())
        out.append('(%s := %s)' % (name, STATIC_CONDS5[c.group(1)]))
    return out


def same_tail5(impl, mod):
    """`execute_impl` after the dispatch equals the modifier tail, up to the DIV_SCALE commit
    lambda (whose modifier copy applies the DPP16 suppression)."""
    if len(impl) != len(mod):
        return False
    for p, q in zip(impl, mod):
        if p == q:
            continue
        if (p.get('k') == q.get('k') == 'decl' and p['name'] == q['name']
                and isinstance(p.get('init'), dict) and p['init'].get('t') == 'lambda'
                and isinstance(q.get('init'), dict) and q['init'].get('t') == 'lambda'):
            continue
        return False
    return True


def load5(root):
    fam = json.load(open(os.path.join(root, 'inventory/isa/cdna5/families.json')))['classes']
    ids = sorted(int(k) for k, v in fam.items() if v == FAMILY)
    forms, spec = {}, {}
    for line in open(os.path.join(root, 'inventory/isa/cdna5/forms.jsonl')):
        r = json.loads(line)
        forms[r['id']] = r
    for line in open(os.path.join(root, 'inventory/isa/cdna5/execspec.jsonl')):
        r = json.loads(line)
        if r['id'] in forms and r['body'] in ('impl', 'modifier'):
            spec.setdefault(r['id'], {})[r['body']] = r
    _, _, _, mirrors = load(root)
    return ids, forms, spec, mirrors


def gen_form5(cls, form, recs, mirrors, rj):
    if form['encoding'] not in VALU_ENCODINGS5:
        raise Unsupported('encoding %s' % form['encoding'])
    impl, mod = recs['impl'], recs.get('modifier')
    ip = impl['parts']
    disp = 'none'
    if ip and ip[0]['k'] == 'guard' and ip[0]['g'] in ('modifier_dispatch_dpp',
                                                       'modifier_dispatch_dpp_dpp8'):
        if ip[0].get('v', {}).get('f') != 'src0':
            raise Unsupported('modifier dispatch field')
        disp = 'dpp16' if ip[0]['g'] == 'modifier_dispatch_dpp' else 'dual'
        ip = ip[1:]
    srcs, dsts = ctor_slots(rj, form)
    spec, secondary, tail = '{}', False, ip
    if disp != 'none':
        if mod is None:
            raise Unsupported('modifier dispatch without a modifier body')
        spec, secondary, tail = modifier_spec5(mod['parts'], srcs, disp)
        if not same_tail5(ip, tail):
            raise Unsupported('modifier tail differs from execute_impl')
    elif mod is not None:
        raise Unsupported('modifier body without a dispatch')
    env = Env({})
    env.c5 = True
    env.ops5 = {}
    env.suppress = False
    oplines = []
    for j, n in enumerate(srcs):
        sname = n + '_s' if n in dsts else n
        env.ops5.setdefault(n, {})['src'] = sname
        oplines.append((sname, 'let %s := srcAt ss %d' % (sname, j)))
    for j, n in enumerate(dsts):
        env.ops5.setdefault(n, {})['dst'] = n
        oplines.append((n, 'let %s := opnd i.dsts %d' % (n, j)))
    body = Body()
    imports = set()
    emit_parts5(tail, body, env, mirrors, imports)
    if body.final is None:
        raise Unsupported('no helper call')
    if env.suppress != secondary:
        raise Unsupported('secondary destination read without its suppressed commit')
    ub = static_ub5(rj, form)
    used = prune(body, [])
    reads = [('exec', 'liftRd (execMaskP c) >>= fun exec =>'),
             ('wm', 'liftRd (vgprWriteMaskP c) >>= fun wm =>'),
             ('gmode', 'liftRd (getCell .mode) >>= fun gmode =>')]
    lines = []
    pre = [t for n, t in oplines if n in used]
    uses = set(used)
    for t in pre:
        uses |= set(IDENT.findall(t.split(':=', 1)[1]))
    if 'd' in uses:
        lines.append('let d : Decode.Cdna5.DecodedInst := { cls := i.cls, words := i.words }')
    lines += pre
    for name, text in reads:
        if name in used:
            lines.append(text)
    lines += [t for _, _, t in body.lines]
    defname = camel(impl['class'])
    alln = set()
    for ln in lines + [body.final]:
        alln |= set(IDENT.findall(ln))
    mn = form['display'][0] if form.get('display') else form['mnemonic'].lower()
    doc = '/-- `%s::execute_impl` (%s, class %d): %s' % (impl['class'], mn, cls, impl['shape'])
    if disp != 'none':
        doc += '; the %s modifier path runs this tail in `execute_modifier_impl`' % (
            'DPP16' if disp == 'dpp16' else 'DPP16/DPP8')
    text = [doc + '.', '', 'Upstream: %s @ e74d2436' % impl['upstream']]
    if mod is not None:
        text.append('Upstream: %s @ e74d2436' % mod['upstream'])
    text[-1] += ' -/'
    text.append('def %s (%s : WaveConfig) (%s : Inst) (%s : Dpp.Ctx) (%s : List Src) : Body :='
                % (defname, 'c' if 'c' in alln else '_c', 'i' if 'i' in alln else '_i',
                   'x' if 'x' in alln else '_x', 'ss' if 'ss' in alln else '_ss'))
    for ln in lines:
        text.append('  ' + ln)
    text.append('  ' + body.final)
    kern = 'kernelOf c i "%s" .%s %s Gen.Cdna5.Vfp.%s' % (mn, disp, spec, defname)
    if ub:
        kern += ' ' + ' '.join(ub)
    return defname, '\n'.join(text), imports, mn, kern


HEADER5 = """-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/vfp.py --arch cdna5 from inventory/isa/cdna5/execspec.jsonl; do not edit.
"""


def module_text5(k, forms_text, imports):
    imp = ['import RjIsa.Glue.Cdna5.VfpConv', 'import RjIsa.Exec.Hand.Cdna4.Vfp.Common',
           'import RjArith.Int.Dot']
    imp += ['import ' + m for m in sorted(imports)]
    return (HEADER5 + '\n'.join(imp) + '\n\n/-!\n# Generated cdna5 VFP bodies (part %d)\n\n'
            'The tails of the `execute_impl` bodies of the cdna5 VFP classes after the modifier '
            'dispatch (equal\nto their `execute_modifier_impl` tails), translated from their '
            'ExecSpec parts\n(`tools/exec_gen/vfp.py --arch cdna5`): the guards, the flag and '
            'modifier computations and one\nglue helper (`RjIsa.Glue.Cdna5.Vfp`). '
            '`RjIsa.Glue.Cdna5.Vfp.kernelOf` runs them with the modifier\ndispatch and the '
            'static diagnostics (`RjIsa.Exec.Families.Cdna5.Vfp`).\n-/\n\n'
            'namespace RjIsa.Exec.Gen.Cdna5.Vfp\n\n'
            'open RjIsa.Operand (execMaskP vgprWriteMaskP getCell)\n'
            'open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vfp '
            'RjIsa.Glue.Cdna5.Vfp RjArith\n'
            'open RjIsa.Exec.Vfp (noOp u8 u32)\n'
            'open RjIsa.Exec.Hand.Cdna4.Vfp (rejectUnsupported)\n'
            'open RjIsa.Glue.Vfp (float16Flags float16F64Flags modeIeee modeDx10Clamp modeFp16Ovfl\n'
            '  modeDenormF32 modeDenormF16F64 modeRoundF32 modeRoundF16F64 pk16SrcNeedsNarrowing\n'
            '  inlineFloatSrc dot2SrcNeedsHalfReplication packedIntegerNegations dotClamp dotLoAHigh\n'
            '  dotLoBHigh dotHiALow dotHiBLow dotNegLoA dotNegLoB dotNegC dotNegHiA dotNegHiB '
            'dotAbsC)\n\n' % k
            + '\n\n'.join(forms_text) + '\n\nend RjIsa.Exec.Gen.Cdna5.Vfp\n')


def registry_text5(entries, chunks):
    imp = ['import RjIsa.Exec.Families.Cdna5.Gen.Vfp%d' % k for k in range(chunks)]
    out = [HEADER5.rstrip('\n')] + imp + ['', '/-!', '# cdna5 family VFP (Phase 8)', '',
           'Owned by the p8-vfp unit. `table` maps a cdna5 class id to its form '
           '(`RjIsa.Exec.Cdna5.Form`);',
           '`classes` lists exactly the ids `table` covers, all assigned to VFP in',
           '`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). '
           '`RjIsa.Exec.Table` joins',
           'the family tables (`families5`) and checks that the lists are disjoint and match '
           'the tables.', '',
           'Every form is generated (`tools/exec_gen/vfp.py --arch cdna5`): its body is '
           '`RjIsa.Glue.Cdna5.Vfp.kernelOf`',
           'with the class\'s modifier dispatch, DPP staging, static diagnostics and generated '
           'tail',
           '(`RjIsa.Exec.Gen.Cdna5.Vfp`). Every class is a VALU instruction.', '-/', '',
           'namespace RjIsa.Exec.Families.Cdna5.Vfp', '',
           'open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Glue.Cdna5.Vfp', '',
           '/-- A VALU form. -/',
           'def valu (name : String) (k : WaveConfig → Inst → Body) : Cdna5.Form :=',
           '  { name, isValu := true, isSalu := false, kernel := .body k }', '',
           '/-- The forms of this family grouped by `class id / 32` (key, forms by class id), '
           'so that a table',
           'lookup walks one bucket. -/',
           'def buckets : List (Nat × List (Nat × Cdna5.Form)) := [']
    groups = bucket_groups(entries)
    for g, (bk, es) in enumerate(groups):
        out.append('  (%d, [' % bk)
        for j, (cls, name, kern) in enumerate(es):
            sep = ',' if j + 1 < len(es) else '])' + (',' if g + 1 < len(groups) else ']')
            out.append('    (%d, valu "%s" fun c i =>' % (cls, name))
            out.append('      %s)%s' % (kern, sep))
    out += ['', '/-- The forms of bucket `b` (`class id / 32`). -/',
            'def bucket (b : Nat) : List (Nat × Cdna5.Form) := (buckets.lookup b).getD []', '',
            '/-- The forms of this family, by class id. -/',
            'def formList : List (Nat × Cdna5.Form) := buckets.flatMap (·.2)', '',
            '/-- The forms of this family: the form in the class\'s bucket. -/',
            'def table (cls : Nat) : Option Cdna5.Form := (bucket (cls / 32)).lookup cls', '',
            '/-- The class ids `table` covers. -/',
            'def classes : List Nat := formList.map (·.1)', '',
            '-- Every form sits in the bucket of its class id.',
            '#guard buckets.all fun (b, l) => l.all fun (k, _) => k / 32 == b', '',
            'end RjIsa.Exec.Families.Cdna5.Vfp']
    return '\n'.join(out) + '\n'


def generate5(root, rj):
    ids, forms, spec, mirrors = load5(root)
    outputs = {}
    entries = []
    gen = []
    failed = []
    for cls in ids:
        form = forms[cls]
        try:
            d, text, imports, mn, kern = gen_form5(cls, form, spec[cls], mirrors, rj)
        except Unsupported as ex:
            failed.append((cls, form['class'], str(ex)))
            continue
        gen.append((cls, d, text, imports))
        entries.append((cls, mn, kern))
    if failed:
        for f in failed:
            print('unsupported: %d %s: %s' % f, file=sys.stderr)
        raise SystemExit('%d cdna5 classes are not translated' % len(failed))
    chunks = [gen[k:k + CHUNK] for k in range(0, len(gen), CHUNK)]
    for k, ch in enumerate(chunks):
        imports = set()
        for _, _, _, im in ch:
            imports |= im
        outputs['%s/Vfp%d.lean' % (GEN_DIR5, k)] = module_text5(k, [t for _, _, t, _ in ch], imports)
    outputs[REGISTRY5] = registry_text5(entries, len(chunks))
    return outputs, len(gen), 0, [(GEN_DIR5, r'Vfp\d+\.lean$')]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--root', default=ROOT)
    ap.add_argument('--rj', default=os.environ.get('RJ'))
    ap.add_argument('--arch', default='cdna4', choices=('cdna4', 'cdna5'))
    a = ap.parse_args()
    if not a.rj:
        raise SystemExit('need the rocjitsu checkout: --rj or $RJ')
    if a.arch == 'cdna5':
        outputs, ngen, nhand, gens = generate5(a.root, a.rj)
    else:
        outputs, ngen, nhand = generate(a.root, a.rj)
        gens = [(GEN_DIR, r'Vfp\d+\.lean$'), (VER_DIR, r'ExecVfpGen\d+\.lean$')]
    bad = []
    for rel, text in sorted(outputs.items()):
        p = os.path.join(a.root, rel)
        if a.check:
            old = open(p).read() if os.path.exists(p) else None
            if old != text:
                bad.append(rel)
        else:
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, 'w') as f:
                f.write(text)
    stale = []
    for d, pat in gens:
        gdir = os.path.join(a.root, d)
        for fn in sorted(os.listdir(gdir)) if os.path.isdir(gdir) else []:
            rel = '%s/%s' % (d, fn)
            if re.match(pat, fn) and rel not in outputs:
                stale.append(rel)
    if a.check:
        if bad or stale:
            print('out of date: %s' % ' '.join(bad + stale), file=sys.stderr)
            return 1
        print('vfp generator: %d generated, %d hand, up to date' % (ngen, nhand))
        return 0
    for rel in stale:
        os.remove(os.path.join(a.root, rel))
    print('vfp generator: %d generated, %d hand, %d files' % (ngen, nhand, len(outputs)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
