# SPDX-License-Identifier: MIT
"""A small reader for the constructor/factory subset of rocjitsu's generated cdna4 C++.

The amdisa generator lowers each IR instruction to a C++ class constructor (operand members,
operand list wiring, literal/DPP/SDWA rewiring) and a decode factory (encoding validation and
per-class rejections).  This module parses that lowering back into a small, explicit AST that the
emitter prints as Lean data.  Any construct it does not recognise raises, so a generator change
cannot be dropped silently.

AST (tuples):
  expressions  ('c', int) | ('f', bitoff, width) | ('bin', op, a, b) | ('not', a) | ('neg', a)
               ('ite', c, a, b) | ('s32', a) | ('u32', a) | ('u16', a) | ('inR', a, [(lo, hi)])
               ('dppValid', a, wave, bcast, xmask) | ('isDpp8', a) | ('mfmaSrc2', v, acc)
               ('matBits', fmt, dim, k) | ('ty', name) | ('str', s) | ('enum', name)
               ('dvgpr', slot)  `slot.decoded_vgpr()` (a constructor's own operand member)
               cdna5 only: ('u64', a) `static_cast<uint64_t>`, ('tag', name) `Operand::UnpackedVgpr{}`
  pointers     ('ptr', struct, word_offset)

The cdna5 dialect (a Ctx built with a family map) also reads typed locals, `sizeof`, braced integer
initialisers, constant-folded word indices and the cdna5 helper calls.
"""
import re

TOKEN = re.compile(r'''
    (?P<ws>\s+|//[^\n]*|/\*.*?\*/)
  | (?P<s>"(?:\\.|[^"\\])*")
  | (?P<n>0[xX][0-9a-fA-F]+[uUlL]*|[0-9]+[uUlL]*)
  | (?P<i>[A-Za-z_]\w*)
  | (?P<p>::|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\|=|&=|\[\[|\]\]|[-+*/%<>=!&|^~?:;,.(){}\[\]])
''', re.S | re.X)


def tokenize(text):
    out = []
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise SyntaxError(f'cxx: cannot tokenize at {text[pos:pos + 40]!r}')
        pos = m.end()
        if m.lastgroup == 'ws':
            continue
        out.append((m.lastgroup, m.group(m.lastgroup)))
    return out


class ParseError(Exception):
    pass


BINOPS = [
    ['||'], ['&&'], ['|'], ['^'], ['&'], ['==', '!='], ['<', '<=', '>', '>='], ['<<', '>>'],
    ['+', '-'], ['*', '/', '%'],
]


class Ctx:
    """Name resolution for one class: struct layouts, constants, local pointer bindings."""

    def __init__(self, structs, consts, fam_struct, inst_off, fam_map=None):
        self.structs = structs          # struct -> {field: (bitoff, width)}
        self.consts = consts            # qualified constant name -> int
        self.fam_struct = fam_struct    # the class's OpEncoding struct
        self.inst_off = inst_off        # word offset of inst_ within the instruction window
        self.locals = {}                # local pointer variable -> ('ptr', struct, off)
        self.slots = ()                 # operand members `slot.decoded_vgpr()` may name
        # Encoding class -> struct. A map other than cdna4's FAM_STRUCT selects the cdna5
        # dialect (typed locals, sizeof, 64-bit literals, the cdna5 helper calls).
        self.fam_map = FAM_STRUCT if fam_map is None else fam_map
        self.cdna5 = fam_map is not None

    def struct_of(self, tname):
        t = tname.split('::')[-1]
        if t == 'OpEncoding':
            # Fam::OpEncoding or the class's own OpEncoding
            if '::' in tname:
                fam = tname.split('::')[0]
                return self.fam_map[fam]
            return self.fam_struct
        if t == 'MachineInst' or (self.cdna5 and t == 'uint32_t'):
            return None
        if t not in self.structs:
            raise ParseError(f'unknown struct {tname}')
        return t

    def field(self, ptr, name):
        _, struct, off = ptr
        if struct is None:
            raise ParseError(f'field {name} of untyped pointer')
        fields = self.structs[struct]
        if name not in fields:
            raise ParseError(f'{struct} has no field {name}')
        bit, width = fields[name]
        return ('f', 32 * off + bit, width)


FAM_STRUCT = {
    'Sop1': 'Sop1MachineInst', 'Sopc': 'SopcMachineInst', 'Sopp': 'SoppMachineInst',
    'Sopk': 'SopkMachineInst', 'Sop2': 'Sop2MachineInst', 'Smem': 'SmemMachineInst',
    'Vop1': 'Vop1MachineInst', 'Vopc': 'VopcMachineInst', 'Vop2': 'Vop2MachineInst',
    'Vop3p': 'Vop3pMachineInst', 'Vop3': 'Vop3MachineInst', 'Ds': 'DsMachineInst',
    'Mubuf': 'MubufMachineInst', 'Mtbuf': 'MtbufMachineInst', 'Flat': 'FlatMachineInst',
    'Vop3SdstEnc': 'Vop3SdstEncMachineInst', 'Vop3pMfma': 'Vop3pMfmaMachineInst',
}


class Parser:
    def __init__(self, toks, ctx):
        self.t = toks
        self.i = 0
        self.ctx = ctx

    # -- token helpers
    def peek(self, k=0):
        j = self.i + k
        return self.t[j] if j < len(self.t) else ('eof', '')

    def at(self, *vals):
        return self.peek()[1] in vals

    def next(self):
        tok = self.peek()
        self.i += 1
        return tok

    def expect(self, val):
        tok = self.next()
        if tok[1] != val:
            raise ParseError(f'expected {val!r}, got {tok[1]!r} near {self.context()}')
        return tok

    def context(self):
        return ' '.join(v for _, v in self.t[max(0, self.i - 6):self.i + 8])

    def qualified(self):
        parts = [self.next()[1]]
        while self.at('::'):
            self.next()
            parts.append(self.next()[1])
        return '::'.join(parts)

    def type_name(self):
        """Parse the inside of a cast: tokens up to the matching '>'."""
        depth = 0
        parts = []
        while True:
            tok = self.next()
            if tok[1] == '<':
                depth += 1
            elif tok[1] == '>':
                if depth == 0:
                    break
                depth -= 1
            elif tok[1] == '>>':
                raise ParseError('nested template in cast')
            parts.append(tok[1])
        return parts

    def skip_balanced(self, open_, close):
        self.expect(open_)
        depth = 1
        while depth:
            tok = self.next()
            if tok[0] == 'eof':
                raise ParseError('unbalanced')
            if tok[1] == open_:
                depth += 1
            elif tok[1] == close:
                depth -= 1

    # -- expressions
    def expr(self):
        c = self.binary(0)
        if self.at('?'):
            self.next()
            a = self.expr()
            self.expect(':')
            b = self.expr()
            return ('ite', c, a, b)
        return c

    def binary(self, level):
        if level == len(BINOPS):
            return self.unary()
        lhs = self.binary(level + 1)
        while self.peek()[0] == 'p' and self.at(*BINOPS[level]):
            op = self.next()[1]
            rhs = self.binary(level + 1)
            lhs = ('bin', op, lhs, rhs)
        return lhs

    def unary(self):
        if self.at('!'):
            self.next()
            return ('not', self.unary())
        if self.at('-'):
            self.next()
            return ('neg', self.unary())
        if self.at('&'):
            self.next()
            # address-of: &inst_ (pointer to the class encoding) or &member
            name = self.next()[1]
            if name == 'inst_':
                return ('ptr', self.ctx.fam_struct, self.ctx.inst_off)
            return ('addr', name)
        return self.postfix(self.primary())

    def postfix(self, e):
        while True:
            if self.at('->'):
                self.next()
                name = self.next()[1]
                if e[0] != 'ptr':
                    raise ParseError(f'-> on non-pointer {e}')
                e = self.ctx.field(e, name)
            elif self.at('.'):
                self.next()
                name = self.next()[1]
                if e == ('inst_',):
                    e = self.ctx.field(('ptr', self.ctx.fam_struct, self.ctx.inst_off), name)
                elif e[0] == 'struct':
                    e = self.ctx.field(('ptr', e[1], e[2]), name)
                else:
                    raise ParseError(f'. on {e}')
            elif self.at('['):
                self.next()
                idx = fold(self.expr())
                self.expect(']')
                if e[0] == 'ptr' and idx[0] == 'c':
                    e = ('f', 32 * (e[2] + idx[1]), 32)
                else:
                    raise ParseError(f'index {e}[{idx}]')
            else:
                return e

    def call_args(self):
        self.expect('(')
        args = []
        if not self.at(')'):
            args.append(self.expr())
            while self.at(','):
                self.next()
                args.append(self.expr())
        self.expect(')')
        return args

    def primary(self):
        kind, val = self.peek()
        if kind == 'n':
            self.next()
            return ('c', int(val.rstrip('uUlL'), 0))
        if kind == 's':
            self.next()
            s = val[1:-1]
            while self.peek()[0] == 's':
                s += self.next()[1][1:-1]
            return ('str', s)
        if val == '(':
            self.next()
            e = self.expr()
            self.expect(')')
            return e
        if kind != 'i':
            raise ParseError(f'unexpected {val!r} near {self.context()}')
        if val in ('reinterpret_cast', 'static_cast'):
            self.next()
            self.expect('<')
            tparts = self.type_name()
            self.expect('(')
            inner = self.expr()
            self.expect(')')
            tname = ''.join(p for p in tparts if p not in ('const', '*'))
            if val == 'reinterpret_cast':
                if inner[0] != 'ptr':
                    raise ParseError(f'reinterpret_cast of {inner}')
                return ('ptr', self.ctx.struct_of(tname), inner[2])
            if tname in ('int', 'int32_t'):
                return ('s32', inner)
            if tname in ('uint32_t', 'unsigned'):
                return ('u32', inner)
            if tname in ('uint16_t', 'unsignedshort', 'unsigned short'):
                return ('u16', inner)
            if tname == 'bool':
                return ('bin', '!=', inner, ('c', 0))
            if tname == 'uint64_t' and self.ctx.cdna5:
                return ('u64', inner)
            raise ParseError(f'static_cast<{tname}>')
        if val == 'sizeof' and self.ctx.cdna5:
            self.next()
            self.expect('(')
            tname = self.qualified()
            self.expect(')')
            if tname == 'OpEncoding':
                return ('c', self.ctx.structs[self.ctx.fam_struct]['__bits__'] // 8)
            if tname in ('uint32_t', 'MachineInst'):
                return ('c', 4)
            raise ParseError(f'sizeof({tname})')
        name = self.qualified()
        if self.ctx.cdna5:
            if name in ('uint32_t', 'uint64_t') and self.at('{'):
                self.next()
                e = self.expr()
                self.expect('}')
                return e
            if name in ('Operand::UnpackedVgpr', 'Operand::UnpackedSource') and self.at('{'):
                self.next()
                self.expect('}')
                return ('tag', name.split('::')[1])
        if name in ('true', 'false'):
            return ('c', 1 if name == 'true' else 0)
        if name in ('inst', 'opcode'):
            if self.at('+'):
                self.next()
                k = self.next()
                return ('ptr', None, int(k[1]))
            return ('ptr', None, 0)
        if name == 'inst_':
            return ('inst_',)
        if name == 'literal_':
            return ('f', 32, 32)
        if name in self.ctx.locals:
            return self.ctx.locals[name]
        if self.ctx.cdna5 and name in self.ctx.consts and not self.at('('):
            return ('c', self.ctx.consts[name])
        if name in self.ctx.slots and self.at('.'):
            self.next()
            if self.next()[1] != 'decoded_vgpr':
                raise ParseError(f'{name}: operand member access near {self.context()}')
            self.expect('(')
            self.expect(')')
            return ('dvgpr', name)
        if name.startswith('OperandType::'):
            return ('ty', name.split('::')[1])
        if name.startswith('Operand::Literal32Widening::') or name.startswith('amdgpu::sdwa::SourceModifierFormat::'):
            return ('enum', name.split('::')[-1])
        if self.at('('):
            args = self.call_args()
            return self.call(name, args)
        if name in self.ctx.consts:
            return ('c', self.ctx.consts[name])
        raise ParseError(f'unknown name {name} near {self.context()}')

    def call(self, name, args):
        short = name.split('::')[-1]
        if short == 'dpp_ctrl_is_valid':
            return ('dppValid', args[0], args[1][1], args[2][1], args[3][1])
        if short == 'is_src_dpp8':
            return ('isDpp8', args[0])
        if short == 'mfma_src2_encoding':
            return ('mfmaSrc2', args[0], args[1])
        if short == 'cdna4_matrix_fmt_operand_size_bits':
            return ('matBits', args[0], args[1][1], args[2][1])
        if short == 'buffer_vaddr_bits':
            p = args[0]
            idxen = self.ctx.field(p, 'idxen')
            offen = self.ctx.field(p, 'offen')
            return ('ite', ('bin', '&&', idxen, offen), ('c', 64),
                    ('ite', ('bin', '||', idxen, offen), ('c', 32), ('c', 0)))
        if short == 'vop3_opsel':
            # amdgpu::vop3_opsel(inst_): the `opsel` or `op_sel` field, else 0
            # (instruction_encoding.h).
            if args != [('inst_',)]:
                raise ParseError(f'vop3_opsel{args}')
            fields = self.ctx.structs[self.ctx.fam_struct]
            for f in ('opsel', 'op_sel'):
                if f in fields:
                    return self.ctx.field(('ptr', self.ctx.fam_struct, self.ctx.inst_off), f)
            return ('c', 0)
        if self.ctx.cdna5:
            if short == 'src_dpp8_fi':
                # amdgpu::dpp::src_dpp8_fi: 1 for SRC_DPP8_FI_1, else 0.
                return ('ite', ('bin', '==', args[0], ('c', self.ctx.consts['amdgpu::SRC_DPP8_FI_1'])),
                        ('c', 1), ('c', 0))
            if short == 'vflat_vaddr_bits':
                # SADDR == NULL selects a 64-bit vector address, otherwise a 32-bit offset.
                saddr = self.ctx.field(args[0], 'saddr')
                return ('ite', ('bin', '==', saddr, ('c', self.ctx.consts['OPR_SREG_NULL'])),
                        ('c', 64), ('c', 32))
            if short == 'vbuffer_vaddr_bits':
                return self.call('buffer_vaddr_bits', args)
            if short == 'gfx12_atomic_returns':
                # TH[0] (GFX12_TH_ATOMIC_RETURN) requests the old value.
                return ('bin', '!=', ('bin', '&', args[0], ('c', 1)), ('c', 0))
            if short == 'cdna5_matrix_fmt_operand_size_bits':
                return ('matBits', args[0], args[1][1], args[2][1])
            if short == 'make_smem_offset':
                # SOFFSET (OPR_SMEM_OFFSET) unless it is NULL, else the IOFFSET immediate.
                soff = self.ctx.field(args[0], 'soffset')
                ioff = self.ctx.field(args[0], 'ioffset')
                c = ('bin', '!=', soff, ('c', self.ctx.consts['OPR_SMEM_OFFSET_NULL']))
                return ('operand', [('c', 32), ('ite', c, ('ty', 'OPR_SMEM_OFFSET'), ('ty', 'OPR_SIMM32')),
                                    ('ite', c, soff, ioff)])
        if short == 'make_smem_offset':
            return ('smemOff', args[0])
        if short == 'Operand':
            return ('operand', args)
        if short == 'make_literal32':
            return ('lit32', args)
        raise ParseError(f'unknown call {name}')


FOLD = {'+': lambda a, b: a + b, '-': lambda a, b: a - b, '*': lambda a, b: a * b,
        '/': lambda a, b: a // b}


def fold(e):
    """Fold constant arithmetic (an index such as `words[literal_word + 1]`)."""
    if e[0] == 'bin' and e[1] in FOLD:
        a, b = fold(e[2]), fold(e[3])
        if a[0] == 'c' and b[0] == 'c':
            return ('c', FOLD[e[1]](a[1], b[1]))
        return ('bin', e[1], a, b)
    return e


def find_matching(text, start, open_='{', close='}'):
    """Index just past the brace matching text[start] (which must be `open_`)."""
    depth = 0
    i = start
    in_str = False
    while i < len(text):
        ch = text[i]
        if in_str:
            if ch == '\\':
                i += 2
                continue
            if ch == '"':
                in_str = False
        elif ch == '"':
            in_str = True
        elif text.startswith('//', i):
            i = text.index('\n', i)
            continue
        elif ch == open_:
            depth += 1
        elif ch == close:
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise ParseError('unbalanced braces')
