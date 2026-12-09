# SPDX-License-Identifier: MIT
"""Parse rocjitsu's generated cdna4 class constructors, decode factories and encoding classes.

Constructors become guarded operand actions (the if/else structure is flattened into guards,
which only read instruction bits), factories become ordered rejection checks, and the encoding
classes give the size rule and the opcode predicates used by disassembly.
"""
import re

from cxx import FAM_STRUCT, Ctx, ParseError, Parser, find_matching, fold, tokenize

LOCAL_TYPES = ('uint32_t', 'uint64_t', 'uint16_t', 'int', 'bool')   # cdna5 typed locals

META = {
    'sdwa_src0_sel_': 'sdwaSrc0Sel', 'sdwa_src0_sext_': 'sdwaSrc0Sext',
    'sdwa_src0_neg_': 'sdwaSrc0Neg', 'sdwa_src0_abs_': 'sdwaSrc0Abs',
    'sdwa_src1_sel_': 'sdwaSrc1Sel', 'sdwa_src1_sext_': 'sdwaSrc1Sext',
    'sdwa_src1_neg_': 'sdwaSrc1Neg', 'sdwa_src1_abs_': 'sdwaSrc1Abs',
    'sdwa_src0_operand_': 'sdwaSrc0Opnd', 'sdwa_src1_operand_': 'sdwaSrc1Opnd',
    'sdwa_src0_format_': 'sdwaSrc0Fmt', 'sdwa_src1_format_': 'sdwaSrc1Fmt',
    'sdwa_dst_sel_': 'sdwaDstSel', 'sdwa_dst_unused_': 'sdwaDstUnused',
    'sdwa_clamp_': 'sdwaClamp', 'sdwa_omod_': 'sdwaOmod', 'sdwa_sdst_': 'sdwaSdst',
    'sdwa_sd_': 'sdwaSd', 'dpp_ctrl_': 'dppCtrl', 'dpp_row_mask_': 'dppRowMask',
    'dpp_bank_mask_': 'dppBankMask', 'dpp_bound_ctrl_': 'dppBoundCtrl', 'dpp_fi_': 'dppFi',
}
META5 = dict(META, dpp8_lane_sel_='dpp8LaneSel')   # cdna5 adds the DPP8 lane selects
IGNORED_MEMBERS = {'raw_encoding_', 'flags_', 'required_isa_features_'}
LITERAL_SUPPORT = {'None': 0, 'Literal32': 1, 'Literal64': 2, 'Both': 3}   # cdna5 LiteralSupport
SRC_FMT = ['NONE', 'F16', 'BF16', 'F32']   # amdgpu::sdwa::SourceModifierFormat order
WIDENING = ['ZeroExtend', 'SignExtend', 'Replicate32', 'F64HighBits']
TRUE = ('c', 1)
ROLES = ['None', 'Src0', 'Src1', 'Src2', 'Dst']   # amdgpu::VgprMsbRole order
LANE_FMTS = ['F16', 'F32', 'BF16']                # Operand::LaneInlineFloatFormat order


def conj(a, b):
    if a == TRUE:
        return b
    if b == TRUE:
        return a
    return ('bin', '&&', a, b)


def neg(a):
    return ('not', a)


def u64_typed(e):
    """Whether a C++ expression has static type `uint64_t`: a `static_cast<uint64_t>` (or a
    `uint64_t` local), a shift of one, or an arithmetic/bitwise operation or conditional with a
    `uint64_t` operand (the usual arithmetic conversions)."""
    if e[0] == 'u64':
        return True
    if e[0] == 'bin':
        if e[1] in ('<<', '>>'):
            return u64_typed(e[2])
        if e[1] in ('|', '&', '^', '+', '-', '*', '/', '%'):
            return u64_typed(e[2]) or u64_typed(e[3])
        return False
    if e[0] == 'ite':
        return u64_typed(e[2]) or u64_typed(e[3])
    return False


class Lowering:
    def __init__(self, structs, consts, fam_map=None):
        self.structs = structs
        self.consts = consts
        # A family map selects the cdna5 dialect (see cxx.Ctx).
        self.fam_map = FAM_STRUCT if fam_map is None else fam_map
        self.cdna5 = fam_map is not None
        self.meta = META5 if self.cdna5 else META

    def ctx(self, fam_struct, inst_off):
        return Ctx(self.structs, self.consts, fam_struct, inst_off,
                   self.fam_map if self.cdna5 else None)

    # ---------------------------------------------------------------- constructors
    def operand_ctor(self, p, call):
        kind, args = call
        if kind == 'smemOff':
            return ('smemOff',)
        if kind == 'lit32':
            size, val, wid = args
            if size[0] != 'c' or wid[0] != 'enum':
                raise ParseError(f'make_literal32 args {args}')
            return ('lit32', size[1], val, WIDENING.index(wid[1]))
        if kind == 'operand':
            if self.cdna5:
                return self.operand5(args)
            if len(args) != 3:
                raise ParseError(f'Operand with {len(args)} args')
            size, ty, val = args
            return ('mk', size, self.type_expr(ty), val)
        raise ParseError(f'operand ctor {call}')

    def operand5(self, args):
        """cdna5 `Operand(...)` overload resolution by the arguments' static types
        (generated cdna5/operand.h):
          (size, UnpackedVgpr{} | UnpackedSource{}, ev)      OPR_VGPR / OPR_SRC, unpacked
          (size, type, ev)                                   the main constructor
          (size, type, ev, bool src16 [, bool dst16])        packed 16-bit VGPR halves
          (size, type, ev, uint16_t display, bool has)       a 16-bit literal display value
          (size, type, uint64_t lit64, bool is_lit64)        a 64-bit literal
        Result: ('mk5', size, type_expr, ev, src16, dst16) | ('lit16', size, ty, ev, disp, has)
                | ('lit64', size, ty, value, is_lit64)."""
        if len(args) < 3 or len(args) > 5:
            raise ParseError(f'Operand with {len(args)} args')
        size, ty, val = args[:3]
        if ty[0] == 'tag':
            if len(args) != 3:
                raise ParseError(f'Operand::{ty[1]} with {len(args)} args')
            t = ('t', 'OPR_VGPR' if ty[1] == 'UnpackedVgpr' else 'OPR_SRC')
            return ('mk5', size, t, val, 0, 0)
        te = self.type_expr(ty)
        if len(args) == 3:
            return ('mk5', size, te, val, 0, 0)
        rest = args[3:]
        if u64_typed(val):
            if len(rest) != 1 or rest[0][0] != 'c':
                raise ParseError(f'literal64 Operand args {args}')
            return ('lit64', size, te, val, rest[0][1])
        if rest[0][0] == 'u16':
            if len(rest) != 2 or rest[1][0] != 'c':
                raise ParseError(f'literal16 display Operand args {args}')
            return ('lit16', size, te, val, rest[0], rest[1][1])
        flags = [r[1] for r in rest if r[0] == 'c' and r[1] in (0, 1)]
        if len(flags) != len(rest):
            raise ParseError(f'packed 16-bit Operand args {args}')
        return ('mk5', size, te, val, flags[0], flags[1] if len(flags) > 1 else 0)

    def type_expr(self, ty):
        if ty[0] == 'ty':
            return ('t', ty[1])
        if ty[0] == 'ite' and ty[2][0] == 'ty' and ty[3][0] == 'ty':
            return ('tite', ty[1], ty[2][1], ty[3][1])
        raise ParseError(f'operand type {ty}')

    def member_init(self, p):
        """`name(args)` or `name{...}` in the constructor initializer list."""
        name = p.next()[1]
        if p.at('{'):
            p.skip_balanced('{', '}')
            return None
        p.expect('(')
        if p.peek()[1] in ('make_smem_offset',):
            e = p.expr()
            p.expect(')')
            if self.cdna5:
                return (name, self.operand5(e[1]))
            return (name, ('smemOff',))
        args = [p.expr()]
        while p.at(','):
            p.next()
            args.append(p.expr())
        p.expect(')')
        if self.cdna5:
            return (name, self.operand5(args))
        if len(args) != 3:
            raise ParseError(f'member {name} with {len(args)} args')
        size, ty, val = args
        return (name, ('mk', size, self.type_expr(ty), val))

    def parse_ctor(self, text, cls, fam):
        m = re.search(rf'^{cls}::{cls}\(const MachineInst \*inst\)\s*:', text, re.M)
        if not m:
            raise ParseError(f'{cls}: constructor not found')
        brace = text.index('{', m.end())
        # The initializer list may contain braces (raw_words_{...}); find the body brace as the
        # first '{' at parenthesis depth 0 not preceded by an identifier.
        i = m.end()
        depth = 0
        while True:
            ch = text[i]
            if ch == '(':
                depth += 1
            elif ch == ')':
                depth -= 1
            elif ch == '{' and depth == 0:
                j = i - 1
                while text[j].isspace():
                    j -= 1
                if not (text[j].isalnum() or text[j] == '_'):
                    brace = i
                    break
                i = find_matching(text, i) - 1
            i += 1
        end = find_matching(text, brace)
        init_toks = tokenize(text[m.end():brace])
        body_toks = tokenize(text[brace:end])
        fam_struct = self.fam_map[fam]
        # base initializer: Fam(mnemonic, pointer, exec)
        ctx = self.ctx(fam_struct, 0)
        p = Parser(init_toks, ctx)
        base = p.next()[1]
        if base != fam:
            raise ParseError(f'{cls}: base {base} != {fam}')
        p.expect('(')
        mn = p.expr()
        p.expect(',')
        ptr = p.expr()
        if ptr[0] != 'ptr':
            raise ParseError(f'{cls}: base pointer {ptr}')
        ctx.inst_off = ptr[2]
        p.expect(',')
        depth = 1   # the execution-function argument is not part of decoding
        while depth:
            tok = p.next()
            if tok[0] == 'eof':
                raise ParseError(f'{cls}: unbalanced base initializer')
            if tok[1] == '(':
                depth += 1
            elif tok[1] == ')':
                depth -= 1
        members = []
        while p.at(','):
            p.next()
            mi = self.member_init(p)
            if mi:
                members.append(mi)
        if p.peek()[0] != 'eof':
            raise ParseError(f'{cls}: trailing initializer tokens {p.context()}')
        slots = [n for n, _ in members]
        acts = [(TRUE, ('init', n, oc)) for n, oc in members]
        bp = Parser(body_toks, ctx)
        self.block(bp, TRUE, acts, slots)
        return dict(mn=self.mnemonic(mn), inst_off=ctx.inst_off, slots=slots, acts=acts,
                    text=text[m.start():end])

    @staticmethod
    def mnemonic_text(mn):
        """The mnemonic of a class whose mnemonic does not depend on the encoding."""
        if mn[0] != 's':
            raise ParseError(f'mnemonic {mn} depends on the encoding')
        return mn[1]

    def mnemonic(self, e):
        if e[0] == 'str':
            return ('s', e[1])
        if e[0] == 'ite' and e[2][0] == 'str' and e[3][0] == 'str':
            return ('ite', e[1], e[2][1], e[3][1])
        raise ParseError(f'mnemonic {e}')

    def local(self, p):
        """A local binding `[const] [auto|T] [*]name = expr;` (bound by substitution). cdna5
        locals may be typed; a `uint64_t` local is marked as such (the 64-bit literal)."""
        ty = None
        while p.at('const', 'auto', '*') or (self.cdna5 and p.at(*LOCAL_TYPES)):
            tok = p.next()[1]
            if tok in LOCAL_TYPES:
                ty = tok
        name = p.next()[1]
        p.expect('=')
        e = p.expr()
        p.expect(';')
        if e[0] in ('str', 'ty', 'enum', 'addr', 'operand', 'lit32', 'smemOff', 'tag'):
            raise ParseError(f'local {name} = {e}')
        if ty == 'uint64_t' and e[0] != 'u64':
            e = ('u64', e)
        elif ty is not None:
            e = fold(e)
        p.ctx.locals[name] = e

    def block(self, p, guard, acts, slots):
        p.expect('{')
        while not p.at('}'):
            self.stmt(p, guard, acts, slots)
        p.expect('}')

    def body(self, p, guard, acts, slots):
        if p.at('{'):
            self.block(p, guard, acts, slots)
        else:
            self.stmt(p, guard, acts, slots)

    def skip_attr(self, p):
        if p.at('[['):
            p.next()
            p.next()
            p.expect(']]')

    def skip_stmt(self, p):
        depth = 0
        while True:
            tok = p.next()
            if tok[0] == 'eof':
                raise ParseError('eof in statement')
            if tok[1] in '({[':
                depth += 1
            elif tok[1] in ')}]':
                depth -= 1
            elif tok[1] == ';' and depth == 0:
                return

    def stmt(self, p, guard, acts, slots):
        kind, val = p.peek()
        if val == '{':
            self.block(p, guard, acts, slots)
            return
        if val == 'if':
            p.next()
            p.expect('(')
            c = p.expr()
            p.expect(')')
            self.skip_attr(p)
            self.body(p, conj(guard, c), acts, slots)
            rest = neg(c)
            while p.at('else'):
                p.next()
                if p.at('if'):
                    p.next()
                    p.expect('(')
                    c2 = p.expr()
                    p.expect(')')
                    self.skip_attr(p)
                    self.body(p, conj(guard, conj(rest, c2)), acts, slots)
                    rest = conj(rest, neg(c2))
                else:
                    self.body(p, conj(guard, rest), acts, slots)
                    break
            return
        if val == 'for':
            # The FLAT scratch addressing loop: remove `&name` from the source list.
            start = p.i
            p.next()
            p.skip_balanced('(', ')')
            loop_start = p.i
            p.skip_balanced('{', '}')
            toks = [v for _, v in p.t[loop_start:p.i]]
            names = [toks[k + 2] for k in range(len(toks) - 2) if toks[k] == '!=' and toks[k + 1] == '&']
            if len(names) != 1 or '--' not in toks or 'num_src_' not in toks:
                raise ParseError(f'unrecognised for loop {toks}')
            acts.append((guard, ('rmSrc', names[0])))
            return
        if val in ('auto', 'const') or (self.cdna5 and val in LOCAL_TYPES and p.peek(1)[0] == 'i'):
            self.local(p)
            return
        if kind != 'i':
            raise ParseError(f'statement starting {val!r}: {p.context()}')
        if val in ('dst_operands_', 'src_operands_'):
            p.next()
            p.expect('[')
            if p.at('num_src_', 'num_dst_'):
                p.next()
                p.expect('++')
                p.expect(']')
                p.expect('=')
                p.expect('&')
                name = p.next()[1]
                p.expect(';')
                acts.append((guard, ('pushDst' if val == 'dst_operands_' else 'pushSrc', name)))
                return
            idx = int(p.next()[1])
            p.expect(']')
            p.expect('=')
            p.expect('&')
            name = p.next()[1]
            p.expect(';')
            acts.append((guard, ('dst' if val == 'dst_operands_' else 'src', idx, name)))
            return
        if val in ('num_src_', 'num_dst_'):
            p.next()
            p.expect('=')
            k = int(p.next()[1])
            p.expect(';')
            acts.append((guard, ('nsrc' if val == 'num_src_' else 'ndst', k)))
            return
        if val == 'size_':
            p.next()
            p.expect('=')
            k = int(p.next()[1])
            p.expect(';')
            acts.append((guard, ('size', k)))
            return
        if self.cdna5 and val == 'omit_repeated_destination_sources_':
            p.next()
            p.expect('=')
            e = p.expr()
            p.expect(';')
            if e != ('c', 1):
                raise ParseError(f'omit_repeated_destination_sources_ = {e}')
            acts.append((guard, ('omitRep',)))
            return
        if self.cdna5 and val == 'required_isa_features_':
            # `required_isa_features_ |= uint32_t{k};`: a target-feature requirement.
            p.next()
            p.expect('|=')
            e = fold(p.expr())
            p.expect(';')
            if e[0] != 'c':
                raise ParseError(f'required_isa_features_ |= {e}')
            acts.append((guard, ('feat', e[1])))
            return
        if val in IGNORED_MEMBERS or (val.startswith('set_') and p.peek(1)[1] == '('):
            self.skip_stmt(p)
            return
        if val in self.meta:
            p.next()
            p.expect('=')
            e = p.expr()
            p.expect(';')
            if e[0] == 'addr':
                acts.append((guard, ('metaSlot', self.meta[val], e[1])))
            elif e[0] == 'enum':
                acts.append((guard, ('meta', self.meta[val], ('c', SRC_FMT.index(e[1])))))
            else:
                acts.append((guard, ('meta', self.meta[val], e)))
            return
        if val in slots:
            p.next()
            if p.at('.'):
                p.next()
                method = p.next()[1]
                acts.append((guard, self.operand_setter(p, val, method, slots)))
                return
            p.expect('=')
            e = p.expr()
            p.expect(';')
            acts.append((guard, ('set', val, self.operand_ctor(p, e))))
            return
        raise ParseError(f'unrecognised statement: {p.context()}')

    def operand_setter(self, p, slot, method, slots):
        """`slot.method(args);`: the construction-time operand setters (isa/operand.h).

        Every method other than these raises, so a new per-operand setter cannot be dropped."""
        p.expect('(')
        if method == 'apply_fieldless_caps':
            args = [p.expr()]
            while p.at(','):
                p.next()
                args.append(p.expr())
            # The Lean decoder models every cdna4 fieldless operand as inert.
            if args != [('c', 0)] * 3:
                raise ParseError(f'{slot}.apply_fieldless_caps{args}: not (false, false, false)')
            out = ('fieldless', slot)
        elif method == 'set_vgpr_msb_role':
            parts = p.qualified().split('::')
            if parts[:-1] != ['amdgpu', 'VgprMsbRole'] or parts[-1] not in ROLES:
                raise ParseError(f'{slot}.set_vgpr_msb_role({"::".join(parts)})')
            out = ('role', slot, parts[-1])
        elif method == 'set_lane_inline_float_format':
            parts = p.qualified().split('::')
            if parts[:-1] != ['Operand', 'LaneInlineFloatFormat'] or parts[-1] not in LANE_FMTS:
                raise ParseError(f'{slot}.set_lane_inline_float_format({"::".join(parts)})')
            out = ('lanefmt', slot, parts[-1])
        elif method == 'set_register_byte_mask' and self.cdna5 and p.peek()[1] == slot and \
                p.peek(2)[1] == 'is_vgpr':
            # `slot.is_vgpr() ? amdgpu::true16_source_byte_mask(sel, k) : m`, sel being
            # `slot.encoding_value()` (None) or an instruction expression.
            want = [slot, '.', 'is_vgpr', '(', ')', '?', 'amdgpu', '::', 'true16_source_byte_mask', '(']
            got = [p.next()[1] for _ in want]
            if got != want:
                raise ParseError(f'{slot}.set_register_byte_mask({" ".join(got)} ...)')
            if p.peek()[1] == slot and p.peek(2)[1] == 'encoding_value':
                for t in (slot, '.', 'encoding_value', '(', ')'):
                    p.expect(t)
                sel = None
            else:
                sel = p.expr()
            p.expect(',')
            k = int(p.next()[1].rstrip('u'))
            p.expect(')')
            p.expect(':')
            m = p.expr()
            if m[0] != 'c':
                raise ParseError(f'{slot}.set_register_byte_mask: non-VGPR mask {m}')
            out = ('bmaskT16', slot, sel, k, m[1])
        elif method == 'set_register_byte_mask':
            p.ctx.slots = tuple(slots)
            e = p.expr()
            p.ctx.slots = ()
            # The value as a function of the operand's own decoded_vgpr(): (VGPR, otherwise).
            out = ('bmask', slot, subst_dvgpr(e, slot, 1), subst_dvgpr(e, slot, 0))
        elif method == 'set_preserve_unwritten_bytes':
            out = ('preserve', slot)
        elif method == 'set_wave_mask' and self.cdna5:
            out = ('wavemask', slot)
        else:
            raise ParseError(f'unknown operand setter {slot}.{method}')
        p.expect(')')
        p.expect(';')
        return out

    # ---------------------------------------------------------------- factories
    def parse_factory(self, text, cls, fam, inst_off):
        m = re.search(rf'DecodeResult decode{cls}\(const MachineInst \*opcode,\s*const DecodeErrorEmitter &emit_error\)\s*\{{', text)
        if not m:
            return None
        start = m.end() - 1
        end = find_matching(text, start)
        ctx = self.ctx(self.fam_map[fam], inst_off)
        p = Parser(tokenize(text[start:end]), ctx)
        checks = []
        self.fblock(p, TRUE, checks, cls)
        return checks

    def fblock(self, p, guard, checks, cls):
        p.expect('{')
        while not p.at('}'):
            self.fstmt(p, guard, checks, cls)
        p.expect('}')

    def fbody(self, p, guard, checks, cls):
        if p.at('{'):
            self.fblock(p, guard, checks, cls)
        else:
            self.fstmt(p, guard, checks, cls)

    def fstmt(self, p, guard, checks, cls):
        val = p.peek()[1]
        if val in ('const', 'auto') or (self.cdna5 and val in LOCAL_TYPES and p.peek(1)[0] == 'i'):
            try:
                self.local(p)
            except ParseError as e:
                raise ParseError(f'{cls}: factory {e}')
            return
        if val == 'Result':
            p.next()
            p.expect('validation')
            p.expect('=')
            fam = p.next()[1]
            p.expect('::')
            p.expect('validate_encoding')
            p.expect('(')
            mn = p.expr()
            if self.cdna5:
                # (mnemonic, encoding, emit_error[, LiteralSupport[, sources[, policy]]])
                p.expect(',')
                p.expr()
                p.expect(',')
                p.expect('emit_error')
                extra = []
                while p.at(','):
                    p.next()
                    q = p.qualified()
                    if q.startswith('LiteralSupport::'):
                        extra.append(LITERAL_SUPPORT[q.split('::')[1]])
                    elif q.startswith('Vop3p::ExtensionDecodePolicy::'):
                        extra.append(q.split('::')[-1])
                    elif q.isdigit():
                        extra.append(int(q))
                    else:
                        raise ParseError(f'{cls}: validate_encoding argument {q}')
                p.expect(')')
                p.expect(';')
                checks.append(('validate', fam, self.mnemonic(mn), extra))
                return
            depth = 1
            while depth:
                tok = p.next()
                if tok[1] == '(':
                    depth += 1
                elif tok[1] == ')':
                    depth -= 1
            p.expect(';')
            checks.append(('validate', fam, self.mnemonic(mn)))
            return
        if val == 'if':
            p.next()
            p.expect('(')
            if p.at('validation'):
                depth = 1
                while depth:
                    tok = p.next()
                    if tok[1] == '(':
                        depth += 1
                    elif tok[1] == ')':
                        depth -= 1
                self.skip_attr(p)
                p.skip_balanced('{', '}')
                return
            c = p.expr()
            p.expect(')')
            self.skip_attr(p)
            self.fbody(p, conj(guard, c), checks, cls)
            if p.at('else'):
                raise ParseError(f'{cls}: else in factory')
            return
        if val == 'return':
            p.next()
            if p.at('emit_error'):
                p.next()
                p.expect('.')
                p.expect('emit')
                p.expect('(')
                p.expect(')')
                msg = ''
                while p.at('<<'):
                    p.next()
                    e = p.primary()
                    if e[0] != 'str':
                        raise ParseError(f'{cls}: message part {e}')
                    msg += e[1]
                p.expect(';')
                checks.append(('fail', guard, msg))
                return
            if p.at('std'):
                self.skip_stmt(p)
                checks.append(('make',))
                return
        raise ParseError(f'{cls}: factory statement {p.context()}')

    # ---------------------------------------------------------------- encoding classes
    def fn_expr(self, p):
        """Body of a predicate member function (switch / guard / return) as one expression."""
        p.expect('{')
        cases = []   # (guard, value)
        while not p.at('}'):
            val = p.peek()[1]
            if val == 'return':
                p.next()
                e = p.expr()
                p.expect(';')
                cases.append((TRUE, e))
            elif val == 'if':
                p.next()
                p.expect('(')
                c = p.expr()
                p.expect(')')
                p.expect('{')
                p.expect('return')
                e = p.expr()
                p.expect(';')
                p.expect('}')
                cases.append((c, e))
            elif val == 'switch':
                p.next()
                p.expect('(')
                sel = p.expr()
                p.expect(')')
                p.expect('{')
                labels = []
                while not p.at('}'):
                    if p.at('case'):
                        p.next()
                        labels.append(p.expr()[1])
                        p.expect(':')
                    elif p.at('default'):
                        p.next()
                        p.expect(':')
                        labels = None
                    else:
                        p.expect('return')
                        e = p.expr()
                        p.expect(';')
                        if labels is None:
                            cases.append((TRUE, e))
                        else:
                            cases.append((('inR', sel, ranges(labels)), e))
                        labels = []
                p.expect('}')
            else:
                raise ParseError(f'predicate body {p.context()}')
        p.expect('}')
        out = None
        for g, e in reversed(cases):
            out = e if (g == TRUE or out is None) else ('ite', g, e, out)
        return out

    def parse_encodings(self, cpp, h):
        fams = {}
        for fam, struct in FAM_STRUCT.items():
            ctx = Ctx(self.structs, self.consts, struct, 0)
            ctx.member_fns = {}
            fns = {}
            for m in re.finditer(rf'^(?:bool|uint32_t) {fam}::(\w+)\(\)(?: const)? \{{', cpp, re.M):
                start = m.end() - 1
                end = find_matching(cpp, start)
                body = cpp[start:end]
                if 'src_operands_' in body:
                    continue   # operand-dependent helpers are ported by hand
                p = Parser(tokenize(body), ctx)
                p.call = self._member_call(p.call, fns)
                fns[m.group(1)] = self.fn_expr(p)
            m = re.search(rf'^{fam}::{fam}\(std::string_view mnemonic, .*?\n\}}', cpp, re.M | re.S)
            if not m:
                raise ParseError(f'{fam}: encoding constructor not found')
            ctor = m.group(0)
            extra = re.search(r'if \((.*?)\) \{\s*size_ \+= sizeof\(MachineInst\);', ctor, re.S)
            ext = ('c', 0)
            if extra:
                p = Parser(tokenize(extra.group(1)), ctx)
                p.call = self._member_call(p.call, fns)
                ext = p.expr()
            fams[fam] = dict(struct=struct, fns=fns, extra=ext,
                             has_lit_word=bool(re.search(r'literal_ = reinterpret_cast', ctor)),
                             mods=self.class_mods(fam, h), dpp_mods=self.dpp_mods(fam, ctor))
        # header-inline encoding rules
        m = re.search(r'if \(inst_\.lds && !\((.*?)\)\) \[\[unlikely\]\]', h, re.S)
        ctx = Ctx(self.structs, self.consts, FAM_STRUCT['Mubuf'], 0)
        fams['Mubuf']['lds_ok'] = Parser(tokenize(m.group(1)), ctx).expr()
        m = re.search(r'segment_masks\[128\] = \{(.*?)\};', h, re.S)
        fams['Flat']['seg_masks'] = [int(x) for x in m.group(1).replace('\n', ' ').split(',') if x.strip()]
        m = re.search(r'vop3p_encoded_source_count\(\),\s*(.*?)\);\s*\}', h, re.S)
        ctx = Ctx(self.structs, self.consts, FAM_STRUCT['Vop3p'], 0)
        fams['Vop3p']['packed'] = Parser(tokenize(m.group(1)), ctx).expr()
        return fams

    @staticmethod
    def class_mods(fam, h):
        """The SDWA/DPP members the encoding class declares (encodings.h), in declaration order,
        and whether it declares `dpp_modifiers_`."""
        m = re.search(rf'^class {fam} : public IsaInstruction<Isa> \{{(.*?)\n\}};', h, re.M | re.S)
        if not m:
            raise ParseError(f'{fam}: encoding class not found')
        out, has_dpp_mods = [], False
        for decl in re.findall(r'^  (?=[A-Za-z])([^;(){}=.]*?\b(?:sdwa|dpp)_\w+_)\b[^;(]*;', m.group(1), re.M):
            name = decl.split()[-1].lstrip('*')
            if name == 'dpp_modifiers_':
                has_dpp_mods = True
            elif name in META:
                out.append(META[name])
            else:
                raise ParseError(f'{fam}: member {name} is not modelled')
        return out, has_dpp_mods

    def dpp_mods(self, fam, ctor):
        """`dpp_modifiers_ = SourceModifiers::decode(*reinterpret_cast<const S *>(inst))` under
        `has_encoded_dpp()` in the encoding constructor: (absolute, negate) over S's fields."""
        hits = re.findall(r'(if \(has_encoded_dpp\(\)\) \{\s*)?dpp_modifiers_ = amdgpu::dpp::SourceModifiers::decode\(\s*'
                          r'\*reinterpret_cast<const (\w+) \*>\(inst\)\);', ctor)
        if len(hits) != ctor.count('dpp_modifiers_'):
            raise ParseError(f'{fam}: unrecognised dpp_modifiers_ assignment')
        if not hits:
            return None
        if len(hits) != 1 or not hits[0][0]:
            raise ParseError(f'{fam}: dpp_modifiers_ not set once under has_encoded_dpp()')
        st = self.structs[hits[0][1]]

        def pair(a, b):
            return ('bin', '|', ('f', *st[a]), ('bin', '<<', ('f', *st[b]), ('c', 1)))
        return pair('src0_abs', 'src1_abs'), pair('src0_neg', 'src1_neg')

    # ---------------------------------------------------------------- cdna5 encoding classes
    def parse_encodings5(self, cpp, h):
        """The cdna5 encoding classes (generated cdna5/encodings.cpp/.h): opcode predicates, the
        size rule as a byte-count expression, the validate_encoding shape, the SDWA/DPP members,
        `dpp_modifiers_`, the mnemonic decoration and the disassembly predicates."""
        fams = {}
        for fam, struct in self.fam_map.items():
            ctx = self.ctx(struct, 0)
            fns = {}
            for m in re.finditer(rf'^(?:bool|uint32_t) {fam}::(\w+)\(\)(?: const)? \{{', cpp, re.M):
                start = m.end() - 1
                body = cpp[start:find_matching(cpp, start)]
                if 'src_operands_' in body:
                    continue   # operand-dependent helpers are ported by hand
                p = Parser(tokenize(body), ctx)
                p.call = self._member_call(p.call, fns)
                fns[m.group(1)] = self.fn_expr(p)
            m = re.search(rf'^{fam}::{fam}\(std::string_view mnemonic, .*?\n\}}', cpp, re.M | re.S)
            if not m:
                raise ParseError(f'{fam}: encoding constructor not found')
            ctor = m.group(0)
            if 'encoding_id_ = raw_encoding_[0] >> 23;' not in ctor or 'opcode_ = inst_.op;' not in ctor:
                raise ParseError(f'{fam}: encoding id or opcode is not the generic one')
            body = ctor[ctor.index('{'):]
            body = body.replace('extension_policy == ExtensionDecodePolicy::Decode', 'true')
            p = Parser(tokenize(body), ctx)
            p.call = self._member_call(p.call, fns)
            incs = []
            self.size_block(p, TRUE, incs)
            size = None
            for g, e in incs:
                if g is None:
                    size = e
            if size is None:
                raise ParseError(f'{fam}: no base size')
            base, extra = size, ('c', 0)
            for g, e in incs:
                if g is not None:
                    inc = e if g == TRUE else ('ite', g, e, ('c', 0))
                    size = ('bin', '+', size, inc)
                    extra = inc if extra == ('c', 0) else ('bin', '+', extra, inc)
            cls = re.search(rf'^class {fam} : public IsaInstruction<Isa> \{{(.*?)\n\}};', h, re.M | re.S)
            if not cls:
                raise ParseError(f'{fam}: encoding class not found')
            fams[fam] = dict(struct=struct, fns=fns, size=size, size_base=base,
                             size_incs=[(g, e) for g, e in incs if g is not None], size_extra=extra,
                             mods=self.class_mods5(fam, cls.group(1)), dpp_mods=self.dpp_mods(fam, ctor),
                             validate=self.validate_shape(fam, cls.group(1)),
                             mnemonic=self.mnemonic_rule(fam, cpp),
                             hint=self.hint_rule(fam, cls.group(1), ctx))
        m = re.search(r'append_vop3p_disassembly\(\s*out, inst->opsel, inst->opsel_hi \| \(inst->opsel_hi_2 << 2\), '
                      r'false \? 0 : inst->neg,\s*false \? 0 : inst->neg_hi, inst->clamp, vop3p_encoded_source_count\(\),'
                      r'(.*?),\s*(!\(.*?\))\);', h, re.S)
        if not m:
            raise ParseError('Vop3p: build_modifiers shape changed')
        ctx = self.ctx(self.fam_map['Vop3p'], 0)
        fams['Vop3p']['packed'] = Parser(tokenize(m.group(1)), ctx).expr()
        fams['Vop3p']['show_opsel_hi'] = Parser(tokenize(m.group(2)), ctx).expr()
        return fams

    def size_block(self, p, guard, incs):
        """`size_ = sizeof(OpEncoding);` (guard None) and the guarded `size_ += k * sizeof(...)`
        increments of an encoding constructor; every other statement is skipped."""
        p.expect('{')
        while not p.at('}'):
            self.size_stmt(p, guard, incs)
        p.expect('}')

    def size_stmt(self, p, guard, incs):
        if p.at('{'):
            self.size_block(p, guard, incs)
            return
        if p.at('if'):
            p.next()
            p.expect('(')
            c = p.expr()
            p.expect(')')
            self.skip_attr(p)
            self.size_stmt(p, conj(guard, c), incs)
            rest = neg(c)
            while p.at('else'):
                p.next()
                if p.at('if'):
                    p.next()
                    p.expect('(')
                    c2 = p.expr()
                    p.expect(')')
                    self.size_stmt(p, conj(guard, conj(rest, c2)), incs)
                    rest = conj(rest, neg(c2))
                else:
                    self.size_stmt(p, conj(guard, rest), incs)
                    break
            return
        if p.at('size_'):
            p.next()
            op = p.next()[1]
            e = p.expr()
            p.expect(';')
            if op == '=':
                if guard != TRUE:
                    raise ParseError('conditional base size')
                incs.append((None, fold(e)))
            elif op == '+=':
                incs.append((guard, fold(e)))
            else:
                raise ParseError(f'size_ {op}')
            return
        self.skip_stmt(p)

    def class_mods5(self, fam, body):
        out, has_dpp_mods = [], False
        for decl in re.findall(r'^  (?=[A-Za-z])([^;(){}=.]*?\b(?:sdwa|dpp)\w*_)\b[^;(]*;', body, re.M):
            name = decl.split()[-1].lstrip('*')
            if name == 'dpp_modifiers_':
                has_dpp_mods = True
            elif name in self.meta:
                out.append(self.meta[name])
            else:
                raise ParseError(f'{fam}: member {name} is not modelled')
        return out, has_dpp_mods

    def validate_shape(self, fam, body):
        """`validate_encoding`'s shape, checked against a canonical rendering: (default number of
        encoded sources, source field names, Vop3p's unconditional Literal64 rejection, the
        DPP/literal combination rejection). None when the class has no validate_encoding."""
        m = re.search(r'static Result\s*validate_encoding\((.*?)\) \{\s*const auto &inst_ = \*inst;(.*?)'
                      r'return Result::success\(\);\s*\}', body, re.S)
        if not m:
            return None
        params = re.sub(r'\s+', ' ', m.group(1))
        n = re.search(r'int num_encoded_sources = (\d+)', params)
        text = re.sub(r'\s+', ' ', m.group(2)).strip()
        srcs = re.findall(r'num_encoded_sources > (\d+) && inst_\.(\w+) == 255', text)
        names = [s for _, s in srcs]
        if [int(k) for k, _ in srcs] != list(range(len(srcs))):
            raise ParseError(f'{fam}: validate_encoding source order')
        policy = 'ExtensionDecodePolicy extension_policy' in params
        dpp = 'DPP and literal operands cannot be combined' in text

        def cond(v):
            return ' || '.join(f'(num_encoded_sources > {k} && inst_.{s} == {v})' for k, s in enumerate(names))

        def lit(n, v):
            return (f'if (!supports_literal(literal_support, LiteralSupport::Literal{n}) && ({cond(v)})) '
                    f'[[unlikely]] {{ return emit_error.emit() << mnemonic << " does not support {n}-bit literals"; }}')
        want = []
        if policy:
            want.append(f'if ({cond(254)}) [[unlikely]] {{ return emit_error.emit() << "Vop3p does not support Literal64"; }}')
        want += [lit(32, 255), lit(64, 254)]
        if dpp:
            others = ' || '.join(f'inst_.{s} == 255' for s in names)
            want.append('if ((inst_.src0 == amdgpu::SRC_DPP || amdgpu::dpp::is_src_dpp8(inst_.src0)) && '
                        f'({others})) [[unlikely]] {{ return emit_error.emit() << "DPP and literal operands cannot be combined"; }}')
        canon = ' '.join(want)
        if policy:
            canon = 'if (extension_policy == ExtensionDecodePolicy::Decode) { ' + canon + ' }'
        got = text
        if got != canon:
            raise ParseError(f'{fam}: validate_encoding is not the canonical shape:\n{got}\n{canon}')
        return dict(nsrc=int(n.group(1)) if n else 0, srcs=names, policy=policy, dpp=dpp)

    def mnemonic_rule(self, fam, cpp):
        """`append_mnemonic`: (0, '') none, (1, s) `_e32` replaced by s under DPP/DPP8,
        (2, s) s appended under DPP/DPP8."""
        m = re.search(rf'^void {fam}::append_mnemonic\(std::string &out\) const \{{(.*?)\n\}}', cpp, re.M | re.S)
        if not m:
            return (0, '')
        body = re.sub(r'\s+', ' ', m.group(1)).strip()
        r = re.fullmatch(r'if \(!\(has_encoded_dpp\(\) \|\| has_encoded_dpp8\(\)\) \|\| !mnemonic_\.ends_with\("_e32"\)\) '
                         r'\{ out \+= mnemonic_; return; \} out\.append\(mnemonic_\.data\(\), mnemonic_\.size\(\) - 4\); '
                         r'out \+= "(\w*)";', body)
        if r:
            return (1, r.group(1))
        r = re.fullmatch(r'out \+= mnemonic_; if \(has_encoded_dpp\(\) \|\| has_encoded_dpp8\(\)\) \{ out \+= "(\w+)"; \}', body)
        if r:
            return (2, r.group(1))
        raise ParseError(f'{fam}: append_mnemonic shape {body}')

    def hint_rule(self, fam, body, ctx):
        """The memory classes' GFX12 temporal-hint kind switch in build_modifiers: (atomic, store)
        opcode predicates, or None."""
        m = re.search(r'amdgpu::Gfx12TemporalHintKind hint_kind = amdgpu::Gfx12TemporalHintKind::Load;\s*'
                      r'switch \(inst->op\) \{(.*?)\n    \}', body, re.S)
        if not m:
            return None
        kinds = {'Atomic': [], 'Store': []}
        for labels, kind in re.findall(r'((?:case \d+:\s*)+)hint_kind = amdgpu::Gfx12TemporalHintKind::(\w+);\s*break;', m.group(1)):
            kinds[kind] += [int(x) for x in re.findall(r'case (\d+):', labels)]
        op = ctx.field(('ptr', ctx.fam_struct, 0), 'op')
        return tuple(('inR', op, ranges(kinds[k])) if kinds[k] else ('c', 0) for k in ('Atomic', 'Store'))

    def _member_call(self, orig, fns):
        def call(name, args):
            if name in fns and not args:
                return fns[name]
            return orig(name, args)
        return call


def subst_dvgpr(e, slot, v):
    """Replace `slot.decoded_vgpr()` by the constant v; any other operand's raises."""
    if not isinstance(e, tuple):
        return e
    if e and e[0] == 'dvgpr':
        if e[1] != slot:
            raise ParseError(f'{slot}: byte mask reads {e[1]}.decoded_vgpr()')
        return ('c', v)
    return tuple(subst_dvgpr(x, slot, v) if isinstance(x, tuple) else x for x in e)


def ranges(vals):
    vals = sorted(set(vals))
    out = []
    for v in vals:
        if out and v == out[-1][1] + 1:
            out[-1] = (out[-1][0], v)
        else:
            out.append((v, v))
    return out
