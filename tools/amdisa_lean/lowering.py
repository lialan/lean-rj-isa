# SPDX-License-Identifier: MIT
"""Parse rocjitsu's generated cdna4 class constructors, decode factories and encoding classes.

Constructors become guarded operand actions (the if/else structure is flattened into guards,
which only read instruction bits), factories become ordered rejection checks, and the encoding
classes give the size rule and the opcode predicates used by disassembly.
"""
import re

from cxx import FAM_STRUCT, Ctx, ParseError, Parser, find_matching, tokenize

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
IGNORED_MEMBERS = {'raw_encoding_', 'flags_', 'required_isa_features_'}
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


class Lowering:
    def __init__(self, structs, consts):
        self.structs = structs
        self.consts = consts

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
            if len(args) != 3:
                raise ParseError(f'Operand with {len(args)} args')
            size, ty, val = args
            return ('mk', size, self.type_expr(ty), val)
        raise ParseError(f'operand ctor {call}')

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
            return (name, ('smemOff',))
        args = [p.expr()]
        while p.at(','):
            p.next()
            args.append(p.expr())
        p.expect(')')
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
        fam_struct = FAM_STRUCT[fam]
        # base initializer: Fam(mnemonic, pointer, exec)
        ctx = Ctx(self.structs, self.consts, fam_struct, 0)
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
        if val in ('auto', 'const'):
            while p.at('const', 'auto', '*'):
                p.next()
            name = p.next()[1]
            p.expect('=')
            e = p.expr()
            p.expect(';')
            if e[0] in ('str', 'ty', 'enum', 'addr', 'operand', 'lit32', 'smemOff'):
                raise ParseError(f'local {name} = {e}')
            p.ctx.locals[name] = e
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
        if val in IGNORED_MEMBERS or (val.startswith('set_') and p.peek(1)[1] == '('):
            self.skip_stmt(p)
            return
        if val in META:
            p.next()
            p.expect('=')
            e = p.expr()
            p.expect(';')
            if e[0] == 'addr':
                acts.append((guard, ('metaSlot', META[val], e[1])))
            elif e[0] == 'enum':
                acts.append((guard, ('meta', META[val], ('c', SRC_FMT.index(e[1])))))
            else:
                acts.append((guard, ('meta', META[val], e)))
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
        elif method == 'set_register_byte_mask':
            p.ctx.slots = tuple(slots)
            e = p.expr()
            p.ctx.slots = ()
            # The value as a function of the operand's own decoded_vgpr(): (VGPR, otherwise).
            out = ('bmask', slot, subst_dvgpr(e, slot, 1), subst_dvgpr(e, slot, 0))
        elif method == 'set_preserve_unwritten_bytes':
            out = ('preserve', slot)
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
        ctx = Ctx(self.structs, self.consts, FAM_STRUCT[fam], inst_off)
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
        if val in ('const', 'auto'):
            while p.at('const', 'auto', '*'):
                p.next()
            name = p.next()[1]
            p.expect('=')
            e = p.expr()
            p.expect(';')
            if e[0] in ('str', 'ty', 'enum', 'addr', 'operand', 'lit32', 'smemOff'):
                raise ParseError(f'{cls}: factory local {name} = {e}')
            p.ctx.locals[name] = e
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
