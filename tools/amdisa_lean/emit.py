#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Emit the gfx950 (rocjitsu cdna4) Lean decoder tables: RjIsa/Decode/Gen/Cdna4*.lean.

Inputs, all read-only at the pin:
  * the amdisa IR (Parser(amdgpu_isa_cdna4.xml, Cdna4Profile(), [legacy_math additions])):
    encoding layouts, the primary and sub decode tables, the instructions with their opcodes and
    required FLAT segments, the operand types and their selector name patterns;
  * rocjitsu's generated cdna4 sources (lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4),
    which hold amdisa's per-class lowering: constructors (operand members, list wiring,
    literal/DPP/SDWA rewiring, the per-operand setters), decode factories (rejections), the
    encoding classes (size rule, opcode predicates, SDWA/DPP members and `dpp_modifiers_`), the
    operand selector validation and decoded VGPR references, and the dispatch table (class ids).

Per-operand constructor state (P18): `set_vgpr_msb_role`, `set_lane_inline_float_format`,
`set_register_byte_mask` (whose value may depend on the operand's own `decoded_vgpr()`) and
`set_preserve_unwritten_bytes` become actions on the operand slot; `apply_fieldless_caps` must be
`(false, false, false)`. The self-check (`check_setters`) matches every `slot.set_*(...)` /
`slot.apply_*(...)` statement of each constructor's C++ text against the lowered actions, and the
total against all such calls in the family sources; any other setter fails the run.

Hand-ported special cases (not in the IR's decode tables), each checked against the sources:
  * VOP3P opcode 44 is the VOP3PX2 prefix (always invalid on its own) and opcodes 45/46 decode
    through the dense F8F6F4 suffix check (generator `gen_decoder`, decodeVop3pX2Prefix /
    decodeCdna4MfmaF8f6f4Suffix);
  * the two VOP3PX2 MFMA-scale classes (4 words) are dispatched before the primary table
    (isMfmaScaleF8f6f4Vop3px2 / isValidMfmaScaleF8f6f4 in generated decoder.cpp); their class ids
    come from the dispatch table;
  * `_lo` selector names print without the suffix at 64 bits (generated Operand::name()).

Every Lean file written is deterministic for fixed inputs.  Usage: emit.py RJ OUTDIR [FORMS]
(FORMS: inventory/isa/cdna4/forms.jsonl, cross-checked for class identity).
"""
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from cxx import FAM_STRUCT, ParseError, find_matching  # noqa: E402
from lowering import LANE_FMTS, ROLES, TRUE, Lowering  # noqa: E402

GEN_REL = 'lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4'
SHARED_REL = 'lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared'
FAMILY_FILES = ['sop1', 'sopc', 'sopp', 'sopk', 'sop2', 'smem', 'vop1', 'vopc', 'vop2', 'vop3p',
                'vop3', 'ds', 'mubuf', 'mtbuf', 'flat']
FAM_LEAN = {'Sop1': 'sop1', 'Sopc': 'sopc', 'Sopp': 'sopp', 'Sopk': 'sopk', 'Sop2': 'sop2',
            'Smem': 'smem', 'Vop1': 'vop1', 'Vopc': 'vopc', 'Vop2': 'vop2', 'Vop3p': 'vop3p',
            'Vop3': 'vop3', 'Ds': 'ds', 'Mubuf': 'mubuf', 'Mtbuf': 'mtbuf', 'Flat': 'flat',
            'Vop3SdstEnc': 'vop3sdst', 'Vop3pMfma': 'vop3pMfma'}
ERRORS = {'InvalidSelector': 'invalidSelector',
          'InvalidScalarRegisterSelector': 'invalidScalarRegister',
          'InvalidLaneSelector': 'invalidLane', 'InvalidExecSelector': 'invalidExec',
          'InvalidVgprSourceSelector': 'invalidVgprSource',
          'InvalidScalarSourceSelector': 'invalidScalarSource'}
CHUNK = 160


def read(path):
    with open(path) as f:
        return f.read()


# ------------------------------------------------------------------------------------ inputs
def load_ir(rj):
    sys.path.insert(0, os.path.join(rj, 'lib', 'python'))
    from amdisa import Cdna4Profile, Parser
    isa = os.path.join(rj, '..', '..', 'shared', 'machine-readable-isa', 'isa')
    xml = [os.path.join(isa, 'amdgpu_isa_cdna4.xml'), os.path.join(isa, 'amdgpu_isa_cdna4_legacy_math.xml')]
    spec = Parser(xml[0], Cdna4Profile(), xml[1:]).parse()
    return spec, xml


def parse_structs(rj):
    """Struct bitfield layouts (GCC packing of uint32_t bitfields) from the machine_insts headers."""
    structs = {}
    for rel in (f'{SHARED_REL}/machine_insts_scalar.h', f'{SHARED_REL}/machine_insts_cdna.h',
                f'{GEN_REL}/machine_insts.h'):
        text = read(os.path.join(rj, rel))
        for m in re.finditer(r'struct (\w+MachineInst) \{(.*?)\};', text, re.S):
            fields, bit = {}, 0
            order = []
            for name, width in re.findall(r'uint32_t (\w+) : (\d+);', m.group(2)):
                width = int(width)
                if bit % 32 + width > 32:
                    bit = (bit // 32 + 1) * 32
                fields[name] = (bit, width)
                order.append(name)
                bit += width
            structs[m.group(1)] = fields
            structs[m.group(1)]['__order__'] = order
            structs[m.group(1)]['__bits__'] = (bit + 31) // 32 * 32
    return structs


def struct_name(enc_name):
    parts = enc_name.split('_')
    if parts[0] == 'ENC':
        parts = parts[1:]
    return ''.join(p.capitalize() for p in parts) + 'MachineInst'


def parse_consts(rj):
    consts = {}
    text = read(os.path.join(rj, GEN_REL, 'operand_types.h'))
    for m in re.finditer(r'enum (OpSel\w+) \{(.*?)\};', text, re.S):
        for name, val in re.findall(r'(\w+) = (-?\w+),', m.group(2)):
            consts[f'{m.group(1)}::{name}'] = int(val, 0)
    enc = read(os.path.join(rj, SHARED_REL, 'instruction_encoding.h'))
    for name, val in re.findall(r'constexpr uint32_t (SRC_\w+) = (\d+);', enc):
        consts[f'amdgpu::{name}'] = int(val)
    m = re.search(r'enum DppCtrl : uint32_t \{(.*?)\};', enc, re.S)
    for name, val in re.findall(r'(\w+) = (0x[0-9A-Fa-f]+|\d+),', m.group(1)):
        consts[f'amdgpu::dpp::{name}'] = int(val, 0)
    types = re.search(r'enum class OperandType \{(.*?)\};', text, re.S).group(1)
    return consts, re.findall(r'(\w+),', types)


def parse_validation(rj):
    """Selector validation per operand type, from the generated Operand constructor."""
    text = read(os.path.join(rj, GEN_REL, 'operand.cpp'))
    ctor = text[text.index('Operand::Operand(int size_bits, OperandType opr_type, int encoding_value)'):]
    ctor = ctor[:ctor.index('\n}\n')]
    out = {}
    for m in re.finditer(r'case OperandType::(\w+):(.*?)break;', ctor, re.S):
        v = re.search(r'if \(!\((.*?)\)\) \{\s*defer_encoding_error\(EncodingError::(\w+)\);', m.group(2), re.S)
        if v:
            iv = [(int(a), int(b)) for a, b in re.findall(r'encoding_value >= (\d+) && encoding_value <= (\d+)', v.group(1))]
            out[m.group(1)] = (iv, v.group(2))
    return out


def parse_vgpr_refs(rj, consts):
    """Per operand type, the `initialize_vgpr_reference` ranges of the generated Operand
    constructor: (lo, hi, base) with decoded VGPR `encoding_value - lo + base`; and the types
    `is_vgpr_operand_type` accepts (operand_types.h)."""
    text = read(os.path.join(rj, GEN_REL, 'operand.cpp'))
    ctor = text[text.index('Operand::Operand(int size_bits, OperandType opr_type, int encoding_value)'):]
    ctor = re.sub(r'\s+', ' ', ctor[:ctor.index('\n}\n')])
    refs = {}
    for m in re.finditer(r'case OperandType::(\w+):(.*?)break;', ctor):
        body = m.group(2)
        hits = re.findall(r'if \(encoding_value >= (\w+::\w+) && encoding_value <= (\w+::\w+)\) \{ '
                          r'initialize_vgpr_reference\( ?encoding_value - (\w+::\w+) \+ (\d+)\); \}', body)
        if len(hits) != body.count('initialize_vgpr_reference'):
            raise SystemExit(f'emit: {m.group(1)}: unrecognised initialize_vgpr_reference')
        rs = []
        for lo, hi, sub, base in hits:
            if sub != lo:
                raise SystemExit(f'emit: {m.group(1)}: VGPR reference offset {sub} is not {lo}')
            rs.append((consts[lo], consts[hi], int(base)))
        for (a, b, _), (c, d, _) in zip(sorted(rs), sorted(rs)[1:]):
            if c <= b:
                raise SystemExit(f'emit: {m.group(1)}: overlapping VGPR reference ranges')
        if rs:
            refs[m.group(1)] = rs
    if 'is_vgpr_ = is_vgpr_operand_type(opr_type);' not in ctor:
        raise SystemExit('emit: Operand constructor does not set is_vgpr_ from is_vgpr_operand_type')
    types_h = read(os.path.join(rj, GEN_REL, 'operand_types.h'))
    m = re.search(r'constexpr bool is_vgpr_operand_type\(OperandType t\) \{\s*switch \(t\) \{(.*?)return true;\s*default:\s*return false;', types_h, re.S)
    if not m:
        raise SystemExit('emit: is_vgpr_operand_type not found')
    vgpr_types = re.findall(r'case OperandType::(\w+):', m.group(1))
    return refs, set(vgpr_types)


SOURCE_MODIFIERS_DECODE = (
    'template <typename Encoding> static SourceModifiers decode(const Encoding &encoding) { '
    'return {.absolute = uint32_t{encoding.src0_abs} | (uint32_t{encoding.src1_abs} << 1), '
    '.negate = uint32_t{encoding.src0_neg} | (uint32_t{encoding.src1_neg} << 1)}; }')


def check_setters(cls, ctor, slots):
    """Self-check against the C++ text: every `slot.method(...)` statement of the constructor
    is one parsed action, with the same enumerator argument."""
    text = ctor['text']
    want = []
    for m in re.finditer(r'\b(\w+)\.((?:set|apply)_\w+)\(', text):
        if m.group(1) not in slots:
            raise SystemExit(f'emit: {cls}: {m.group(1)}.{m.group(2)} on a non-operand')
        end = find_matching(text, m.end() - 1, '(', ')')
        arg = re.sub(r'\s+', '', text[m.end():end - 1])
        want.append((m.group(1), m.group(2), arg if m.group(2) != 'set_register_byte_mask' else ''))
    got = []
    for _g, a in ctor['acts']:
        if a[0] == 'fieldless':
            got.append((a[1], 'apply_fieldless_caps', 'false,false,false'))
        elif a[0] == 'role':
            got.append((a[1], 'set_vgpr_msb_role', f'amdgpu::VgprMsbRole::{a[2]}'))
        elif a[0] == 'lanefmt':
            got.append((a[1], 'set_lane_inline_float_format', f'Operand::LaneInlineFloatFormat::{a[2]}'))
        elif a[0] == 'bmask':
            got.append((a[1], 'set_register_byte_mask', ''))
        elif a[0] == 'preserve':
            got.append((a[1], 'set_preserve_unwritten_bytes', ''))
    if sorted(want) != sorted(got):
        raise SystemExit(f'emit: {cls}: operand setters differ from the C++: {sorted(set(want) ^ set(got))}')
    # Setters never target a fieldless (inert) operand, and byte masks stay within 4 bits.
    fieldless = {a[1] for _g, a in ctor['acts'] if a[0] == 'fieldless'}
    for _g, a in ctor['acts']:
        if a[0] in ('role', 'lanefmt', 'bmask', 'preserve') and a[1] in fieldless:
            raise SystemExit(f'emit: {cls}: {a[0]} on the fieldless operand {a[1]}')
        if a[0] == 'bmask':
            for v in (a[2], a[3]):
                if not all(0 <= x <= 0xF for x in mask_values(v)):
                    raise SystemExit(f'emit: {cls}: byte mask {v} outside 0..15')
    return len(want)


def mask_values(e):
    """The possible results of a byte-mask expression (constants under conditionals)."""
    if e[0] == 'c':
        return [e[1]]
    if e[0] == 'ite':
        return mask_values(e[2]) + mask_values(e[3])
    raise SystemExit(f'emit: byte mask expression {e} is not a conditional constant')


def ir_intervals(sel, profile):
    """Port of the generator's merged selector intervals (_operand_selector_intervals)."""
    vals = {}
    for name, value in sel.op_sel_vals:
        try:
            vals[name] = int(value, 0)
        except (TypeError, ValueError):
            pass
    iv = [(v, v) for v in vals.values()]
    for p in sel.name_patterns:
        if kind_name(p.kind) in ('reg_range', 'pos_int', 'neg_int'):
            lo, hi = vals[p.min_enum], vals[p.max_enum]
            iv.append((min(lo, hi), max(lo, hi)))
    if sel.operand_type == 'OPR_SSRC_LANESEL':
        iv.extend(profile.extra_lane_selector_intervals)
    merged = []
    for lo, hi in sorted(iv):
        if merged and lo <= merged[-1][1] + 1:
            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        else:
            merged.append((lo, hi))
    return merged, vals


def kind_name(k):
    return str(getattr(k, 'value', k)).lower()


def max_bit(e):
    """One past the highest instruction bit an expression reads."""
    if not isinstance(e, tuple):
        return 0
    if e and e[0] == 'f':
        return e[1] + e[2]
    return max([max_bit(x) for x in e if isinstance(x, (tuple, list))] +
               [max_bit(y) for x in e if isinstance(x, list) for y in x if isinstance(y, tuple)] + [0])


def check_forms(path, rows, ir_insts):
    """Cross-check class identity with the p0 inventory (inventory/isa/cdna4/forms.jsonl)."""
    with open(path) as f:
        forms = [json.loads(line) for line in f if line.strip()]
    if sorted(r['id'] for r in forms) != list(range(len(rows))):
        raise SystemExit(f'emit: {path} has {len(forms)} classes, emitted {len(rows)}')
    for r in forms:
        row = rows[r['id']]
        inst = ir_insts.get(row['name'])
        if r['class'] != row['name'] or r['mnemonic'] != row['ir'] or \
                (inst is not None and r['opcode'] is not None and r['opcode'] != inst.opcode):
            raise SystemExit(f"emit: class {r['id']}: inventory {r['class']} {r['mnemonic']} {r['opcode']}, "
                             f"emitted {row['name']} {row['ir']}")


def check_tables(inc, want):
    """Compare the emitted decode tables with the generated decode_tables.inc row macros."""
    macros = {}
    for m in re.finditer(r'#define (RJ_\w+?_ROWS)(?:_\d+)? \\\n(.*?)(?=\n#define|\Z)', inc, re.S):
        macros.setdefault(m.group(1), []).append(m.group(2))
    for key, rows in want.items():
        if key == 'primary':
            macro = 'RJ_PRIMARY_DECODE_TABLE_ROWS'
        else:
            macro = 'RJ_SUB_DECODE_' + key[len('subDecode'):].upper() + '_ROWS'
        body = '\n'.join(macros.get(macro, []))
        if not body.strip():
            raise SystemExit(f'emit: decode_tables.inc has no {macro}')
        got, default = {}, None
        for kind, args in re.findall(r'RJ_DECODE_(CASE|ALIAS|GAP|DEFAULT)\(([^)]*)\)', body):
            a = [x.strip() for x in args.split(',')]
            if kind in ('CASE', 'ALIAS'):
                got[int(a[0])] = (a[1], a[2])
            elif kind == 'GAP':
                for j in range(int(a[0]), int(a[0]) + int(a[1])):
                    got[j] = (a[2], a[3])
            else:
                default = (a[0], a[1])
        for j, fn in rows.items():
            if got.get(j, default) != fn:
                raise SystemExit(f'emit: {macro}[{j}] is {got.get(j, default)}, emitted {fn}')


# ------------------------------------------------------------------------------------ Lean printing
BIN = {'+': 'add', '-': 'sub', '*': 'mul', '&': 'band', '|': 'bor', '^': 'bxor', '<<': 'shl',
       '>>': 'shr', '==': 'eq', '!=': 'ne', '<': 'lt', '<=': 'le', '&&': 'land', '||': 'lor',
       '%': 'mod'}   # `%` only in cdna5 (emit_cdna5.py checks a power-of-two divisor)


def simplify(e):
    """Fold opcode lists (x == a || (x >= b && x <= c) || ...) into inR."""
    if not isinstance(e, tuple):
        return e
    if e[0] == 'bin':
        a, b = simplify(e[2]), simplify(e[3])
        e = ('bin', e[1], a, b)
        if e[1] == '||':
            ra, rb = as_ranges(a), as_ranges(b)
            if ra and rb and ra[0] == rb[0]:
                return ('inR', ra[0], merge(ra[1] + rb[1]))
        if e[1] in ('==', '<=', '>=', '&&'):
            r = as_ranges(e)
            if r and e[1] != '&&' or (r and e[1] == '&&'):
                return ('inR', r[0], r[1]) if r else e
        return e
    if e[0] in ('not', 'neg', 's32', 'u32', 'u16', 'u64', 'isDpp8'):
        return (e[0], simplify(e[1])) + e[2:]
    if e[0] == 'ite':
        return ('ite', simplify(e[1]), simplify(e[2]), simplify(e[3]))
    if e[0] == 'inR':
        return ('inR', simplify(e[1]), e[2])
    if e[0] == 'dppValid':
        return ('dppValid', simplify(e[1])) + e[2:]
    if e[0] in ('mfmaSrc2',):
        return (e[0], simplify(e[1]), simplify(e[2]))
    if e[0] == 'matBits':
        return ('matBits', simplify(e[1]), e[2], e[3])
    return e


def merge(rs):
    out = []
    for lo, hi in sorted(rs):
        if out and lo <= out[-1][1] + 1:
            out[-1] = (out[-1][0], max(out[-1][1], hi))
        else:
            out.append((lo, hi))
    return out


def as_ranges(e):
    """(subject, [(lo, hi)]) if e is a membership test on one subject, else None."""
    if e[0] == 'inR':
        return (e[1], list(e[2]))
    if e[0] != 'bin':
        return None
    op, a, b = e[1], e[2], e[3]
    if op == '==' and b[0] == 'c' and b[1] >= 0:
        return (a, [(b[1], b[1])])
    if op == '<=' and b[0] == 'c' and b[1] >= 0:
        return (a, [(0, b[1])])
    if op == '&&':
        ra, rb = as_ranges_ge(a), as_ranges(b)
        if ra and rb and ra[0] == rb[0] and len(rb[1]) == 1 and rb[1][0][0] == 0:
            return (ra[0], [(ra[1], rb[1][0][1])])
    return None


def as_ranges_ge(e):
    if e[0] == 'bin' and e[1] == '>=' and e[3][0] == 'c':
        return (e[2], e[3][1])
    return None


def lean_e(e):
    k = e[0]
    if k == 'c':
        return f'(.c {e[1]})' if e[1] >= 0 else f'(.c ({e[1]}))'
    if k == 'f':
        return f'(.f {e[1]} {e[2]})'
    if k == 'bin':
        op = e[1]
        if op == '>':
            return f'(.lt {lean_e(e[3])} {lean_e(e[2])})'
        if op == '>=':
            return f'(.le {lean_e(e[3])} {lean_e(e[2])})'
        return f'(.{BIN[op]} {lean_e(e[2])} {lean_e(e[3])})'
    if k == 'not':
        return f'(.not {lean_e(e[1])})'
    if k == 'neg':
        return f'(.sub (.c 0) {lean_e(e[1])})'
    if k == 'ite':
        return f'(.ite {lean_e(e[1])} {lean_e(e[2])} {lean_e(e[3])})'
    if k in ('s32', 'u32', 'u16', 'u64', 'isDpp8'):
        return f'(.{k} {lean_e(e[1])})'
    if k == 'inR':
        rs = ', '.join(f'({lo}, {hi})' for lo, hi in e[2])
        return f'(.inR {lean_e(e[1])} [{rs}])'
    if k == 'dppValid':
        b = lambda v: 'true' if v else 'false'
        return f'(.dppValid {lean_e(e[1])} {b(e[2])} {b(e[3])} {b(e[4])})'
    if k == 'mfmaSrc2':
        return f'(.mfmaSrc2 {lean_e(e[1])} {lean_e(e[2])})'
    if k == 'matBits':
        return f'(.matBits {lean_e(e[1])} {e[2]} {e[3]})'
    raise ValueError(f'lean_e {e}')


def lean_str(s):
    return json.dumps(s)


def lean_oc(oc):
    if oc[0] == 'smemOff':
        return '.smemOff'
    if oc[0] == 'lit32':
        w = ['zext', 'sext', 'rep32', 'f64hi'][oc[3]]
        return f'(.lit32 {oc[1]} {lean_e(simplify(oc[2]))} .{w})'
    ty = oc[2]
    te = f'(.t .{ty[1]})' if ty[0] == 't' else f'(.ite {lean_e(simplify(ty[1]))} .{ty[2]} .{ty[3]})'
    return f'(.mk {lean_e(simplify(oc[1]))} {te} {lean_e(simplify(oc[3]))})'


def lean_act(a, slot):
    k = a[0]
    if k in ('init', 'set'):
        return f'(.{k} {slot[a[1]]} {lean_oc(a[2])})'
    if k in ('dst', 'src'):
        return f'(.{k} {a[1]} {slot[a[2]]})'
    if k in ('nsrc', 'ndst', 'size'):
        return f'(.{k} {a[1]})'
    if k in ('pushSrc', 'pushDst', 'rmSrc', 'fieldless'):
        return f'(.{k} {slot[a[1]]})'
    if k == 'meta':
        return f'(.mset .{a[1]} {lean_e(simplify(a[2]))})'
    if k == 'metaSlot':
        return f'(.metaSlot .{a[1]} {slot[a[2]]})'
    if k == 'role':
        return f'(.role {slot[a[1]]} .{a[2].lower()})'
    if k == 'lanefmt':
        return f'(.laneFmt {slot[a[1]]} .{a[2].lower()})'
    if k == 'bmask':
        if a[2] == a[3]:
            return f'(.bmask {slot[a[1]]} {lean_e(simplify(a[2]))} none)'
        return f'(.bmask {slot[a[1]]} {lean_e(simplify(a[3]))} (some {lean_e(simplify(a[2]))}))'
    if k == 'preserve':
        return f'(.preserve {slot[a[1]]})'
    raise ValueError(a)


def lean_mn(mn):
    if mn[0] == 's':
        return f'(.s {lean_str(mn[1])})'
    return f'(.ite {lean_e(simplify(mn[1]))} {lean_str(mn[2])} {lean_str(mn[3])})'


def guard_e(g):
    return '(.c 1)' if g == TRUE else lean_e(simplify(g))


def dpp_mods_lean(info):
    """`dpp_modifiers_`: none when the class does not declare it, else (absolute, negate)."""
    declared = info['mods'][1]
    if not declared:
        if info['dpp_mods'] is not None:
            raise SystemExit('emit: dpp_modifiers_ set but not declared')
        return 'none'
    ab, ng = info['dpp_mods'] or (('c', 0), ('c', 0))
    return f'some ({lean_e(simplify(ab))}, {lean_e(simplify(ng))})'


# ------------------------------------------------------------------------------------ main
HEADER = '''-- SPDX-License-Identifier: MIT
-- GENERATED by tools/amdisa_lean/emit.py from the amdisa IR and rocjitsu's generated cdna4
-- sources at the pin ({pin}). Do not edit; regenerate with
--   python3 -I tools/amdisa_lean/emit.py "$RJ" RjIsa/Decode/Gen
-- Inputs: {inputs}
'''


def main(argv):
    rj, outdir = argv[1], argv[2]
    spec, xml = load_ir(rj)
    structs = parse_structs(rj)
    consts, opr_types = parse_consts(rj)
    validation = parse_validation(rj)
    vgpr_refs, vgpr_types = parse_vgpr_refs(rj, consts)
    enc_shared = re.sub(r'\s+', ' ', read(os.path.join(rj, SHARED_REL, 'instruction_encoding.h')))
    if SOURCE_MODIFIERS_DECODE not in enc_shared:
        raise SystemExit('emit: amdgpu::dpp::SourceModifiers::decode changed')
    gen = os.path.join(rj, GEN_REL)
    texts = {f: read(os.path.join(gen, f + '.cpp')) for f in FAMILY_FILES}
    alltext = '\n'.join(texts[f] for f in FAMILY_FILES)
    enc_cpp = read(os.path.join(gen, 'encodings.cpp'))
    enc_h = read(os.path.join(gen, 'encodings.h'))
    dispatch = read(os.path.join(gen, 'execution_backend_exec.cpp'))
    classes = re.findall(r'&execute_with_backend<(\w+)>', dispatch)
    cls_id = {c: i for i, c in enumerate(classes)}
    if len(classes) != len(cls_id):
        raise SystemExit('emit: duplicate class in dispatch table')

    # IR cross-checks: operand types, layouts, class identity and order.
    if sorted(opr_types) != sorted(spec.operand_types):
        raise SystemExit('emit: operand types differ between IR and operand_types.h')
    layouts = []
    for enc in spec.inst_encodings:
        sname = struct_name(enc.enc_name)
        fields = [(f.name, f.bit_offset, f.bit_cnt) for f in enc.ucode_fields]
        st = structs.get(sname)
        if st is not None:
            got = [(n, st[n][0], st[n][1]) for n in st['__order__']]
            if got != fields:
                raise SystemExit(f'emit: layout of {enc.enc_name} differs from {sname}: {got} vs {fields}')
        covered = sum(w for _, _, w in fields)
        layouts.append((enc.enc_name, enc.bit_cnt, fields, covered == enc.bit_cnt))
    ir_insts = {}
    ir_order = []
    profile = spec.profile
    children = {}
    for enc in spec.inst_encodings:
        if enc.insts and profile.is_alt_encoding(enc.enc_name):
            children.setdefault(profile.derive_parent_enc_name(enc.enc_name), []).append(enc)
    for enc in spec.inst_encodings:
        if profile.is_alt_encoding(enc.enc_name):
            continue
        group = list(enc.insts) + [i for c in children.get(enc.enc_name, []) for i in c.insts]
        for inst in group:
            ir_insts[inst.fmt_name] = inst
            ir_order.append(inst.fmt_name)
        if enc.enc_name == 'ENC_VOP3P':
            ir_order += ['VMfmaScaleF3216x16x128F8f6f4Vop3px2', 'VMfmaScaleF3232x32x64F8f6f4Vop3px2']
    if ir_order != classes:
        diff = next(k for k in range(min(len(ir_order), len(classes))) if ir_order[k] != classes[k])
        raise SystemExit(f'emit: IR class order differs from the dispatch table at {diff}: {ir_order[diff]} vs {classes[diff]}')

    low = Lowering(structs, consts)
    fams = low.parse_encodings(enc_cpp, enc_h)
    # The size rule and the opcode predicates read word 0 only (the decoder's size and
    # suffix-independence arguments rely on it).
    for fam, info in fams.items():
        for key, e in list(info['fns'].items()) + [('extra', info['extra'])] + \
                [(k, info[k]) for k in ('packed', 'lds_ok') if k in info]:
            if max_bit(e) > 32:
                raise SystemExit(f'emit: {fam}.{key} reads beyond word 0')

    # Per-class lowering.
    cls_rows, progs, prog_ids, checks, check_ids = [], [], {}, [], {}
    nsetters = 0
    for c in classes:
        m = re.search(rf'^{c}::{c}\(const MachineInst \*inst\)\s*:\s*(\w+)\(', alltext, re.M)
        if not m:
            raise SystemExit(f'emit: no constructor for {c}')
        fam = m.group(1)
        try:
            ctor = low.parse_ctor(alltext, c, fam)
            chk = low.parse_factory(alltext, c, fam, ctor['inst_off']) or []
        except ParseError as e:
            raise SystemExit(f'emit: {c}: {e}')
        nsetters += check_setters(c, ctor, set(ctor['slots']))
        # The decoder sizes an instruction before running its constructor: a size override
        # must be unconditional, and only the overriding (VOP3PX2) classes may place the
        # encoding struct after word 0.
        sizes = [(g, a) for g, a in ctor['acts'] if a[0] == 'size']
        if any(g != TRUE for g, _ in sizes) or (ctor['inst_off'] != 0 and not sizes):
            raise SystemExit(f'emit: {c}: conditional size or offset struct without a size')
        slot = {n: k for k, n in enumerate(ctor['slots'])}
        acts = [f'⟨{guard_e(g)}, {lean_act(a, slot)}⟩' for g, a in ctor['acts'] if a[0] != 'size']
        size_ov = f'some {sizes[-1][1][1]}' if sizes else 'none'
        key = '#[' + ', '.join(acts) + ']'
        if key not in prog_ids:
            prog_ids[key] = len(progs)
            progs.append(key)
        cks = []
        for ck in chk:
            if ck[0] == 'validate':
                # The factory validates under the constructor's mnemonic; the Lean side reuses it.
                if ck[2] != ctor['mn']:
                    raise SystemExit(f'emit: {c}: factory mnemonic {ck[2]} differs from the constructor')
                cks.append('.validate')
            elif ck[0] == 'fail':
                cks.append(f'(.fail {guard_e(ck[1])} {lean_str(ck[2])})')
        ckey = '[' + ', '.join(cks) + ']'
        if ckey not in check_ids:
            check_ids[ckey] = len(checks)
            checks.append(ckey)
        inst = ir_insts.get(c)
        cls_rows.append(dict(name=c, ir=inst.name if inst else low.mnemonic_text(ctor['mn']).upper(), fam=FAM_LEAN[fam], mn=lean_mn(ctor['mn']),
                             off=ctor['inst_off'], nslots=len(ctor['slots']), prog=prog_ids[key],
                             chk=check_ids[ckey], hasfactory=bool(chk), sizeov=size_ov))

    # Every operand setter call of the family sources sits in a constructor and was lowered.
    total = len(re.findall(r'\.(?:set_vgpr_msb_role|set_lane_inline_float_format|set_register_byte_mask|'
                           r'set_preserve_unwritten_bytes|apply_fieldless_caps)\(', alltext))
    if total != nsetters:
        raise SystemExit(f'emit: {total} operand setter calls in the sources, {nsetters} lowered')
    if re.search(r'\.set_(?!vgpr_msb_role\(|lane_inline_float_format\(|register_byte_mask\(|'
                 r'preserve_unwritten_bytes\()\w+\(', alltext):
        raise SystemExit('emit: an operand setter outside the modelled set')

    if len(argv) > 3:
        check_forms(argv[3], cls_rows, ir_insts)

    # Decode tables (IR), with the hand-ported VOP3P/FLAT special entries.
    seg_cls = {}
    for inst in ir_insts.values():
        if inst.required_flat_segment is not None:
            seg_cls.setdefault(inst.opcode, {})[inst.required_flat_segment] = cls_id[inst.fmt_name]
    sub_names, sub_rows, primary = {}, [], []
    # Factory per slot, for the cross-check against the generated decode_tables.inc.
    want = {'primary': {}}

    def entry(func, fam_name, opv):
        if fam_name == 'ENC_VOP3P' and opv == 44:
            return '.x2prefix', ('DecoderImpl', 'decodeVop3pX2Prefix')
        if fam_name == 'ENC_VOP3P' and opv in (45, 46):
            return '.f8suffix', ('DecoderImpl', 'decodeCdna4MfmaF8f6f4Suffix')
        if func == 'decodeInvalid':
            return '.inv', ('DecoderImpl', 'decodeInvalid')
        if func.startswith('decodeFlatSegment'):
            segs = seg_cls[int(func[len('decodeFlatSegment'):])]
            return f'(.seg {segs[2]} {segs[1]})', ('DecoderImpl', func)
        return f'(.cls {cls_id[func[len("decode"):]]})', ('detail', func)

    for k, dte in enumerate(spec.primary_decode_table):
        if dte is None:
            primary.append('.inv')
            want['primary'][k] = ('DecoderImpl', 'decodeInvalid')
        elif dte.is_primary:
            lean, fn = entry(dte.decode_func, dte.enc.enc_name, None)
            primary.append(lean)
            want['primary'][k] = fn
        else:
            name = dte.sub_decode_table
            if name not in sub_names:
                fam = dte.enc.enc_name
                st = structs[struct_name(fam)]
                off, width = st['op']
                funcs = dte.sub_decode_funcs
                if len(funcs) != 1 << width:
                    raise SystemExit(f'emit: {name} has {len(funcs)} entries for a {width}-bit opcode')
                sub_names[name] = len(sub_rows)
                ents = [entry(f, fam, j) for j, f in enumerate(funcs)]
                want[dte.decode_func] = {j: fn for j, (_, fn) in enumerate(ents)}
                sub_rows.append(f'⟨{off}, {width}, #[{", ".join(e for e, _ in ents)}]⟩')
            primary.append(f'(.sub {sub_names[name]})')
            want['primary'][k] = ('DecoderImpl', dte.decode_func)
    if len(primary) != 512:
        raise SystemExit('emit: primary table size')
    check_tables(read(os.path.join(gen, 'decode_tables.inc')), want)
    special = dict(
        x2_16=cls_id['VMfmaScaleF3216x16x128F8f6f4Vop3px2'], x2_32=cls_id['VMfmaScaleF3232x32x64F8f6f4Vop3px2'],
        f8_16=cls_id['VMfmaF3216x16x128F8f6f4Vop3pMfma'], f8_32=cls_id['VMfmaF3232x32x64F8f6f4Vop3pMfma'])

    # Operand selectors.
    sel_rows = []
    for t in opr_types:
        sel = next((s for s in spec.opnd_selectors if s.operand_type == t), None)
        pats = []
        iv_ir = []
        if sel is not None:
            iv_ir, vals = ir_intervals(sel, spec.profile)
            # gen_operand: lane selectors whose XML range stops at 63 print 192 as "64".
            if t == 'OPR_SSRC_LANESEL' and any(lo <= 192 <= hi for lo, hi in spec.profile.extra_lane_selector_intervals):
                pats.append('(.named 192 "64" "64")')
            for p in sel.name_patterns:
                kind = kind_name(p.kind)
                if kind == 'reg_range':
                    pats.append(f'(.reg {vals[p.min_enum]} {vals[p.max_enum]} {lean_str(p.prefix)})')
                elif kind in ('named', 'float_const'):
                    v = vals[p.enum_name]
                    nm = p.operand_name
                    alt = nm.removesuffix('_lo') if nm in spec.profile.paired_special_register_names else nm
                    pats.append(f'(.named {v} {lean_str(nm)} {lean_str(alt)})')
                elif kind == 'pos_int':
                    pats.append(f'(.posInt {vals[p.min_enum]} {vals[p.max_enum]})')
                elif kind == 'neg_int':
                    pats.append(f'(.negInt {vals[p.min_enum]} {vals[p.max_enum]})')
                elif kind == 'literal':
                    pats.append(f'(.named {vals[p.enum_name]} "literal" "literal")')
                else:
                    raise SystemExit(f'emit: selector pattern kind {kind}')
        refs = vgpr_refs.get(t, [])
        if sel is not None:
            # The decoded VGPR ranges are the IR's VGPR (v, base 0) and AccVGPR (acc, base 256)
            # register ranges.
            ir_refs = sorted((min(vals[p.min_enum], vals[p.max_enum]), max(vals[p.min_enum], vals[p.max_enum]),
                              {'v': 0, 'acc': 256}[p.prefix])
                             for p in sel.name_patterns
                             if kind_name(p.kind) == 'reg_range' and p.prefix in ('v', 'acc'))
            if sorted(refs) != ir_refs:
                raise SystemExit(f'emit: {t} VGPR references {refs} differ from the IR {ir_refs}')
        elif refs:
            raise SystemExit(f'emit: {t} has VGPR references but no IR selector')
        if t in validation:
            iv, err = validation[t]
            if t != 'OPR_SIMM8' and iv != iv_ir:
                raise SystemExit(f'emit: {t} validation {iv} differs from the IR selectors {iv_ir}')
            valid = f'some (⟨[{", ".join(f"({a}, {b})" for a, b in iv)}], .{ERRORS[err]}⟩)'
        else:
            valid = 'none'
        vref = ', '.join(f'({a}, {b}, {k})' for a, b, k in refs)
        isv = 'true' if t in vgpr_types else 'false'
        sel_rows.append(f'  | .{t} => ⟨[{", ".join(pats)}], {valid}, [{vref}], {isv}⟩')

    # Family info.
    fam_rows = []
    for fam, struct in FAM_STRUCT.items():
        st = structs[struct]
        info = fams[fam]
        fields = ', '.join(f'({lean_str(n)}, {st[n][0]}, {st[n][1]})' for n in st['__order__'])
        fn = info['fns']
        get = lambda k: guard_e(fn[k]) if k in fn else '(.c 0)'
        extra = lean_e(simplify(info['extra']))
        lits = [fn[k] for k in ('has_encoded_literal32', 'hasImpliedLiteral') if k in fn]
        lit = lean_e(simplify(lits[0] if len(lits) == 1 else ('bin', '||', lits[0], lits[1]))) if lits else '(.c 0)'
        fam_rows.append(
            f'  | .{FAM_LEAN[fam]} =>\n    {{ struct := {lean_str(struct)}, fields := [{fields}], bytes := {st["__bits__"] // 8},\n'
            f'      extra := {extra},\n'
            f'      dpp := {get("has_encoded_dpp")}, sdwa := {get("has_encoded_sdwa")},\n'
            f'      lit := {lit},\n'
            f'      opsel := {get("displays_vop3_op_sel")}, split := {get("uses_split_ds_offsets")},\n'
            f'      omitMods := {get("omits_vop3p_source_modifiers")},\n'
            f'      packed := {lean_e(simplify(info["packed"])) if "packed" in info else "(.c 0)"},\n'
            f'      ldsOk := {lean_e(simplify(info["lds_ok"])) if "lds_ok" in info else "(.c 1)"},\n'
            f'      segMasks := #[{", ".join(str(x) for x in info.get("seg_masks", []))}],\n'
            f'      mods := [{", ".join("." + x for x in info["mods"][0])}],\n'
            f'      dppMods := {dpp_mods_lean(info)} }}')

    # Layouts (forms) for the encoder / field view.
    lay_rows = []
    for name, bits, fields, full in layouts:
        fs = ', '.join(f'({lean_str(n)}, {o}, {w})' for n, o, w in fields)
        lay_rows.append(f'  ⟨{lean_str(name)}, {bits}, [{fs}]⟩')

    # Digest of inputs for the header (replay identity).
    inputs = []
    for path in xml + [os.path.join(rj, GEN_REL, f + '.cpp') for f in FAMILY_FILES] + [
            os.path.join(gen, n) for n in ('encodings.cpp', 'encodings.h', 'operand.cpp', 'operand_types.h',
                                           'machine_insts.h', 'execution_backend_exec.cpp')] + [
            os.path.join(rj, SHARED_REL, 'instruction_encoding.h')]:
        inputs.append(hashlib.sha256(open(path, 'rb').read()).hexdigest()[:16])
    in_digest = hashlib.sha256(' '.join(inputs).encode()).hexdigest()[:16]
    pin = 'e74d2436'
    head = HEADER.format(pin=pin, inputs=f'sha256[:16] of IR XML + generated sources = {in_digest}')

    os.makedirs(outdir, exist_ok=True)
    files = {}
    files['Cdna4Oprs.lean'] = head + '\nnamespace RjIsa.Decode\n\n/-- cdna4 operand types (generated operand_types.h order). -/\ninductive OprType where\n' + \
        ''.join(f'  | {t}\n' for t in opr_types) + '  deriving DecidableEq, Repr, Inhabited\n\n' + \
        '/-- The C++ enumerator name of an operand type. -/\ndef OprType.cname : OprType → String\n' + \
        ''.join(f'  | .{t} => {lean_str(t)}\n' for t in opr_types) + '\nend RjIsa.Decode\n'
    tables = [head, 'import RjIsa.Decode.Types\n\nnamespace RjIsa.Decode.Gen.Cdna4\nopen RjIsa.Decode\n\nset_option maxRecDepth 100000\n\n']
    tables.append('/-- Selector name patterns and validation per operand type (IR selectors, operand.cpp). -/\n')
    tables.append('def selector : OprType → Sel\n' + '\n'.join(sel_rows) + '\n\n')
    tables.append('/-- Encoding-class facts (encodings.cpp/.h): struct layout, size rule, opcode predicates. -/\n')
    tables.append('def famInfo : Fam → FamInfo\n' + '\n'.join(fam_rows) + '\n\n')
    tables.append('/-- IR encoding layouts (forms), field offsets over the concatenated words. -/\n')
    tables.append('def layouts : Array Layout := #[\n' + ',\n'.join(lay_rows) + ']\n\n')
    tables.append('/-- Primary decode table, indexed by word0 >> 23 (IR primary decode table). -/\n')
    tables.append('def primary : Array DEnt := #[' + ', '.join(primary) + ']\n\n')
    tables.append('/-- Sub decode tables: opcode field offset/width and entries (IR sub decode tables). -/\n')
    tables.append('def subTables : Array SubTable := #[\n  ' + ',\n  '.join(sub_rows) + ']\n\n')
    tables.append(f'/-- Class ids of the hand-ported VOP3PX2 and dense F8F6F4 MFMA decoders. -/\n')
    for k, v in special.items():
        tables.append(f'def cls_{k} : Nat := {v}\n')
    tables.append('\nend RjIsa.Decode.Gen.Cdna4\n')
    files['Cdna4Tables.lean'] = ''.join(tables)

    nchunks = (len(progs) + CHUNK - 1) // CHUNK
    for k in range(nchunks):
        body = [head, 'import RjIsa.Decode.Types\n\nnamespace RjIsa.Decode.Gen.Cdna4\nopen RjIsa.Decode\n\nset_option maxRecDepth 100000\n\n']
        for j in range(k * CHUNK, min(len(progs), (k + 1) * CHUNK)):
            body.append(f'def prog{j} : Array Stmt := {progs[j]}\n')
        body.append(f'\n/-- Constructor programs {k * CHUNK}..{min(len(progs), (k + 1) * CHUNK) - 1}. -/\n')
        body.append(f'def progs{k} : Array (Array Stmt) := #[' + ', '.join(f'prog{j}' for j in range(k * CHUNK, min(len(progs), (k + 1) * CHUNK))) + ']\n')
        body.append('\nend RjIsa.Decode.Gen.Cdna4\n')
        files[f'Cdna4Progs{k}.lean'] = ''.join(body)
    chk_body = [head, 'import RjIsa.Decode.Types\n\nnamespace RjIsa.Decode.Gen.Cdna4\nopen RjIsa.Decode\n\nset_option maxRecDepth 100000\n\n',
                '/-- Decode-factory rejection checks, deduplicated. -/\n',
                'def checks : Array (List Chk) := #[\n  ' + ',\n  '.join(checks) + ']\n',
                '\nend RjIsa.Decode.Gen.Cdna4\n']
    files['Cdna4Checks.lean'] = ''.join(chk_body)
    cls_lines = []
    for k, r in enumerate(cls_rows):
        cls_lines.append(f'  ⟨{lean_str(r["name"])}, {lean_str(r["ir"])}, .{r["fam"]}, {r["mn"]}, {r["off"]}, {r["nslots"]}, {r["prog"]}, {r["chk"]}, {"true" if r["hasfactory"] else "false"}, {r["sizeov"]}⟩')
    agg = [head] + [f'import RjIsa.Decode.Gen.Cdna4Progs{k}\n' for k in range(nchunks)] + \
        ['import RjIsa.Decode.Gen.Cdna4Checks\nimport RjIsa.Decode.Gen.Cdna4Tables\n\nnamespace RjIsa.Decode.Gen.Cdna4\nopen RjIsa.Decode\n\nset_option maxRecDepth 100000\n\n',
         '/-- Constructor programs, indexed by `Cls.prog`. -/\n',
         'def progs : Array (Array Stmt) := ' + ' ++ '.join(f'progs{k}' for k in range(nchunks)) + '\n\n',
         f'/-- The {len(classes)} cdna4 instruction classes in dispatch-table order (class id = index). -/\n',
         'def classes : Array Cls := #[\n' + ',\n'.join(cls_lines) + ']\n',
         '\nend RjIsa.Decode.Gen.Cdna4\n']
    files['Cdna4.lean'] = ''.join(agg)
    for name, text in files.items():
        with open(os.path.join(outdir, name), 'w') as f:
            f.write(text)
    print(f'emit: {len(classes)} classes, {len(progs)} programs in {nchunks} modules, {len(checks)} check lists, '
          f'{len(sub_rows)} sub tables, inputs {in_digest}')


if __name__ == '__main__':
    main(sys.argv)
