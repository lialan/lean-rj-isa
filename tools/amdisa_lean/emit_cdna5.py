#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Emit the gfx1250 (rocjitsu cdna5) Lean decoder tables: RjIsa/Decode/Gen/Cdna5*.lean.

Inputs, all read-only at the pin:
  * the amdisa IR (Parser(amdgpu_isa_cdna5.xml, Cdna5Profile(), [gfx1251 delta]) with the ISA
    variants manifest): encoding layouts, the primary and sub decode tables, the instructions;
  * rocjitsu's generated cdna5 sources (lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5):
    constructors (operand members with the cdna5 `Operand` overloads: unpacked VGPR/source tags,
    packed 16-bit halves, 16-bit literal display values, 64-bit literals; list wiring;
    literal/DPP16/DPP8 rewiring; the per-operand setters incl. `set_wave_mask`; target-feature
    requirements), decode factories (validate_encoding with its literal support and source count,
    per-class rejections), the encoding classes (size rule, opcode predicates, DPP/DPP8/SDWA
    members, `dpp_modifiers_`, mnemonic decoration, validate_encoding shape, memory temporal-hint
    kinds), the operand selector validation, VGPR references and names (`Operand::name()`), and
    the dispatch table (class ids).

The lowering shares tools/amdisa_lean/cxx.py and lowering.py with the cdna4 emitter (emit.py) in
their cdna5 dialect; the cdna4 output is unchanged.

Hand-ported special cases (the Lean side, RjIsa/Decode/Cdna5/*.lean), checked here against the
sources by text:
  * VOPD/VOPD3 (class 0, `Vopd`, generated vopd.cpp): primary entries 400-407 and 414-415;
  * the 4-word `VWmmaScaleF32Vop3px2` pair (VOP3P sub-table entries 53 and 58, decoder.cpp
    decodeVWmmaScaleF32Vop3px2) and its constructor and modifiers (vop3p.cpp);
  * the per-class VOP3P `build_modifiers` overrides (WMMA F8F6F4 formats, SWMMAC index key and
    reuse flags, F64 WMMA), classified here by body text.

Every Lean file written is deterministic for fixed inputs.
Usage: emit_cdna5.py RJ OUTDIR [FORMS]   (FORMS: inventory/isa/cdna5/forms.jsonl)
"""
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import emit as E4  # noqa: E402
from cxx import ParseError, find_matching  # noqa: E402
from lowering import TRUE, Lowering  # noqa: E402

GEN_REL = 'lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5'
SHARED_REL = E4.SHARED_REL
FAMILY_FILES = ['sop1', 'sopc', 'sopp', 'sopk', 'sop2', 'smem', 'vop1', 'vopc_cmp', 'vopc_cmpx', 'vop2',
                'vop3p', 'vop3_alu', 'vop3_cmp', 'vop3_cvt', 'vop3_data', 'vop3_misc', 'vop3_ternary', 'vds',
                'vbuffer', 'vimage', 'vflat', 'vscratch', 'vglobal']
FAM_STRUCT = {
    'Sop1': 'Sop1MachineInst', 'Sopc': 'SopcMachineInst', 'Sopp': 'SoppMachineInst',
    'Sopk': 'SopkMachineInst', 'Sop2': 'Sop2MachineInst', 'Smem': 'SmemMachineInst',
    'Vop1': 'Vop1MachineInst', 'Vopc': 'VopcMachineInst', 'Vop2': 'Vop2MachineInst',
    'Vop3p': 'Vop3pMachineInst', 'Vop3': 'Vop3MachineInst', 'Vds': 'VdsMachineInst',
    'Vbuffer': 'VbufferMachineInst', 'Vimage': 'VimageMachineInst', 'Vflat': 'VflatMachineInst',
    'Vscratch': 'VscratchMachineInst', 'Vglobal': 'VglobalMachineInst',
    'Vop3SdstEnc': 'Vop3SdstEncMachineInst',
}
FAM_LEAN = {'Sop1': 'sop1', 'Sopc': 'sopc', 'Sopp': 'sopp', 'Sopk': 'sopk', 'Sop2': 'sop2',
            'Smem': 'smem', 'Vop1': 'vop1', 'Vopc': 'vopc', 'Vop2': 'vop2', 'Vop3p': 'vop3p',
            'Vop3': 'vop3', 'Vds': 'vds', 'Vbuffer': 'vbuffer', 'Vimage': 'vimage', 'Vflat': 'vflat',
            'Vscratch': 'vscratch', 'Vglobal': 'vglobal', 'Vop3SdstEnc': 'vop3sdst'}
VOPD = 'Vopd'
# Primary slots (word0 >> 23) of VOPD (encoding 0x32 in bits 31:26) and VOPD3 (0xCF in bits
# 31:24); the IR has no primary entry there, the codegen adds `decodeVopd` (decode_tables.inc,
# checked by check_tables).
VOPD_SLOTS = set(range(0x32 << 3, (0x32 << 3) + 8)) | {0xCF << 1, (0xCF << 1) + 1}
WMMA_SCALE = 'VWmmaScaleF32Vop3px2'
# VOP3P sub-table slots of the WMMA-scale prefix opcodes (0x35 scale, 0x3A scale16); the IR has
# decodeInvalid there, the codegen adds the 4-word pair decoder (checked by check_tables).
WMMA_SUB = {('ENC_VOP3P', 0x35), ('ENC_VOP3P', 0x3A)}
SETTERS = ('set_vgpr_msb_role', 'set_lane_inline_float_format', 'set_register_byte_mask',
           'set_preserve_unwritten_bytes', 'set_wave_mask', 'apply_fieldless_caps')
CHUNK = 160

# Source texts of the helpers the lowering inlines (cxx.Parser.call, cdna5 dialect); a change
# fails the run.
HELPERS = {
    'shared/gfx12_cache_flags.h': [
        '[[nodiscard]] inline constexpr bool gfx12_atomic_returns(uint8_t th) { '
        'return (th & GFX12_TH_ATOMIC_RETURN) != 0; }',
        'inline constexpr uint8_t GFX12_TH_ATOMIC_RETURN = 1;'],
    'shared/instruction_encoding.h': [
        'constexpr uint8_t true16_source_byte_mask(uint32_t opsel, uint32_t source_index) { '
        'return (opsel & (1u << source_index)) ? 0xc : 0x3; }',
        'inline uint32_t src_dpp8_fi(uint32_t src0) { return src0 == SRC_DPP8_FI_1 ? 1u : 0u; }',
        'inline bool is_src_dpp8(uint32_t src0) { return src0 == SRC_DPP8_FI_0 || src0 == SRC_DPP8_FI_1; }'],
    'generated/cdna5/vflat.cpp': [
        'template <typename VmemMachineInst> uint32_t vflat_vaddr_bits(const VmemMachineInst *inst) { '
        '// SADDR == NULL selects a 64-bit vector address; otherwise VADDR is a 32-bit offset. '
        'return inst->saddr == OPR_SREG_NULL ? 64 : 32; }'],
    'generated/cdna5/vglobal.cpp': [
        'template <typename VmemMachineInst> uint32_t vflat_vaddr_bits(const VmemMachineInst *inst) { '
        '// SADDR == NULL selects a 64-bit vector address; otherwise VADDR is a 32-bit offset. '
        'return inst->saddr == OPR_SREG_NULL ? 64 : 32; }'],
    'generated/cdna5/vbuffer.cpp': [
        'uint32_t vbuffer_vaddr_bits(const VbufferMachineInst *inst) { if (inst->idxen && inst->offen) '
        '{ return 64; } if (inst->idxen || inst->offen) { return 32; } return 0; }'],
    'generated/cdna5/smem.cpp': [
        'Operand make_smem_offset(const Smem::OpEncoding *enc) { if (enc->soffset != OPR_SMEM_OFFSET_NULL) '
        '{ return Operand(32, OperandType::OPR_SMEM_OFFSET, static_cast<int>(enc->soffset)); } '
        'return Operand(32, OperandType::OPR_SIMM32, static_cast<int>(enc->ioffset)); }'],
    'generated/cdna5/encodings.h': [
        'enum class LiteralSupport : uint8_t { None = 0, Literal32 = 1, Literal64 = 2, Both = 3, };',
        '[[nodiscard]] constexpr bool supports_literal(LiteralSupport support, LiteralSupport required) { '
        'return (static_cast<uint8_t>(support) & static_cast<uint8_t>(required)) != 0; }'],
    'generated/cdna5/vop3p.cpp': [
        'uint32_t cdna5_matrix_fmt_element_bits(uint32_t fmt) { switch (fmt) { case 2: case 3: return 6; '
        'case 4: return 4; default: return 8; } } int cdna5_matrix_fmt_operand_size_bits(uint32_t fmt, '
        'uint32_t dim, uint32_t k) { return static_cast<int>((dim * k * cdna5_matrix_fmt_element_bits(fmt)) / 32); }'],
}

# VOP3P per-class `build_modifiers` bodies (normalised), by kind: 1 WMMA F8F6F4 formats, 2 SWMMAC
# index key and reuse, 3 F64 WMMA reuse and negation, 4 the WMMA-scale pair (hand-ported).
MODS_KINDS = {
    'out += " matrix_a_fmt:"; out += cdna5_matrix_fmt_name(inst_.opsel); out += " matrix_b_fmt:"; '
    'out += cdna5_matrix_fmt_name((inst_.opsel_hi_2 << 2) | inst_.opsel_hi);': 1,
    'if (inst_.opsel & 0x1) { out += " index_key:1"; } if (inst_.opsel & 0x4) { out += " matrix_a_reuse"; } '
    'if (inst_.opsel_hi_2) { out += " matrix_b_reuse"; }': 2,
    'if (inst_.opsel & 0x4) { out += " matrix_a_reuse"; } if (inst_.opsel_hi_2) { out += " matrix_b_reuse"; } '
    'amdgpu::vop::append_vop3p_disassembly(out, 0, 0, inst_.neg, inst_.neg_hi, 0, 3, false);': 3,
}
DST_OVERRIDE = ('if (operand_index == 0) { out += vdst.name(); return; } '
                'Instruction::append_dst_operand(out, operand_index);')

# The sources of the hand-ported decoders (RjIsa/Decode/Cdna5/{Vopd,Wmma}.lean), pinned by the
# sha256[:16] of their whitespace-normalised text: (file, first line, last line) regions; a
# change fails the run and needs a review of the Lean port.
HANDPORT = {
    'vopd': ('generated/cdna5/vopd.cpp', r'^namespace \{', r'^\} // namespace cdna5'),
    'vopd.h': ('generated/cdna5/vopd.h', r'^class Vopd', r'^\};'),
    'wmma.helpers': ('generated/cdna5/vop3p.cpp', r'^const char \*cdna5_matrix_fmt_name', r'^\} // namespace$'),
    'wmma.class': ('generated/cdna5/vop3p.cpp', r'^VWmmaScaleF32Vop3px2::VWmmaScaleF32Vop3px2',
                   r'^\} // namespace cdna5'),
    'wmma.decoder': ('generated/cdna5/decoder.cpp', r'^bool isVop3pOp', r'^\} // namespace$'),
    'decoder.special': ('generated/cdna5/decoder.cpp', r'^DecodeResult DecoderImpl::decodeVopd',
                        r'^DecodeResult DecoderImpl::subDecodeVopc'),
    'wmma.factory': ('generated/cdna5/decoder.cpp', r'^DecodeResult DecoderImpl::decodeVWmmaScaleF32Vop3px2',
                     r'^DecodeResult DecoderImpl::subDecodeVimage'),
}
HANDPORT_SHA = {
    'vopd': '2cb82cb0c8a18d64', 'vopd.h': 'e8d095bbc0e50879', 'wmma.helpers': '90ffe5def953b157',
    'wmma.class': '7974f1fcca8aa8b2', 'wmma.decoder': '6e051665ff03f89a',
    'decoder.special': 'f34abb9c71234db1', 'wmma.factory': 'a53e9d510fba63e3',
}


def handport_regions(rj):
    """The pinned hand-port source regions (text), by key."""
    base = os.path.join(rj, 'lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu')
    out = {}
    for key, (rel, first, last) in HANDPORT.items():
        text = read(os.path.join(base, rel))
        a = re.search(first, text, re.M)
        if not a:
            raise SystemExit(f'emit5: hand-port region {key}: start not found')
        b = re.compile(last, re.M).search(text, a.end())
        if not b:
            raise SystemExit(f'emit5: hand-port region {key}: end not found')
        out[key] = text[a.start():b.start()]
    return out


def check_handports(rj):
    regions = handport_regions(rj)
    bad = []
    for key, text in regions.items():
        h = hashlib.sha256(norm(text).encode()).hexdigest()[:16]
        if h != HANDPORT_SHA[key]:
            bad.append(f'{key}={h}')
    if bad:
        raise SystemExit('emit5: hand-ported sources changed: ' + ' '.join(bad))
    return regions


def read(path):
    with open(path) as f:
        return f.read()


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


# ------------------------------------------------------------------------------------ inputs
def load_ir(rj):
    sys.path.insert(0, os.path.join(rj, 'lib', 'python'))
    from amdisa import Parser
    from amdisa.isa_profile import Cdna5Profile
    from amdisa.isa_variants import load_isa_variants
    isa = os.path.join(rj, '..', '..', 'shared', 'machine-readable-isa', 'isa')
    xml = [os.path.join(isa, 'amdgpu_isa_cdna5.xml'), os.path.join(isa, 'amdgpu_isa_cdna5_gfx1251_delta.xml')]
    variants = os.path.join(isa, 'amdgpu_isa_cdna5_variants.json')
    spec = Parser(xml[0], Cdna5Profile(), xml[1:]).parse()
    load_isa_variants(spec, variants)
    return spec, xml + [variants]


def parse_structs(rj):
    """Bitfield layouts (GCC packing of uint32_t/uint64_t bitfields: a field that would straddle
    its type's unit starts the next unit) and the `using X = amdgpu::Y;` aliases."""
    structs = {}
    texts = [read(os.path.join(rj, SHARED_REL, 'machine_insts_scalar.h')),
             read(os.path.join(rj, GEN_REL, 'machine_insts.h'))]
    for text in texts:
        for m in re.finditer(r'struct (\w+MachineInst) \{(.*?)\};', text, re.S):
            fields, bit, order = {}, 0, []
            for ty, name, width in re.findall(r'uint(32|64)_t (\w+) : (\d+);', m.group(2)):
                width, unit = int(width), int(ty)
                if bit % unit + width > unit:
                    bit = (bit // unit + 1) * unit
                fields[name] = (bit, width)
                order.append(name)
                bit += width
            fields['__order__'] = order
            fields['__bits__'] = (bit + 31) // 32 * 32
            structs[m.group(1)] = fields
    for a, b in re.findall(r'using (\w+MachineInst) = amdgpu::(\w+MachineInst);', texts[1]):
        structs[a] = structs[b]
    return structs


def parse_consts(rj):
    consts = {}
    text = read(os.path.join(rj, GEN_REL, 'operand_types.h'))
    for m in re.finditer(r'enum (OpSel\w+) \{(.*?)\};', text, re.S):
        for name, val in re.findall(r'(\w+) = (-?\w+),', m.group(2)):
            consts[f'{m.group(1)}::{name}'] = int(val, 0)
            consts[name] = int(val, 0)
    enc = read(os.path.join(rj, SHARED_REL, 'instruction_encoding.h'))
    for name, val in re.findall(r'constexpr uint32_t (SRC_\w+) = (\d+);', enc):
        consts[f'amdgpu::{name}'] = int(val)
    m = re.search(r'enum DppCtrl : uint32_t \{(.*?)\};', enc, re.S)
    for name, val in re.findall(r'(\w+) = (0x[0-9A-Fa-f]+|\d+),', m.group(1)):
        consts[f'amdgpu::dpp::{name}'] = int(val, 0)
    types = re.search(r'enum class OperandType \{(.*?)\};', text, re.S).group(1)
    return consts, re.findall(r'(\w+),', types)


def operand_ctor_bodies(text):
    """The switch bodies of the four field-validating Operand constructors (generated
    operand.cpp), keyed by their parameter lists."""
    out = {}
    for m in re.finditer(r'^Operand::Operand\((.*?)\)\s*:.*?\{\n(.*?)\n\}\n', text, re.M | re.S):
        if 'switch (opr_type)' in m.group(2):
            out[norm(m.group(1))] = m.group(2)
    return out


PACKED_CTOR = 'int size_bits, OperandType opr_type, int encoding_value, bool packed_16bit_source, bool packed_16bit_dst'


def parse_operand_ctor(rj, consts):
    """Per operand type: selector validation (intervals, error), VGPR reference ranges
    (lo, hi, base) and the packed 16-bit rule (0 none, 1 packed source, 2 packed source or
    destination: the reference index masked to 7 bits and the byte mask 0x3/0xC by bit 7).
    The unpacked constructors must be the packed one with both flags false."""
    text = read(os.path.join(rj, GEN_REL, 'operand.cpp'))
    bodies = operand_ctor_bodies(text)
    main = bodies.get(PACKED_CTOR)
    if main is None:
        raise SystemExit('emit5: packed Operand constructor not found')
    canon = norm(main)
    for params, body in bodies.items():
        if params == PACKED_CTOR:
            continue
        b = re.sub(r'constexpr OperandType opr_type = OperandType::\w+;', '', body)
        b = re.sub(r'constexpr bool packed_16bit_(source|dst) = false;', '', b)
        if norm(b) != canon:
            raise SystemExit(f'emit5: Operand({params}) differs from the packed constructor')
    ctor = norm(main)
    valid, refs, packed = {}, {}, {}
    for m in re.finditer(r'case OperandType::(\w+):(.*?)break;', ctor):
        t, body = m.group(1), m.group(2)
        v = re.search(r'if \(!\((.*?)\)\) \{ defer_encoding_error\(EncodingError::(\w+)\); \}', body)
        if v:
            iv = [(int(a), int(b)) for a, b in re.findall(r'encoding_value >= (\d+) && encoding_value <= (\d+)', v.group(1))]
            valid[t] = (iv, v.group(2))
        plain = re.findall(r'if \(encoding_value >= (\w+::\w+) && encoding_value <= (\w+::\w+)\) \{ '
                           r'initialize_vgpr_reference\( ?encoding_value - (\w+::\w+) \+ (\d+)\); \}', body)
        pk = re.findall(r'if \(encoding_value >= (\w+::\w+) && encoding_value <= (\w+::\w+)\) \{ '
                        r'initialize_vgpr_reference\( ?\(encoding_value - (\w+::\w+) \+ (\d+)\) & '
                        r'\(\(size_bits == 16 && \(([\w |]+)\)\) \? 127 : 255\)\); '
                        r'if \(size_bits == 16 && \(\5\)\) \{ set_register_byte_mask\(\(encoding_value & 128\) \? 0xc : 0x3\); \} \}',
                        body)
        if len(plain) + len(pk) != body.count('initialize_vgpr_reference'):
            raise SystemExit(f'emit5: {t}: unrecognised initialize_vgpr_reference')
        rs = []
        for lo, hi, sub, base, *flags in plain + pk:
            if sub != lo:
                raise SystemExit(f'emit5: {t}: VGPR reference offset {sub} is not {lo}')
            rs.append((consts[lo], consts[hi], int(base)))
        if pk:
            flags = {f[4] for f in pk}
            if len(flags) != 1:
                raise SystemExit(f'emit5: {t}: mixed packed rules')
            f = flags.pop()
            packed[t] = {'packed_16bit_source': 1, 'packed_16bit_source || packed_16bit_dst': 2}[f]
        if rs:
            refs[t] = rs
    if 'is_vgpr_ = is_vgpr_operand_type(opr_type);' not in ctor:
        raise SystemExit('emit5: Operand constructor does not set is_vgpr_ from is_vgpr_operand_type')
    types_h = read(os.path.join(rj, GEN_REL, 'operand_types.h'))
    m = re.search(r'constexpr bool is_vgpr_operand_type\(OperandType t\) \{\s*switch \(t\) \{(.*?)return true;\s*default:\s*return false;', types_h, re.S)
    if not m:
        raise SystemExit('emit5: is_vgpr_operand_type not found')
    return valid, refs, packed, set(re.findall(r'case OperandType::(\w+):', m.group(1)))


def parse_names(rj, consts):
    """`Operand::name()` per operand type (generated operand.cpp): the ordered name patterns, and
    the types printed in hexadecimal (`OPR_SIMM32`); every other value prints in decimal."""
    text = read(os.path.join(rj, GEN_REL, 'operand.cpp'))
    m = re.search(r'^std::string Operand::name\(\) const \{\n(.*?)\n\}\n', text, re.M | re.S)
    body = norm(m.group(1)).replace('( ', '(').replace(' )', ')')
    pre = ('if (has_literal64_) { return std::format("0x{:x}", literal64_value_); } '
           'if (has_literal16_display_) { return std::format("0x{:x}", literal16_display_value_); } '
           'if (auto packed = packed_16bit_vgpr_source(packed_16bit_source_, size_bits_, opr_type_, encoding_value_)) '
           '{ return std::format("v{}.{}", packed->reg, packed->shift ? "h" : "l"); } '
           'if (auto packed = packed_16bit_vgpr_dst(packed_16bit_dst_, size_bits_, opr_type_, encoding_value_)) '
           '{ return std::format("v{}.{}", packed->reg, packed->shift ? "h" : "l"); } switch (opr_type_) {')
    if not body.startswith(pre):
        raise SystemExit('emit5: Operand::name() prologue changed')
    if not body.endswith('} return std::to_string(encoding_value_);'):
        raise SystemExit('emit5: Operand::name() epilogue changed')

    def val(x):
        x = x.rstrip('u')
        return int(x) if x.isdigit() else consts[x]
    pats, hexes = {}, set()
    for c in re.finditer(r'case OperandType::(\w+): (\{ (.*?) break; \}|return (.*?);)', body):
        t = c.group(1)
        if c.group(4) is not None:
            if c.group(4) == 'std::to_string(encoding_value_)':
                continue
            if c.group(4) == 'std::format("0x{:x}", static_cast<uint32_t>(encoding_value_))':
                hexes.add(t)
                continue
            raise SystemExit(f'emit5: name() of {t}: {c.group(4)}')
        rest, out = c.group(3), []
        stmt = re.compile(
            r'if \(encoding_value_ == (\S+?)\) \{ return "(.*?)"; \}'
            r'|if \(encoding_value_ >= (\S+) && encoding_value_ <= (\S+)\) \{ return (?:'
            r'reg_name\("(\w+)", encoding_value_ - (\S+), size_bits_\)'
            r'|std::to_string\(encoding_value_ - (\S+)\)'
            r'|std::to_string\(-\(encoding_value_ - (\S+) \+ 1\)\)); \}')
        pos = 0
        while pos < len(rest):
            s = stmt.match(rest, pos)
            if not s:
                raise SystemExit(f'emit5: name() of {t}: {rest[pos:pos + 80]}')
            if s.group(1):
                out.append(('named', val(s.group(1)), s.group(2)))
            else:
                lo, hi = val(s.group(3)), val(s.group(4))
                sub = s.group(6) or s.group(7) or s.group(8)
                if val(sub) != lo:
                    raise SystemExit(f'emit5: name() of {t}: offset {sub}')
                kind = 'reg' if s.group(5) else ('pos' if s.group(7) else 'neg')
                out.append((kind, lo, hi, s.group(5) or ''))
            pos = s.end()
            while pos < len(rest) and rest[pos] == ' ':
                pos += 1
        pats[t] = out
    return pats, hexes


def check_regref(rj, consts, vgpr_refs):
    """`Operand::to_register_ref()` (generated operand.cpp): no register for a zero-sized or
    fieldless operand, a VGPR for a packed 16-bit half, and per type the VGPR class exactly on the
    `initialize_vgpr_reference` ranges. The Lean side (`Opnd.regVgpr`) relies on this."""
    text = read(os.path.join(rj, GEN_REL, 'operand.cpp'))
    m = re.search(r'^std::optional<RegisterRef> Operand::to_register_ref\(\) const \{\n(.*?)\n\}\n', text, re.M | re.S)
    body = re.sub(r'//[^\n]*', '', m.group(1))
    body = norm(body).replace('( ', '(').replace(' )', ')')
    pre = ('if (size_bits_ == 0) { return std::nullopt; } if (fieldless_) { return std::nullopt; } '
           'const auto reg_width = static_cast<uint8_t>(size_bits_ > 32 ? size_bits_ / 32 : 1); '
           'if (auto packed = packed_16bit_vgpr_source(packed_16bit_source_, size_bits_, opr_type_, encoding_value_)) '
           '{ return RegisterRef{RegClass::VGPR, static_cast<uint16_t>(packed->reg), reg_width}; } '
           'if (auto packed = packed_16bit_vgpr_dst(packed_16bit_dst_, size_bits_, opr_type_, encoding_value_)) '
           '{ return RegisterRef{RegClass::VGPR, static_cast<uint16_t>(packed->reg), reg_width}; } switch (opr_type_) {')
    if not body.startswith(pre):
        raise SystemExit('emit5: Operand::to_register_ref() prologue changed')
    got = {}
    for c in re.finditer(r'case OperandType::(\w+): \{(.*?)break; \}', body):
        for lo, hi in re.findall(r'if \(encoding_value_ >= (\S+) && encoding_value_ <= (\S+)\) \{ return RegisterRef\{ ?RegClass::VGPR,', c.group(2)):
            got.setdefault(c.group(1), []).append((consts[lo], consts[hi]))
    want = {t: [(lo, hi) for lo, hi, _ in rs] for t, rs in vgpr_refs.items()}
    if got != want:
        raise SystemExit(f'emit5: to_register_ref VGPR ranges {got} differ from the VGPR references {want}')


def check_helpers(rj):
    base = os.path.join(rj, 'lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu')
    for rel, snippets in HELPERS.items():
        text = norm(read(os.path.join(base, rel)))
        for s in snippets:
            if norm(s) not in text:
                raise SystemExit(f'emit5: helper changed in {rel}: {s[:60]}')


# ------------------------------------------------------------------------------------ self-checks
def check_setters(cls, ctor, slots):
    """Every `slot.method(...)` statement of the constructor is one lowered action."""
    text = ctor['text']
    want = []
    for m in re.finditer(r'\b(\w+)\.((?:set|apply)_\w+)\(', text):
        if m.group(1) not in slots:
            raise SystemExit(f'emit5: {cls}: {m.group(1)}.{m.group(2)} on a non-operand')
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
        elif a[0] in ('bmask', 'bmaskT16'):
            got.append((a[1], 'set_register_byte_mask', ''))
        elif a[0] == 'preserve':
            got.append((a[1], 'set_preserve_unwritten_bytes', ''))
        elif a[0] == 'wavemask':
            got.append((a[1], 'set_wave_mask', ''))
    if sorted(want) != sorted(got):
        raise SystemExit(f'emit5: {cls}: operand setters differ from the C++: {sorted(set(want) ^ set(got))}')
    fieldless = {a[1] for _g, a in ctor['acts'] if a[0] == 'fieldless'}
    for _g, a in ctor['acts']:
        if a[0] in ('role', 'lanefmt', 'bmask', 'bmaskT16', 'preserve', 'wavemask') and a[1] in fieldless:
            raise SystemExit(f'emit5: {cls}: {a[0]} on the fieldless operand {a[1]}')
        if a[0] == 'bmask':
            for v in (a[2], a[3]):
                if not all(0 <= x <= 0xF for x in E4.mask_values(v)):
                    raise SystemExit(f'emit5: {cls}: byte mask {v} outside 0..15')
    return len(want)


def check_mods(x, where):
    """`%` reaches the Lean side as `Int.emod`; that equals the C++ value (an unsigned operand
    after `- 108u`, say) only for a positive power-of-two divisor."""
    if isinstance(x, tuple):
        if len(x) == 4 and x[0] == 'bin' and x[1] == '%':
            d = x[3]
            if d[0] != 'c' or d[1] <= 0 or d[1] & (d[1] - 1):
                raise SystemExit(f'emit5: {where}: % by {d}')
        for y in x:
            check_mods(y, where)
    elif isinstance(x, list):
        for y in x:
            check_mods(y, where)


def check_forms(path, rows):
    with open(path) as f:
        forms = [json.loads(line) for line in f if line.strip()]
    if sorted(r['id'] for r in forms) != list(range(len(rows))):
        raise SystemExit(f'emit5: {path} has {len(forms)} classes, emitted {len(rows)}')
    for r in forms:
        row = rows[r['id']]
        if r['class'] != row['name'] or (r['required_feature_mask'] or 0) != row['feat']:
            raise SystemExit(f"emit5: class {r['id']}: inventory {r['class']} feature {r['required_feature_mask']}, "
                             f"emitted {row['name']} {row['feat']}")


# ------------------------------------------------------------------------------------ Lean printing
def lean_e(e):
    return E4.lean_e(E4.simplify(e))


def lean_te(ty):
    if ty[0] == 't':
        return f'(.t .{ty[1]})'
    return f'(.ite {lean_e(ty[1])} .{ty[2]} .{ty[3]})'


def lean_b(v):
    return 'true' if v else 'false'


def lean_oc(oc):
    k = oc[0]
    if k == 'mk5':
        return f'(.mk {lean_e(oc[1])} {lean_te(oc[2])} {lean_e(oc[3])} {lean_b(oc[4])} {lean_b(oc[5])})'
    if k == 'lit32':
        w = ['zext', 'sext', 'rep32', 'f64hi'][oc[3]]
        return f'(.lit32 {oc[1]} {lean_e(oc[2])} .{w})'
    if k == 'lit64':
        return f'(.lit64 {lean_e(oc[1])} {lean_te(oc[2])} {lean_e(oc[3])} {lean_b(oc[4])})'
    if k == 'lit16':
        return f'(.lit16 {lean_e(oc[1])} {lean_te(oc[2])} {lean_e(oc[3])} {lean_e(oc[4])} {lean_b(oc[5])})'
    raise ValueError(oc)


def lean_act(a, slot):
    k = a[0]
    if k in ('init', 'set'):
        return f'(.{k} {slot[a[1]]} {lean_oc(a[2])})'
    if k in ('dst', 'src'):
        return f'(.{k} {a[1]} {slot[a[2]]})'
    if k in ('nsrc', 'ndst'):
        return f'(.{k} {a[1]})'
    if k in ('pushSrc', 'pushDst', 'rmSrc', 'fieldless'):
        return f'(.{k} {slot[a[1]]})'
    if k == 'wavemask':
        return f'(.waveMask {slot[a[1]]})'
    if k == 'feat':
        return f'(.feat {a[1]})'
    if k == 'omitRep':
        return '.omitRep'
    if k == 'bmaskT16':
        sel = 'none' if a[2] is None else f'(some {lean_e(a[2])})'
        return f'(.bmaskT16 {slot[a[1]]} {sel} {a[3]} {a[4]})'
    if k == 'meta':
        return f'(.mset .{a[1]} {lean_e(a[2])})'
    if k == 'metaSlot':
        return f'(.metaSlot .{a[1]} {slot[a[2]]})'
    if k == 'role':
        return f'(.role {slot[a[1]]} .{a[2].lower()})'
    if k == 'lanefmt':
        return f'(.laneFmt {slot[a[1]]} .{a[2].lower()})'
    if k == 'bmask':
        if a[2] == a[3]:
            return f'(.bmask {slot[a[1]]} {lean_e(a[2])} none)'
        return f'(.bmask {slot[a[1]]} {lean_e(a[3])} (some {lean_e(a[2])}))'
    if k == 'preserve':
        return f'(.preserve {slot[a[1]]})'
    raise ValueError(a)


def guard_e(g):
    return '(.c 1)' if g == TRUE else lean_e(g)


HEADER = '''-- SPDX-License-Identifier: MIT
-- GENERATED by tools/amdisa_lean/emit_cdna5.py from the amdisa IR and rocjitsu's generated cdna5
-- sources at the pin ({pin}). Do not edit; regenerate with
--   python3 -I tools/amdisa_lean/emit_cdna5.py "$RJ" RjIsa/Decode/Gen inventory/isa/cdna5/forms.jsonl
-- Inputs: {inputs}
'''
OPEN = 'namespace RjIsa.Decode.Cdna5.Gen\nopen RjIsa.Decode RjIsa.Decode.Cdna5\n\nset_option maxRecDepth 100000\n\n'


def main(argv):
    rj, outdir = argv[1], argv[2]
    spec, xml = load_ir(rj)
    structs = parse_structs(rj)
    consts, opr_types = parse_consts(rj)
    valid, vgpr_refs, packed, vgpr_types = parse_operand_ctor(rj, consts)
    names, hexes = parse_names(rj, consts)
    check_helpers(rj)
    check_regref(rj, consts, vgpr_refs)
    regions = check_handports(rj)
    gen = os.path.join(rj, GEN_REL)
    texts = {f: read(os.path.join(gen, f + '.cpp')) for f in FAMILY_FILES}
    alltext = '\n'.join(texts[f] for f in FAMILY_FILES)
    enc_cpp = read(os.path.join(gen, 'encodings.cpp'))
    enc_h = read(os.path.join(gen, 'encodings.h'))
    dispatch = read(os.path.join(gen, 'execution_backend_exec.cpp'))
    classes = re.findall(r'&execute_with_backend<(\w+)>', dispatch)
    cls_id = {c: i for i, c in enumerate(classes)}
    if len(classes) != len(cls_id) or classes[0] != VOPD:
        raise SystemExit('emit5: dispatch table')
    if sorted(opr_types) != sorted(spec.operand_types):
        raise SystemExit('emit5: operand types differ between IR and operand_types.h')

    # IR layouts against the C++ structs.
    layouts = []
    for enc in spec.inst_encodings:
        sname = E4.struct_name(enc.enc_name)
        fields = [(f.name, f.bit_offset, f.bit_cnt) for f in enc.ucode_fields]
        st = structs.get(sname)
        if st is not None:
            got = [(n, st[n][0], st[n][1]) for n in st['__order__']]
            if got != fields:
                # The 64-bit literal of the *InstLiteral64 structs sits at bit 64 in the C++
                # layout (uint64_t unit alignment); the IR places it right after word 0.
                if not (sname.endswith('Literal64MachineInst') and
                        [g for g in got if g[0] != 'literal64'] == [f for f in fields if f[0] != 'literal64']):
                    raise SystemExit(f'emit5: layout of {enc.enc_name} differs from {sname}: {got} vs {fields}')
        layouts.append((enc.enc_name, enc.bit_cnt, fields))
    ir_insts = {}
    for enc in spec.inst_encodings:
        for inst in enc.insts:
            ir_insts.setdefault(inst.fmt_name, inst)

    low = Lowering(structs, consts, FAM_STRUCT)
    fams = low.parse_encodings5(enc_cpp, enc_h)
    for fam, info in fams.items():
        bits = structs[info['struct']]['__bits__']
        for key, e in list(info['fns'].items()) + [('size', info['size'])]:
            if E4.max_bit(e) > bits:
                raise SystemExit(f'emit5: {fam}.{key} reads beyond its encoding struct')

    # Per-class lowering.
    vop3p_text = texts['vop3p']
    cls_rows, progs, prog_ids, checks, check_ids = [], [], {}, [], {}
    dst_names = []
    nsetters = 0
    errors = {}
    for c in classes:
        if c == VOPD:
            cls_rows.append(dict(name=c, ir='VOPD', fam='vopd', mn='(.s "")', off=0, nslots=0, prog=0, chk=0,
                                 hasfactory=False, sizeov='none', feat=0, special=1, mods=0))
            continue
        m = re.search(rf'^{c}::{c}\(const MachineInst \*inst\)\s*:\s*(\w+)\(', alltext, re.M)
        if not m:
            raise SystemExit(f'emit5: no constructor for {c}')
        fam = m.group(1)
        if c == WMMA_SCALE:
            cls_rows.append(dict(name=c, ir='V_WMMA_SCALE_F32_16X16X128_F8F6F4', fam='vop3p', mn='(.s "")', off=2,
                                 nslots=6, prog=0, chk=0, hasfactory=False, sizeov='some 16', feat=0, special=2,
                                 mods=4))
            continue
        try:
            ctor = low.parse_ctor(alltext, c, fam)
            chk = low.parse_factory(alltext, c, fam, ctor['inst_off']) or []
        except ParseError as e:
            errors.setdefault(re.sub(r'\d+', 'N', str(e))[:90], []).append(c)
            continue
        nsetters += check_setters(c, ctor, set(ctor['slots']))
        check_mods(ctor['acts'], c)
        check_mods(chk, c)
        if ctor['inst_off'] != 0 or any(a[0] == 'size' for _g, a in ctor['acts']):
            raise SystemExit(f'emit5: {c}: offset encoding struct or size override')
        # Feature requirements stay in the program (some are guarded, e.g. by the DPP form); the
        # unconditional ones are the inventory's per-class mask.
        feat = 0
        for g, a in ctor['acts']:
            if a[0] == 'feat' and g == TRUE:
                feat |= a[1]
        slot = {n: k for k, n in enumerate(ctor['slots'])}
        acts = [f'⟨{guard_e(g)}, {lean_act(a, slot)}⟩' for g, a in ctor['acts']]
        key = '#[' + ', '.join(acts) + ']'
        if key not in prog_ids:
            prog_ids[key] = len(progs)
            progs.append(key)
        cks = []
        for ck in chk:
            if ck[0] == 'validate':
                if ck[2] != ctor['mn'] or ck[1] != fam:
                    raise SystemExit(f'emit5: {c}: factory validates {ck[1]} {ck[2]}')
                # Encoding classes without their own validate_encoding inherit the accepting
                # IsaInstruction one (instruction.h:807).
                shape = fams[fam]['validate'] or dict(nsrc=0)
                extra = ck[3]
                lit = extra[0] if len(extra) > 0 else 3
                nsrc = extra[1] if len(extra) > 1 else shape['nsrc']
                if len(extra) > 2:
                    raise SystemExit(f'emit5: {c}: validate_encoding policy argument')
                cks.append(f'(.validate {lit} {nsrc})')
            elif ck[0] == 'fail':
                cks.append(f'(.fail {guard_e(ck[1])} {E4.lean_str(ck[2])})')
        ckey = '[' + ', '.join(cks) + ']'
        if ckey not in check_ids:
            check_ids[ckey] = len(checks)
            checks.append(ckey)
        # Per-class disassembly overrides (vop3p.cpp).
        mods = 0
        bm = re.search(rf'^void {c}::build_modifiers\(std::string &out\) const \{{(.*?)\n\}}', vop3p_text, re.M | re.S)
        if bm:
            mods = MODS_KINDS.get(norm(bm.group(1)))
            if mods is None:
                raise SystemExit(f'emit5: {c}: unrecognised build_modifiers override')
        dm = re.search(rf'^void {c}::append_dst_operand\(std::string &out,\s*uint8_t operand_index\) const \{{(.*?)\n\}}',
                       vop3p_text, re.M | re.S)
        if dm and norm(dm.group(1)) != DST_OVERRIDE:
            raise SystemExit(f'emit5: {c}: unrecognised append_dst_operand override')
        if dm:
            dst_names.append((cls_id[c], ctor['slots'].index('vdst')))
        inst = ir_insts.get(c)
        cls_rows.append(dict(name=c, ir=inst.name if inst else Lowering.mnemonic_text(ctor['mn']).upper(),
                             fam=FAM_LEAN[fam], mn=E4.lean_mn(ctor['mn']), off=0, nslots=len(ctor['slots']),
                             prog=prog_ids[key], chk=check_ids[ckey], hasfactory=bool(chk), sizeov='none',
                             feat=feat, special=0, mods=mods))
    if errors:
        for k, v in sorted(errors.items(), key=lambda kv: -len(kv[1])):
            print(f'{len(v):5d} {k} | {v[0]}')
        raise SystemExit(f'emit5: {sum(len(v) for v in errors.values())} classes failed to lower')

    # The hand-ported WMMA-scale constructor's setters (the four VGPR-MSB roles) are in Wmma.lean.
    wmma_setters = re.findall(r'\b(\w+)\.(' + '|'.join(SETTERS) + r')\(([^)]*)\)', regions['wmma.class'])
    if wmma_setters != [('vdst', 'set_vgpr_msb_role', 'amdgpu::VgprMsbRole::Dst'),
                        ('src0', 'set_vgpr_msb_role', 'amdgpu::VgprMsbRole::Src0'),
                        ('src1', 'set_vgpr_msb_role', 'amdgpu::VgprMsbRole::Src1'),
                        ('src2', 'set_vgpr_msb_role', 'amdgpu::VgprMsbRole::Src2')]:
        raise SystemExit(f'emit5: {WMMA_SCALE} setters {wmma_setters}')
    nsetters += len(wmma_setters)
    total = len(re.findall(r'\.(?:' + '|'.join(SETTERS) + r')\(', alltext))
    if total != nsetters:
        raise SystemExit(f'emit5: {total} operand setter calls in the sources, {nsetters} lowered')
    if re.search(r'\.set_(?!(?:' + '|'.join(s[4:] for s in SETTERS if s.startswith('set_')) + r')\()\w+\(',
                 alltext):
        raise SystemExit('emit5: an operand setter outside the modelled set')
    if len(argv) > 3:
        check_forms(argv[3], cls_rows)

    # Every class-level disassembly override in the family sources is one the Lean printer
    # models: the VOP3P build_modifiers kinds and the vdst-name append_dst_operand override
    # (vop3p.cpp). The encoding classes' own overrides are encodings.h/.cpp (FamInfo), VOPD's
    # disassemble is hand-ported.
    ovr = re.findall(r'^(?:void|bool|std::string) (\w+)::(append_dst_operand|append_src_operand|should_print_dst_operand|'
                     r'should_print_src_operand|append_mnemonic|disassemble|build_modifiers)\(', alltext, re.M)
    for f in os.listdir(gen):
        if f.endswith('.h') and f not in ('encodings.h', 'vopd.h'):
            if re.search(r'\b(?:append_dst_operand|append_src_operand|should_print_dst_operand|'
                         r'should_print_src_operand|append_mnemonic|disassemble|build_modifiers)\([^;{]*\)'
                         r'[^;{]*\{', read(os.path.join(gen, f))):
                raise SystemExit(f'emit5: an inline disassembly override in {f}')
    nmods = sum(1 for r in cls_rows if r['mods'] != 0)
    got = sorted(fn for _, fn in ovr)
    want = sorted(['build_modifiers'] * nmods + ['append_dst_operand'] * len(dst_names))
    if got != want:
        raise SystemExit(f'emit5: class disassembly overrides {ovr} not all modelled')

    # The constants the Lean side spells out (Cdna5/Eval.lean, Cdna5/Core.lean).
    for k, v in (('amdgpu::SRC_DPP', 250), ('amdgpu::SRC_DPP8_FI_0', 233), ('amdgpu::SRC_DPP8_FI_1', 234),
                 ('OPR_SMEM_OFFSET_NULL', 124)):
        if consts.get(k) != v:
            raise SystemExit(f'emit5: {k} is {consts.get(k)}, the Lean decoder assumes {v}')

    # Decode tables (IR) with the hand-ported VOPD and WMMA-scale entries.
    want = {'primary': {}}
    sub_names, sub_rows, primary = {}, [], []

    def entry(func):
        if func == 'decodeInvalid':
            return '.inv', ('DecoderImpl', 'decodeInvalid')
        if func == 'decodeVopd':
            return '.vopd', ('DecoderImpl', 'decodeVopd')
        if func == 'decode' + WMMA_SCALE:
            return '.wmma', ('DecoderImpl', func)
        return f'(.cls {cls_id[func[len("decode"):]]})', ('detail', func)

    for k, dte in enumerate(spec.primary_decode_table):
        if dte is None and k in VOPD_SLOTS:
            primary.append('.vopd')
            want['primary'][k] = ('DecoderImpl', 'decodeVopd')
        elif dte is None:
            primary.append('.inv')
            want['primary'][k] = ('DecoderImpl', 'decodeInvalid')
        elif dte.is_primary:
            lean, fn = entry(dte.decode_func)
            primary.append(lean)
            want['primary'][k] = fn
        else:
            name = dte.sub_decode_table
            if name not in sub_names:
                st = structs[E4.struct_name(dte.enc.enc_name)]
                off, width = st['op']
                if off + width > 32:
                    raise SystemExit(f'emit5: {name} opcode field outside word 0')
                funcs = dte.sub_decode_funcs
                if len(funcs) != 1 << width:
                    raise SystemExit(f'emit5: {name} has {len(funcs)} entries for a {width}-bit opcode')
                sub_names[name] = len(sub_rows)
                ents = [entry('decode' + WMMA_SCALE if (dte.enc.enc_name, j) in WMMA_SUB else f)
                        for j, f in enumerate(funcs)]
                want[dte.decode_func] = {j: fn for j, (_, fn) in enumerate(ents)}
                sub_rows.append(f'⟨{off}, {width}, #[{", ".join(e for e, _ in ents)}]⟩')
            primary.append(f'(.sub {sub_names[name]})')
            want['primary'][k] = ('DecoderImpl', dte.decode_func)
    if len(primary) != 512:
        raise SystemExit('emit5: primary table size')
    E4.check_tables(read(os.path.join(gen, 'decode_tables.inc')), want)

    # Operand selectors: name patterns (Operand::name()), validation, VGPR references.
    def li(v):
        return str(v) if v >= 0 else f'({v})'
    sel_rows = []
    for t in opr_types:
        pats = []
        for p in names.get(t, []):
            if p[0] == 'named':
                pats.append(f'(.named {li(p[1])} {E4.lean_str(p[2])})')
            elif p[0] == 'reg':
                pats.append(f'(.reg {li(p[1])} {li(p[2])} {E4.lean_str(p[3])})')
            elif p[0] == 'pos':
                pats.append(f'(.posInt {li(p[1])} {li(p[2])})')
            else:
                pats.append(f'(.negInt {li(p[1])} {li(p[2])})')
        if t in valid:
            iv, err = valid[t]
            vd = f'some (⟨[{", ".join(f"({a}, {b})" for a, b in iv)}], .{E4.ERRORS[err]}⟩)'
        else:
            vd = 'none'
        vref = ', '.join(f'({a}, {b}, {k})' for a, b, k in vgpr_refs.get(t, []))
        sel_rows.append(f'  | .{t} => ⟨[{", ".join(pats)}], {vd}, [{vref}], {packed.get(t, 0)}, '
                        f'{lean_b(t in vgpr_types)}, {lean_b(t in hexes)}⟩')

    # Encoding-class facts.
    fam_rows = []
    for fam, struct in FAM_STRUCT.items():
        st = structs[struct]
        info = fams[fam]
        bytes_ = st['__bits__'] // 8
        if info['size_base'] != ('c', bytes_):
            raise SystemExit(f'emit5: {fam} base size {info["size_base"]} is not sizeof(OpEncoding) {bytes_}')
        for g, e in info['size_incs']:
            if not (e[0] == 'c' and e[1] in (4, 8) or
                    e[0] == 'bin' and e[1] == '*' and e[3] == ('c', 4)):
                raise SystemExit(f'emit5: {fam} size increment {e} is not a whole number of words')
        fn = info['fns']
        get = lambda k: lean_e(fn[k]) if k in fn else '(.c 0)'
        lit64 = [fn[k] for k in ('has_encoded_literal64', 'hasImpliedLiteral64') if k in fn]
        lit32 = [fn[k] for k in ('has_encoded_literal32', 'hasImpliedLiteral') if k in fn]

        def disj(xs):
            if not xs:
                return ('c', 0)
            out = xs[0]
            for x in xs[1:]:
                out = ('bin', '||', out, x)
            return out
        lit_words = ('ite', disj(lit64), ('c', 2), ('ite', disj(lit32), ('c', 1), ('c', 0)))
        mods, has_dm = info['mods']
        if has_dm and info['dpp_mods'] is None:
            dm = 'some ((.c 0), (.c 0))'
        elif has_dm:
            dm = f'some ({lean_e(info["dpp_mods"][0])}, {lean_e(info["dpp_mods"][1])})'
        elif info['dpp_mods'] is not None:
            raise SystemExit(f'emit5: {fam} sets dpp_modifiers_ without declaring it')
        else:
            dm = 'none'
        v = info['validate']
        vrow = (f'vnsrc := {v["nsrc"]}, vsrcs := [{", ".join(E4.lean_str(s) for s in v["srcs"])}], '
                f'vpolicy := {lean_b(v["policy"])}, vdpp := {lean_b(v["dpp"])}') if v else \
            'vnsrc := 0, vsrcs := [], vpolicy := false, vdpp := false'
        mk, ms = info['mnemonic']
        hint = info['hint']
        hrow = f'some ({lean_e(hint[0])}, {lean_e(hint[1])})' if hint else 'none'
        fields = ', '.join(f'({E4.lean_str(n)}, {st[n][0]}, {st[n][1]})' for n in st['__order__'])
        fam_rows.append(
            f'  | .{FAM_LEAN[fam]} =>\n    {{ struct := {E4.lean_str(struct)}, fields := [{fields}],\n'
            f'      bytes := {bytes_}, extra := {lean_e(info["size_extra"])},\n'
            f'      dpp := {get("has_encoded_dpp")}, dpp8 := {get("has_encoded_dpp8")},\n'
            f'      litWords := {lean_e(lit_words)},\n'
            f'      opsel := {get("displays_vop3_op_sel")},\n'
            f'      packed := {lean_e(info["packed"]) if "packed" in info else "(.c 0)"},\n'
            f'      showOpSelHi := {lean_e(info["show_opsel_hi"]) if "show_opsel_hi" in info else "(.c 1)"},\n'
            f'      mods := [{", ".join("." + x for x in mods)}], dppMods := {dm},\n'
            f'      {vrow},\n'
            f'      mnKind := {mk}, mnSuffix := {E4.lean_str(ms)}, hint := {hrow} }}')
    fam_rows.append('  | .vopd =>\n    { struct := "", fields := [], bytes := 8, extra := (.c 0), dpp := (.c 0), '
                    'dpp8 := (.c 0),\n      litWords := (.c 0), opsel := (.c 0), packed := (.c 0), '
                    'showOpSelHi := (.c 1), mods := [],\n      dppMods := none, vnsrc := 0, vsrcs := [], '
                    'vpolicy := false, vdpp := false, mnKind := 0,\n      mnSuffix := "", hint := none }')

    lay_rows = []
    for name, bits, fields in layouts:
        fs = ', '.join(f'({E4.lean_str(n)}, {o}, {w})' for n, o, w in fields)
        lay_rows.append(f'  ⟨{E4.lean_str(name)}, {bits}, [{fs}]⟩')

    # Digest of the inputs for the header.
    base = os.path.join(rj, 'lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu')
    paths = xml + [os.path.join(gen, f + '.cpp') for f in FAMILY_FILES] + [
        os.path.join(gen, n) for n in ('encodings.cpp', 'encodings.h', 'operand.cpp', 'operand_types.h',
                                       'machine_insts.h', 'execution_backend_exec.cpp', 'decode_tables.inc',
                                       'decoder.cpp', 'vopd.cpp', 'vopd.h')] + [
        os.path.join(rj, SHARED_REL, n) for n in ('instruction_encoding.h', 'machine_insts_scalar.h',
                                                  'gfx12_cache_flags.h')]
    digests = [hashlib.sha256(open(p, 'rb').read()).hexdigest()[:16] for p in paths]
    in_digest = hashlib.sha256(' '.join(digests).encode()).hexdigest()[:16]
    head = HEADER.format(pin='e74d2436', inputs=f'sha256[:16] of IR XML + generated sources = {in_digest}')

    files = {}
    files['Cdna5Oprs.lean'] = (
        head + '\nnamespace RjIsa.Decode.Cdna5\n\n/-- cdna5 operand types (generated operand_types.h order). -/\n'
        'inductive OprType where\n' + ''.join(f'  | {t}\n' for t in opr_types) +
        '  deriving DecidableEq, Repr, Inhabited\n\n/-- The C++ enumerator name of an operand type. -/\n'
        'def OprType.cname : OprType → String\n' + ''.join(f'  | .{t} => {E4.lean_str(t)}\n' for t in opr_types) +
        '\nend RjIsa.Decode.Cdna5\n')
    tab = [head, 'import RjIsa.Decode.Cdna5.Types\n\n', OPEN]
    tab.append('/-- Selector name patterns, validation, VGPR references, packed 16-bit rule, VGPR type and\n'
               'hexadecimal printing per operand type (generated operand.cpp/operand_types.h). -/\n')
    tab.append('def selector : OprType → Sel\n' + '\n'.join(sel_rows) + '\n\n')
    tab.append('/-- Encoding-class facts (generated encodings.cpp/.h). -/\n')
    tab.append('def famInfo : Fam → FamInfo\n' + '\n'.join(fam_rows) + '\n\n')
    tab.append('/-- IR encoding layouts (forms), field offsets over the concatenated words. -/\n')
    tab.append('def layouts : Array Layout := #[\n' + ',\n'.join(lay_rows) + ']\n\n')
    tab.append('/-- Primary decode table, indexed by word0 >> 23 (IR primary decode table). -/\n')
    tab.append('def primary : Array DEnt := #[' + ', '.join(primary) + ']\n\n')
    tab.append('/-- Sub decode tables: opcode field offset/width (word 0) and entries. -/\n')
    tab.append('def subTables : Array SubTable := #[\n  ' + ',\n  '.join(sub_rows) + ']\n\n')
    tab.append(f'/-- Class id of the hand-ported 4-word WMMA-scale pair (`{WMMA_SCALE}`). -/\n')
    tab.append(f'def cls_wmma : Nat := {cls_id[WMMA_SCALE]}\n')
    tab.append('\nend RjIsa.Decode.Cdna5.Gen\n')
    files['Cdna5Tables.lean'] = ''.join(tab)

    nchunks = (len(progs) + CHUNK - 1) // CHUNK
    for k in range(nchunks):
        lo, hi = k * CHUNK, min(len(progs), (k + 1) * CHUNK)
        body = [head, 'import RjIsa.Decode.Cdna5.Types\n\n', OPEN]
        for j in range(lo, hi):
            body.append(f'def prog{j} : Array Stmt := {progs[j]}\n')
        body.append(f'\n/-- Constructor programs {lo}..{hi - 1}. -/\n')
        body.append(f'def progs{k} : Array (Array Stmt) := #[' + ', '.join(f'prog{j}' for j in range(lo, hi)) + ']\n')
        body.append('\nend RjIsa.Decode.Cdna5.Gen\n')
        files[f'Cdna5Progs{k}.lean'] = ''.join(body)
    files['Cdna5Checks.lean'] = ''.join([
        head, 'import RjIsa.Decode.Cdna5.Types\n\n', OPEN, '/-- Decode-factory checks, deduplicated. -/\n',
        'def checks : Array (List Chk) := #[\n  ' + ',\n  '.join(checks) + ']\n', '\nend RjIsa.Decode.Cdna5.Gen\n'])
    cls_lines = []
    for r in cls_rows:
        cls_lines.append(f'  ⟨{E4.lean_str(r["name"])}, {E4.lean_str(r["ir"])}, .{r["fam"]}, {r["mn"]}, {r["nslots"]}, '
                         f'{r["prog"]}, {r["chk"]}, {lean_b(r["hasfactory"])}, {r["feat"]}, {r["special"]}, {r["mods"]}⟩')
    files['Cdna5.lean'] = ''.join(
        [head] + [f'import RjIsa.Decode.Gen.Cdna5Progs{k}\n' for k in range(nchunks)] +
        ['import RjIsa.Decode.Gen.Cdna5Checks\nimport RjIsa.Decode.Gen.Cdna5Tables\n\n', OPEN,
         '/-- Constructor programs, indexed by `Cls.prog`. -/\n',
         'def progs : Array (Array Stmt) := ' + ' ++ '.join(f'progs{k}' for k in range(nchunks)) + '\n\n',
         f'/-- The {len(classes)} cdna5 instruction classes in dispatch-table order (class id = index). -/\n',
         'def classes : Array Cls := #[\n' + ',\n'.join(cls_lines) + ']\n\n',
         '/-- Classes whose `append_dst_operand` prints another operand member for destination 0\n'
         '(class id, slot of `vdst`). -/\n',
         'def dstNameSlots : List (Nat × Nat) := [' + ', '.join(f'({k}, {s})' for k, s in dst_names) + ']\n',
         '\nend RjIsa.Decode.Cdna5.Gen\n'])
    os.makedirs(outdir, exist_ok=True)
    for name, text in files.items():
        with open(os.path.join(outdir, name), 'w') as f:
            f.write(text)
    print(f'emit5: {len(classes)} classes, {len(progs)} programs in {nchunks} modules, {len(checks)} check lists, '
          f'{len(sub_rows)} sub tables, {nsetters} setters, inputs {in_digest}')
    return dict(spec=spec, fams=fams, structs=structs, cls_rows=cls_rows)


if __name__ == '__main__':
    main(sys.argv)
