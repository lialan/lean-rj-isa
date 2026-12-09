#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O0 decoder oracle input generator for gfx1250 (rocjitsu cdna5).

Writes one probe input line per case: ``<seed> <cat> <n> <w0> [<w1> [<w2> [<w3>]]]`` (hex words,
``n`` = number of real words given to the length-aware window; the public decode gets the same
words zero-padded to four).  Every case is derived from its seed string alone (sha256 -> RNG), so
a record can be replayed from its seed and words, and reruns are byte-stable.

The instruction knowledge comes from the amdisa IR (read-only import, loaded as
tools/inventory/amdisa_ir.py does for cdna5: the cdna5 XML, the gfx1251 delta and the ISA variant
manifest), not from the Lean emitter: encoding layouts, the primary decode table, the per-instruction
opcodes, operand types, available encodings and ISA feature masks.  The VOPD slot opcode sets come
from the amdisa Cdna5Profile and the VOPD/VOP3PX2 layouts and identifiers from the cdna5 XML (the IR
leaves those encodings out); the scaled-WMMA pair opcodes are the ones rocjitsu's generated decoder
routes (generated/cdna5/decoder.cpp decodeVWmmaScaleF32Vop3px2).  Categories:

  cls       every IR instruction: an operand-type-aware 'nice' witness, an 'alt' witness (scalar /
            inline-constant selectors) and seeded random field fillings
  lit       32-bit literal selector (255) per source, per literal-capable family (and one rejection
            witness per class without a literal form)
  lit64     64-bit literal selector (254) plus two literal words (SOP1/SOP2/SOPC/VOP1/VOP2/VOPC),
            and 254 in VOP3/VOP3P/VOP3_SDST_ENC sources (rejections)
  impl      implied-literal opcodes (SOPK op 19, SOP2 ops 69/70, VOP2 ops 44/45/55/56 one literal
            word, VOP2 ops 35/36 two literal words), also combined with 255/254/DPP selectors
  dpp16     src0 = 250 + DPP16 word (incl. reserved dpp_ctrl values), VOP1/VOP2/VOPC/VOP3/VOP3P/
            VOP3_SDST_ENC
  dpp8      src0 = 233/234 + DPP8 lane-select word, same families
  vopd      VOPDXY (word0[31:26] = 0x32) and VOPD3 (word0[31:24] = 0xCF): every slot opcode pair,
            literal forms, invalid opcodes, literal selectors, overlapping VOPD3 destinations
  wmmascale the 4-word scaled-WMMA pair (scale VOP3P op 0x35/0x3A + matrix VOP3P op 0x33/0x88):
            valid and invalid combinations, and the XML ENC_VOP3PX2/PX3 identifiers
  vimage    VIMAGE (tensor) opcodes with seeded field fillings
  vmem      VBUFFER, VFLAT, VGLOBAL, VSCRATCH, VDS, SMEM opcodes with alt and seeded fillings
  feat      instructions or forms that need ISA features gfx1250 lacks (gfx1251-only VOP3P ops,
            64-bit DPP16 forms)
  opsweep   every opcode value of every encoding with an opcode field (reserved/aliased opcodes)
  prim      every primary-table index (word0 >> 23) with seeded low bits
  rfield    random class with every field (incl. pads) uniformly random
  rand      uniformly random 4-word windows
  trunc     short windows (n < size) of the structured witnesses above
  kernel    every word offset of every gfx1250 code object .text (instruction starts and
            continuation words), window = up to four following words

Usage: gen_inputs.py RJ OUT [CODE_OBJECT_DIR ...]
"""
import hashlib
import os
import random
import struct
import sys

SEED = 'p8-decode-o0-cdna5-v1'
EF_AMDGPU_MACH_GFX1250 = 0x49
EM_AMDGPU = 224
ISA_DIR = ('shared', 'machine-readable-isa', 'isa')


def rng_for(seed):
    return random.Random(int.from_bytes(hashlib.sha256(f'{SEED}:{seed}'.encode()).digest()[:8], 'little'))


def isa_path(rj, name):
    return os.path.join(rj, '..', '..', *ISA_DIR, name)


def load_ir(rj):
    sys.path.insert(0, os.path.join(rj, 'lib', 'python'))
    sys.dont_write_bytecode = True
    from amdisa.isa_profile import Cdna5Profile
    from amdisa.isa_variants import load_isa_variants
    from amdisa.parser import Parser
    spec = Parser(isa_path(rj, 'amdgpu_isa_cdna5.xml'), Cdna5Profile(),
                  [isa_path(rj, 'amdgpu_isa_cdna5_gfx1251_delta.xml')]).parse()
    load_isa_variants(spec, isa_path(rj, 'amdgpu_isa_cdna5_variants.json'))
    return spec


def xml_encodings(rj, names):
    """Field layouts and identifiers of the named XML encodings the IR does not carry."""
    import xml.etree.ElementTree as ET
    out = {}
    for _ev, el in ET.iterparse(isa_path(rj, 'amdgpu_isa_cdna5.xml')):
        if el.tag != 'Encoding':
            continue
        name = el.findtext('EncodingName')
        if name in names and name not in out:
            fields = []
            for f in el.iter('Field'):
                rs = [(int(r.findtext('BitOffset')), int(r.findtext('BitCount'))) for r in f.iter('Range')]
                fields.append((f.findtext('FieldName').lower(), rs))
            ids = [int(e.text, 2) for e in el.iter('EncodingIdentifier')]
            out[name] = (int(el.findtext('BitCount')), fields, ids)
        el.clear()
    missing = sorted(set(names) - set(out))
    if missing:
        raise SystemExit(f'gen_inputs: XML encodings {missing} not found')
    return out


class Layout:
    def __init__(self, name, bits, fields, enc_bits=0):
        self.name = name
        self.bits = bits
        self.fields = fields  # [(name, offset, width)]
        self.enc_bits = enc_bits
        self.width = {n: w for n, _o, w in fields}

    @staticmethod
    def of(enc):
        return Layout(enc.enc_name, enc.bit_cnt, [(f.name, f.bit_offset, f.bit_cnt) for f in enc.ucode_fields],
                      enc.enc_field_bit_cnt)

    def pack(self, vals):
        v = 0
        for name, off, width in self.fields:
            v |= (vals.get(name, 0) & ((1 << width) - 1)) << off
        return [(v >> (32 * k)) & 0xFFFFFFFF for k in range(self.bits // 32)]


def family(enc_name):
    """ENC_VOP1 -> VOP1, VOP3_SDST_ENC -> VOP3_SDST_ENC, VOP2_INST_LITERAL64 -> VOP2."""
    if enc_name.startswith('ENC_'):
        return enc_name[4:]
    for suffix in ('_INST_LITERAL64', '_INST_LITERAL', '_VOP_DPP16', '_VOP_DPP8'):
        if enc_name.endswith(suffix):
            return enc_name[:-len(suffix)]
    return enc_name


def enc_values(spec, layouts):
    """Encoding identifier value per IR encoding, from the primary decode table; alternate
    encodings (literal/DPP forms, VOP3_SDST_ENC) reuse their family's identifier."""
    vals = {}
    for idx, dte in enumerate(spec.primary_decode_table):
        if dte is None:
            continue
        lay = layouts[dte.enc.enc_name]
        vals.setdefault(dte.enc.enc_name, idx >> (9 - lay.enc_bits))
    for name in layouts:
        if name in vals:
            continue
        fam = family(name)
        base = 'ENC_VOP3' if fam == 'VOP3_SDST_ENC' else f'ENC_{fam}'
        if base in vals:
            vals[name] = vals[base]
    return vals


# 9-bit source selectors outside the VGPR/SGPR ranges, incl. the DPP (250), DPP8 (233/234),
# SCC (253) and literal (254/255) markers and unassigned values.
SRC9_SPECIAL = list(range(102, 128)) + list(range(209, 240)) + list(range(249, 256))
DPP_CTRLS = [0x000, 0x0E4, 0x01B, 0x0FF, 0x100, 0x101, 0x10F, 0x110, 0x111, 0x11F, 0x120, 0x121,
             0x12F, 0x130, 0x134, 0x138, 0x13C, 0x140, 0x141, 0x142, 0x143, 0x150, 0x151, 0x15F,
             0x160, 0x161, 0x16F, 0x131, 0x135, 0x139, 0x13D, 0x144, 0x14F, 0x152, 0x15A, 0x170,
             0x1FF]
SGPR_SPECIAL = [102, 103, 104, 105, 106, 107, 108, 115, 123, 124, 125, 126, 127]


def pick_src9(r):
    x = r.random()
    if x < 0.40:
        return r.randrange(256, 512)
    if x < 0.55:
        return r.randrange(0, 106)
    if x < 0.65:
        return r.randrange(128, 209)
    if x < 0.73:
        return r.randrange(240, 249)
    if x < 0.78:
        return 255
    if x < 0.88:
        return r.choice(SRC9_SPECIAL)
    return r.randrange(0, 512)


def pick_src8(r):
    x = r.random()
    if x < 0.35:
        return r.randrange(0, 106)
    if x < 0.50:
        return r.randrange(102, 128)
    if x < 0.70:
        return r.randrange(128, 209)
    if x < 0.80:
        return r.randrange(240, 249)
    if x < 0.85:
        return 255
    if x < 0.88:
        return 254
    return r.randrange(0, 256)


def pick_lit(r):
    return r.choice([r.getrandbits(32), 0x3F800000, 0xBF800000, 0x00000001, 0xFFFFFFFF, 0x80000000,
                     0x7FFFFFFF, 0x0000FFFF, 0x3C00, 0x40490FDB, r.getrandbits(16)])


def pick_lit64(r):
    return r.choice([r.getrandbits(64), 0x3FF0000000000000, 0xBFF0000000000000, 1,
                     0xFFFFFFFFFFFFFFFF, 0x8000000000000000, 0x00000000FFFFFFFF, 0xFFFFFFFF00000000,
                     0x400921FB54442D18, r.getrandbits(32), r.getrandbits(32) << 32])


SRC_FIELDS9 = ('src0', 'src1', 'src2', 'srcx0', 'srcy0')
VGPR_FIELDS = ('vdst', 'vsrc1', 'vsrc0', 'vsrc', 'addr', 'data0', 'data1', 'vaddr', 'vdata', 'vaddr0',
               'vaddr1', 'vaddr2', 'vaddr3', 'vaddr4', 'vsrcx1', 'vsrcx2', 'vsrcy1', 'vsrcy2', 'vdstx',
               'vdsty')


def random_fields(r, lay, fixed, sparse=True):
    """Seeded field values for the non-fixed fields of `lay`."""
    vals = dict(fixed)
    for name, _off, width in lay.fields:
        if name in vals:
            continue
        if name.startswith('pad'):
            vals[name] = r.getrandbits(width) if r.random() < 0.1 else 0
        elif name == 'simm32':
            vals[name] = pick_lit(r)
        elif name == 'literal64':
            vals[name] = pick_lit64(r)
        elif width == 9 and name in SRC_FIELDS9:
            vals[name] = pick_src9(r)
        elif width == 8 and name.startswith('ssrc'):
            vals[name] = pick_src8(r)
        elif name in ('sdst', 'sdata', 'soffset', 'saddr') and width == 7:
            vals[name] = r.randrange(0, 106) if r.random() < 0.6 else r.choice(SGPR_SPECIAL + [r.getrandbits(7)])
        elif name in VGPR_FIELDS:
            vals[name] = r.getrandbits(width)
        elif sparse and width <= 4 and r.random() < 0.5:
            vals[name] = 0
        else:
            vals[name] = r.getrandbits(width)
    return vals


# Operand-type-aware selector values: (nice, alt) per amdisa operand type.
TYPE_VALUES = {
    'OPR_SRC': (257, 6), 'OPR_SRC_NOINLINE': (257, 6), 'OPR_SRC_SIMPLE': (257, 129),
    'OPR_SRC_VGPR': (257, 300), 'OPR_SRC_VGPR_OR_INLINE': (257, 130),
    'OPR_SREG': (8, 2), 'OPR_SREG_M0': (124, 6), 'OPR_SGPR': (4, 10), 'OPR_SDST': (4, 10),
    'OPR_EXEC': (126, 126), 'OPR_SSRC': (4, 129), 'OPR_SSRC_BARRIER_ID': (128, 125),
    'OPR_SSRC_LANESEL': (4, 130), 'OPR_SMEM_OFFSET': (124, 6), 'OPR_SMEM_OFFSET_NOK': (124, 6),
    'OPR_VGPR': (4, 10), 'OPR_SENDMSG_RTN': (128, 129),
}
# Fields whose (nice, alt) value does not follow from the operand type.
FIELD_VALUES = {'saddr': (124, 2), 'sbase': (1, 2)}


def typed_fields(inst, lay, fixed, alt=False):
    """Every non-fixed field: a valid-looking selector for the operand type the instruction
    gives that field, zero for modifier fields."""
    types = {op.name: op.operand_type for op in inst.operands if not op.is_implicit}
    vals = dict(fixed)
    k = 1 if alt else 0
    for name, _off, width in lay.fields:
        if name in vals:
            continue
        t = types.get(name)
        if name in FIELD_VALUES and (t is None or t == 'OPR_SREG'):
            v = FIELD_VALUES[name][k]
        elif t in TYPE_VALUES:
            v = TYPE_VALUES[t][k]
            if name in ('src1', 'vsrc1') and v >= 256:
                v += 1
            elif name == 'src2' and v >= 256:
                v += 2
        elif name == 'simm32':
            v = 0x3F800000 if not alt else 0x40490FDB
        elif name == 'literal64':
            v = 0x3FF0000000000000 if not alt else 0x400921FB54442D18
        elif name in ('row_mask', 'bank_mask'):
            v = 0xF
        elif name == 'dpp_ctrl':
            v = 0x0E4 if not alt else 0x111
        elif name.startswith('lane_sel_'):
            v = int(name[-1])
        else:
            v = 0
        vals[name] = v
    return vals


class Gen:
    def __init__(self, rj):
        self.spec = load_ir(rj)
        self.profile = self.spec.profile
        self.lay = {e.enc_name: Layout.of(e) for e in self.spec.inst_encodings}
        self.encv = enc_values(self.spec, self.lay)
        self.insts = [i for e in self.spec.inst_encodings for i in e.insts]
        xml = xml_encodings(rj, ['VOPDXY_X', 'VOPDXY_INST_LITERAL_X', 'VOPD3XY', 'ENC_VOP3PX2',
                                 'ENC_VOP3PX3'])
        for name in ('VOPDXY_X', 'VOPDXY_INST_LITERAL_X', 'VOPD3XY'):
            bits, fields, _ids = xml[name]
            self.lay[name] = Layout(name, bits, [(n, rs[0][0], rs[0][1]) for n, rs in fields])
        self.px_ids = sorted({i & 0xFFFF0000 for n in ('ENC_VOP3PX2', 'ENC_VOP3PX3') for i in xml[n][2]})
        self.lines = []
        self.size = {}  # line index -> intended instruction words (for trunc)

    def emit(self, seed, cat, words, n=None, size=None):
        words = [w & 0xFFFFFFFF for w in words][:4]
        n = len(words) if n is None else n
        if size is not None:
            self.size[len(self.lines)] = size
        self.lines.append(f'{seed} {cat} {n} ' + ' '.join(f'{w:08x}' for w in words))

    def ident(self, inst, lay):
        return {'encoding': self.encv[lay.name], 'op': inst.opcode}

    def tail(self, r, words, total=4):
        """Random continuation words after the instruction (suffix independence)."""
        return words + [r.getrandbits(32) for _ in range(total - len(words))]

    def avail(self, inst):
        return set(inst.available_encodings or [])

    def alt_layout(self, inst, suffix):
        name = f'{family(inst.enc_name)}{suffix}'
        return self.lay.get(name)

    # -- every instruction ------------------------------------------------------------------
    def gen_cls(self, variants=5):
        for inst in self.insts:
            lay = self.lay[inst.enc_name]
            key = inst.fmt_name
            fixed = self.ident(inst, lay)
            words = lay.bits // 32
            for tag, alt in (('nice', False), ('alt', True)):
                seed = f'cls:{key}:{tag}'
                self.emit(seed, 'cls', self.tail(rng_for(seed), lay.pack(typed_fields(inst, lay, fixed, alt))),
                          size=None if alt else words)
            for k in range(variants):
                seed = f'cls:{key}:{k}'
                r = rng_for(seed)
                self.emit(seed, 'cls', self.tail(r, lay.pack(random_fields(r, lay, fixed))))

    # -- literal forms --------------------------------------------------------------------------
    def src_fields(self, lay):
        return [n for n in ('ssrc0', 'ssrc1', 'src0', 'src1', 'src2') if n in lay.width]

    def gen_lit(self):
        for inst in self.insts:
            if not inst.enc_name.startswith(('ENC_', 'VOP3_SDST_ENC')):
                continue
            lit = self.alt_layout(inst, '_INST_LITERAL')
            if lit is None:
                continue
            base = self.lay[inst.enc_name]
            key = inst.fmt_name
            fixed = self.ident(inst, base)
            capable = lit.name in self.avail(inst)
            srcs = self.src_fields(base)
            reps = 2 if capable else 1
            words = lit.bits // 32
            for k in range(reps):
                for s in srcs:
                    seed = f'lit:{key}:{s}:{k}'
                    r = rng_for(seed)
                    vals = typed_fields(inst, lit, dict(fixed, **{s: 255}), alt=bool(k)) if k == 0 else \
                        random_fields(r, lit, dict(fixed, **{s: 255}))
                    vals['simm32'] = pick_lit(r)
                    self.emit(seed, 'lit', self.tail(r, lit.pack(vals)), size=words if k == 0 and s == srcs[0] else None)
                if len(srcs) > 1:
                    seed = f'lit:{key}:all:{k}'
                    r = rng_for(seed)
                    vals = random_fields(r, lit, dict(fixed, **{s: 255 for s in srcs}))
                    self.emit(seed, 'lit', self.tail(r, lit.pack(vals)))

    def gen_lit64(self):
        for inst in self.insts:
            if not inst.enc_name.startswith(('ENC_', 'VOP3_SDST_ENC')):
                continue
            fam = family(inst.enc_name)
            base = self.lay[inst.enc_name]
            key = inst.fmt_name
            fixed = self.ident(inst, base)
            srcs = self.src_fields(base)
            lit64 = self.alt_layout(inst, '_INST_LITERAL64')
            if lit64 is not None:
                capable = lit64.name in self.avail(inst)
                for k in range(2 if capable else 1):
                    for s in srcs:
                        seed = f'lit64:{key}:{s}:{k}'
                        r = rng_for(seed)
                        vals = typed_fields(inst, lit64, dict(fixed, **{s: 254})) if k == 0 else \
                            random_fields(r, lit64, dict(fixed, **{s: 254}))
                        vals['literal64'] = pick_lit64(r)
                        self.emit(seed, 'lit64', self.tail(r, lit64.pack(vals)),
                                  size=3 if k == 0 and s == srcs[0] else None)
                    if len(srcs) > 1:
                        seed = f'lit64:{key}:all:{k}'
                        r = rng_for(seed)
                        vals = random_fields(r, lit64, dict(fixed, **{s: 254 for s in srcs}))
                        self.emit(seed, 'lit64', self.tail(r, lit64.pack(vals)))
                        seed = f'lit64:{key}:mix:{k}'
                        r = rng_for(seed)
                        vals = random_fields(r, lit64, dict(fixed, **{srcs[0]: 254, srcs[1]: 255}))
                        self.emit(seed, 'lit64', self.tail(r, lit64.pack(vals)))
            elif fam in ('VOP3', 'VOP3P', 'VOP3_SDST_ENC'):
                for s in srcs:
                    seed = f'lit64:{key}:{s}'
                    r = rng_for(seed)
                    vals = typed_fields(inst, base, dict(fixed, **{s: 254}))
                    self.emit(seed, 'lit64', base.pack(vals) + [r.getrandbits(32), r.getrandbits(32)],
                              size=4 if s == srcs[0] else None)

    def gen_impl(self):
        for inst in self.insts:
            if not inst.is_implied_literal_enc:
                continue
            lay = self.lay[inst.enc_name]
            words = lay.bits // 32
            fixed = self.ident(inst, lay)
            for k in range(10):
                seed = f'impl:{inst.fmt_name}:{k}'
                r = rng_for(seed)
                vals = typed_fields(inst, lay, fixed, alt=k == 1) if k < 2 else random_fields(r, lay, fixed)
                self.emit(seed, 'impl', self.tail(r, lay.pack(vals)), size=words if k < 2 else None)
            for sel in (255, 254, 250, 233, 234, 128, 6):
                for s in self.src_fields(lay):
                    seed = f'impl:{inst.fmt_name}:{s}={sel}'
                    r = rng_for(seed)
                    vals = typed_fields(inst, lay, dict(fixed, **{s: sel}))
                    self.emit(seed, 'impl', self.tail(r, lay.pack(vals)))

    # -- DPP ----------------------------------------------------------------------------------
    DPP_FAMS = ('VOP1', 'VOP2', 'VOPC', 'VOP3', 'VOP3P', 'VOP3_SDST_ENC')

    def dpp_targets(self):
        for inst in self.insts:
            if inst.enc_name.startswith('ENC_') or inst.enc_name == 'VOP3_SDST_ENC':
                if family(inst.enc_name) in self.DPP_FAMS:
                    yield inst

    def gen_dpp16(self):
        for inst in self.dpp_targets():
            dpp = self.alt_layout(inst, '_VOP_DPP16')
            key = inst.fmt_name
            fixed = self.ident(inst, self.lay[inst.enc_name])
            reps = 6 if dpp.name in self.avail(inst) else 1
            for k in range(reps):
                seed = f'dpp16:{key}:{k}'
                r = rng_for(seed)
                if k == 0:
                    vals = typed_fields(inst, dpp, dict(fixed, src0=250))
                else:
                    vals = random_fields(r, dpp, dict(fixed, src0=250))
                    vals['dpp_ctrl'] = DPP_CTRLS[k] if k < 2 else (r.choice(DPP_CTRLS) if r.random() < 0.7 else r.getrandbits(9))
                self.emit(seed, 'dpp16', self.tail(r, dpp.pack(vals)), size=dpp.bits // 32 if k == 0 else None)

    def gen_dpp8(self):
        for inst in self.dpp_targets():
            dpp = self.alt_layout(inst, '_VOP_DPP8')
            key = inst.fmt_name
            fixed = self.ident(inst, self.lay[inst.enc_name])
            reps = 4 if dpp.name in self.avail(inst) else 1
            for k in range(reps):
                seed = f'dpp8:{key}:{k}'
                r = rng_for(seed)
                sel = 233 if k % 2 == 0 else 234
                vals = typed_fields(inst, dpp, dict(fixed, src0=sel)) if k == 0 else \
                    random_fields(r, dpp, dict(fixed, src0=sel))
                self.emit(seed, 'dpp8', self.tail(r, dpp.pack(vals)), size=dpp.bits // 32 if k == 0 else None)

    # -- VOPD ---------------------------------------------------------------------------------
    def gen_vopd(self):
        prefixes = {p.is_vopd3: p for p in self.profile.vopd_encoding_prefixes}
        xy_x = sorted(self.profile.vopd_x_slot_opcodes)
        xy_y = sorted(self.profile.vopd_y_slot_opcodes)
        d3_x = sorted(self.profile.vopd3_x_slot_opcodes)
        d3_y = sorted(self.profile.vopd3_y_slot_opcodes)
        f64 = {op.opcode for op in self.profile.vopd_slot_ops if op.mnemonic.endswith('_f64')}
        lit_ops = {op.opcode for op in self.profile.vopd_slot_ops if op.mnemonic in ('v_dual_fmaak_f32', 'v_dual_fmamk_f32')}
        xy = self.lay['VOPDXY_INST_LITERAL_X']
        d3 = self.lay['VOPD3XY']
        xy_enc = prefixes[False].prefix
        d3_enc = prefixes[True].prefix

        def xy_words(r, opx, opy, nice, extra=None):
            if nice:
                vals = {'srcx0': 257, 'vsrcx1': 2, 'srcy0': 262, 'vsrcy1': 7, 'vdstx': 10, 'vdsty': 5,
                        'literal': 0x3F800000}
            else:
                vals = {'srcx0': pick_src9(r), 'vsrcx1': r.getrandbits(8), 'srcy0': pick_src9(r),
                        'vsrcy1': r.getrandbits(8), 'vdstx': r.getrandbits(8), 'vdsty': r.getrandbits(7),
                        'literal': pick_lit(r)}
            vals.update(encoding=xy_enc, opx=opx, opy=opy, **(extra or {}))
            return xy.pack(vals)

        def d3_words(r, opx, opy, nice, extra=None):
            if nice:
                vals = {'srcx0': 257, 'vsrcx1': 2, 'vsrcx2': 3, 'srcy0': 262, 'vsrcy1': 7, 'vsrcy2': 8,
                        'vdstx': 10, 'vdsty': 20, 'negx': 0, 'negy': 0}
            else:
                vals = {n: r.getrandbits(w) for n, _o, w in d3.fields}
                vals['srcx0'] = pick_src9(r)
                vals['srcy0'] = pick_src9(r)
                if r.random() < 0.5:
                    vals['negx'] = vals['negy'] = 0
            vals.update(encoding=d3_enc, opx=opx, opy=opy, **(extra or {}))
            return d3.pack(vals)

        # VOPDXY: every (X, Y) opcode pair (4-bit X, 5-bit Y), nice operands.
        for opx in range(16):
            for opy in range(32):
                seed = f'vopd:xy:{opx}:{opy}'
                r = rng_for(seed)
                size = 3 if (opx in lit_ops or opy in lit_ops) else 2
                valid = opx in xy_x and opy in xy_y
                self.emit(seed, 'vopd', self.tail(r, xy_words(r, opx, opy, True)[:size]), size=size if valid else None)
        # VOPDXY: seeded operands for every valid pair, with and without the 255 literal.
        for opx in xy_x:
            for opy in xy_y:
                for k in range(2):
                    seed = f'vopd:xy:{opx}:{opy}:{k}'
                    r = rng_for(seed)
                    extra = {'srcx0': 255} if k == 1 and r.random() < 0.5 else ({'srcy0': 255} if k == 1 else None)
                    self.emit(seed, 'vopd', xy_words(r, opx, opy, False, extra) + [r.getrandbits(32)])
        # VOPDXY literal selectors: 64-bit literals are rejected, 32-bit ones take word 2.
        for opx, opy in ((0, 0), (3, 4), (1, 8), (8, 2), (9, 9), (11, 24)):
            for sx, sy in ((254, 257), (257, 254), (254, 254), (255, 255), (255, 257), (257, 255), (253, 106)):
                seed = f'vopd:xy:{opx}:{opy}:sel:{sx}:{sy}'
                r = rng_for(seed)
                self.emit(seed, 'vopd', xy_words(r, opx, opy, True, {'srcx0': sx, 'srcy0': sy}) + [r.getrandbits(32)])
        # VOPD3: every (X, Y) pair up to opcode 39, nice operands; opcodes 40..63 against a valid partner.
        pairs = [(x, y) for x in range(40) for y in range(40)]
        pairs += [(x, 0) for x in range(40, 64)] + [(0, y) for y in range(40, 64)]
        for opx, opy in pairs:
            seed = f'vopd:d3:{opx}:{opy}'
            r = rng_for(seed)
            valid = opx in d3_x and opy in d3_y
            self.emit(seed, 'vopd', self.tail(r, d3_words(r, opx, opy, True)), size=3 if valid else None)
        # VOPD3: seeded operands for every valid pair.
        for opx in d3_x:
            for opy in d3_y:
                seed = f'vopd:d3:{opx}:{opy}:0'
                r = rng_for(seed)
                self.emit(seed, 'vopd', self.tail(r, d3_words(r, opx, opy, False)))
        # VOPD3 literal selectors and destination overlaps (64-bit slots cover two VGPRs).
        for opx, opy in ((0, 0), (4, 16), (32, 18), (35, 24), (9, 9), (19, 19)):
            for sx, sy in ((254, 257), (257, 254), (255, 257), (257, 255), (255, 255)):
                seed = f'vopd:d3:{opx}:{opy}:sel:{sx}:{sy}'
                r = rng_for(seed)
                self.emit(seed, 'vopd', self.tail(r, d3_words(r, opx, opy, True, {'srcx0': sx, 'srcy0': sy})))
        f64x = [x for x in d3_x if x in f64]
        for opx in (0, 4) + tuple(f64x):
            for opy in (0, 16, 24):
                for dx, dy in ((10, 10), (10, 11), (11, 10), (10, 9), (9, 10), (10, 12), (12, 10), (255, 0), (0, 255)):
                    seed = f'vopd:d3:{opx}:{opy}:dst:{dx}:{dy}'
                    r = rng_for(seed)
                    self.emit(seed, 'vopd', self.tail(r, d3_words(r, opx, opy, True, {'vdstx': dx, 'vdsty': dy})))

    # -- scaled WMMA (VOP3PX2) --------------------------------------------------------------
    # Scale prefix opcodes (VOP3P sub-table slots routed to decodeVWmmaScaleF32Vop3px2) and the
    # dense WMMA opcodes the second VOP3P pair must carry (generated/cdna5/decoder.cpp).
    WMMA_SCALE_OPS = (0x35, 0x3A)
    WMMA_MATRIX_OPS = (0x33, 0x88)

    def gen_wmmascale(self):
        lay = self.lay['ENC_VOP3P']
        enc = self.encv['ENC_VOP3P']

        def scale_src(r, scale16, bad=False):
            if bad:
                return r.choice([106, 124, 126, 129, 200, 240, 253, 255, 254] + ([257, 511] if scale16 else []))
            x = r.random()
            if x < 0.5:
                v = 256 + 2 * r.randrange(0, 127) if scale16 else r.randrange(256, 512)
                return v
            if x < 0.8:
                return r.randrange(0, 106)
            return 128

        def legal(ma, mb, sa, sb):
            if ma > 4 or mb > 4 or sa > 2 or sb > 2:
                return False
            if sa == 0 and sb == 0:
                return True
            if (sa != 0 and ma != 4) or (sb != 0 and mb != 4):
                return False
            return ma != 4 or mb != 4 or sa == sb

        def build(r, sop, mop, bad=None):
            scale16 = sop == 0x3A
            # Matrix formats (opsel / opsel_hi_2:opsel_hi, both 4 for the F4 op) and scale formats
            # (neg[1:0] / neg_hi[1:0]): a legal combination, or an illegal one for bad == 'fmt'.
            mfmts = [(4, 4)] if mop == 0x88 else [(a, b) for a in range(8) for b in range(8)]
            combos = [(ma, mb, sa, sb) for ma, mb in mfmts for sa in range(4) for sb in range(4)
                      if legal(ma, mb, sa, sb) != (bad == 'fmt')]
            if bad != 'fmt':
                combos = [c for c in combos if c[0] <= 4 and c[1] <= 4]
            ma, mb, sa, sb = r.choice(combos)
            s = random_fields(r, lay, {'encoding': enc, 'op': sop})
            s.update(vdst=0, neg_hi=sb | (4 if bad == 'neg_hi' else 0),
                     opsel=r.getrandbits(3) & ~2 | (2 if bad == 'opsel' else 0), clamp=1 if bad == 'clamp' else 0,
                     src2=r.choice([0x80, 0x100]) if bad != 'src2' else r.choice([0, 0x81, 0xFF, 0x101, 257]),
                     opsel_hi=r.getrandbits(2) & ~2 | (2 if bad == 'opsel_hi' else 0),
                     neg=sa | (4 if bad == 'neg' else 0),
                     src0=scale_src(r, scale16, bad == 'src0'), src1=scale_src(r, scale16, bad == 'src1'))
            if bad == 'vdst':
                s['vdst'] = r.randrange(1, 256)
            m = random_fields(r, lay, {'encoding': enc, 'op': mop})
            m.update(neg_hi=(r.getrandbits(1) << 2) | (r.randrange(1, 4) if bad == 'mneg_hi' else 0),
                     clamp=1 if bad == 'mclamp' else 0,
                     neg=(r.getrandbits(1) << 2) | (r.randrange(1, 4) if bad == 'mneg' else 0),
                     src0=r.randrange(256, 512), src1=r.randrange(256, 512),
                     src2=r.choice([r.randrange(256, 512), 128, 242]))
            if mop != 0x88:
                m.update(opsel=ma, opsel_hi=mb & 3, opsel_hi_2=mb >> 2)
            w = lay.pack(s) + lay.pack(m)
            if bad == 'mop':
                w[2] = (w[2] & 0xFF00FFFF) | (r.choice([0x32, 0x34, 0x35, 0x3A, 0x87, 0x89, 0x00]) << 16)
            elif bad == 'menc':
                w[2] = (w[2] & 0x00FFFFFF) | (r.choice([0xCD, 0xCB, 0x00, 0xCF]) << 24)
            return w

        kinds = [None] * 8 + ['fmt', 'neg_hi', 'opsel', 'clamp', 'src2', 'opsel_hi', 'neg', 'src0', 'src1',
                              'vdst', 'mneg_hi', 'mclamp', 'mneg', 'mop', 'menc']
        for sop in self.WMMA_SCALE_OPS:
            for mop in self.WMMA_MATRIX_OPS:
                for kind in sorted(set(kinds), key=str):
                    for k in range(kinds.count(kind) * 4 if kind is None else 3):
                        seed = f'wmmascale:{sop:x}:{mop:x}:{kind or "valid"}:{k}'
                        self.emit(seed, 'wmmascale', build(rng_for(seed), sop, mop, kind), size=4 if k == 0 else None)
        # The XML ENC_VOP3PX2/PX3 identifiers (word0[31:16]) with valid-looking remaining fields.
        for ident in self.px_ids:
            for mop in self.WMMA_MATRIX_OPS:
                seed = f'wmmascale:xmlid:{ident >> 16:x}:{mop:x}'
                r = rng_for(seed)
                w = build(r, 0x35, mop)
                w[0] = (w[0] & 0xFFFF) | ident
                self.emit(seed, 'wmmascale', w)

    # -- memory --------------------------------------------------------------------------------
    MEM_ENCS = ('ENC_VBUFFER', 'ENC_VFLAT', 'ENC_VGLOBAL', 'ENC_VSCRATCH', 'ENC_VDS', 'ENC_SMEM')

    def gen_mem(self):
        for inst in self.insts:
            if inst.enc_name not in self.MEM_ENCS + ('ENC_VIMAGE',):
                continue
            cat = 'vimage' if inst.enc_name == 'ENC_VIMAGE' else 'vmem'
            lay = self.lay[inst.enc_name]
            fixed = self.ident(inst, lay)
            reps = 24 if cat == 'vimage' else 4
            for k in range(reps):
                seed = f'{cat}:{inst.fmt_name}:{k}'
                r = rng_for(seed)
                if k == 0:
                    vals = typed_fields(inst, lay, fixed)
                    for f in ('nv', 'scale_offset', 'sve', 'offen', 'idxen', 'tfe', 'r128', 'd16', 'a16'):
                        if f in vals:
                            vals[f] = r.getrandbits(1)
                    for f in ('th', 'scope', 'ioffset', 'offset0', 'offset1', 'format', 'dmask', 'dim'):
                        if f in vals:
                            vals[f] = r.getrandbits(lay.width[f])
                else:
                    vals = random_fields(r, lay, fixed)
                    if r.random() < 0.5:
                        for f in ('saddr', 'soffset', 'rsrc', 'sbase', 'vaddr0', 'vaddr1', 'vaddr2', 'vaddr3'):
                            if f in vals:
                                vals[f] = r.choice([0, 2, 4, 8, 104, 106, 124, 125, 126, 127, r.getrandbits(lay.width[f])])
                self.emit(seed, cat, self.tail(r, lay.pack(vals)), size=lay.bits // 32 if k == 0 else None)

    # -- target ISA features ---------------------------------------------------------------
    def gen_feat(self):
        """Forms gfx1250 (ISA feature mask 16) lacks: the gfx1251-only instructions (IR
        required_feature_mask) and the per-encoding feature forms (IR encoding_feature_masks,
        64-bit DPP16). Besides the typed and random fillings, 'aligned' fillings keep every source
        and destination tuple 4-aligned with plain element layouts (opsel 0, opsel_hi 3 or 0,
        unused src2 128) and the DPP16 forms use row-share controls, so that the decode reaches
        the target feature check."""
        for inst in self.insts:
            lay = self.lay[inst.enc_name]
            fixed = self.ident(inst, lay)
            key = inst.fmt_name
            if inst.required_feature_mask:
                for k in range(8):
                    seed = f'feat:{key}:{k}'
                    r = rng_for(seed)
                    vals = typed_fields(inst, lay, fixed, alt=k == 1) if k < 2 else random_fields(r, lay, fixed)
                    self.emit(seed, 'feat', self.tail(r, lay.pack(vals)))
                for k in range(8):
                    seed = f'feat:{key}:aligned:{k}'
                    r = rng_for(seed)
                    vals = {n: 0 for n, _o, _w in lay.fields}
                    vals.update(fixed)
                    sgpr = k & 4
                    vals.update(vdst=16, src0=4 if sgpr else 260, src1=8 if sgpr else 264,
                                src2=128 if k & 1 else 268)
                    if k & 2:
                        vals.update(opsel_hi=3, opsel_hi_2=1)
                    self.emit(seed, 'feat', self.tail(r, lay.pack(vals)), size=lay.bits // 32 if k == 0 else None)
            for enc_name in sorted(inst.encoding_feature_masks or {}):
                if family(enc_name) != family(inst.enc_name) or enc_name not in self.lay:
                    continue
                alt = self.lay[enc_name]
                for k in range(4):
                    seed = f'feat:{key}:{enc_name}:{k}'
                    r = rng_for(seed)
                    sel = 250 if 'DPP16' in enc_name else (233 if 'DPP8' in enc_name else None)
                    f = dict(fixed, src0=sel) if sel is not None else dict(fixed)
                    vals = typed_fields(inst, alt, f, alt=k == 1) if k < 2 else random_fields(r, alt, f)
                    for n in ('vdst', 'vsrc0', 'vsrc1'):
                        if n in vals and k < 2:
                            vals[n] = 4 * (k + 1)
                    if 'dpp_ctrl' in vals:
                        vals['dpp_ctrl'] = 0x150 + (r.randrange(16) if k else 0) if k < 3 else \
                            r.choice([0x0E4, 0x01B, 0x101, 0x111, 0x121, 0x140, 0x141, 0x160])
                    self.emit(seed, 'feat', self.tail(r, alt.pack(vals)), size=alt.bits // 32 if k == 0 else None)

    # -- sweeps and random -----------------------------------------------------------------------
    def gen_opsweep(self):
        for enc in self.spec.inst_encodings:
            if not enc.enc_name.startswith('ENC_') or enc.enc_name not in self.encv:
                continue
            lay = self.lay[enc.enc_name]
            opw = lay.width.get('op')
            if opw is None:
                continue
            for op in range(1 << opw):
                for k in range(2):
                    seed = f'opsweep:{enc.enc_name}:{op}:{k}'
                    r = rng_for(seed)
                    fixed = {'encoding': self.encv[enc.enc_name], 'op': op}
                    if k == 0:
                        vals = {n: 0 for n, _o, _w in lay.fields}
                        vals.update(fixed)
                        for n in ('src0', 'src1', 'src2'):
                            if n in vals:
                                vals[n] = 256 + {'src0': 1, 'src1': 2, 'src2': 3}[n]
                        for n in ('vdst', 'vsrc1', 'addr', 'data0', 'vaddr', 'vdata', 'vsrc'):
                            if n in vals:
                                vals[n] = 4
                    else:
                        vals = random_fields(r, lay, fixed)
                    self.emit(seed, 'opsweep', self.tail(r, lay.pack(vals)))

    def gen_prim(self):
        for idx in range(512):
            for k in range(4):
                seed = f'prim:{idx}:{k}'
                r = rng_for(seed)
                w0 = (idx << 23) | (r.getrandbits(23) if k else 0)
                self.emit(seed, 'prim', [w0] + [r.getrandbits(32) for _ in range(3)])

    def gen_rfield(self, count=8000):
        alts = {}
        for name, lay in self.lay.items():
            if name in self.encv and not name.startswith('ENC_') and name != 'VOP3_SDST_ENC':
                alts.setdefault(family(name), []).append(name)
        for k in range(count):
            seed = f'rfield:{k}'
            r = rng_for(seed)
            inst = r.choice(self.insts)
            lay = self.lay[inst.enc_name]
            fam = family(inst.enc_name)
            if fam in alts and r.random() < 0.5:
                lay = self.lay[r.choice(sorted(alts[fam]))]
            vals = {n: r.getrandbits(w) for n, _o, w in lay.fields}
            vals.update(self.ident(inst, lay))
            self.emit(seed, 'rfield', self.tail(r, lay.pack(vals)))

    def gen_rand(self, count=8000):
        for k in range(count):
            seed = f'rand:{k}'
            r = rng_for(seed)
            self.emit(seed, 'rand', [r.getrandbits(32) for _ in range(4)])

    def gen_trunc(self):
        """Short windows of one representative structured witness per class and form: the window
        one word short of the intended size and a one-word window of every form of three or more
        words; for the 'nice' class witnesses also the exact window. An empty window (n = 0) is
        the same case for every input; keep a few."""
        empty = 0
        base = [(i, self.lines[i].split()) for i in sorted(self.size)]
        for i, parts in base:
            seed, words, size = parts[0], [int(w, 16) for w in parts[3:]], self.size[i]
            ns = set()
            if size >= 2:
                ns.add(size - 1)
            if size >= 3:
                ns.add(1)
            if size < 4 and seed.startswith('cls:'):
                ns.add(size)
            if empty < 8:
                ns.add(0)
                empty += 1
            for n in sorted(ns):
                self.emit(f'trunc:{n}:{seed}', 'trunc', words, n=n)

    def gen_kernel(self, dirs):
        texts = {}
        for d in dirs:
            for dp, _dn, fn in os.walk(d):
                if '/_deps' in dp or 'CMakeFiles' in dp:
                    continue
                for f in sorted(fn):
                    p = os.path.join(dp, f)
                    if os.path.islink(p) or not os.path.isfile(p):
                        continue
                    with open(p, 'rb') as fh:
                        blob = fh.read()
                    for text in gfx1250_texts(blob):
                        texts.setdefault(hashlib.sha256(text).hexdigest()[:16], text)
        seen = set()
        for tid in sorted(texts):
            text = texts[tid]
            words = list(struct.unpack(f'<{len(text) // 4}I', text[:len(text) // 4 * 4]))
            for off in range(len(words)):
                win = tuple(words[off:off + 4])
                if win in seen:
                    continue
                seen.add(win)
                self.emit(f'kernel:{tid}:{off}', 'kernel', list(win))
        return len(texts)


def gfx1250_texts(blob):
    """The .text sections of every gfx1250 AMDGPU ELF embedded in `blob` (raw or bundled)."""
    out = []
    i = 0
    while True:
        i = blob.find(b'\x7fELF', i)
        if i < 0:
            return out
        try:
            if blob[i + 4] == 2 and struct.unpack_from('<H', blob, i + 18)[0] == EM_AMDGPU and \
                    struct.unpack_from('<I', blob, i + 48)[0] & 0xFF == EF_AMDGPU_MACH_GFX1250:
                shoff = struct.unpack_from('<Q', blob, i + 40)[0]
                shentsize, shnum, shstrndx = struct.unpack_from('<HHH', blob, i + 58)
                secs = [struct.unpack_from('<IIQQQQIIQQ', blob, i + shoff + k * shentsize) for k in range(shnum)]
                stroff = secs[shstrndx][4]
                for s in secs:
                    name = blob[i + stroff + s[0]:].split(b'\0', 1)[0]
                    if name == b'.text' and s[1] == 1:
                        out.append(blob[i + s[4]:i + s[4] + s[5]])
        except (struct.error, IndexError):
            pass
        i += 4


def main(argv):
    rj, out, dirs = argv[1], argv[2], argv[3:]
    g = Gen(rj)
    g.gen_cls()
    g.gen_lit()
    g.gen_lit64()
    g.gen_impl()
    g.gen_dpp16()
    g.gen_dpp8()
    g.gen_vopd()
    g.gen_wmmascale()
    g.gen_mem()
    g.gen_feat()
    g.gen_trunc()
    g.gen_opsweep()
    g.gen_prim()
    g.gen_rfield()
    g.gen_rand()
    ntext = g.gen_kernel(dirs)
    with open(out, 'w') as f:
        f.write('\n'.join(g.lines) + '\n')
    cats = {}
    for ln in g.lines:
        c = ln.split(' ', 2)[1]
        cats[c] = cats.get(c, 0) + 1
    print(f'gen_inputs: {len(g.lines)} cases, {ntext} gfx1250 .text sections:',
          ' '.join(f'{k}={v}' for k, v in sorted(cats.items())))


if __name__ == '__main__':
    main(sys.argv)
