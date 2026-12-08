#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O0 decoder oracle input generator for gfx950 (rocjitsu cdna4).

Writes one probe input line per case: ``<seed> <cat> <n> <w0> [<w1> [<w2> [<w3>]]]`` (hex words,
``n`` = number of real words given to the length-aware window; the public decode gets the same
words zero-padded to four).  Every case is derived from its seed string alone (sha256 -> RNG), so
a record can be replayed from its seed and words.

The instruction knowledge comes from the amdisa IR (read-only import), not from the Lean emitter:
encoding layouts, the primary decode table and the per-instruction opcodes and available
encodings.  Categories:

  cls     every IR instruction: one 'nice' witness and several seeded random field fillings
  lit     src0/ssrc literal selector (255) with a random literal, per literal-capable class
  dpp     src0 = 250 (DPP) with seeded DPP words incl. reserved dpp_ctrl values, VOP1/VOP2/VOPC
  sdwa    src0 = 249 (SDWA) with seeded SDWA words incl. invalid selects, VOP1/VOP2/VOPC
  impl    implied-literal opcodes (SOPK op 20, VOP2 ops 23/24/36/37)
  x2      cdna4 VOP3PX2 MFMA-scale 4-word forms (valid and invalid prefix/suffix combinations)
  mfma8   dense F8F6F4 MFMA (VOP3P ops 45/46) with abid/cbsz/blgp variants
  flat    every FLAT opcode under each segment value 0..3
  mubuf   every MUBUF opcode with lds = 1
  opsweep every opcode value of every sub-decoded or primary encoding (reserved/aliased opcodes)
  prim    every primary-table index (word0 >> 23) with seeded low bits
  rfield  random class with every non-identifier field (incl. pads) uniformly random
  rand    uniformly random 4-word windows
  trunc   short windows (n < 4) of 'nice' witnesses and literal/DPP/SDWA/x2 forms
  kernel  every word offset of every gfx950 code object .text (instruction starts and
          continuation words), window = up to four following words

Usage: gen_inputs.py RJ OUT [CODE_OBJECT_DIR ...]
"""
import hashlib
import os
import random
import struct
import sys

SEED = 'p1-decode-o0-v1'


def rng_for(seed):
    return random.Random(int.from_bytes(hashlib.sha256(f'{SEED}:{seed}'.encode()).digest()[:8], 'little'))


def load_ir(rj):
    sys.path.insert(0, os.path.join(rj, 'lib', 'python'))
    from amdisa import Parser, Cdna4Profile
    isa = os.path.join(rj, '..', '..', 'shared', 'machine-readable-isa', 'isa')
    return Parser(os.path.join(isa, 'amdgpu_isa_cdna4.xml'), Cdna4Profile(),
                  [os.path.join(isa, 'amdgpu_isa_cdna4_legacy_math.xml')]).parse()


class Layout:
    def __init__(self, enc):
        self.name = enc.enc_name
        self.bits = enc.bit_cnt
        self.fields = [(f.name, f.bit_offset, f.bit_cnt) for f in enc.ucode_fields]
        self.enc_bits = enc.enc_field_bit_cnt

    def pack(self, vals):
        v = 0
        for name, off, width in self.fields:
            v |= (vals.get(name, 0) & ((1 << width) - 1)) << off
        return [(v >> (32 * k)) & 0xFFFFFFFF for k in range(self.bits // 32)]


# Encoding identifier values (the 'encoding' field) per IR encoding, from the primary decode table.
# Alternate encodings reuse their family's identifier.
FAMILY = {
    'VOP3_SDST_ENC': 'ENC_VOP3', 'VOP3P_MFMA': 'ENC_VOP3P', 'SOPK_INST_LITERAL': 'ENC_SOPK',
    'VOP2_INST_LITERAL': 'ENC_VOP2', 'SOP1_INST_LITERAL': 'ENC_SOP1',
    'SOP2_INST_LITERAL': 'ENC_SOP2', 'SOPC_INST_LITERAL': 'ENC_SOPC',
    'VOP1_INST_LITERAL': 'ENC_VOP1', 'VOP1_VOP_DPP': 'ENC_VOP1', 'VOP1_VOP_SDWA': 'ENC_VOP1',
    'VOP2_VOP_DPP': 'ENC_VOP2', 'VOP2_VOP_SDWA': 'ENC_VOP2', 'VOP2_VOP_SDWA_SDST_ENC': 'ENC_VOP2',
    'VOPC_INST_LITERAL': 'ENC_VOPC', 'VOPC_VOP_SDWA_SDST_ENC': 'ENC_VOPC',
}


def enc_values(spec, layouts):
    vals = {}
    for idx, dte in enumerate(spec.primary_decode_table):
        if dte is None:
            continue
        lay = layouts[dte.enc.enc_name]
        v = idx >> (9 - lay.enc_bits)
        vals.setdefault(dte.enc.enc_name, v)
    for child, fam in FAMILY.items():
        if fam in vals:
            vals[child] = vals[fam]
    return vals


SRC9_SPECIAL = list(range(102, 128)) + list(range(209, 240)) + [249, 250, 251, 252, 253, 254]
DPP_CTRLS = [0x000, 0x0E4, 0x01B, 0x0FF, 0x100, 0x101, 0x10F, 0x110, 0x111, 0x11F, 0x120, 0x121,
             0x12F, 0x130, 0x134, 0x138, 0x13C, 0x140, 0x141, 0x142, 0x143, 0x150, 0x151, 0x15F,
             0x160, 0x161, 0x16F, 0x131, 0x135, 0x139, 0x13D, 0x144, 0x14F, 0x152, 0x15A, 0x170,
             0x1FF]


def pick_src9(r):
    x = r.random()
    if x < 0.40:
        return r.randrange(256, 512)
    if x < 0.55:
        return r.randrange(0, 102)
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
        return r.randrange(0, 102)
    if x < 0.50:
        return r.randrange(102, 128)
    if x < 0.70:
        return r.randrange(128, 209)
    if x < 0.80:
        return r.randrange(240, 249)
    if x < 0.85:
        return 255
    return r.randrange(0, 256)


def pick_lit(r):
    return r.choice([r.getrandbits(32), 0x3F800000, 0xBF800000, 0x00000001, 0xFFFFFFFF, 0x80000000,
                     0x7FFFFFFF, 0x0000FFFF, 0x3C00, 0x40490FDB, r.getrandbits(16)])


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
        elif width == 9 and name.startswith('src'):
            vals[name] = pick_src9(r)
        elif width == 8 and name.startswith('ssrc'):
            vals[name] = pick_src8(r)
        elif name in ('sdst', 'sdata', 'soffset') and width == 7:
            vals[name] = r.randrange(0, 102) if r.random() < 0.7 else r.getrandbits(width)
        elif name in ('vdst', 'vsrc1', 'vsrc0', 'addr', 'data', 'data0', 'data1', 'vaddr', 'vdata'):
            vals[name] = r.getrandbits(width)
        elif sparse and width <= 4 and r.random() < 0.5:
            vals[name] = 0
        else:
            vals[name] = r.getrandbits(width)
    return vals


def nice_fields(lay, fixed):
    vals = dict(fixed)
    for name, _off, width in lay.fields:
        if name in vals:
            continue
        if width == 9 and name.startswith('src'):
            vals[name] = 256 + {'src0': 1, 'src1': 2, 'src2': 3}.get(name, 4)
        elif name == 'simm32':
            vals[name] = 0x3F800000
        elif name in ('vdst', 'vsrc1', 'addr', 'data', 'data0', 'vaddr', 'vdata'):
            vals[name] = 4
        elif name == 'saddr':
            vals[name] = 0x7F
        elif name in ('row_mask', 'bank_mask'):
            vals[name] = 0xF
        elif name in ('dst_sel', 'src0_sel', 'src1_sel'):
            vals[name] = 6
        else:
            vals[name] = 0
    return vals


class Gen:
    def __init__(self, rj):
        self.spec = load_ir(rj)
        self.lay = {e.enc_name: Layout(e) for e in self.spec.inst_encodings}
        self.encv = enc_values(self.spec, self.lay)
        self.insts = [i for e in self.spec.inst_encodings for i in e.insts]
        self.lines = []

    def emit(self, seed, cat, words, n=None):
        words = [w & 0xFFFFFFFF for w in words][:4]
        n = len(words) if n is None else n
        self.lines.append(f'{seed} {cat} {n} ' + ' '.join(f'{w:08x}' for w in words))

    def ident(self, inst, lay):
        fixed = {'encoding': self.encv[lay.name], 'op': inst.opcode}
        if inst.required_flat_segment is not None:
            fixed['seg'] = inst.required_flat_segment
        return fixed

    def tail(self, r, words, total=4):
        """Random continuation words after the instruction (suffix independence)."""
        return words + [r.getrandbits(32) for _ in range(total - len(words))]

    def gen_cls(self, variants=5):
        for inst in self.insts:
            lay = self.lay[inst.enc_name]
            key = f'{inst.enc_name}.{inst.name}'
            fixed = self.ident(inst, lay)
            self.emit(f'cls:{key}:nice', 'cls', self.tail(rng_for(f'cls:{key}:nice'),
                                                          lay.pack(nice_fields(lay, fixed))))
            for k in range(variants):
                seed = f'cls:{key}:{k}'
                r = rng_for(seed)
                self.emit(seed, 'cls', self.tail(r, lay.pack(random_fields(r, lay, fixed))))

    def avail(self, inst):
        return set(inst.available_encodings or [])

    def gen_forms(self):
        for inst in self.insts:
            if inst.enc_name not in ('ENC_SOP1', 'ENC_SOP2', 'ENC_SOPC', 'ENC_VOP1', 'ENC_VOP2',
                                     'ENC_VOPC'):
                continue
            base = self.lay[inst.enc_name]
            fam = inst.enc_name[4:]
            key = f'{inst.enc_name}.{inst.name}'
            fixed = self.ident(inst, base)
            lit = self.lay[f'{fam}_INST_LITERAL']
            srcs = ['ssrc0', 'ssrc1'] if fam in ('SOP2', 'SOPC') else (['ssrc0'] if fam == 'SOP1' else ['src0'])
            reps = 3 if f'{fam}_INST_LITERAL' in self.avail(inst) else 1
            for k in range(reps):
                for s in srcs:
                    seed = f'lit:{key}:{s}:{k}'
                    r = rng_for(seed)
                    vals = random_fields(r, lit, dict(fixed, **{s: 255}))
                    self.emit(seed, 'lit', self.tail(r, lit.pack(vals)))
                if len(srcs) == 2:
                    seed = f'lit:{key}:both:{k}'
                    r = rng_for(seed)
                    self.emit(seed, 'lit', self.tail(r, lit.pack(random_fields(r, lit, dict(fixed, ssrc0=255, ssrc1=255)))))
            if not fam.startswith('VOP'):
                continue
            if fam != 'VOPC':
                dpp = self.lay[f'{fam}_VOP_DPP']
                reps = 6 if f'{fam}_VOP_DPP' in self.avail(inst) else 1
                for k in range(reps):
                    seed = f'dpp:{key}:{k}'
                    r = rng_for(seed)
                    vals = random_fields(r, dpp, dict(fixed, src0=250))
                    vals['dpp_ctrl'] = DPP_CTRLS[k] if k < 2 else (r.choice(DPP_CTRLS) if r.random() < 0.7 else r.getrandbits(9))
                    if k == 0:
                        vals.update(row_mask=0xF, bank_mask=0xF, bound_ctrl=0, src0_neg=0, src0_abs=0, src1_neg=0, src1_abs=0)
                    self.emit(seed, 'dpp', self.tail(r, dpp.pack(vals)))
            sdwa_names = [n for n in (f'{fam}_VOP_SDWA', f'{fam}_VOP_SDWA_SDST_ENC') if n in self.lay]
            supported = [n for n in sdwa_names if n in self.avail(inst)]
            for name in (supported or sdwa_names[:1]):
                sd = self.lay[name]
                reps = 6 if supported else 1
                for k in range(reps):
                    seed = f'sdwa:{key}:{name}:{k}'
                    r = rng_for(seed)
                    vals = random_fields(r, sd, dict(fixed, src0=249), sparse=True)
                    for f in ('dst_sel', 'src0_sel', 'src1_sel'):
                        if f in vals and r.random() < 0.85:
                            vals[f] = r.randrange(0, 7)
                    if k == 0:
                        for f, _o, _w in sd.fields:
                            if f not in fixed and f not in ('src0', 'vsrc0', 'vsrc1', 'vdst', 'sdst'):
                                vals[f] = 6 if f.endswith('_sel') else 0
                    self.emit(seed, 'sdwa', self.tail(r, sd.pack(vals)))

    def gen_impl(self):
        for inst in self.insts:
            if inst.enc_name in ('SOPK_INST_LITERAL', 'VOP2_INST_LITERAL'):
                lay = self.lay[inst.enc_name]
                for k in range(8):
                    seed = f'impl:{inst.name}:{k}'
                    r = rng_for(seed)
                    self.emit(seed, 'impl', self.tail(r, lay.pack(random_fields(r, lay, self.ident(inst, lay)))))

    def vop3p_word(self, r, op, extra=None, fixed=None):
        lay = self.lay['ENC_VOP3P']
        vals = random_fields(r, lay, dict({'encoding': self.encv['ENC_VOP3P'], 'op': op}, **(fixed or {})))
        if extra:
            vals.update(extra)
        return lay.pack(vals)

    def mfma_words(self, r, op, fixed):
        lay = self.lay['VOP3P_MFMA']
        vals = random_fields(r, lay, dict({'encoding': self.encv['ENC_VOP3P'], 'op': op}, **fixed))
        return lay.pack(vals)

    def gen_x2(self):
        legal = list(range(240, 249)) + list(range(256, 512))
        for k in range(160):
            seed = f'x2:{k}'
            r = rng_for(seed)
            op2 = 45 + (k % 2)
            s0 = r.choice(legal)
            s1 = r.choice(legal)
            abid2, cbsz, blgp = 1, r.randrange(0, 5), r.randrange(0, 5)
            variant = k // 2
            op_pre = 44
            enc2 = self.encv['ENC_VOP3P']
            if variant >= 40:  # invalid combinations
                bad = variant % 8
                if bad == 0:
                    s0 = r.choice(list(range(0, 240)) + list(range(249, 256)))
                elif bad == 1:
                    s1 = r.choice(list(range(0, 240)) + list(range(249, 256)))
                elif bad == 2:
                    cbsz = r.randrange(5, 8)
                elif bad == 3:
                    blgp = r.randrange(5, 8)
                elif bad == 4:
                    abid2 = r.choice([0, 2, 3, 15])
                elif bad == 5:
                    op2 = r.choice([44, 47, 53, 0, 127])
                elif bad == 6:
                    enc2 = r.choice([0, 422, 416, 511])
                else:
                    op_pre = r.choice([43, 45, 46])
            w01 = self.vop3p_word(r, op_pre, {'src0': s0, 'src1': s1})
            w23 = self.mfma_words(r, op2, {'abid': abid2, 'cbsz': cbsz, 'blgp': blgp})
            lay = self.lay['VOP3P_MFMA']
            if enc2 != self.encv['ENC_VOP3P']:
                w23[0] = (w23[0] & 0x007FFFFF) | (enc2 << 23)
            self.emit(seed, 'x2', w01 + w23)

    def gen_mfma8(self):
        for op in (45, 46):
            for k in range(40):
                seed = f'mfma8:{op}:{k}'
                r = rng_for(seed)
                fixed = {'abid': 0 if k < 20 else r.randrange(0, 16),
                         'cbsz': r.randrange(0, 5) if k % 4 else r.randrange(0, 8),
                         'blgp': r.randrange(0, 5) if k % 3 else r.randrange(0, 8)}
                self.emit(seed, 'mfma8', self.tail(r, self.mfma_words(r, op, fixed)))

    def gen_flat_mubuf(self):
        for inst in self.insts:
            lay = self.lay[inst.enc_name]
            if inst.enc_name == 'ENC_FLAT':
                for seg in range(4):
                    for k in range(2):
                        seed = f'flat:{inst.name}:{seg}:{k}'
                        r = rng_for(seed)
                        fixed = {'encoding': self.encv['ENC_FLAT'], 'op': inst.opcode, 'seg': seg}
                        vals = nice_fields(lay, fixed) if k == 0 else random_fields(r, lay, fixed)
                        if k == 0 and seg == 2:
                            vals['saddr'] = 2 * r.randrange(0, 50)
                        self.emit(seed, 'flat', self.tail(r, lay.pack(vals)))
            if inst.enc_name == 'ENC_MUBUF':
                for k in range(2):
                    seed = f'mubuf:{inst.name}:{k}'
                    r = rng_for(seed)
                    fixed = {'encoding': self.encv['ENC_MUBUF'], 'op': inst.opcode, 'lds': 1}
                    self.emit(seed, 'mubuf', self.tail(r, lay.pack(random_fields(r, lay, fixed))))

    def gen_opsweep(self):
        for enc in self.spec.inst_encodings:
            if enc.enc_name not in self.encv or not enc.enc_name.startswith('ENC_'):
                continue
            lay = self.lay[enc.enc_name]
            opw = dict((n, w) for n, _o, w in lay.fields).get('op')
            if opw is None:
                continue
            for op in range(1 << opw):
                for k in range(2):
                    seed = f'opsweep:{enc.enc_name}:{op}:{k}'
                    r = rng_for(seed)
                    fixed = {'encoding': self.encv[enc.enc_name], 'op': op}
                    vals = nice_fields(lay, fixed) if k == 0 else random_fields(r, lay, fixed)
                    self.emit(seed, 'opsweep', self.tail(r, lay.pack(vals)))

    def gen_prim(self):
        for idx in range(512):
            for k in range(4):
                seed = f'prim:{idx}:{k}'
                r = rng_for(seed)
                w0 = (idx << 23) | (r.getrandbits(23) if k else 0)
                self.emit(seed, 'prim', [w0] + [r.getrandbits(32) for _ in range(3)])

    def gen_rfield(self, count=6000):
        for k in range(count):
            seed = f'rfield:{k}'
            r = rng_for(seed)
            inst = r.choice(self.insts)
            lay = self.lay[inst.enc_name]
            fam = inst.enc_name[4:]
            if fam in ('VOP1', 'VOP2', 'VOPC', 'SOP1', 'SOP2', 'SOPC') and r.random() < 0.5:
                alts = [n for n in self.lay if n.startswith(fam + '_') and self.lay[n].bits == 64]
                lay = self.lay[r.choice(alts)]
            vals = {n: r.getrandbits(w) for n, _o, w in lay.fields}
            vals.update(self.ident(inst, lay))
            self.emit(seed, 'rfield', self.tail(r, lay.pack(vals)))

    def gen_rand(self, count=8000):
        for k in range(count):
            seed = f'rand:{k}'
            r = rng_for(seed)
            self.emit(seed, 'rand', [r.getrandbits(32) for _ in range(4)])

    def gen_trunc(self):
        # Short windows of every case emitted so far whose words beyond the first may matter.
        # An empty window (n = 0) is the same case for every input; keep a few.
        base = [ln.split() for ln in self.lines if ln.split()[1] in ('cls', 'lit', 'dpp', 'sdwa', 'impl', 'x2', 'mfma8')]
        empty = 0
        for parts in base:
            seed, cat, words = parts[0], parts[1], parts[3:]
            if cat == 'cls' and not seed.endswith(':nice'):
                continue
            start = 0 if empty < 8 else 1
            empty += 1
            for n in range(start, 4):
                if cat != 'x2' and n > 1:
                    break
                self.emit(f'trunc:{n}:{seed}', 'trunc', [int(w, 16) for w in words], n=n)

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
                    for text in gfx950_texts(blob):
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


def gfx950_texts(blob):
    """The .text sections of every gfx950 AMDGPU ELF embedded in `blob` (raw or bundled)."""
    out = []
    i = 0
    while True:
        i = blob.find(b'\x7fELF', i)
        if i < 0:
            return out
        try:
            if blob[i + 4] == 2 and struct.unpack_from('<H', blob, i + 18)[0] == 224 and \
                    struct.unpack_from('<I', blob, i + 48)[0] & 0xFF == 0x4F:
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
    g.gen_forms()
    g.gen_impl()
    g.gen_x2()
    g.gen_mfma8()
    g.gen_flat_mubuf()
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
    print(f'gen_inputs: {len(g.lines)} cases, {ntext} gfx950 .text sections:', ' '.join(f'{k}={v}' for k, v in sorted(cats.items())))


if __name__ == '__main__':
    main(sys.argv)
