// SPDX-License-Identifier: MIT
#include "values.h"

#include <algorithm>

namespace isarec5 {
namespace {

std::vector<uint64_t> f32_table() {
  return {
      0x00000000, 0x80000000,                         // +-0
      0x7f800000, 0xff800000,                         // +-inf
      0x7fc00000, 0xffc00000, 0x7fc12345, 0x7fffffff, // qNaN, -qNaN, payloads
      0x7f800001, 0xff800001, 0x7fa00000, 0x7fbfffff, // sNaN with payloads
      0x00000001, 0x80000001, 0x007fffff, 0x807fffff, // denormal min/max
      0x00400000,                                     // mid denormal
      0x00800000, 0x80800000, 0x7f7fffff, 0xff7fffff, // normal min/max
      0x3f800000, 0xbf800000, 0x40000000, 0x3f000000, // +-1, 2, 0.5
      0x3f800001, 0x3f7fffff, 0x3effffff, 0x3f000001, // ulps next to 1 and 0.5
      0x3fc00000, 0x40200000, 0xbfc00000,             // 1.5, 2.5, -1.5 (ties)
      0x4b000000, 0x4affffff, 0x4b000001, 0x4b800000, // 2^23 neighbourhood (integer grid)
      0x4f000000, 0x4effffff, 0xcf000000, 0xcf000001, // +-2^31 (i32 conversion edges)
      0x4f800000, 0x4f7fffff,                         // 2^32 (u32 edge)
      0x477fe000, 0x477ff000, 0x47800000,             // f16 max, f16 overflow round, 2^16
      0x33000000, 0x387fc000, 0x38800000,             // f16 denormal/normal boundaries
      0x40490fdb, 0x3e22f983,                         // pi, 1/(2pi)
      0x55555555, 0xaaaaaaaa, 0xffffffff, 0x0000ffff, 0xffff0000};
}

std::vector<uint64_t> f16_table() {
  return {0x0000, 0x8000, 0x7c00, 0xfc00, 0x7e00, 0xfe00, 0x7e55, 0x7fff, 0x7c01,
          0xfc01, 0x7d00, 0x7dff, 0x0001, 0x8001, 0x03ff, 0x83ff, 0x0200, 0x0400,
          0x8400, 0x7bff, 0xfbff, 0x3c00, 0xbc00, 0x4000, 0x3800, 0x3c01, 0x3bff,
          0x37ff, 0x3e00, 0x4100, 0x6800, 0x67ff, 0x7800, 0x5bff, 0x4248, 0x3118,
          0x5555, 0xaaaa, 0xffff};
}

std::vector<uint64_t> bf16_table() {
  return {0x0000, 0x8000, 0x7f80, 0xff80, 0x7fc0, 0xffc0, 0x7fc1, 0x7fff, 0x7f81, 0xff81,
          0x7fa0, 0x0001, 0x8001, 0x007f, 0x807f, 0x0080, 0x8080, 0x7f7f, 0xff7f, 0x3f80,
          0xbf80, 0x4000, 0x3f00, 0x3f81, 0x3f7f, 0x3fc0, 0x4b00, 0x4f00, 0xcf00, 0x5555,
          0xaaaa, 0xffff};
}

std::vector<uint64_t> f64_table() {
  return {0x0000000000000000, 0x8000000000000000, 0x7ff0000000000000, 0xfff0000000000000,
          0x7ff8000000000000, 0xfff8000000000000, 0x7ff8000012345678, 0x7fffffffffffffff,
          0x7ff0000000000001, 0xfff0000000000001, 0x7ff4000000000000, 0x7ff7ffffffffffff,
          0x0000000000000001, 0x8000000000000001, 0x000fffffffffffff, 0x800fffffffffffff,
          0x0008000000000000, 0x0010000000000000, 0x8010000000000000, 0x7fefffffffffffff,
          0xffefffffffffffff, 0x3ff0000000000000, 0xbff0000000000000, 0x4000000000000000,
          0x3fe0000000000000, 0x3ff0000000000001, 0x3fefffffffffffff, 0x3ff8000000000000,
          0x4004000000000000, 0x4330000000000000, 0x432fffffffffffff, 0x41e0000000000000,
          0x41dfffffffc00000, 0xc1e0000000000000, 0xc1e0000000200000, 0x41f0000000000000,
          0x47efffffe0000000, 0x47effffff0000000, 0x36a0000000000000, 0x3810000000000000,
          0x400921fb54442d18, 0x5555555555555555, 0xaaaaaaaaaaaaaaaa, 0xffffffffffffffff,
          0x00000000ffffffff, 0xffffffff00000000};
}

std::vector<uint64_t> i32_table() {
  return {0x00000000, 0x00000001, 0xffffffff, 0x7fffffff, 0x80000000, 0x80000001, 0x7ffffffe,
          0x00000002, 0xfffffffe, 0x55555555, 0xaaaaaaaa, 0x0000ffff, 0x00010000, 0xffff0000,
          0x00007fff, 0x00008000, 0xffff8000, 0xffff7fff, 0x000000ff, 0x00000080, 0xffffff80,
          0x0000001f, 0x00000020, 0x00000021, 0x0000003f, 0x00000040, 0x00ffffff, 0x00800000,
          0xff800000, 0x007fffff, 0x01000000, 0x0f0f0f0f, 0xf0f0f0f0, 0x12345678, 0x3f800000,
          0xdeadbeef, 0x00000003, 0x00000007, 0x0000000f, 0x0000001e};
}

std::vector<uint64_t> i16_table() {
  return {0x0000, 0x0001, 0xffff, 0x7fff, 0x8000, 0x8001, 0x7ffe, 0x0002, 0xfffe, 0x5555,
          0xaaaa, 0x00ff, 0xff00, 0x0080, 0xff80, 0x007f, 0x000f, 0x0010, 0x0011, 0x001f,
          0x3c00, 0x1234};
}

std::vector<uint64_t> i64_table() {
  return {0x0000000000000000, 0x0000000000000001, 0xffffffffffffffff, 0x7fffffffffffffff,
          0x8000000000000000, 0x8000000000000001, 0x7ffffffffffffffe, 0x00000000ffffffff,
          0xffffffff00000000, 0x0000000100000000, 0x00000000fffffffe, 0x0000000080000000,
          0xffffffff80000000, 0x000000007fffffff, 0x5555555555555555, 0xaaaaaaaaaaaaaaaa,
          0x000000000000003f, 0x0000000000000040, 0x0000000000000020, 0x000000000000001f,
          0x0123456789abcdef, 0x3ff0000000000000};
}

std::vector<uint64_t> all_codes(unsigned bits) {
  std::vector<uint64_t> t(size_t{1} << bits);
  for (size_t i = 0; i < t.size(); ++i)
    t[i] = i;
  return t;
}

std::vector<uint64_t> i24_table() {
  return {0x000000, 0x000001, 0xffffff, 0x7fffff, 0x800000, 0x800001, 0x7ffffe, 0x555555,
          0xaaaaaa, 0x00ffff, 0x010000, 0xff0000, 0x000fff, 0x001000, 0xfff000, 0x000002,
          0xfffffe, 0x7fff80, 0x123456};
}

} // namespace

const std::vector<uint64_t> &sweep_table(Elem e) {
  static const std::vector<uint64_t> f32 = f32_table(), f16 = f16_table(), bf16 = bf16_table(),
                                     f64 = f64_table(), i32 = i32_table(), i16 = i16_table(),
                                     i64 = i64_table(), c8 = all_codes(8), c6 = all_codes(6),
                                     c4 = all_codes(4), i24 = i24_table();
  switch (e) {
  case Elem::F32:
    return f32;
  case Elem::F16:
    return f16;
  case Elem::BF16:
    return bf16;
  case Elem::F64:
    return f64;
  case Elem::I16:
    return i16;
  case Elem::I64:
    return i64;
  case Elem::I8:
  case Elem::FP8:
  case Elem::BF8:
    return c8;
  case Elem::FP6:
    return c6;
  case Elem::FP4:
  case Elem::I4:
    return c4;
  case Elem::I24:
    return i24;
  case Elem::B32:
  case Elem::I32:
    return i32;
  }
  return i32;
}

ValueFormat parse_format(const std::string &fmt, unsigned size_bits) {
  ValueFormat f;
  f.name = fmt;
  std::string n = fmt.rfind("FMT_NUM_", 0) == 0 ? fmt.substr(8) : fmt;
  f.name = n;
  unsigned count = 1;
  if (n.rfind("PK", 0) == 0) {
    const size_t us = n.find('_');
    count = static_cast<unsigned>(std::stoul(n.substr(2, us - 2)));
    n = n.substr(us + 1);
  }
  // gfx1250 WMMA/SWMMAC matrix formats (FMT_WMMA_AB_16X128_FP8, FMT_WMMA_DC_16X16_F32, ...):
  // the element type is the last component; IU8/IU4 are integer bytes/nibbles; the index sets
  // of SWMMAC are 32-bit words.
  if (n.rfind("FMT_WMMA_", 0) == 0) {
    n = n.substr(n.rfind('_') + 1);
    if (n == "IU8")
      n = "I8";
    else if (n == "IU4")
      n = "I4";
    else if (n == "SET" || n == "SET2")
      n = "B32";
  } else if (n == "PK4_IU8" || n == "IU8") {
    n = "I8";
  } else if (n == "IU4") {
    n = "I4";
  }
  struct E {
    const char *name;
    Elem e;
    unsigned bits;
  };
  static const E table[] = {
      {"F16", Elem::F16, 16},   {"BF16", Elem::BF16, 16}, {"F32", Elem::F32, 32},
      {"F64", Elem::F64, 64},   {"I16", Elem::I16, 16},   {"U16", Elem::I16, 16},
      {"B16", Elem::I16, 16},   {"I32", Elem::I32, 32},   {"U32", Elem::I32, 32},
      {"B32", Elem::B32, 32},   {"M64", Elem::I64, 64},   {"I64", Elem::I64, 64},
      {"U64", Elem::I64, 64},   {"B64", Elem::I64, 64},   {"I8", Elem::I8, 8},
      {"U8", Elem::I8, 8},      {"B8", Elem::I8, 8},      {"FP8", Elem::FP8, 8},
      {"BF8", Elem::BF8, 8},    {"FP6", Elem::FP6, 6},    {"BF6", Elem::FP6, 6},
      {"FP4", Elem::FP4, 4},    {"I4", Elem::I4, 4},      {"U4", Elem::I4, 4},
      {"I24", Elem::I24, 24},   {"U24", Elem::I24, 24},   {"B128", Elem::B32, 32},
  };
  f.elem = Elem::B32;
  f.elem_bits = 32;
  for (const E &e : table)
    if (n == e.name) {
      f.elem = e.e;
      f.elem_bits = e.bits;
    }
  unsigned total = size_bits ? size_bits : f.elem_bits * count;
  f.dwords = std::max(1u, (total + 31) / 32);
  return f;
}

void lane_value(const ValueFormat &f, uint64_t c, unsigned role, bool random, Rng &rng,
                uint32_t *out) {
  for (unsigned d = 0; d < f.dwords; ++d)
    out[d] = 0;
  if (random) {
    for (unsigned d = 0; d < f.dwords; ++d)
      out[d] = rng.u32();
    return;
  }
  const std::vector<uint64_t> &t = sweep_table(f.elem);
  const uint64_t n = t.size();
  // Element k of role j takes table index (c + (j + 4 k) * (c / n)) mod n: every element cycles
  // through the whole table every n counter steps, and in block b = c / n role 1 is shifted by b
  // against role 0, so roles 0 and 1 meet every value pair within n * n steps.
  auto pick = [&](unsigned k) { return t[(c + uint64_t{role + 4 * k} * (c / n)) % n]; };
  if (f.elem_bits == 64) {
    for (unsigned d = 0; d < f.dwords; d += 2) {
      const uint64_t v = pick(d / 2);
      out[d] = static_cast<uint32_t>(v);
      if (d + 1 < f.dwords)
        out[d + 1] = static_cast<uint32_t>(v >> 32);
    }
    return;
  }
  // 32-bit and narrower elements: pack 32 / elem_bits elements per dword (24-bit and 6-bit
  // elements use their container: one 24-bit element per dword, 6-bit elements in a byte-free
  // bit stream).
  if (f.elem == Elem::FP6) {
    unsigned bit = 0, k = 0;
    const unsigned total = f.dwords * 32;
    while (bit + 6 <= total) {
      const uint64_t v = pick(k++) & 0x3f;
      for (unsigned b = 0; b < 6; ++b, ++bit)
        if (v >> b & 1)
          out[bit / 32] |= 1u << (bit % 32);
    }
    return;
  }
  const unsigned per = f.elem_bits >= 24 ? 1 : 32 / f.elem_bits;
  unsigned k = 0;
  for (unsigned d = 0; d < f.dwords; ++d) {
    uint32_t w = 0;
    for (unsigned e = 0; e < per; ++e) {
      const uint64_t v = pick(k++);
      const unsigned bits = f.elem_bits >= 24 ? 32 : f.elem_bits;
      w |= static_cast<uint32_t>(v & ((bits == 32) ? 0xffffffffull : ((1ull << bits) - 1)))
           << (e * bits);
    }
    // A 16-bit scalar operand occupies the low half; its high half still gets table values so
    // op_sel and SDWA word selects read meaningful data.
    out[d] = w;
  }
}

unsigned sweep_phases(const std::vector<ValueFormat> &srcs, bool vector, unsigned cap) {
  uint64_t n = 1;
  for (const ValueFormat &f : srcs)
    n = std::max<uint64_t>(n, sweep_table(f.elem).size());
  const unsigned lanes = vector ? kLanes : 1;
  uint64_t need = (n + lanes - 1) / lanes;
  if (srcs.size() >= 2)
    need = std::max<uint64_t>(need, (n * n + lanes - 1) / lanes);
  return static_cast<unsigned>(std::min<uint64_t>(std::max<uint64_t>(need, 1), cap));
}

} // namespace isarec5
