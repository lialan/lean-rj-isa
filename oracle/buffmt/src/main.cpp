// SPDX-License-Identifier: MIT
/// @file main.cpp
/// @brief Direct buffer-format oracle (docs/buffmt.md): calls the pinned rocjitsu buffer-format
/// functions on generated inputs and writes one JSONL record per batch.
///
///   buffmt record --kind KIND --seed HEX --corpus ID --out FILE
///   buffmt kinds
///
/// Kinds (each record carries "set": "b" boundary, "x" exhaustive, "r" seeded random):
///   decode   decode_buffer_format / buffer_format_bytes over format ids, every numbering
///   f16      util::f16_to_f32 over all 65536 halves
///   f32to16  util::f32_to_f16 and util::f32_to_f16_rtz
///   unorm    hwfloat::unorm_from_f32 for widths 2, 8, 10, 16
///   ucomp    unpack_buffer_component per (width, number)
///   load     unpack_buffer_format per (numbering, format, selectors): texels to register values
///   store    pack_buffer_format per (numbering, format, selectors, components): values to bytes
///   prep     prepare_buffer_format on a gfx950 wave (V# word 3, explicit format, components)
///   cload    complete_buffer_format_load (64 lanes) after prepare, on gfx950 and gfx908 CUs
///   cstore   capture_buffer_format_store (64 lanes) after prepare
#include "rocjitsu/isa/arch/amdgpu/shared/addr_calc_buffer.h"
#include "rocjitsu/isa/arch/amdgpu/shared/hwfloat/unorm.h"
#include "rocjitsu/isa/target_registry.h"
#include "rocjitsu/vm/amdgpu/buffer_format.h"
#include "rocjitsu/vm/amdgpu/buffer_format_detail.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/gpu_memory.h"
#include "rocjitsu/vm/amdgpu/l2_cache.h"
#include "rocjitsu/vm/amdgpu/mem_state.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"
#include "util/data_types.h"
#include "util/diagnostic.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace rocjitsu;
using amdgpu::BufferFormat;
using amdgpu::BufferFormatEncoding;
using amdgpu::BufferNumberFormat;
using amdgpu::ComputeUnitCore;
using amdgpu::Wavefront;
using Number = BufferNumberFormat;

namespace {

// ---------------------------------------------------------------- utilities

struct Rng {
  uint64_t s;
  uint64_t next() {
    uint64_t z = (s += 0x9e3779b97f4a7c15ull);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
  }
  uint32_t u32() { return static_cast<uint32_t>(next()); }
  uint32_t below(uint32_t n) { return n ? static_cast<uint32_t>(next() % n) : 0; }
  bool chance(unsigned pct) { return below(100) < pct; }
};

uint32_t f2u(float f) { return std::bit_cast<uint32_t>(f); }
float u2f(uint32_t u) { return std::bit_cast<float>(u); }
uint32_t mask_of(uint32_t w) { return w >= 32 ? ~0u : (1u << w) - 1; }

std::string hex(uint64_t v, unsigned digits) {
  static const char *d = "0123456789abcdef";
  std::string s(digits, '0');
  for (unsigned i = 0; i < digits; ++i)
    s[digits - 1 - i] = d[(v >> (4 * i)) & 15];
  return s;
}
std::string hexq(uint64_t v, unsigned digits) { return "\"0x" + hex(v, digits) + "\""; }
std::string bytes_hex(const uint8_t *p, size_t n) {
  std::string s;
  s.reserve(2 * n);
  for (size_t i = 0; i < n; ++i)
    s += hex(p[i], 2);
  return s;
}
template <class T> std::string list(const std::vector<T> &v) {
  std::string s = "[";
  for (size_t i = 0; i < v.size(); ++i) {
    if (i)
      s += ",";
    s += std::to_string(v[i]);
  }
  return s + "]";
}
std::string lanes_hex(const std::array<uint32_t, 64> &l) {
  std::string s;
  for (uint32_t w : l)
    s += hex(w, 8);
  return s;
}

void dedupe(std::vector<uint32_t> &v) {
  std::set<uint32_t> seen;
  std::vector<uint32_t> out;
  for (uint32_t x : v)
    if (seen.insert(x).second)
      out.push_back(x);
  v = out;
}

// Neighbours of a float encoding (k ulps up and down, same sign region; skips NaN/inf wrap).
void add_ulps(std::vector<uint32_t> &v, float f, int k) {
  float lo = f, hi = f;
  v.push_back(f2u(f));
  for (int i = 0; i < k; ++i) {
    lo = std::nextafter(lo, -INFINITY);
    hi = std::nextafter(hi, INFINITY);
    v.push_back(f2u(lo));
    v.push_back(f2u(hi));
  }
}

const std::vector<uint32_t> &f32_specials() {
  static const std::vector<uint32_t> v = {
      0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000,
      0x80800000, 0x3f800000, 0xbf800000, 0x3f000000, 0xbf000000, 0x40000000, 0xc0000000,
      0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001,
      0xff800001, 0x7fa00000, 0x7fbfffff, 0x7fffffff, 0xffffffff, 0x7f802000, 0x7f801fff,
      0xff801fff, 0x7fc00001, 0x3f7fffff, 0x3f800001, 0xbf7fffff, 0xbf800001, 0x33800000,
      0x33000000, 0x33000001, 0x32ffffff, 0x33400000, 0x33c00000, 0x38800000, 0x387fe000,
      0x387fffff, 0x38000000, 0x477fe000, 0x477fefff, 0x477ff000, 0x477ff001, 0x477fffff,
      0x47800000, 0xc77ff000, 0x3f801000, 0x3f803000, 0x3f800fff, 0x3f801001, 0x4f800000,
      0x4f7fffff, 0x4f000000, 0xcf000000, 0xcf000001, 0x4effffff, 0x4b800000, 0x4b800001,
      0x4b7fffff, 0x3effffff, 0x3f000001, 0x3e800000, 0x40400000, 0xc0400000, 0x3fc00000,
      0xbfc00000, 0x42fe0000, 0x437f0000, 0x477fff00, 0xbf000001, 0x80400000, 0x00400000};
  return v;
}

const std::vector<uint32_t> &f16_specials() {
  static const std::vector<uint32_t> v = {
      0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff, 0x0400, 0x8400, 0x3c00, 0xbc00, 0x3800,
      0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7c01, 0xfc01, 0x7e00, 0xfe00, 0x7dff, 0x7fff, 0xffff,
      0x0200, 0x3bff, 0x3c01, 0x5555, 0xd555, 0x4000, 0xc000};
  return v;
}

// ---------------------------------------------------------------- value sets

/// Raw channel bits a load reads: boundaries of the width and of the number kind.
std::vector<uint32_t> load_raw(uint32_t w, Number n) {
  const uint32_t m = mask_of(w), h = w ? 1u << (w - 1) : 0;
  std::vector<uint32_t> v = {0, 1, 2, 3, m, m - 1, m - 2, h, h - 1, h + 1, h - 2, h + 2};
  if (w == 32)
    for (uint32_t x : {0x00ffffffu, 0x01000000u, 0x01000001u, 0x01000002u, 0x01000003u,
                       0x7fffffbfu, 0x7fffffc0u, 0x7fffffc1u, 0x7fffff7fu, 0xffffff7fu,
                       0xffffff80u, 0xffffff81u, 0x80000040u, 0x80000041u, 0x8000007fu,
                       0x80000080u, 0x80000081u, 0xffffffbfu, 0xffffffc0u})
      v.push_back(x);
  if (w >= 16)
    for (uint32_t x : {0x7fffu, 0x8000u, 0x8001u, 0xffffu, 0x10000u, 0xff00u})
      v.push_back(x);
  if (n == Number::Float) {
    if (w == 32)
      for (uint32_t x : f32_specials())
        v.push_back(x);
    if (w == 16)
      for (uint32_t x : f16_specials())
        v.push_back(x);
    if (w == 10 || w == 11) {
      const uint32_t mb = w - 5, mm = mask_of(mb);
      for (uint32_t x : {1u, mm, 1u << mb, (1u << mb) | 1, 15u << mb, (15u << mb) | 1,
                         (30u << mb) | mm, 30u << mb, 31u << mb, (31u << mb) | 1,
                         (31u << mb) | (1u << (mb - 1)), (31u << mb) | mm, 14u << mb})
        v.push_back(x);
    }
  }
  std::vector<uint32_t> out;
  for (uint32_t x : v)
    if (x <= m)
      out.push_back(x);
  dedupe(out);
  return out;
}

/// The float nearest to a double (nearest even), and its neighbours.
void around(std::vector<uint32_t> &v, double d, int k = 2) { add_ulps(v, static_cast<float>(d), k); }

/// Register values a store converts: boundaries of the width and number kind, as integers or
/// FP32 encodings (clamp points, rounding ties, overflow, NaN/inf/denormals).
std::vector<uint32_t> store_in(uint32_t w, Number n) {
  std::vector<uint32_t> v;
  const uint32_t m = mask_of(w), h = w ? 1u << (w - 1) : 0;
  if (n == Number::Uint || n == Number::Sint) {
    v = {0, 1, 2, 3, m - 1, m, m + 1, h - 1, h, h + 1, 0u - h, 0u - h - 1, 0u - h + 1,
         ~0u, ~0u - 1, 0x7fffffff, 0x80000000, 0x7fff, 0x8000, 0xffff, 0x10000, 0xffff7fff,
         0xffff8000, 0x7f, 0x80, 0xff, 0x100, 0xffffff80, 0xffffff7f, 0x3ff, 0x400, 0x7ff, 0x800,
         0x1ff, 0x200, 0xfffffe00, 0xfffffdff, 0xfffffc00, 0xfffffbff};
    dedupe(v);
    return v;
  }
  v = f32_specials();
  if (n == Number::Float && w == 32) {
    dedupe(v);
    return v;
  }
  if (n == Number::Unorm) {
    const double md = m;
    for (double k : {0.0, 1.0, 2.0, std::floor(md / 2), std::floor(md / 2) + 1, md - 2, md - 1, md}) {
      around(v, k / md);
      around(v, (k + 0.5) / md);
    }
    around(v, std::ldexp(1.0, -static_cast<int>(w) - 1));
    around(v, std::ldexp(1.0, -static_cast<int>(w) - 2));
    if (w == 32) {
      // Products that round (in double) onto or next to a tie.
      for (double k : {1.0e9, 2147483647.0, 3.0e9, 4294967000.0, 12345.0})
        around(v, (k + 0.5) / md, 4);
    }
  } else if (n == Number::Snorm) {
    const double md = mask_of(w - 1);
    for (double k : {-md, -md + 1, -1.0, 0.0, 1.0, md - 1, md, std::floor(md / 2)}) {
      around(v, k / md);
      around(v, (k + 0.5) / md);
      around(v, (k - 0.5) / md);
    }
    if (w == 32)
      for (double k : {1.0e9, 2147483000.0, -1.5e9})
        around(v, (k + 0.5) / md, 4);
  } else if (n == Number::Uscaled) {
    for (double k : {0.0, 1.0, 2.0, double(m) - 1, double(m), double(m) + 1, 16777216.0,
                     16777218.0, 2147483648.0}) {
      if (k > double(m) + 1)
        continue;
      around(v, k);
      around(v, k + 0.5);
      around(v, k - 0.5);
    }
  } else if (n == Number::Sscaled) {
    const double hd = h;
    for (double k : {-hd - 1, -hd, -hd + 1, -1.0, 0.0, 1.0, hd - 2, hd - 1, hd}) {
      around(v, k);
      around(v, k + 0.5);
      around(v, k - 0.5);
    }
  } else if (n == Number::Float && (w == 10 || w == 11)) {
    const int mb = static_cast<int>(w) - 5;
    const double maxf = std::ldexp(2.0 - std::ldexp(1.0, -mb), 15);
    around(v, maxf, 3);
    around(v, maxf + std::ldexp(1.0, 15 - mb - 1), 3); // max + half ulp
    around(v, 1.0 + std::ldexp(1.0, -mb - 1), 2);      // tie to even (down)
    around(v, 1.0 + 3 * std::ldexp(1.0, -mb - 1), 2);  // tie to even (up)
    around(v, std::ldexp(1.0, -14), 2);                // min normal
    around(v, std::ldexp(1.0, -14 - mb), 2);           // min denormal
    around(v, std::ldexp(1.0, -15 - mb), 2);           // half min denormal (tie to 0)
    around(v, 3 * std::ldexp(1.0, -15 - mb), 2);       // 1.5 min denormal (tie to 2)
    around(v, std::ldexp(1.0, -14) - std::ldexp(1.0, -15 - mb), 2);
    around(v, 65536.0, 1);
    around(v, 0.5, 1);
  }
  // Negations of everything (unsigned formats clamp them).
  const size_t k = v.size();
  for (size_t i = 0; i < k; ++i)
    v.push_back(v[i] ^ 0x80000000u);
  dedupe(v);
  return v;
}

/// Random register values for a store channel of kind n.
uint32_t store_random(Rng &r, Number n) {
  switch (r.below(4)) {
  case 0:
    return r.u32();
  case 1:
    return f2u(static_cast<float>(std::ldexp(static_cast<double>(r.u32()) / 4294967296.0, 0)));
  case 2:
    return f2u(static_cast<float>(2.0 * static_cast<double>(r.u32()) / 4294967296.0 - 1.0) *
               (n == Number::Uscaled || n == Number::Sscaled ? 70000.0f : 1.0f));
  default:
    return f2u(std::ldexp(static_cast<float>(r.u32() & 0xffffff) / 16777216.0f,
                          static_cast<int>(r.below(60)) - 40) *
               (r.chance(50) ? -1.0f : 1.0f));
  }
}

std::vector<uint32_t> rand_comps(Rng &r, Number n, uint32_t count) {
  std::vector<uint32_t> c;
  for (uint32_t i = 0; i < count; ++i)
    c.push_back(store_random(r, n));
  return c;
}

// ---------------------------------------------------------------- formats

struct Fmt {
  BufferFormatEncoding enc;
  uint32_t id;
  BufferFormat f;
};

uint32_t channels_of(const BufferFormat &f) {
  uint32_t c = 0;
  for (uint32_t w : f.widths)
    c += w != 0;
  return c;
}

/// Every valid format of every numbering (ids 0..127 for GFX9, 0..127 for the others).
std::vector<Fmt> valid_formats(bool gfx9_only = false) {
  std::vector<Fmt> out;
  for (auto enc : {BufferFormatEncoding::Gfx9, BufferFormatEncoding::Rdna1,
                   BufferFormatEncoding::Rdna2, BufferFormatEncoding::Gfx11}) {
    if (gfx9_only && enc != BufferFormatEncoding::Gfx9)
      continue;
    for (uint32_t id = 0; id < 128; ++id) {
      auto d = amdgpu::decode_buffer_format(id, enc);
      if (d.succeeded() && channels_of(d.value()))
        out.push_back({enc, id, d.value()});
    }
  }
  return out;
}

int enc_value(BufferFormatEncoding e) { return static_cast<int>(e); }

uint32_t typed_selectors(const BufferFormat &f) {
  uint32_t s = 0;
  for (uint32_t i = 0; i < channels_of(f); ++i)
    s |= (i + 4) << (3 * i);
  return s;
}

/// Write `width` bits of `value` at `offset` into a texel.
void put_bits(std::vector<uint8_t> &t, uint32_t offset, uint32_t width, uint32_t value) {
  for (uint32_t b = 0; b < width; ++b)
    if ((value >> b) & 1)
      t[(offset + b) / 8] |= static_cast<uint8_t>(1u << ((offset + b) % 8));
}

// ---------------------------------------------------------------- record writer

struct Out {
  std::ofstream f;
  std::string corpus;
  size_t n = 0;
  void rec(const std::string &kind, const char *set, const std::string &body) {
    f << "{\"v\":1,\"corpus\":\"" << corpus << "\",\"k\":\"" << kind << "\",\"set\":\"" << set
      << "\"," << body << "}\n";
    ++n;
  }
};

// ---------------------------------------------------------------- kinds

void kind_decode(Out &o, Rng &r) {
  for (auto enc : {BufferFormatEncoding::Gfx9, BufferFormatEncoding::Rdna1,
                   BufferFormatEncoding::Rdna2, BufferFormatEncoding::Gfx11}) {
    std::vector<uint32_t> ids;
    const uint32_t top = enc == BufferFormatEncoding::Gfx9 ? 512 : 256;
    for (uint32_t id = 0; id < top; ++id)
      ids.push_back(id);
    for (uint32_t x : {0x80000000u, 0xffffffffu, 0xfffffff0u, 0x100u, 0x1000u, 0x7fffffffu})
      ids.push_back(x);
    for (int i = 0; i < 26; ++i)
      ids.push_back(r.u32());
    for (size_t s = 0; s < ids.size(); s += 64) {
      std::string rs = "[", bs = "[", is = "[";
      for (size_t i = s; i < std::min(ids.size(), s + 64); ++i) {
        const auto d = amdgpu::decode_buffer_format(ids[i], enc);
        const auto b = amdgpu::buffer_format_bytes(ids[i], enc);
        if (i > s) {
          rs += ",";
          bs += ",";
          is += ",";
        }
        is += std::to_string(ids[i]);
        if (d.failed()) {
          rs += "null";
        } else {
          const auto &f = d.value();
          rs += "[" + std::to_string(f.widths[0]) + "," + std::to_string(f.widths[1]) + "," +
                std::to_string(f.widths[2]) + "," + std::to_string(f.widths[3]) + "," +
                std::to_string(static_cast<int>(f.number)) + "]";
        }
        bs += b.failed() ? "null" : std::to_string(b.value());
      }
      o.rec("decode", "b",
            "\"enc\":" + std::to_string(enc_value(enc)) + ",\"ids\":" + is + "],\"r\":" + rs +
                "],\"bytes\":" + bs + "]");
    }
  }
}

void kind_f16(Out &o, Rng &) {
  // Exhaustive; the chunks at zero, the subnormal/normal edge, one, the largest finite values,
  // infinity, the quiet-NaN edge and the last NaNs (both signs) are also the boundary set.
  const std::set<uint32_t> boundary = {0x0000, 0x03c0, 0x0400, 0x3c00, 0x7bc0, 0x7c00, 0x7e00,
                                       0x7fc0};
  for (uint32_t s = 0; s < 65536; s += 64) {
    std::vector<uint32_t> x, y;
    for (uint32_t h = s; h < s + 64; ++h) {
      x.push_back(h);
      y.push_back(f2u(util::f16_to_f32(static_cast<uint16_t>(h))));
    }
    o.rec("f16", boundary.count(s & 0x7fff) ? "b" : "x",
          "\"x\":" + list(x) + ",\"y\":" + list(y));
  }
}

void emit_f32to16(Out &o, const char *set, const std::vector<uint32_t> &xs) {
  for (size_t s = 0; s < xs.size(); s += 64) {
    std::vector<uint32_t> x, a, b;
    for (size_t i = s; i < std::min(xs.size(), s + 64); ++i) {
      x.push_back(xs[i]);
      a.push_back(util::f32_to_f16(u2f(xs[i])));
      b.push_back(util::f32_to_f16_rtz(u2f(xs[i])));
    }
    o.rec("f32to16", set, "\"x\":" + list(x) + ",\"rne\":" + list(a) + ",\"rtz\":" + list(b));
  }
}

void kind_f32to16(Out &o, Rng &r) {
  std::vector<uint32_t> b = f32_specials();
  // Every FP16 value's FP32 image and its neighbours / midpoints, around the subnormal range.
  for (uint32_t h = 0; h < 0x7c00; h += 37) {
    const float f = util::f16_to_f32(static_cast<uint16_t>(h));
    add_ulps(b, f, 1);
    add_ulps(b, -f, 1);
  }
  for (uint32_t e = 100; e < 145; ++e)
    for (uint32_t m : {0u, 1u, 0x1000u, 0x0fffu, 0x1001u, 0x3000u, 0x2000u, 0x7fffffu, 0x7fe000u,
                       0x7ff000u})
      b.push_back((e << 23) | m), b.push_back(0x80000000u | (e << 23) | m);
  dedupe(b);
  emit_f32to16(o, "b", b);
  std::vector<uint32_t> x;
  for (int i = 0; i < 64 * 512; ++i)
    x.push_back(r.u32());
  emit_f32to16(o, "r", x);
}

void kind_unorm(Out &o, Rng &r) {
  for (uint32_t w : {2u, 8u, 10u, 16u}) {
    std::vector<uint32_t> b = store_in(w, Number::Unorm);
    std::vector<uint32_t> x;
    for (int i = 0; i < 64 * 64; ++i)
      x.push_back(r.chance(50) ? r.u32() : f2u(static_cast<float>(r.u32()) / 4294967296.0f));
    for (int pass = 0; pass < 2; ++pass) {
      const auto &xs = pass ? x : b;
      for (size_t s = 0; s < xs.size(); s += 64) {
        std::vector<uint32_t> in, y;
        for (size_t i = s; i < std::min(xs.size(), s + 64); ++i) {
          in.push_back(xs[i]);
          y.push_back(amdgpu::hwfloat::unorm_from_f32(xs[i], w));
        }
        o.rec("unorm", pass ? "r" : "b",
              "\"w\":" + std::to_string(w) + ",\"x\":" + list(in) + ",\"y\":" + list(y));
      }
    }
  }
}

/// The (width, number) channel kinds the valid formats of every numbering contain.
std::vector<std::pair<uint32_t, Number>> channel_kinds() {
  std::set<std::pair<uint32_t, int>> s;
  for (const auto &f : valid_formats())
    for (uint32_t w : f.f.widths)
      if (w)
        s.insert({w, static_cast<int>(f.f.number)});
  std::vector<std::pair<uint32_t, Number>> out;
  for (auto [w, n] : s)
    out.push_back({w, static_cast<Number>(n)});
  return out;
}

void kind_ucomp(Out &o, Rng &r) {
  for (auto [w, n] : channel_kinds()) {
    auto emit = [&](const char *set, const std::vector<uint32_t> &xs) {
      for (size_t s = 0; s < xs.size(); s += 64) {
        std::vector<uint32_t> in, y;
        for (size_t i = s; i < std::min(xs.size(), s + 64); ++i) {
          in.push_back(xs[i]);
          y.push_back(amdgpu::unpack_buffer_component(xs[i], w, n));
        }
        o.rec("ucomp", set,
              "\"w\":" + std::to_string(w) + ",\"n\":" + std::to_string(static_cast<int>(n)) +
                  ",\"x\":" + list(in) + ",\"y\":" + list(y));
      }
    };
    emit("b", load_raw(w, n));
    std::vector<uint32_t> x;
    if (w <= 16) {
      for (uint32_t v = 0; v <= mask_of(w); ++v)
        x.push_back(v);
      emit("x", x);
    } else {
      for (int i = 0; i < 64 * 64; ++i)
        x.push_back(r.u32());
      emit("r", x);
    }
  }
}

std::string comps_json(const std::vector<std::vector<uint32_t>> &cs) {
  std::string s = "[";
  for (size_t i = 0; i < cs.size(); ++i)
    s += (i ? "," : "") + list(cs[i]);
  return s + "]";
}

/// Load direction: texels through unpack_buffer_format.
void kind_load(Out &o, Rng &r) {
  auto emit = [&](const char *set, const Fmt &f, uint32_t sel,
                  const std::vector<std::vector<uint8_t>> &ts) {
    for (size_t s = 0; s < ts.size(); s += 16) {
      std::string tj = "[", yj = "[";
      for (size_t i = s; i < std::min(ts.size(), s + 16); ++i) {
        const auto res = amdgpu::unpack_buffer_format(f.id, sel, ts[i], f.enc);
        tj += std::string(i > s ? "," : "") + "\"" + bytes_hex(ts[i].data(), ts[i].size()) + "\"";
        if (res.failed()) {
          yj += std::string(i > s ? "," : "") + "null";
        } else {
          const auto &v = res.value();
          yj += std::string(i > s ? "," : "") + "[" + std::to_string(v[0]) + "," +
                std::to_string(v[1]) + "," + std::to_string(v[2]) + "," + std::to_string(v[3]) + "]";
        }
      }
      o.rec("load", set,
            "\"enc\":" + std::to_string(enc_value(f.enc)) + ",\"id\":" + std::to_string(f.id) +
                ",\"sel\":" + std::to_string(sel) + ",\"t\":" + tj + "],\"y\":" + yj + "]");
    }
  };
  const uint32_t ident = 4 | (5 << 3) | (6 << 6) | (7 << 9);
  std::set<int> sel_done;
  for (const auto &f : valid_formats()) {
    const uint32_t size = f.f.byte_size();
    auto texel = [&](int fixed_ch, uint32_t fixed_v) {
      std::vector<uint8_t> t(size, 0);
      uint32_t off = 0;
      for (int i = 0; i < 4; ++i) {
        const uint32_t w = f.f.widths[i];
        if (w)
          put_bits(t, off, w, i == fixed_ch ? fixed_v : (r.u32() & mask_of(w)));
        off += w;
      }
      return t;
    };
    // Boundary: every channel through every raw boundary value; the empty texel.
    std::vector<std::vector<uint8_t>> ts = {{}};
    for (int ch = 0; ch < 4; ++ch)
      if (f.f.widths[ch])
        for (uint32_t v : load_raw(f.f.widths[ch], f.f.number))
          ts.push_back(texel(ch, v));
    emit("b", f, ident, ts);
    // Selectors (one format per channel count and integer kind): each field through 0..7
    // (others identity), and the empty texel.
    const bool integer = f.f.number == Number::Uint || f.f.number == Number::Sint;
    if (sel_done.insert(static_cast<int>(channels_of(f.f)) * 2 + (integer ? 1 : 0)).second)
      for (int fld = 0; fld < 4; ++fld)
        for (uint32_t v = 0; v < 8; ++v) {
          const uint32_t sel = (ident & ~(7u << (3 * fld))) | (v << (3 * fld));
          emit("b", f, sel, {texel(-1, 0), texel(-1, 0), {}});
        }
    // Random texels and selectors.
    std::vector<std::vector<uint8_t>> rt;
    for (int i = 0; i < 48; ++i)
      rt.push_back(texel(-1, 0));
    emit("r", f, ident, rt);
    for (int i = 0; i < 4; ++i)
      emit("r", f, r.below(4096), {texel(-1, 0), texel(-1, 0), texel(-1, 0), texel(-1, 0)});
  }
  // Invalid formats (failure) and the empty formats.
  for (auto enc : {BufferFormatEncoding::Gfx9, BufferFormatEncoding::Rdna1,
                   BufferFormatEncoding::Rdna2, BufferFormatEncoding::Gfx11})
    for (uint32_t id = 0; id < 256; ++id) {
      const auto d = amdgpu::decode_buffer_format(id, enc);
      if (d.succeeded() && channels_of(d.value()))
        continue;
      emit("b", {enc, id, {}}, ident, {std::vector<uint8_t>{0x12, 0x34, 0x56, 0x78}, {}});
    }
  // Every selector on one integer and one float 4-channel format.
  for (uint32_t id : {0x4cu /* 16x4 uint */, 0x7cu /* 16x4 float */})
    for (uint32_t sel = 0; sel < 4096; sel += 16) {
      std::vector<std::vector<uint8_t>> ts;
      for (uint32_t k = 0; k < 16; ++k) {
        std::vector<uint8_t> t(8);
        for (auto &b : t)
          b = static_cast<uint8_t>(r.u32());
        ts.push_back(t);
      }
      for (uint32_t k = 0; k < 16; ++k)
        emit("x", {BufferFormatEncoding::Gfx9, id, amdgpu::decode_buffer_format(id, BufferFormatEncoding::Gfx9).value()},
             sel + k, {ts[k]});
    }
}

/// Store direction: register values through pack_buffer_format.
void kind_store(Out &o, Rng &r) {
  auto emit = [&](const char *set, const Fmt &f, uint32_t sel, amdgpu::BufferStoreMissingChannel miss,
                  const std::vector<std::vector<uint32_t>> &cs) {
    const auto bytes = amdgpu::buffer_format_bytes(f.id, f.enc);
    const uint32_t size = bytes.succeeded() && bytes.value() ? bytes.value() : 4;
    for (size_t s = 0; s < cs.size(); s += 16) {
      std::vector<std::vector<uint32_t>> chunk(cs.begin() + s, cs.begin() + std::min(cs.size(), s + 16));
      std::string yj = "[";
      for (size_t i = 0; i < chunk.size(); ++i) {
        std::vector<uint8_t> out(size, 0xa5);
        const auto res = amdgpu::pack_buffer_format(f.id, sel, chunk[i], out, f.enc, miss);
        yj += std::string(i ? "," : "") +
              (res.failed() ? std::string("null") : "\"" + bytes_hex(out.data(), out.size()) + "\"");
      }
      o.rec("store", set,
            "\"enc\":" + std::to_string(enc_value(f.enc)) + ",\"id\":" + std::to_string(f.id) +
                ",\"sel\":" + std::to_string(sel) + ",\"miss\":" + std::to_string(static_cast<int>(miss)) +
                ",\"size\":" + std::to_string(size) + ",\"c\":" + comps_json(chunk) + ",\"y\":" + yj + "]");
    }
  };
  const auto zero = amdgpu::BufferStoreMissingChannel::Zero;
  const auto rep = amdgpu::BufferStoreMissingChannel::ReplicateFirst;
  std::set<int> sel_done;
  for (const auto &f : valid_formats()) {
    const uint32_t ch = channels_of(f.f);
    const bool gfx11 = f.enc == BufferFormatEncoding::Gfx11;
    const Number pn = !gfx11 ? f.f.number
                      : f.f.number == Number::Uscaled ? Number::Unorm
                      : f.f.number == Number::Sscaled ? Number::Snorm
                                                      : f.f.number;
    const uint32_t typed = typed_selectors(f.f);
    auto randc = [&](uint32_t n) { return rand_comps(r, f.f.number, n); };
    // Boundary: every channel's slot through the channel kind's values.
    std::vector<std::vector<uint32_t>> cs;
    for (uint32_t slot = 0; slot < ch; ++slot)
      for (uint32_t x : store_in(f.f.widths[slot], pn)) {
        auto c = randc(ch);
        c[slot] = x;
        cs.push_back(c);
      }
    emit("b", f, typed, zero, cs);
    // Component counts 0..5 (failures at 0 and 5) with both missing-channel policies.
    for (auto miss : {zero, rep})
      emit("b", f, typed, miss, {randc(0), randc(1), randc(2), randc(3), randc(4), randc(5)});
    // Selectors (one format per numbering, channel count, single-FLOAT32 view and integer kind):
    // the measured special views, then each field through 0..7 (others typed).
    const bool f32 = ch == 1 && f.f.widths[0] == 32 && f.f.number == Number::Float;
    const bool integer = f.f.number == Number::Uint || f.f.number == Number::Sint;
    const int sel_key = static_cast<int>(enc_value(f.enc) * 100 + ch * 10) + (f32 ? 2 : 0) +
                        (integer ? 1 : 0);
    if (sel_done.insert(sel_key).second) {
      const uint32_t ident = 4 | (5 << 3) | (6 << 6) | (7 << 9);
      const uint32_t rev = 7 | (6 << 3) | (5 << 6) | (4 << 9);
      const uint32_t rgb = 4 | (5 << 3) | (6 << 6);
      const uint32_t bgra = 6 | (5 << 3) | (4 << 6) | (7 << 9);
      for (uint32_t sel : {ident, rev, rgb, rgb | (1u << 9), bgra, 4u << 9, 0u, ident | 0x1000u})
        for (auto miss : {zero, rep})
          emit("b", f, sel, miss, {randc(1), randc(ch), randc(4)});
      for (int fld = 0; fld < 4; ++fld)
        for (uint32_t v = 0; v < 8; ++v) {
          const uint32_t sel = (typed & ~(7u << (3 * fld))) | (v << (3 * fld));
          emit("b", f, sel, gfx11 ? rep : zero, {randc(1), randc(ch), randc(4)});
        }
    }
    // Random.
    std::vector<std::vector<uint32_t>> rc;
    for (int i = 0; i < 32; ++i)
      rc.push_back(randc(ch));
    emit("r", f, typed, zero, rc);
    for (int i = 0; i < 8; ++i)
      emit("r", f, r.below(4096), r.chance(50) ? zero : rep, {randc(1 + r.below(4)), randc(ch)});
  }
  // Invalid and empty formats.
  for (auto enc : {BufferFormatEncoding::Gfx9, BufferFormatEncoding::Rdna1,
                   BufferFormatEncoding::Rdna2, BufferFormatEncoding::Gfx11})
    for (uint32_t id = 0; id < 256; ++id) {
      const auto d = amdgpu::decode_buffer_format(id, enc);
      if (d.succeeded() && channels_of(d.value()))
        continue;
      emit("b", {enc, id, {}}, 4 | (5 << 3) | (6 << 6) | (7 << 9), zero, {{1, 2, 3, 4}});
    }
  // Every selector, for one format per (numbering, channel count) and the single FLOAT32 view.
  for (auto enc : {BufferFormatEncoding::Gfx9, BufferFormatEncoding::Rdna1,
                   BufferFormatEncoding::Rdna2, BufferFormatEncoding::Gfx11}) {
    std::set<std::pair<uint32_t, bool>> done;
    for (const auto &f : valid_formats()) {
      if (f.enc != enc)
        continue;
      const bool f32 = channels_of(f.f) == 1 && f.f.widths[0] == 32 && f.f.number == Number::Float;
      if (!done.insert({channels_of(f.f), f32}).second)
        continue;
      for (uint32_t sel = 0; sel < 4096; ++sel) {
        const uint32_t n = 1 + (sel % 4);
        emit("x", f, sel, sel & 1 ? rep : zero, {rand_comps(r, f.f.number, n)});
      }
    }
  }
}

// ---------------------------------------------------------------- CU-based kinds

struct Wave {
  std::unique_ptr<amdgpu::GpuMemory> mem;
  std::unique_ptr<amdgpu::L2Cache> l2;
  std::unique_ptr<ComputeUnitCore> cu;
  Wavefront *wf = nullptr;
  uint32_t sb = 0, vb = 0;
};

std::unique_ptr<Wave> make_wave(IsaFamily arch, decltype(ComputeUnitCore::Config{}.target) target,
                                uint32_t sgprs = 102,
                                uint32_t vgprs = 512) {
  auto w = std::make_unique<Wave>();
  w->mem = std::make_unique<amdgpu::GpuMemory>("buffmt");
  w->l2 = std::make_unique<amdgpu::L2Cache>("buffmt-l2");
  w->l2->set_backing_memory(w->mem.get());
  ComputeUnitCore::Config config{};
  config.arch = arch;
  config.target = target;
  config.num_wf_slots = 1;
  config.sgprs_per_wf = 112;
  config.vgprs_per_wf = 256;
  config.lds_size_kb = 64;
  config.memory_wait_diagnostics = amdgpu::MemoryWaitDiagnostics::Off;
  util::StringDiagnostic diag;
  w->cu = ComputeUnitCore::create("buffmt-cu", config, w->mem.get(), w->l2.get(),
                                  simdojo::ExecMode::FUNCTIONAL, diag.emitter());
  if (!w->cu) {
    std::fprintf(stderr, "CU create failed: %s\n", diag.message().c_str());
    std::exit(2);
  }
  w->wf = w->cu->dispatch_wf(0, 0x100000, sgprs, vgprs, 64);
  if (!w->wf) {
    std::fprintf(stderr, "dispatch failed\n");
    std::exit(2);
  }
  w->sb = w->wf->sgpr_alloc().base;
  w->vb = w->wf->vgpr_alloc().base;
  return w;
}

constexpr uint32_t kResource = 8; // s[8:11]

struct PrepCase {
  uint32_t word3 = 0;
  int format = -1;
  uint32_t comps = 1;
  bool load = true;
  bool d16 = false, hi = false;
  uint32_t resource = kResource;
  uint64_t exec = ~0ull;
};

const char *prepared_name(const util::FailureOr<bool> &p) {
  return p.failed() ? "failure" : p.value() ? "ready" : "skipped";
}

std::string state_json(const amdgpu::VectorMemState &d) {
  const auto &f = d.decoded_buffer_format;
  return "\"bf\":" + std::to_string(d.buffer_format) +
         ",\"benc\":" + std::to_string(static_cast<int>(d.buffer_format_encoding)) +
         ",\"bsel\":" + std::to_string(d.buffer_selectors) +
         ",\"bcomp\":" + std::to_string(d.buffer_components) + ",\"dec\":[" +
         std::to_string(f.widths[0]) + "," + std::to_string(f.widths[1]) + "," +
         std::to_string(f.widths[2]) + "," + std::to_string(f.widths[3]) + "," +
         std::to_string(static_cast<int>(f.number)) + "],\"es\":" + std::to_string(d.elem_size) +
         ",\"ne\":" + std::to_string(d.num_elems) + ",\"wfs\":" + std::to_string(d.wf_size) +
         ",\"execm\":" + hexq(d.exec_mask, 16);
}

std::string case_json(const PrepCase &c, bool backed) {
  return "\"w3\":" + hexq(c.word3, 8) + ",\"fmt\":" + std::to_string(c.format) +
         ",\"comps\":" + std::to_string(c.comps) + ",\"load\":" + (c.load ? "true" : "false") +
         ",\"d16\":" + (c.d16 ? "true" : "false") + ",\"hi\":" + (c.hi ? "true" : "false") +
         ",\"rsrc\":" + std::to_string(c.resource) + ",\"backed\":" + (backed ? "true" : "false") +
         ",\"exec\":" + hexq(c.exec, 16);
}

util::FailureOr<bool> run_prepare(Wave &w, const PrepCase &c, amdgpu::VectorMemState &d,
                                  bool &backed) {
  backed = amdgpu::addr_calc::buffer_resource_range_is_backed(*w.wf, c.resource);
  // The V# goes to the case's SGPRs; an unbacked range is not written.
  if (backed)
    for (uint32_t i = 0; i < 4; ++i)
      w.cu->write_sgpr(w.sb + c.resource + i, i == 3 ? c.word3 : 0x1000u * (i + 1));
  w.wf->set_exec_raw(c.exec);
  d.is_load = c.load;
  d.buffer_d16 = c.d16;
  d.d16_hi = c.hi;
  return amdgpu::prepare_buffer_format(*w.wf, d, c.resource, c.format, c.comps);
}

uint32_t word3_of(uint32_t dfmt, uint32_t nfmt, uint32_t sel, uint32_t high = 0) {
  return (sel & 0xfff) | (nfmt << 12) | (dfmt << 15) | high;
}

void kind_prep(Out &o, Rng &r) {
  auto w = make_wave(IsaFamily::Cdna4, ROCJITSU_CODE_TARGET_GFX950);
  const uint32_t ident = 4 | (5 << 3) | (6 << 6) | (7 << 9);
  auto one = [&](const char *set, const PrepCase &c) {
    amdgpu::VectorMemState d(amdgpu::GLOBAL_MEM);
    bool backed = false;
    const auto p = run_prepare(*w, c, d, backed);
    o.rec("prep", set,
          case_json(c, backed) + ",\"res\":\"" + prepared_name(p) + "\"," + state_json(d));
  };
  for (uint32_t dfmt = 0; dfmt < 16; ++dfmt)
    for (uint32_t nfmt = 0; nfmt < 8; ++nfmt)
      for (uint32_t comps = 1; comps <= 4; ++comps)
        for (bool load : {true, false}) {
          // Untyped (MUBUF): descriptor format, identity / typed / random selectors.
          const auto dec = amdgpu::decode_buffer_format(dfmt | (nfmt << 4), BufferFormatEncoding::Gfx9);
          const uint32_t typed = dec.succeeded() ? typed_selectors(dec.value()) : ident;
          for (uint32_t sel : {ident, typed, 0u, 4u << 9, r.below(4096)})
            one("b", {word3_of(dfmt, nfmt, sel, r.u32() & 0xfffc0000u & ~(0x7fu << 12) & ~(15u << 15)), -1, comps, load});
          // Typed (MTBUF): explicit format, descriptor DATA_FORMAT 0 or not.
          for (uint32_t rd : {0u, 1u + r.below(14)}) {
            one("b", {word3_of(rd, r.below(8), r.below(4096)), static_cast<int>(dfmt | (nfmt << 4)), comps, load});
          }
        }
  // D16 flags, exec masks, explicit formats beyond 7 bits, unbacked resources.
  for (int i = 0; i < 2000; ++i) {
    PrepCase c;
    c.word3 = r.u32();
    c.format = r.chance(50) ? -1 : static_cast<int>(r.below(r.chance(80) ? 128 : 4096));
    c.comps = 1 + r.below(4);
    c.load = r.chance(50);
    c.d16 = r.chance(30);
    c.hi = c.d16 && r.chance(30);
    c.exec = r.chance(50) ? ~0ull : (static_cast<uint64_t>(r.u32()) << 32 | r.u32());
    c.resource = r.chance(90) ? kResource : (r.chance(50) ? 96u : 100u);
    one("r", c);
  }
}

/// Lane values for a texel of format f (a boundary value per channel, cycling).
std::vector<uint8_t> boundary_texel(const BufferFormat &f, uint32_t lane, uint32_t salt, Rng &r) {
  std::vector<uint8_t> t(f.byte_size(), 0);
  uint32_t off = 0;
  for (uint32_t i = 0; i < 4; ++i) {
    const uint32_t wd = f.widths[i];
    if (!wd)
      continue;
    const auto vs = load_raw(wd, f.number);
    const uint32_t v = r.chance(75) ? vs[(lane * 7 + i * 13 + salt) % vs.size()] : (r.u32() & mask_of(wd));
    put_bits(t, off, wd, v);
    off += wd;
  }
  return t;
}

std::string regs_json(const std::vector<std::array<uint32_t, 64>> &regs) {
  std::string s = "[";
  for (size_t i = 0; i < regs.size(); ++i)
    s += std::string(i ? "," : "") + "\"" + lanes_hex(regs[i]) + "\"";
  return s + "]";
}

struct LoadMode {
  bool d16, hi;
};

void kind_cload(Out &o, Rng &r) {
  auto w950 = make_wave(IsaFamily::Cdna4, ROCJITSU_CODE_TARGET_GFX950);
  auto w908 = make_wave(IsaFamily::Cdna1, ROCJITSU_CODE_TARGET_GFX908);
  constexpr uint32_t kDst = 40;
  auto one = [&](const char *set, Wave &w, const PrepCase &c, BufferFormatEncoding enc_override,
                 bool override_enc) {
    amdgpu::VectorMemState d(amdgpu::GLOBAL_MEM);
    bool backed = false;
    auto p = run_prepare(w, c, d, backed);
    std::string extra;
    if (override_enc) {
      // Another numbering on the same CU: decode in it, keep the selectors.
      d.buffer_format_encoding = enc_override;
      p = amdgpu::prepare_buffer_format_state(d);
      extra = ",\"ovr\":" + std::to_string(enc_value(enc_override));
    }
    if (p.failed() || !p.value())
      return;
    d.dst_reg_base = w.vb + kDst;
    // exec and lane masks: lanes in exec without data read the empty texel.
    uint64_t lm = d.exec_mask;
    if (r.chance(50))
      lm &= static_cast<uint64_t>(r.u32()) << 32 | r.u32() | 0x8000000000000001ull;
    d.lane_mask = lm;
    d.response_data.assign(64 * d.elem_size, 0);
    for (uint32_t lane = 0; lane < 64; ++lane) {
      const auto t = boundary_texel(d.decoded_buffer_format, lane, r.below(64), r);
      std::memcpy(d.response_data.data() + lane * d.elem_size, t.data(), t.size());
    }
    const uint32_t regs = d.buffer_d16 ? (d.buffer_components + 1) / 2 : d.buffer_components;
    std::vector<std::array<uint32_t, 64>> old(regs), out(regs);
    for (uint32_t g = 0; g < regs; ++g)
      for (uint32_t lane = 0; lane < 64; ++lane) {
        old[g][lane] = r.u32();
        w.cu->write_vgpr(d.dst_reg_base + g, lane, old[g][lane]);
      }
    const bool owned = w.cu->owns_vgpr_range(*w.wf, d.dst_reg_base, regs);
    amdgpu::complete_buffer_format_load(*w.wf, *w.cu, d);
    for (uint32_t g = 0; g < regs; ++g)
      for (uint32_t lane = 0; lane < 64; ++lane)
        out[g][lane] = w.cu->read_vgpr(d.dst_reg_base + g, lane);
    o.rec("cload", set,
          case_json(c, backed) + extra + ",\"ecc\":" + (w.cu->sram_ecc() ? "true" : "false") +
              ",\"owned\":" + (owned ? "true" : "false") + ",\"lm\":" + hexq(lm, 16) +
              ",\"resp\":\"" + bytes_hex(d.response_data.data(), d.response_data.size()) +
              "\",\"old\":" + regs_json(old) + ",\"out\":" + regs_json(out));
  };
  const uint32_t ident = 4 | (5 << 3) | (6 << 6) | (7 << 9);
  for (const auto &f : valid_formats(true)) {
    const uint32_t dfmt = f.id & 15, nfmt = f.id >> 4;
    const uint32_t ch = channels_of(f.f);
    for (uint32_t comps = 1; comps <= 4; ++comps)
      for (LoadMode m : {LoadMode{false, false}, LoadMode{true, false}, LoadMode{true, true}}) {
        if (m.hi && comps != 1)
          continue;
        const uint64_t exec = r.chance(50) ? ~0ull : (static_cast<uint64_t>(r.u32()) << 32 | r.u32());
        const char *set = comps == ch || (m.d16 && comps == 1) ? "b" : "r";
        // Typed (MTBUF) and untyped (MUBUF, identity or random selectors), gfx950.
        PrepCase typed{word3_of(1 + r.below(14), r.below(8), r.below(4096)), static_cast<int>(f.id),
                       comps, true, m.d16, m.hi, kResource, exec};
        one(set, *w950, typed, {}, false);
        PrepCase untyped{word3_of(dfmt, nfmt, r.chance(50) ? ident : r.below(4096)), -1, comps,
                         true, m.d16, m.hi, kResource, exec};
        one(set, *w950, untyped, {}, false);
        // gfx908 (no SRAM ECC: partial D16 words keep the other half).
        one(m.d16 ? set : "r", *w908, untyped, {}, false);
      }
  }
  // The other numberings' D16 policies (GFX11 saturation), on the gfx950 CU.
  for (const auto &f : valid_formats()) {
    if (f.enc == BufferFormatEncoding::Gfx9)
      continue;
    for (uint32_t comps : {1u, 2u, 3u, 4u})
      for (LoadMode m : {LoadMode{false, false}, LoadMode{true, false}}) {
        // A GFX9 resource that decodes as some format; the id is then re-decoded.
        PrepCase c{word3_of(4, 4, r.chance(50) ? ident : r.below(4096)), static_cast<int>(f.id),
                   comps, true, m.d16, false, kResource, ~0ull};
        // prepare decodes `f.id` as GFX9 first; skip ids GFX9 rejects or reads as empty.
        const auto g9 = amdgpu::decode_buffer_format(f.id, BufferFormatEncoding::Gfx9);
        if (g9.failed() || !channels_of(g9.value()))
          continue;
        one(m.d16 && comps <= 2 ? "b" : "r", *w950, c, f.enc, true);
      }
  }
}

void kind_cstore(Out &o, Rng &r) {
  auto w = make_wave(IsaFamily::Cdna4, ROCJITSU_CODE_TARGET_GFX950);
  constexpr uint32_t kData = 20;
  auto one = [&](const char *set, const PrepCase &c, bool zero_lanes) {
    amdgpu::VectorMemState d(amdgpu::GLOBAL_MEM);
    bool backed = false;
    const auto p = run_prepare(*w, c, d, backed);
    if (p.failed())
      return;
    uint64_t lm = p.value() ? d.exec_mask : 0;
    if (p.value() && r.chance(50))
      lm &= static_cast<uint64_t>(r.u32()) << 32 | r.u32() | 1;
    if (zero_lanes)
      lm = 0;
    d.lane_mask = lm;
    const uint32_t regs = c.d16 ? (c.comps + 1) / 2 : c.comps;
    const Number n = d.decoded_buffer_format.number;
    std::vector<std::array<uint32_t, 64>> data(regs);
    for (uint32_t lane = 0; lane < 64; ++lane) {
      for (uint32_t i = 0; i < c.comps; ++i) {
        const uint32_t wd = d.decoded_buffer_format.widths[std::min(i, 3u)] ? d.decoded_buffer_format.widths[std::min(i, 3u)] : 32;
        uint32_t v;
        if (!c.d16) {
          const auto vs = store_in(wd, n);
          v = r.chance(80) ? vs[(lane * 5 + i * 11 + r.below(8)) % vs.size()] : store_random(r, n);
          data[i][lane] = v;
        } else {
          const auto &vs = f16_specials();
          const uint32_t half = r.chance(60) ? vs[(lane + i * 3) % vs.size()] : (r.u32() & 0xffff);
          const uint32_t g = i / 2, shift = c.hi ? 16 : (i % 2) * 16;
          if (i % 2 == 0)
            data[g][lane] = r.u32();
          data[g][lane] = (data[g][lane] & ~(0xffffu << shift)) | (half << shift);
        }
      }
    }
    for (uint32_t g = 0; g < regs; ++g)
      for (uint32_t lane = 0; lane < 64; ++lane)
        w->cu->write_vgpr(w->vb + kData + g, lane, data[g][lane]);
    amdgpu::capture_buffer_format_store(*w->wf, d, w->vb + kData);
    o.rec("cstore", set,
          case_json(c, backed) + ",\"res\":\"" + prepared_name(p) + "\",\"lm\":" + hexq(lm, 16) +
              ",\"data\":" + regs_json(data) + ",\"out\":\"" +
              bytes_hex(d.store_data.data(), d.store_data.size()) + "\"");
  };
  const uint32_t ident = 4 | (5 << 3) | (6 << 6) | (7 << 9);
  for (const auto &f : valid_formats(true)) {
    const uint32_t dfmt = f.id & 15, nfmt = f.id >> 4;
    const uint32_t ch = channels_of(f.f);
    const uint32_t typed = typed_selectors(f.f);
    for (uint32_t comps = 1; comps <= 4; ++comps)
      for (LoadMode m : {LoadMode{false, false}, LoadMode{true, false}, LoadMode{true, true}}) {
        if (m.hi && comps != 1)
          continue;
        const uint64_t exec = r.chance(50) ? ~0ull : (static_cast<uint64_t>(r.u32()) << 32 | r.u32());
        const char *set = comps == ch || (m.d16 && comps == 1) ? "b" : "r";
        one(set, {word3_of(1 + r.below(14), r.below(8), r.below(4096)), static_cast<int>(f.id),
                  comps, false, m.d16, m.hi, kResource, exec}, false);
        one(set, {word3_of(dfmt, nfmt, ch == 4 ? ident : typed), -1, comps, false, m.d16, m.hi,
                  kResource, exec}, false);
        one("r", {word3_of(dfmt, nfmt, r.below(4096)), -1, comps, false, m.d16, m.hi, kResource,
                  exec}, false);
      }
  }
  // A skipped preparation (descriptor DATA_FORMAT 0): capture still runs, with no lanes.
  for (uint32_t comps = 1; comps <= 4; ++comps)
    one("b", {word3_of(0, 4, ident), static_cast<int>(4 | (4 << 4)), comps, false, false, false,
              kResource, ~0ull}, true);
}

} // namespace

int main(int argc, char **argv) {
  std::string kind, out_path, corpus = "none";
  uint64_t seed = 1;
  if (argc >= 2 && std::string(argv[1]) == "kinds") {
    std::puts("decode f16 f32to16 unorm ucomp load store prep cload cstore");
    return 0;
  }
  if (argc < 2 || std::string(argv[1]) != "record") {
    std::fprintf(stderr, "usage: buffmt record --kind K --seed HEX --corpus ID --out FILE\n");
    return 2;
  }
  for (int i = 2; i + 1 < argc; i += 2) {
    const std::string a = argv[i], v = argv[i + 1];
    if (a == "--kind")
      kind = v;
    else if (a == "--seed")
      seed = std::stoull(v, nullptr, 0);
    else if (a == "--corpus")
      corpus = v;
    else if (a == "--out")
      out_path = v;
  }
  Out o;
  o.corpus = corpus;
  o.f.open(out_path);
  if (!o.f) {
    std::fprintf(stderr, "cannot write %s\n", out_path.c_str());
    return 2;
  }
  uint64_t kseed = seed;
  for (char ch : kind)
    kseed = kseed * 131 + static_cast<unsigned char>(ch);
  Rng r{kseed};
  if (kind == "decode")
    kind_decode(o, r);
  else if (kind == "f16")
    kind_f16(o, r);
  else if (kind == "f32to16")
    kind_f32to16(o, r);
  else if (kind == "unorm")
    kind_unorm(o, r);
  else if (kind == "ucomp")
    kind_ucomp(o, r);
  else if (kind == "load")
    kind_load(o, r);
  else if (kind == "store")
    kind_store(o, r);
  else if (kind == "prep")
    kind_prep(o, r);
  else if (kind == "cload")
    kind_cload(o, r);
  else if (kind == "cstore")
    kind_cstore(o, r);
  else {
    std::fprintf(stderr, "unknown kind %s\n", kind.c_str());
    return 2;
  }
  o.f.close();
  std::fprintf(stderr, "%s: %zu records\n", kind.c_str(), o.n);
  return 0;
}
