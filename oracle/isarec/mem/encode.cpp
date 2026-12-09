// SPDX-License-Identifier: MIT
#include "encode.h"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna4/builders.h"

namespace memrec {
namespace c4 = rocjitsu::cdna4;

namespace {
uint32_t get(const EncFields &f, const char *k) {
  auto it = f.find(k);
  return it == f.end() ? 0u : it->second;
}
template <size_t N> std::vector<uint32_t> vec(const std::array<uint32_t, N> &w) {
  return std::vector<uint32_t>(w.begin(), w.end());
}
} // namespace

std::optional<std::vector<uint32_t>> encode_mem(const std::string &enc, unsigned op,
                                                const EncFields &f) {
  using u8 = uint8_t;
  using u16 = uint16_t;
  const auto g = [&](const char *k) { return get(f, k); };
  if (enc == "SMEM")
    return vec(c4::build_smem(op, {.sbase = u8(g("sbase")),
                                   .sdata = u8(g("sdata")),
                                   .soffset_en = u8(g("soffset_en")),
                                   .nv = u8(g("nv")),
                                   .glc = u8(g("glc")),
                                   .imm = u8(g("imm")),
                                   .offset = g("offset"),
                                   .soffset = u8(g("soffset"))}));
  if (enc == "DS")
    return vec(c4::build_ds(op, {.offset0 = u8(g("offset0")),
                                 .offset1 = u8(g("offset1")),
                                 .gds = u8(g("gds")),
                                 .acc = u8(g("acc")),
                                 .addr = u8(g("addr")),
                                 .data0 = u8(g("data0")),
                                 .data1 = u8(g("data1")),
                                 .vdst = u8(g("vdst"))}));
  if (enc == "MUBUF")
    return vec(c4::build_mubuf(op, {.offset = u16(g("offset")),
                                    .offen = u8(g("offen")),
                                    .idxen = u8(g("idxen")),
                                    .sc0 = u8(g("sc0")),
                                    .sc1 = u8(g("sc1")),
                                    .lds = u8(g("lds")),
                                    .nt = u8(g("nt")),
                                    .vaddr = u8(g("vaddr")),
                                    .vdata = u8(g("vdata")),
                                    .srsrc = u8(g("srsrc")),
                                    .acc = u8(g("acc")),
                                    .soffset = u8(g("soffset"))}));
  if (enc == "MTBUF")
    return vec(c4::build_mtbuf(op, {.offset = u16(g("offset")),
                                    .offen = u8(g("offen")),
                                    .idxen = u8(g("idxen")),
                                    .sc0 = u8(g("sc0")),
                                    .dfmt = u8(g("dfmt")),
                                    .nfmt = u8(g("nfmt")),
                                    .vaddr = u8(g("vaddr")),
                                    .vdata = u8(g("vdata")),
                                    .srsrc = u8(g("srsrc")),
                                    .sc1 = u8(g("sc1")),
                                    .nt = u8(g("nt")),
                                    .acc = u8(g("acc")),
                                    .soffset = u8(g("soffset"))}));
  if (enc == "FLAT") {
    auto w = c4::build_flat(op, {.offset = u16(g("offset") & 0xfff),
                                 .lds = u8(g("lds")),
                                 .seg = u8(g("seg")),
                                 .sc0 = u8(g("sc0")),
                                 .nt = u8(g("nt")),
                                 .sc1 = u8(g("sc1")),
                                 .addr = u8(g("addr")),
                                 .data = u8(g("data")),
                                 .saddr = u8(g("saddr")),
                                 .acc = u8(g("acc")),
                                 .vdst = u8(g("vdst"))});
    w[0] |= (g("offset") >> 12 & 1u) << 12;
    return vec(w);
  }
  return std::nullopt;
}

} // namespace memrec
