// SPDX-License-Identifier: MIT
#include "encode.h"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna5/builders.h"
#include "rocjitsu/isa/arch/amdgpu/generated/cdna5/opcodes.h"

namespace memrec {
namespace c5 = rocjitsu::cdna5;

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
  const uint16_t o = static_cast<uint16_t>(op);
  if (enc == "SMEM")
    return vec(c5::build_smem(o, {.sbase = u8(g("sbase")),
                                  .sdata = u8(g("sdata")),
                                  .nv = 0,
                                  .scope = u8(g("scope")),
                                  .th = u8(g("th")),
                                  .ioffset = g("ioffset") & 0xffffffu,
                                  .scale_offset = u8(g("scale_offset")),
                                  .soffset = u8(g("soffset"))}));
  if (enc == "VDS")
    return vec(c5::build_vds(o, {.offset0 = u8(g("offset0")),
                                 .offset1 = u8(g("offset1")),
                                 .addr = u8(g("addr")),
                                 .data0 = u8(g("data0")),
                                 .data1 = u8(g("data1")),
                                 .vdst = u8(g("vdst"))}));
  if (enc == "VBUFFER")
    return vec(c5::build_vbuffer(o, {.soffset = u8(g("soffset")),
                                     .nv = 0,
                                     .tfe = u8(g("tfe")),
                                     .vdata = u8(g("vdata")),
                                     .rsrc = u16(g("rsrc")),
                                     .scope = u8(g("scope")),
                                     .th = u8(g("th")),
                                     .format = u8(g("format")),
                                     .offen = u8(g("offen")),
                                     .idxen = u8(g("idxen")),
                                     .vaddr = u8(g("vaddr")),
                                     .ioffset = g("ioffset") & 0xffffffu}));
  if (enc == "VGLOBAL")
    return vec(c5::build_vglobal(o, {.saddr = u8(g("saddr")),
                                     .nv = 0,
                                     .vdst = u8(g("vdst")),
                                     .scale_offset = u8(g("scale_offset")),
                                     .sve = u8(g("sve")),
                                     .scope = u8(g("scope")),
                                     .th = u8(g("th")),
                                     .vsrc = u8(g("vsrc")),
                                     .vaddr = u8(g("vaddr")),
                                     .ioffset = g("ioffset") & 0xffffffu}));
  if (enc == "VFLAT")
    return vec(c5::build_vflat(o, {.saddr = u8(g("saddr")),
                                   .nv = 0,
                                   .vdst = u8(g("vdst")),
                                   .scale_offset = u8(g("scale_offset")),
                                   .sve = u8(g("sve")),
                                   .scope = u8(g("scope")),
                                   .th = u8(g("th")),
                                   .vsrc = u8(g("vsrc")),
                                   .vaddr = u8(g("vaddr")),
                                   .ioffset = g("ioffset") & 0xffffffu}));
  if (enc == "VSCRATCH")
    return vec(c5::build_vscratch(o, {.saddr = u8(g("saddr")),
                                      .nv = 0,
                                      .vdst = u8(g("vdst")),
                                      .scale_offset = u8(g("scale_offset")),
                                      .sve = u8(g("sve")),
                                      .scope = u8(g("scope")),
                                      .th = u8(g("th")),
                                      .vsrc = u8(g("vsrc")),
                                      .vaddr = u8(g("vaddr")),
                                      .ioffset = g("ioffset") & 0xffffffu}));
  if (enc == "VIMAGE")
    return vec(c5::build_vimage(o, {.dim = 0,
                                    .r128 = 0,
                                    .d16 = 0,
                                    .a16 = 0,
                                    .nv = 0,
                                    .dmask = 0,
                                    .vdata = u8(g("vdata")),
                                    .rsrc = u16(g("rsrc")),
                                    .scope = u8(g("scope")),
                                    .th = u8(g("th")),
                                    .tfe = 0,
                                    .vaddr4 = u8(g("vaddr4")),
                                    .vaddr0 = u8(g("vaddr0")),
                                    .vaddr1 = u8(g("vaddr1")),
                                    .vaddr2 = u8(g("vaddr2")),
                                    .vaddr3 = u8(g("vaddr3"))}));
  return std::nullopt;
}

uint32_t encode_s_wait_asynccnt(uint16_t count) {
  return c5::build_sopp(c5::kSWaitAsynccntSopp, {.simm16 = count})[0];
}

} // namespace memrec
