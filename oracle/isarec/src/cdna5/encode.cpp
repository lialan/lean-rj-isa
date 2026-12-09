// SPDX-License-Identifier: MIT
#include "encode.h"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna5/builders.h"

namespace isarec5 {
namespace c5 = rocjitsu::cdna5;

namespace {
uint32_t get(const Fields &f, const char *k) {
  auto it = f.find(k);
  return it == f.end() ? 0u : it->second;
}
template <size_t N>
std::vector<uint32_t> cat(const std::array<uint32_t, N> &w, const std::vector<uint32_t> &extra) {
  std::vector<uint32_t> out(w.begin(), w.end());
  out.insert(out.end(), extra.begin(), extra.end());
  return out;
}
} // namespace

std::string field_of(const std::string &enc, const std::string &name) {
  if (name == "literal" || name == "literal64" || name == "simm32")
    return "";
  (void)enc;
  return name;
}

std::optional<std::vector<uint32_t>> encode(const std::string &enc, unsigned op, const Fields &f,
                                            const std::vector<uint32_t> &extra) {
  using u8 = uint8_t;
  using u16 = uint16_t;
  const auto g = [&](const char *k) { return get(f, k); };
  const u16 o = static_cast<u16>(op);
  if (enc == "ENC_SOP1")
    return cat(c5::build_sop1(o, {.ssrc0 = u8(g("ssrc0")), .sdst = u8(g("sdst"))}), extra);
  if (enc == "ENC_SOP2" || enc == "SOP2_INST_LITERAL")
    return cat(c5::build_sop2(o, {.ssrc0 = u8(g("ssrc0")), .ssrc1 = u8(g("ssrc1")),
                                  .sdst = u8(g("sdst"))}),
               extra);
  if (enc == "ENC_SOPC")
    return cat(c5::build_sopc(o, {.ssrc0 = u8(g("ssrc0")), .ssrc1 = u8(g("ssrc1"))}), extra);
  if (enc == "ENC_SOPK" || enc == "SOPK_INST_LITERAL")
    return cat(c5::build_sopk(o, {.simm16 = u16(g("simm16")), .sdst = u8(g("sdst"))}), extra);
  if (enc == "ENC_SOPP")
    return cat(c5::build_sopp(o, {.simm16 = u16(g("simm16"))}), extra);
  if (enc == "ENC_SMEM")
    return cat(c5::build_smem(o, {.sbase = u8(g("sbase")),
                                  .sdata = u8(g("sdata")),
                                  .nv = 0,
                                  .scope = u8(g("scope")),
                                  .th = u8(g("th")),
                                  .ioffset = g("ioffset"),
                                  .scale_offset = u8(g("scale_offset")),
                                  .soffset = u8(g("soffset"))}),
               extra);
  if (enc == "ENC_VOP1")
    return cat(c5::build_vop1(o, {.src0 = u16(g("src0")), .vdst = u8(g("vdst"))}), extra);
  if (enc == "ENC_VOPC")
    return cat(c5::build_vopc(o, {.src0 = u16(g("src0")), .vsrc1 = u8(g("vsrc1"))}), extra);
  if (enc == "ENC_VOP2" || enc == "VOP2_INST_LITERAL" || enc == "VOP2_INST_LITERAL64")
    return cat(c5::build_vop2(o, {.src0 = u16(g("src0")), .vsrc1 = u8(g("vsrc1")),
                                  .vdst = u8(g("vdst"))}),
               extra);
  if (enc == "ENC_VOP3")
    return cat(c5::build_vop3(o, {.vdst = u8(g("vdst")),
                                  .abs = u8(g("abs")),
                                  .opsel = u8(g("opsel")),
                                  .clamp = u8(g("clamp")),
                                  .src0 = u16(g("src0")),
                                  .src1 = u16(g("src1")),
                                  .src2 = u16(g("src2")),
                                  .omod = u8(g("omod")),
                                  .neg = u8(g("neg"))}),
               extra);
  if (enc == "VOP3_SDST_ENC")
    return cat(c5::build_vop3_sdst_enc(o, {.vdst = u8(g("vdst")),
                                           .sdst = u8(g("sdst")),
                                           .clamp = u8(g("clamp")),
                                           .src0 = u16(g("src0")),
                                           .src1 = u16(g("src1")),
                                           .src2 = u16(g("src2")),
                                           .omod = u8(g("omod")),
                                           .neg = u8(g("neg"))}),
               extra);
  if (enc == "ENC_VOP3P")
    return cat(c5::build_vop3p(o, {.vdst = u8(g("vdst")),
                                   .neg_hi = u8(g("neg_hi")),
                                   .opsel = u8(g("opsel")),
                                   .opsel_hi_2 = u8(g("opsel_hi_2")),
                                   .clamp = u8(g("clamp")),
                                   .src0 = u16(g("src0")),
                                   .src1 = u16(g("src1")),
                                   .src2 = u16(g("src2")),
                                   .opsel_hi = u8(g("opsel_hi")),
                                   .neg = u8(g("neg"))}),
               extra);
  if (enc == "ENC_VDS")
    return cat(c5::build_vds(o, {.offset0 = u8(g("offset0")),
                                 .offset1 = u8(g("offset1")),
                                 .addr = u8(g("addr")),
                                 .data0 = u8(g("data0")),
                                 .data1 = u8(g("data1")),
                                 .vdst = u8(g("vdst"))}),
               extra);
  if (enc == "ENC_VGLOBAL")
    return cat(c5::build_vglobal(o, {.saddr = u8(g("saddr")),
                                     .nv = 0,
                                     .vdst = u8(g("vdst")),
                                     .scale_offset = u8(g("scale_offset")),
                                     .sve = u8(g("sve")),
                                     .scope = u8(g("scope")),
                                     .th = u8(g("th")),
                                     .vsrc = u8(g("vsrc")),
                                     .vaddr = u8(g("vaddr")),
                                     .ioffset = g("ioffset")}),
               extra);
  if (enc == "ENC_VFLAT")
    return cat(c5::build_vflat(o, {.saddr = u8(g("saddr")),
                                   .nv = 0,
                                   .vdst = u8(g("vdst")),
                                   .scale_offset = u8(g("scale_offset")),
                                   .sve = u8(g("sve")),
                                   .scope = u8(g("scope")),
                                   .th = u8(g("th")),
                                   .vsrc = u8(g("vsrc")),
                                   .vaddr = u8(g("vaddr")),
                                   .ioffset = g("ioffset")}),
               extra);
  if (enc == "ENC_VIMAGE")
    return cat(c5::build_vimage(o, {.dim = u8(g("dim")),
                                    .r128 = u8(g("r128")),
                                    .d16 = u8(g("d16")),
                                    .a16 = u8(g("a16")),
                                    .nv = 0,
                                    .dmask = u8(g("dmask")),
                                    .vdata = u8(g("vdata")),
                                    .rsrc = u16(g("rsrc")),
                                    .scope = u8(g("scope")),
                                    .th = u8(g("th")),
                                    .tfe = u8(g("tfe")),
                                    .vaddr4 = u8(g("vaddr4")),
                                    .vaddr0 = u8(g("vaddr0")),
                                    .vaddr1 = u8(g("vaddr1")),
                                    .vaddr2 = u8(g("vaddr2")),
                                    .vaddr3 = u8(g("vaddr3"))}),
               extra);
  return std::nullopt;
}

std::vector<uint32_t> encode_vopd(bool vopd3, const VopdSlot &x, const VopdSlot &y,
                                  std::optional<uint32_t> literal) {
  if (vopd3) {
    const uint32_t w0 = (0xCFu << 24) | (x.op & 0x3f) << 18 | (y.op & 0x3f) << 12 | (x.src0 & 0x1ff);
    const uint32_t w1 = (x.vsrc2 & 0xff) << 24 | (x.vsrc1 & 0xff) << 16 | (y.neg & 7) << 12 |
                        (x.neg & 7) << 9 | (y.src0 & 0x1ff);
    const uint32_t w2 =
        (y.vdst & 0xff) << 24 | (y.vsrc2 & 0xff) << 16 | (y.vsrc1 & 0xff) << 8 | (x.vdst & 0xff);
    return {w0, w1, w2};
  }
  const uint32_t w0 = (0x32u << 26) | (x.op & 0xf) << 22 | (y.op & 0x1f) << 17 |
                      (x.vsrc1 & 0xff) << 9 | (x.src0 & 0x1ff);
  const uint32_t w1 = (x.vdst & 0xff) << 24 | ((y.vdst >> 1) & 0x7f) << 17 | (y.vsrc1 & 0xff) << 9 |
                      (y.src0 & 0x1ff);
  std::vector<uint32_t> w{w0, w1};
  if (literal)
    w.push_back(*literal);
  return w;
}

} // namespace isarec5
