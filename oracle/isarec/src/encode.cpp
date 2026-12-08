// SPDX-License-Identifier: MIT
#include "encode.h"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna4/builders.h"

namespace isarec {
namespace c4 = rocjitsu::cdna4;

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
  if (name == "simm32" || name.rfind("scale_src", 0) == 0)
    return "";
  if (enc == "VOP3_SDST_ENC" && name == "sdst")
    return "sdst";
  return name;
}

std::optional<std::vector<uint32_t>> encode(const std::string &enc, unsigned op, const Fields &f,
                                            const std::vector<uint32_t> &extra) {
  using u8 = uint8_t;
  using u16 = uint16_t;
  const auto g = [&](const char *k) { return get(f, k); };
  if (enc == "ENC_SOP1")
    return cat(c4::build_sop1(op, {.ssrc0 = u8(g("ssrc0")), .sdst = u8(g("sdst"))}), extra);
  if (enc == "ENC_SOP2")
    return cat(c4::build_sop2(op, {.ssrc0 = u8(g("ssrc0")), .ssrc1 = u8(g("ssrc1")),
                                   .sdst = u8(g("sdst"))}),
               extra);
  if (enc == "ENC_SOPC")
    return cat(c4::build_sopc(op, {.ssrc0 = u8(g("ssrc0")), .ssrc1 = u8(g("ssrc1"))}), extra);
  if (enc == "ENC_SOPK" || enc == "SOPK_INST_LITERAL")
    return cat(c4::build_sopk(op, {.simm16 = u16(g("simm16")), .sdst = u8(g("sdst"))}), extra);
  if (enc == "ENC_SOPP")
    return cat(c4::build_sopp(op, {.simm16 = u16(g("simm16"))}), extra);
  if (enc == "ENC_SMEM")
    return cat(c4::build_smem(op, {.sbase = u8(g("sbase")),
                                   .sdata = u8(g("sdata")),
                                   .soffset_en = u8(g("soffset_en")),
                                   .nv = 0,
                                   .glc = u8(g("glc")),
                                   .imm = u8(g("imm")),
                                   .offset = g("offset"),
                                   .soffset = u8(g("soffset"))}),
               extra);
  if (enc == "ENC_VOP1")
    return cat(c4::build_vop1(op, {.src0 = u16(g("src0")), .vdst = u8(g("vdst"))}), extra);
  if (enc == "ENC_VOPC")
    return cat(c4::build_vopc(op, {.src0 = u16(g("src0")), .vsrc1 = u8(g("vsrc1"))}), extra);
  if (enc == "ENC_VOP2" || enc == "VOP2_INST_LITERAL")
    return cat(c4::build_vop2(op, {.src0 = u16(g("src0")), .vsrc1 = u8(g("vsrc1")),
                                   .vdst = u8(g("vdst"))}),
               extra);
  if (enc == "ENC_VOP3")
    return cat(c4::build_vop3(op, {.vdst = u8(g("vdst")),
                                   .abs = u8(g("abs")),
                                   .op_sel = u8(g("op_sel")),
                                   .clamp = u8(g("clamp")),
                                   .src0 = u16(g("src0")),
                                   .src1 = u16(g("src1")),
                                   .src2 = u16(g("src2")),
                                   .omod = u8(g("omod")),
                                   .neg = u8(g("neg"))}),
               extra);
  if (enc == "VOP3_SDST_ENC")
    return cat(c4::build_vop3_sdst_enc(op, {.vdst = u8(g("vdst")),
                                            .sdst = u8(g("sdst")),
                                            .clamp = u8(g("clamp")),
                                            .src0 = u16(g("src0")),
                                            .src1 = u16(g("src1")),
                                            .src2 = u16(g("src2")),
                                            .omod = u8(g("omod")),
                                            .neg = u8(g("neg"))}),
               extra);
  if (enc == "ENC_VOP3P")
    return cat(c4::build_vop3p(op, {.vdst = u8(g("vdst")),
                                    .neg_hi = u8(g("neg_hi")),
                                    .op_sel = u8(g("op_sel")),
                                    .op_sel_hi_2 = u8(g("op_sel_hi_2")),
                                    .clamp = u8(g("clamp")),
                                    .src0 = u16(g("src0")),
                                    .src1 = u16(g("src1")),
                                    .src2 = u16(g("src2")),
                                    .op_sel_hi = u8(g("op_sel_hi")),
                                    .neg = u8(g("neg"))}),
               extra);
  if (enc == "VOP3P_MFMA")
    return cat(c4::build_vop3p_mfma(op, {.vdst = u8(g("vdst")),
                                         .cbsz = u8(g("cbsz")),
                                         .abid = u8(g("abid")),
                                         .acc_cd = u8(g("acc_cd")),
                                         .src0 = u16(g("src0")),
                                         .src1 = u16(g("src1")),
                                         .src2 = u16(g("src2")),
                                         .acc = u8(g("acc")),
                                         .blgp = u8(g("blgp"))}),
               extra);
  if (enc == "ENC_DS")
    return cat(c4::build_ds(op, {.offset0 = u8(g("offset0")),
                                 .offset1 = u8(g("offset1")),
                                 .gds = u8(g("gds")),
                                 .acc = u8(g("acc")),
                                 .addr = u8(g("addr")),
                                 .data0 = u8(g("data0")),
                                 .data1 = u8(g("data1")),
                                 .vdst = u8(g("vdst"))}),
               extra);
  if (enc == "ENC_MUBUF")
    return cat(c4::build_mubuf(op, {.offset = u16(g("offset")),
                                    .sc0 = u8(g("sc0")),
                                    .sc1 = u8(g("sc1")),
                                    .nt = u8(g("nt"))}),
               extra);
  return std::nullopt;
}

} // namespace isarec
