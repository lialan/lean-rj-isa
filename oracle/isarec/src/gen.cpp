// SPDX-License-Identifier: MIT
#include "gen.h"

#include "encode.h"
#include "values.h"

#include <algorithm>
#include <functional>
#include <map>
#include <set>

namespace isarec {
namespace {

// ---- class categories ----

bool is_valu(const PlanClass &pc) {
  return pc.encoding == "VOP1" || pc.encoding == "VOP2" || pc.encoding == "VOPC" ||
         pc.encoding == "VOP3" || (pc.encoding == "VOP3P" && pc.ir_encoding == "ENC_VOP3P");
}
bool is_mfma(const PlanClass &pc) {
  return pc.ir_encoding == "VOP3P_MFMA" || pc.ir_encoding == "-";
}
bool is_salu(const PlanClass &pc) {
  return pc.encoding == "SOP1" || pc.encoding == "SOP2" || pc.encoding == "SOPC" ||
         pc.encoding == "SOPK";
}
bool is_vop3(const PlanClass &pc) {
  return pc.ir_encoding == "ENC_VOP3" || pc.ir_encoding == "VOP3_SDST_ENC";
}
bool is_32bit_enc(const PlanClass &pc) {
  return pc.ir_encoding == "ENC_VOP1" || pc.ir_encoding == "ENC_VOP2" ||
         pc.ir_encoding == "ENC_VOPC" || pc.ir_encoding == "ENC_SOP1" ||
         pc.ir_encoding == "ENC_SOP2" || pc.ir_encoding == "ENC_SOPC" ||
         pc.ir_encoding == "ENC_SOPK";
}
bool is_vector_src(const std::string &t) {
  return t == "OPR_SRC" || t == "OPR_SRC_NOLDS" || t == "OPR_SRC_NOLIT" || t == "OPR_SRC_SIMPLE" ||
         t == "OPR_VGPR_OR_LDS";
}
bool is_scalar_src(const std::string &t) {
  return t == "OPR_SSRC" || t == "OPR_SSRC_NOLIT" || t == "OPR_SSRC_LANESEL";
}
bool literal_allowed(const std::string &t) {
  return t == "OPR_SRC" || t == "OPR_SRC_NOLDS" || t == "OPR_SSRC";
}

// MODE variants (FP_ROUND [3:0], FP_DENORM [7:4], DX10_CLAMP 8, IEEE 9, FP16_OVFL 23).
struct ModeVariant {
  const char *name;
  uint32_t mode;
};
constexpr uint32_t kModeBase = 0x3f0; // RNE, all denormals kept, DX10_CLAMP, IEEE
constexpr ModeVariant kModeVariants[] = {
    {"asm_default", 0x3c0},            // f32 denormals flushed, f16/f64 kept
    {"flush_all", 0x300},              // every denormal flushed
    {"denorm_in_only", 0x350},         // inputs kept, outputs flushed (f32 and f16/f64 1)
    {"denorm_out_only", 0x3a0},        // inputs flushed, outputs kept (f32 and f16/f64 2)
    {"rtp", kModeBase | 0x5},          // round toward +inf (f32 and f16/f64)
    {"rtn", kModeBase | 0xa},          // round toward -inf
    {"rtz", kModeBase | 0xf},          // round toward zero
    {"round_split", kModeBase | 0xd},  // f32 RTP, f16/f64 RTZ
    {"ieee_off", kModeBase & ~0x200u}, // IEEE off
    {"dx10_off", kModeBase & ~0x100u}, // DX10_CLAMP off
    {"fp16_ovfl", kModeBase | (1u << 23)},
};

constexpr uint16_t kInline[] = {128, 129, 130, 136, 192, 193, 200, 208,
                                240, 241, 242, 243, 244, 245, 246, 247, 248};

struct Special {
  uint16_t sel;
  const char *name;
  bool pair_ok; ///< usable as a 64-bit source
};
constexpr Special kSpecialSrc[] = {
    {106, "vcc", true},          {107, "vcc_hi", false},       {124, "m0", false},
    {126, "exec", true},         {127, "exec_hi", false},      {102, "flat_scratch", true},
    {104, "xnack_mask", true},   {110, "ttmp2", true},         {113, "ttmp5", false},
    {235, "src_shared_base", true}, {236, "src_shared_limit", true},
    {237, "src_private_base", true}, {238, "src_private_limit", true},
    {239, "src_pops_exiting_wave_id", false}, {251, "src_vccz", false},
    {252, "src_execz", false},   {253, "src_scc", false},      {254, "src_lds_direct", false},
};
constexpr Special kSpecialDst[] = {
    {106, "vcc", true}, {126, "exec", true}, {124, "m0", false},
    {102, "flat_scratch", true}, {108, "ttmp0", true}, {111, "ttmp3", false},
};

unsigned dwords_of(const PlanOperand &o) { return std::max(1u, (o.size + 31) / 32); }

std::string hex(uint64_t v) {
  char b[24];
  std::snprintf(b, sizeof b, "0x%llx", static_cast<unsigned long long>(v));
  return b;
}

/// Builds one case.
struct Builder {
  const PlanClass &pc;
  const Control &ctl;
  Case c;
  Rng rng;
  Fields fields;
  std::vector<uint32_t> literal; ///< at most one literal dword
  std::vector<uint32_t> ctrl;    ///< DPP/SDWA control dword
  std::set<unsigned> used_v, used_s;
  unsigned vlimit = 256; ///< VGPRs v0..vlimit-1 usable for sources
  unsigned role = 0;     ///< next value role
  std::string reason;
  int first_vsrc = -1;   ///< first VGPR source register (alias control)
  bool literal_used = false;
  // M0 GPR indexing: index and enable bits (12 src0, 13 src1, 14 src2, 15 dst).
  uint32_t idx = 0, idx_en = 0;
  int mfma_d = -1; ///< placed MFMA D tuple base (Control::place)

  Builder(const PlanClass &p, const Control &k, uint64_t seed) : pc(p), ctl(k), rng(seed) {
    c.seed = seed;
  }

  bool overlaps(const std::set<unsigned> &u, unsigned b, unsigned n) const {
    for (unsigned i = b; i < b + n; ++i)
      if (u.count(i))
        return true;
    return false;
  }
  /// A free VGPR range [b, b+n) inside [lo, hi), even-aligned for n >= 2.
  std::optional<unsigned> pick_v(unsigned n, unsigned lo, unsigned hi) {
    const unsigned align = n >= 2 ? 2 : 1;
    if (hi < lo + n)
      return std::nullopt;
    for (int tries = 0; tries < 64; ++tries) {
      unsigned b = lo + rng.below(hi - lo - n + 1);
      b -= (b - lo) % align;
      if (!overlaps(used_v, b, n)) {
        for (unsigned i = b; i < b + n; ++i)
          used_v.insert(i);
        return b;
      }
    }
    return std::nullopt;
  }
  std::optional<unsigned> pick_s(unsigned n) {
    const unsigned align = n >= 4 ? 4 : (n == 2 ? 2 : 1);
    for (int tries = 0; tries < 64; ++tries) {
      unsigned b = rng.below(102 - n + 1);
      b -= b % align;
      if (!overlaps(used_s, b, n)) {
        for (unsigned i = b; i < b + n; ++i)
          used_s.insert(i);
        return b;
      }
    }
    return std::nullopt;
  }

  void fill_vector(const std::vector<SliceLoc> &locs, const ValueFormat &f, unsigned r) {
    std::vector<uint32_t> buf(f.dwords);
    for (unsigned lane = 0; lane < kLanes; ++lane) {
      lane_value(f, uint64_t{ctl.phase} * kLanes + lane, r, ctl.random, rng, buf.data());
      for (size_t d = 0; d < locs.size(); ++d)
        c.pre.v(locs[d].index, lane) = buf[d % f.dwords];
    }
  }
  void fill_scalar(const std::vector<SliceLoc> &locs, const ValueFormat &f, unsigned r) {
    std::vector<uint32_t> buf(f.dwords);
    lane_value(f, ctl.phase, r, ctl.random, rng, buf.data());
    for (size_t d = 0; d < locs.size(); ++d) {
      const uint32_t v = buf[d % f.dwords];
      if (locs[d].cls == 's')
        c.pre.sgpr[locs[d].index] = v;
      else if (locs[d].cls == 't')
        c.pre.ttmp[locs[d].index] = v;
    }
  }
  static std::vector<SliceLoc> vlocs(unsigned b, unsigned n) {
    std::vector<SliceLoc> l;
    for (unsigned i = 0; i < n; ++i)
      l.push_back({'v', b + i, ""});
    return l;
  }
  static std::vector<SliceLoc> slocs(unsigned b, unsigned n) {
    std::vector<SliceLoc> l;
    for (unsigned i = 0; i < n; ++i)
      l.push_back({'s', b + i, ""});
    return l;
  }
  static SliceLoc frame(const char *k) { return {'f', 0, k}; }

  /// Locations of a scalar selector (SGPR, TTMP or special); empty for constants.
  std::vector<SliceLoc> sel_locs(unsigned sel, unsigned n) {
    if (sel < 102)
      return slocs(sel, std::min(n, 102 - sel));
    if (sel >= 108 && sel <= 123) {
      std::vector<SliceLoc> l;
      for (unsigned i = 0; i < n && sel - 108 + i < 16; ++i)
        l.push_back({'t', sel - 108 + i, ""});
      return l;
    }
    if (sel == 106 || sel == 107)
      return {frame("vcc")};
    if (sel == 126 || sel == 127)
      return {frame("exec")};
    if (sel == 124)
      return {frame("m0")};
    if (sel == 102 || sel == 103)
      return {frame("flat_scratch")};
    if (sel == 251 || sel == 252 || sel == 253)
      return {frame(sel == 251 ? "vcc" : sel == 252 ? "exec" : "status")};
    return {};
  }

  /// A source operand: choose its selector and fill its value.
  bool source(const PlanOperand &o, unsigned bits, bool vector_ok, bool scalar_ok, bool lit_ok,
              DeclOperand &d) {
    const ValueFormat f = parse_format(o.format, o.size);
    const unsigned n = dwords_of(o);
    const unsigned r = role++;
    SrcMode m = ctl.src;
    // Apply a non-default source kind to one source only (ctl.src_role, by default the first;
    // the others keep the default), so each record varies one thing.
    if (m != SrcMode::Default && r != ctl.src_role)
      m = SrcMode::Default;
    if (m == SrcMode::Literal && !(lit_ok && is_32bit_enc(pc)))
      return fail("literal not encodable");
    // OPR_VGPR_OR_LDS (v_readlane/v_readfirstlane src0): a VGPR or src_lds_direct only.
    const bool vgpr_or_lds = o.type == "OPR_VGPR_OR_LDS";
    if (vgpr_or_lds && (m == SrcMode::Sgpr || m == SrcMode::Inline))
      return fail("operand takes a VGPR or LDS direct only");
    if (m == SrcMode::Default)
      m = vector_ok ? SrcMode::Default : SrcMode::Sgpr;
    if (m == SrcMode::Default) { // VGPR
      auto b = pick_v(n, 0, vlimit);
      if (!b)
        return fail("no VGPR range");
      d.kind = "vgpr";
      d.locs = vlocs(*b, n);
      fields[o.name] = 256 + *b;
      if (first_vsrc < 0)
        first_vsrc = static_cast<int>(*b);
      fill_vector(d.locs, f, r);
      add_indexed(d, *b, n, r == 0 ? 12 : r == 1 ? 13 : 14, f, r, true);
      return true;
    }
    if (m == SrcMode::Sgpr) {
      if (!scalar_ok)
        return fail("operand takes no SGPR");
      auto b = pick_s(n);
      if (!b)
        return fail("no SGPR range");
      d.kind = "sgpr";
      d.locs = slocs(*b, n);
      fields[o.name] = *b;
      fill_scalar(d.locs, f, r);
      return true;
    }
    if (m == SrcMode::Inline) {
      const uint16_t sel = kInline[(ctl.src_k + ctl.phase) % std::size(kInline)];
      d.kind = "const";
      d.value = hex(sel);
      fields[o.name] = sel;
      return true;
    }
    if (m == SrcMode::Literal) {
      std::vector<uint32_t> buf(f.dwords);
      lane_value(f, ctl.phase + ctl.src_k, r, ctl.random, rng, buf.data());
      // A 64-bit operand takes its literal as the high dword (FP) or the sign/zero extended
      // low dword; record the dword as encoded.
      // A literal shared with an earlier simm32 keeps that value.
      const uint32_t lit = literal.empty()
                               ? (buf.size() == 2 && f.elem == Elem::F64 ? buf[1] : buf[0])
                               : literal[0];
      literal = {lit};
      literal_used = true;
      d.kind = "literal";
      d.value = hex(lit);
      fields[o.name] = 255;
      return true;
    }
    // Special register selector.
    std::vector<Special> ok;
    for (const Special &s : kSpecialSrc)
      if ((n == 1 || s.pair_ok) && (bits == 9 || s.sel < 256) &&
          !(s.sel == 254 && o.type != "OPR_SRC" && !vgpr_or_lds) &&
          !(vgpr_or_lds && s.sel != 254))
        ok.push_back(s);
    const Special &s = ok[(ctl.src_k + ctl.phase) % ok.size()];
    d.kind = "special";
    d.value = s.name;
    d.locs = sel_locs(s.sel, n);
    fields[o.name] = s.sel;
    if (s.sel >= 108 && s.sel <= 123)
      fill_scalar(d.locs, f, r);
    return true;
  }

  /// M0 GPR indexing: the VGPR an enabled role really accesses is also declared and filled.
  void add_indexed(DeclOperand &d, unsigned b, unsigned n, unsigned bit, const ValueFormat &f,
                   unsigned r, bool src) {
    if (!(idx_en >> bit & 1) || idx == 0)
      return;
    if (b + idx + n > 256)
      return;
    auto extra = vlocs(b + idx, n);
    for (unsigned i = b + idx; i < b + idx + n; ++i)
      used_v.insert(i);
    if (src)
      fill_vector(extra, f, r);
    d.locs.insert(d.locs.end(), extra.begin(), extra.end());
  }

  bool fail(std::string why) {
    reason = std::move(why);
    return false;
  }

  /// MFMA budget: the explicit control fields replace the drawn ones.
  void mfma_fields() {
    const std::pair<const char *, int> kv[] = {{"cbsz", ctl.cbsz}, {"abid", ctl.abid},
                                               {"blgp", ctl.blgp}, {"acc", ctl.acc},
                                               {"acc_cd", ctl.acc_cd}};
    for (const auto &[k, v] : kv)
      if (v >= 0)
        fields[k] = static_cast<uint32_t>(v);
  }

  /// MFMA budget: the D tuple placed by Control::place (1 across v255 into the AccVGPRs, 2 past
  /// a255, 3 anywhere); only registers inside the 512-register block are declared.
  bool mfma_place_dst(const PlanOperand &o, DeclOperand &d, bool agpr) {
    const unsigned n = dwords_of(o);
    const unsigned lo = agpr ? kAgprBase : 0;
    std::optional<unsigned> b;
    if (ctl.place == 3)
      b = pick_v(n, lo, lo + vlimit);
    else
      b = lo + 256 - std::max(n / 2, 1u);
    if (!b)
      return fail("no destination range");
    for (unsigned i = *b; i < *b + n; ++i)
      used_v.insert(i);
    d.kind = "vgpr";
    d.locs = vlocs(*b, std::min(n, kVgprBlock - *b));
    fields[o.name] = *b - lo;
    mfma_d = static_cast<int>(*b);
    return true;
  }

  /// MFMA budget: C at the placed D tuple (Control::place), declared like D.
  std::optional<std::vector<SliceLoc>> mfma_place_c(const PlanOperand &o, unsigned &enc_reg) {
    if (ctl.place == 0 || mfma_d < 0 || o.type != "OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST")
      return std::nullopt;
    const unsigned b = static_cast<unsigned>(mfma_d);
    enc_reg = b >= kAgprBase ? b - kAgprBase : b;
    return vlocs(b, std::min(dwords_of(o), kVgprBlock - b));
  }

  bool vgpr_dst(const PlanOperand &o, DeclOperand &d, bool agpr) {
    if (ctl.place != 0)
      return mfma_place_dst(o, d, agpr);
    const unsigned n = dwords_of(o);
    std::optional<unsigned> b;
    if (ctl.discard && !agpr)
      b = pick_v(n, 64, 256); // outside the 32-VGPR allocation
    else if (ctl.alias && first_vsrc >= 0 && !agpr)
      b = static_cast<unsigned>(first_vsrc);
    else
      b = agpr ? pick_v(n, kAgprBase, kAgprBase + vlimit) : pick_v(n, 0, vlimit);
    if (!b)
      return fail("no destination range");
    d.kind = "vgpr";
    d.locs = vlocs(*b, n);
    fields[o.name] = agpr ? *b - kAgprBase : *b;
    if (!agpr)
      add_indexed(d, *b, n, 15, ValueFormat{}, 0, false);
    return true;
  }

  bool scalar_dst(const PlanOperand &o, DeclOperand &d, bool specials_ok) {
    const unsigned n = dwords_of(o);
    if (ctl.special_dst && specials_ok) {
      std::vector<Special> ok;
      for (const Special &s : kSpecialDst)
        if (n == 1 || s.pair_ok)
          ok.push_back(s);
      const Special &s = ok[(ctl.src_k + ctl.phase) % ok.size()];
      d.kind = "special";
      d.value = s.name;
      d.locs = sel_locs(s.sel, n);
      fields[o.name] = s.sel;
      return true;
    }
    auto b = pick_s(n);
    if (!b)
      return fail("no SGPR range");
    d.kind = "sgpr";
    d.locs = slocs(*b, n);
    fields[o.name] = *b;
    return true;
  }

  /// A fixed OPR_SREG selector (U-SALU budgets): SGPR, special or TTMP; a source is filled
  /// like the other scalar sources.
  void forced_sreg(const PlanOperand &o, DeclOperand &d, bool in) {
    const unsigned sel = static_cast<unsigned>(ctl.sreg_sel), n = dwords_of(o);
    d.kind = sel < 102 ? "sgpr" : "special";
    d.value = sel < 102 ? "" : hex(sel);
    d.locs = sel_locs(sel, n);
    for (unsigned i = sel; i < sel + n && i < 102; ++i)
      used_s.insert(i);
    fields[field_of(pc.ir_encoding, o.name)] = sel;
    if (in)
      fill_scalar(d.locs, parse_format(o.format, o.size), role++);
  }

  /// Forced STATUS.SCC and M0 (U-SALU budgets), once the operands are chosen.
  void salu_frame() {
    if (ctl.scc >= 0)
      c.pre.f.status = (c.pre.f.status & ~1u) | static_cast<uint32_t>(ctl.scc);
    if (ctl.m0 < 0)
      return;
    uint32_t base = 0;
    if (ctl.m0_rel)
      for (const PlanOperand &o : pc.operands)
        if (o.type == "OPR_SREG")
          base = fields[field_of(pc.ir_encoding, o.name)];
    c.pre.f.m0 = static_cast<uint32_t>(ctl.m0) - base;
  }

  /// The forced immediate of a U-SCTRL budget (`ctl.imm`), narrowed to the operand.
  std::optional<uint32_t> forced_imm(const PlanOperand &o) const {
    if (ctl.imm < 0)
      return std::nullopt;
    const uint32_t v = static_cast<uint32_t>(ctl.imm);
    return o.type == "OPR_SIMM4" ? v & 15u : o.type == "OPR_SIMM8" ? v & 127u : v & 0xffffu;
  }

  /// U-SCTRL budgets, once the operands are chosen: the PC (callback boundary), VCC, STATUS
  /// bits, the self-halt latch, the trap handler's saved STATUS/EXEC, and the value of the first
  /// SGPR source.
  void sctrl_frame() {
    FullState &s = c.pre;
    if (ctl.pc && c.boundary == "callback")
      s.f.pc = *ctl.pc;
    if (ctl.vcc)
      s.f.vcc = *ctl.vcc;
    s.f.status |= ctl.status_set;
    if (ctl.self_halted)
      s.w.self_halted = true;
    if (ctl.trap_saved) {
      s.w.trap_saved_status = rng.u32();
      s.w.trap_saved_exec = rng.next();
    }
    if (ctl.sval)
      for (const DeclOperand &d : c.decl)
        if (d.dir != "out" && d.kind == "sgpr") {
          for (size_t k = 0; k < d.locs.size(); ++k)
            s.sgpr[d.locs[k].index] = static_cast<uint32_t>(*ctl.sval >> (32 * (k % 2)));
          break;
        }
  }

  uint32_t imm16(const PlanOperand &o) {
    if (auto v = forced_imm(o))
      return *v;
    const std::string &mn = pc.mnemonic;
    if (o.type == "OPR_HWREG") {
      static constexpr unsigned ids[] = {1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 18, 19, 20, 21, 22, 23};
      const unsigned id = rng.chance(85) ? ids[rng.below(std::size(ids))] : rng.below(64);
      const unsigned off = rng.chance(50) ? 0 : rng.below(32);
      const unsigned size = rng.chance(50) ? 31 - off : rng.below(32 - off);
      return id | off << 6 | size << 11;
    }
    if (o.type == "OPR_SENDMSG") {
      static constexpr unsigned ids[] = {1, 2, 3, 4, 9, 10, 15};
      return rng.chance(80) ? ids[rng.below(std::size(ids))] | rng.below(4) << 4 | rng.below(4) << 8
                            : rng.u32() & 0xffff;
    }
    if (o.type == "OPR_LABEL")
      return static_cast<uint16_t>(static_cast<int16_t>(rng.below(129)) - 64);
    if (o.type == "OPR_SIMM16" && pc.encoding == "SOPK" && mn != "S_CBRANCH_I_FORK") {
      const auto &t = sweep_table(Elem::I16);
      return ctl.random ? rng.u32() & 0xffff : static_cast<uint32_t>(t[ctl.phase % t.size()]);
    }
    return rng.chance(50) ? rng.below(16) : rng.u32() & 0xffff;
  }

  std::optional<Case> build();
};

std::optional<Case> Builder::build() {
  FullState &s = c.pre;
  fill_background(s, c.seed);
  c.boundary = ctl.boundary;
  c.mode = ctl.mode;
  c.control = ctl.label;
  c.trap_handler = ctl.trap_handler;
  if (ctl.discard) {
    c.cfg = {102, 32, 0};
    vlimit = 32;
  }
  // Frame.
  s.f.pc = kCodePc;
  switch (ctl.exec) {
  case 0:
    s.f.exec = ~uint64_t{0};
    break;
  case 1:
    s.f.exec = 0;
    break;
  case 2:
    s.f.exec = 0x5555555555555555ull;
    break;
  case 3:
    s.f.exec = uint64_t{1} << rng.below(64);
    break;
  default:
    s.f.exec = rng.next();
  }
  s.f.vcc = rng.next();
  s.f.m0 = rng.u32();
  s.f.status = (rng.u32() & 1u) | (ctl.priv ? 1u << 5 : 0u);
  s.f.mode = ctl.mode_reg;
  s.f.trapsts = ctl.trapsts;
  s.f.flat_scratch = rng.next();
  s.f.vgpr_write_mask = ctl.wmask ? rng.next() : ~uint64_t{0};
  s.w = WaveMisc{};
  s.w.in_trap_handler = ctl.in_trap;
  if (ctl.gpr_idx && (is_valu(pc) || is_mfma(pc))) {
    idx = 1 + rng.below(15);
    idx_en = (1u + rng.below(15)) << 12;
    s.f.mode |= 1u << 27;
    s.f.m0 = (s.f.m0 & ~0xf0ffu) | idx | idx_en;
  }

  const std::string &enc = pc.ir_encoding;
  // Default VOP3P op_sel_hi: all ones (the assembler default).
  if (enc == "ENC_VOP3P") {
    fields["op_sel_hi"] = 3;
    fields["op_sel_hi_2"] = 1;
  }
  if (pc.encoding == "SMEM")
    fields["imm"] = 1;
  if (pc.encoding == "DS") { // swizzle pattern / permute offset, AGPR data
    fields["offset0"] = rng.below(256);
    fields["offset1"] = rng.below(256);
    fields["acc"] = rng.chance(25) ? 1 : 0;
  }
  // Modifiers.
  if (ctl.mods) {
    if (enc == "ENC_VOP3") {
      fields["abs"] = rng.below(8);
      fields["neg"] = rng.below(8);
      fields["omod"] = rng.below(4);
      fields["clamp"] = rng.below(2);
      fields["op_sel"] = rng.below(16);
    } else if (enc == "VOP3_SDST_ENC") {
      fields["neg"] = rng.below(8);
      fields["omod"] = rng.below(4);
      fields["clamp"] = rng.below(2);
    } else if (enc == "ENC_VOP3P") {
      fields["op_sel"] = rng.below(8);
      fields["op_sel_hi"] = rng.below(4);
      fields["op_sel_hi_2"] = rng.below(2);
      fields["neg"] = rng.below(8);
      fields["neg_hi"] = rng.below(8);
      fields["clamp"] = rng.below(2);
    } else if (enc == "VOP3P_MFMA" || enc == "-") {
      const bool f8f6f4 = pc.mnemonic.find("F8F6F4") != std::string::npos;
      fields["cbsz"] = rng.below(5);
      fields["abid"] = enc == "-" ? 1 : f8f6f4 ? 0 : rng.below(16);
      fields["blgp"] = f8f6f4 ? rng.below(5) : rng.below(8);
    } else {
      return fail("no modifier fields"), std::nullopt;
    }
  }
  if (is_mfma(pc)) {
    if (!ctl.mods)
      fields["abid"] = enc == "-" ? 1 : 0;
    fields["acc"] = rng.below(4);
    fields["acc_cd"] = rng.below(2);
    mfma_fields();
  }

  // Operands.
  for (const PlanOperand &o : pc.operands) {
    DeclOperand d;
    d.name = o.name;
    d.dir = o.dir;
    const std::string &t = o.type;
    const std::string fld = field_of(enc, o.name);
    if (o.implicit || t == "OPR_VCC" || t == "OPR_SDST_EXEC" || t == "OPR_SSRC_SPECIAL_SCC" ||
        t == "OPR_SDST_M0" || t == "OPR_PC") {
      d.kind = "implicit";
      const char *k = t == "OPR_VCC"        ? "vcc"
                      : t == "OPR_SDST_EXEC" ? "exec"
                      : t == "OPR_SDST_M0"   ? "m0"
                      : t == "OPR_PC"        ? "pc"
                                             : "status";
      d.locs = {frame(k)};
      c.decl.push_back(d);
      continue;
    }
    const bool in = o.dir != "out";
    bool ok = true;
    if (o.name == "simm32") {
      const ValueFormat f = parse_format(o.format, o.size);
      std::vector<uint32_t> buf(1);
      lane_value(f, ctl.phase, role++, ctl.random, rng, buf.data());
      if (literal.empty())
        literal = {buf[0]};
      literal_used = true;
      d.kind = "literal";
      d.value = hex(literal[0]);
    } else if (t == "OPR_SIMM16" || t == "OPR_LABEL" || t == "OPR_HWREG" || t == "OPR_SENDMSG" ||
               t == "OPR_WAITCNT") {
      if (t == "OPR_HWREG" && enc == "ENC_SOPK" && !in) {
        // s_getreg_b32: simm16 names the register read; its sdst is the result.
      }
      const uint32_t v = imm16(o);
      fields[fld] = v;
      d.kind = "imm";
      d.value = hex(v);
    } else if (t == "OPR_SIMM4" || t == "OPR_SIMM8") {
      const uint32_t v = forced_imm(o).value_or(rng.below(t == "OPR_SIMM4" ? 16 : 128));
      fields[fld] = v;
      d.kind = "imm";
      d.value = hex(v);
    } else if (t == "OPR_SMEM_OFFSET") {
      const uint32_t v = rng.below(1u << 20) & ~3u;
      fields["offset"] = v;
      d.kind = "imm";
      d.value = hex(v);
    } else if (is_scalar_src(t) || ((t == "OPR_SDST" || t == "OPR_SREG") && in)) {
      const bool plain = t == "OPR_SDST" || t == "OPR_SREG";
      if (pc.encoding == "SMEM" && o.name == "sbase") {
        auto b = pick_s(std::max(2u, dwords_of(o)));
        ok = b.has_value();
        if (ok) {
          d.kind = "sgpr";
          d.locs = slocs(*b, dwords_of(o));
          fields["sbase"] = *b / 2;
          fill_scalar(d.locs, parse_format(o.format, o.size), role++);
        }
      } else if (t == "OPR_SREG" && ctl.sreg_sel >= 0) {
        forced_sreg(o, d, true);
      } else if (plain) {
        auto b = pick_s(dwords_of(o));
        ok = b.has_value();
        if (ok) {
          d.kind = "sgpr";
          d.locs = slocs(*b, dwords_of(o));
          fields[fld] = *b;
          fill_scalar(d.locs, parse_format(o.format, o.size), role++);
        }
      } else {
        ok = source(o, 8, false, true, literal_allowed(t) && !literal_used, d);
      }
    } else if (is_vector_src(t)) {
      const bool modpath = ctl.modpath != 0 && o.name == "src0";
      if (modpath) {
        auto b = pick_v(dwords_of(o), 0, vlimit);
        ok = b.has_value();
        if (ok) {
          d.kind = "vgpr";
          d.locs = vlocs(*b, dwords_of(o));
          fields["src0"] = ctl.modpath == 1 ? 250 : 249;
          fill_vector(d.locs, parse_format(o.format, o.size), role++);
          if (first_vsrc < 0)
            first_vsrc = static_cast<int>(*b);
          ctrl = {*b};
          if (dwords_of(o) > 1)
            ctrl.push_back(*b + 1);
        }
      } else {
        ok = source(o, 9, true, true, literal_allowed(t) && !literal_used, d);
      }
    } else if (t == "OPR_SRC_VGPR" || t == "OPR_SRC_ACCVGPR" || t == "OPR_SRC_VGPR_OR_ACCVGPR" ||
               t == "OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST" || (t == "OPR_VGPR" && in)) {
      bool agpr = t == "OPR_SRC_ACCVGPR";
      if (t == "OPR_SRC_VGPR_OR_ACCVGPR")
        agpr = fields["acc"] >> (o.name == "src0" ? 0 : 1) & 1;
      if (t == "OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST")
        agpr = fields["acc_cd"] & 1;
      if (agpr && ctl.modpath != 0 && o.name == "src0") {
        // DPP/SDWA (V_ACCVGPR_MOV_B32): src0 selects the path, the control dword's src0 byte
        // the AccVGPR.
        auto b = pick_v(1, kAgprBase, kAgprBase + vlimit);
        ok = b.has_value();
        if (ok) {
          d.kind = "vgpr";
          d.locs = vlocs(*b, 1);
          fields["src0"] = ctl.modpath == 1 ? 250 : 249;
          fill_vector(d.locs, parse_format(o.format, o.size), role++);
          ctrl = {*b - kAgprBase};
        }
      } else if (t == "OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST" && ctl.src == SrcMode::Inline) {
        const uint16_t sel = kInline[(ctl.src_k + ctl.phase) % std::size(kInline)];
        fields[fld] = sel;
        d.kind = "const";
        d.value = hex(sel);
      } else if (unsigned enc_reg = 0; auto placed = mfma_place_c(o, enc_reg)) {
        d.kind = "vgpr";
        d.locs = *placed;
        fields[fld] = 256 + enc_reg;
        fill_vector(d.locs, parse_format(o.format, o.size), role++);
      } else {
        const unsigned n = dwords_of(o);
        auto b = agpr ? pick_v(n, kAgprBase, kAgprBase + vlimit) : pick_v(n, 0, vlimit);
        ok = b.has_value();
        if (ok) {
          d.kind = "vgpr";
          d.locs = vlocs(*b, n);
          const unsigned enc_reg = agpr ? *b - kAgprBase : *b;
          fields[fld] = t == "OPR_VGPR" ? enc_reg : 256 + enc_reg;
          const unsigned r = role++;
          fill_vector(d.locs, parse_format(o.format, o.size), r);
          if (!agpr && first_vsrc < 0)
            first_vsrc = static_cast<int>(*b);
          if (!agpr)
            add_indexed(d, *b, n, o.name == "vsrc1" || o.name == "src1" ? 13 : 12,
                        parse_format(o.format, o.size), r, true);
          if (t == "OPR_SRC_VGPR" && !in) // v_swap: the source is also written
            d.dir = "inout";
        }
      }
    } else if (t == "OPR_VGPR" || t == "OPR_ACCVGPR" || t == "OPR_VGPR_OR_ACCVGPR") {
      bool agpr = t == "OPR_ACCVGPR";
      if (t == "OPR_VGPR_OR_ACCVGPR")
        agpr = enc == "ENC_DS" ? fields["acc"] & 1 : fields["acc_cd"] & 1;
      if (enc == "ENC_DS" && in) { // ds data0
        auto b = agpr ? pick_v(1, kAgprBase, kAgprBase + vlimit) : pick_v(1, 0, vlimit);
        ok = b.has_value();
        if (ok) {
          d.kind = "vgpr";
          d.locs = vlocs(*b, 1);
          fields[fld] = agpr ? *b - kAgprBase : *b;
          fill_vector(d.locs, parse_format(o.format, o.size), role++);
        }
      } else {
        ok = vgpr_dst(o, d, agpr);
      }
    } else if (t == "OPR_SDST" || t == "OPR_SREG" || t == "OPR_SREG_NOVCC") {
      if (pc.encoding == "SMEM" && o.name == "sdata") {
        auto b = pick_s(dwords_of(o));
        ok = b.has_value();
        if (ok) {
          d.kind = "sgpr";
          d.locs = slocs(*b, dwords_of(o));
          fields["sdata"] = *b;
        }
      } else if (t == "OPR_SREG" && ctl.sreg_sel >= 0) {
        forced_sreg(o, d, false);
      } else if (t == "OPR_SDST" && ctl.sreg_sel >= 0 && !is_salu(pc)) {
        forced_sreg(o, d, false); // U-VINT: the VOP3 V_CMPX destination
      } else {
        ok = scalar_dst(o, d, t == "OPR_SDST" && is_salu(pc));
      }
    } else {
      return fail("operand type " + t), std::nullopt;
    }
    if (!ok) {
      if (reason.empty())
        fail("no register range for " + o.name);
      return std::nullopt;
    }
    c.decl.push_back(d);
  }

  salu_frame();
  sctrl_frame();

  // VOP3PX2 MFMA scale pair: A and B matrices (not in the inventory operand list) and the
  // v_mfma_ld_scale_b32 prefix.
  std::vector<uint32_t> prefix;
  if (enc == "-") {
    for (const char *nm : {"src0", "src1"}) {
      const bool agpr = fields["acc"] >> (nm[3] == '0' ? 0 : 1) & 1;
      auto b = agpr ? pick_v(8, kAgprBase, kAgprBase + vlimit) : pick_v(8, 0, vlimit);
      if (!b)
        return fail("no MFMA source range"), std::nullopt;
      DeclOperand d{nm, "in", "vgpr", vlocs(*b, 8), ""};
      fields[nm] = 256 + (agpr ? *b - kAgprBase : *b);
      fill_vector(d.locs, parse_format("FMT_NUM_B32", 256), role++);
      c.decl.push_back(d);
    }
    for (DeclOperand &d : c.decl)
      if (d.dir == "-")
        d.dir = d.name == "vdst" ? "out" : "in";
    Fields pf;
    pf["src0"] = fields["scale_src0"];
    pf["src1"] = fields["scale_src1"];
    pf["op_sel_hi"] = 0;
    if (ctl.mods) // op_sel picks the scale byte; the decoder requires op_sel_hi = 0
      pf["op_sel"] = rng.below(4);
    auto p = encode("ENC_VOP3P", 44, pf, {});
    if (!p)
      return fail("prefix"), std::nullopt;
    prefix = *p;
  }

  // Control dword of a DPP or SDWA modifier path.
  std::vector<uint32_t> extra;
  if (ctl.modpath == 1) {
    if (ctrl.empty())
      return fail("DPP needs a VGPR src0"), std::nullopt;
    static constexpr uint16_t ctls[] = {0x0e4, 0x01b, 0x000, 0x0ff, 0x101, 0x108, 0x10f, 0x111,
                                        0x118, 0x11f, 0x121, 0x12f, 0x130, 0x134, 0x138, 0x13c,
                                        0x140, 0x141, 0x142, 0x143, 0x100, 0x110, 0x1ff};
    // 64-bit DPP (v_mov_b64, v_fmac_f64, ...) only takes row_newbcast (0x150-0x15f).
    const bool dpp64 = ctrl.size() > 1;
    if (ctl.mod_word >= 0) {
      uint32_t w = static_cast<uint32_t>(ctl.mod_word) & ~0xffu;
      if (dpp64)
        w = (w & ~(0x1ffu << 8)) | (0x150u + ((w >> 8) & 0xf)) << 8;
      extra = {(ctrl[0] & 0xff) | w};
    } else {
      const uint32_t dpp = dpp64            ? 0x150 + rng.below(16)
                           : rng.chance(20) ? rng.below(256)
                                            : ctls[(ctl.phase + ctl.src_k) % std::size(ctls)];
      const uint32_t bound = rng.below(2);
      const uint32_t mods = rng.chance(40) ? rng.below(16) : 0;
      const uint32_t bank = rng.chance(70) ? 0xf : rng.below(16);
      const uint32_t row = rng.chance(70) ? 0xf : rng.below(16);
      extra = {(ctrl[0] & 0xff) | dpp << 8 | bound << 19 | mods << 20 | bank << 24 | row << 28};
    }
  } else if (ctl.modpath == 2 && ctl.mod_word >= 0) {
    if (ctrl.empty())
      return fail("SDWA needs a VGPR src0"), std::nullopt;
    uint32_t w = (ctrl[0] & 0xff) | (static_cast<uint32_t>(ctl.mod_word) & ~0xffu);
    if (pc.encoding == "VOPC") {
      w &= ~(0x7fu << 8);
      if (w & 1u << 15) { // SD: an SGPR pair sdst, otherwise VCC
        auto b = pick_s(2);
        if (b) {
          w |= (*b & 0x7f) << 8;
          c.decl.push_back({"sdwa_sdst", "out", "sgpr", slocs(*b, 2), ""});
        } else {
          w &= ~(1u << 15);
        }
      }
    }
    if (w & 1u << 23) { // S0: an SGPR src0
      auto b = pick_s(1);
      if (b) {
        w = (w & ~0xffu) | *b;
        c.decl.push_back({"sdwa_src0", "in", "sgpr", slocs(*b, 1), ""});
        fill_scalar(c.decl.back().locs, ValueFormat{}, 7);
      } else {
        w &= ~(1u << 23);
      }
    }
    if (w & 1u << 31) { // S1: an SGPR vsrc1
      auto b = fields.count("vsrc1") ? pick_s(1) : std::nullopt;
      if (b) {
        fields["vsrc1"] = *b;
        c.decl.push_back({"sdwa_src1", "in", "sgpr", slocs(*b, 1), ""});
        fill_scalar(c.decl.back().locs, ValueFormat{}, 8);
      } else {
        w &= ~(1u << 31);
      }
    }
    extra = {w};
  } else if (ctl.modpath == 2) {
    if (ctrl.empty())
      return fail("SDWA needs a VGPR src0"), std::nullopt;
    uint32_t w = ctrl[0] & 0xff;
    const uint32_t src0_sel = rng.below(7), src1_sel = rng.below(7);
    const uint32_t src_mods = rng.chance(40) ? rng.below(16) : 0;
    if (pc.encoding == "VOPC") {
      // sdst [14:8] with SD [15]; SD = 0 writes VCC.
      if (rng.chance(50)) {
        auto b = pick_s(2);
        if (b) {
          w |= (*b & 0x7f) << 8 | 1u << 15;
          c.decl.push_back({"sdwa_sdst", "out", "sgpr", slocs(*b, 2), ""});
        }
      }
    } else {
      w |= rng.below(7) << 8 | rng.below(3) << 11 | (rng.chance(30) ? 1u : 0u) << 13 |
           (rng.chance(30) ? rng.below(4) : 0u) << 14;
    }
    w |= src0_sel << 16 | (src_mods & 3) << 19 | src1_sel << 24 | (src_mods >> 2) << 27;
    if (rng.chance(10)) // SGPR src0 (S0)
    {
      auto b = pick_s(1);
      if (b) {
        w = (w & ~0xffu) | *b | 1u << 23;
        c.decl.push_back({"sdwa_src0", "in", "sgpr", slocs(*b, 1), ""});
        fill_scalar(c.decl.back().locs, ValueFormat{}, 7);
      }
    }
    extra = {w};
  }
  if (!literal.empty())
    extra.insert(extra.end(), literal.begin(), literal.end());

  auto words = encode(enc == "-" ? "VOP3P_MFMA" : enc, static_cast<unsigned>(std::max(pc.opcode, 0)),
                      fields, extra);
  if (enc == "-") {
    const unsigned op = pc.mnemonic.find("16X16") != std::string::npos ? 45 : 46;
    words = encode("VOP3P_MFMA", op, fields, {});
    if (words)
      words->insert(words->begin(), prefix.begin(), prefix.end());
  }
  if (!words)
    return fail("no builder for " + enc), std::nullopt;
  c.words = *words;
  c.implicit = pc.implicit;
  return c;
}

} // namespace

std::optional<Case> build_case(const PlanClass &pc, const Control &ctl, uint64_t seed,
                               std::string &reason) {
  Builder b(pc, ctl, seed);
  auto c = b.build();
  reason = b.reason;
  return c;
}

// The DPP/SDWA modifier-path budget (unit p2-dppsdwa, kind dppsdwa, added to a class's own
// budget): explicit DPP and SDWA control dwords (Control::mod_word), the controls in turn in the
// semantics modes 0, 1, 2, 3 and 7. DPP: quad_perm (identity, reverse, lane-0 broadcast,
// mixed), row_shl/row_shr/row_ror by 1, 8 and 15, wave_shl/rol/shr/ror, row_mirror,
// row_half_mirror, row_bcast15/31, row_newbcast (0x150-0x15f; 64-bit DPP only takes these) and
// reserved controls; row and bank masks, bound_ctrl under controls that leave lanes without a
// source, the source neg/abs bits and the unused bits 17-18 (cdna4 encodes no FI, dpp_fi_ stays
// 0), under all, random, alternating and single-lane EXEC, with a VGPR write mask and at the
// issue boundary. SDWA: every dst_sel with each dst_unused (pad, sext, preserve; 3 is reserved),
// src0_sel/src1_sel with and without sext, the source neg/abs bits, clamp, omod 1-3, an SGPR src0
// (S0) and vsrc1 (S1), reserved selectors; VOPC: VCC and an SGPR pair sdst (SD). Modes the class
// rejects (arith_routes.jsonl) keep two witnesses per path.
static void add_dppsdwa_budget(const PlanClass &pc, std::vector<Control> &out) {
  static constexpr int kModes[] = {0, 1, 2, 3, 7};
  std::map<std::pair<int, int>, unsigned> rejected_seen;
  unsigned n = 0;
  auto add = [&](int path, const std::string &name, uint32_t word, int exec, bool wmask = false,
                 bool issue = false) {
    const int m = issue ? 7 : kModes[n % 5];
    const bool rejected = std::find(pc.rejected_modes.begin(), pc.rejected_modes.end(), m) !=
                          pc.rejected_modes.end();
    if (!rejected || issue || rejected_seen[{path, m}]++ < 2)
      out.push_back({.label = std::string("dppsdwa_") + (path == 1 ? "dpp_" : "sdwa_") + name +
                              "/m" + std::to_string(m) + "/" + std::to_string(n),
                     .boundary = issue ? "issue" : "callback", .mode = m, .exec = exec,
                     .phase = n, .random = n % 2 == 1, .modpath = path, .wmask = wmask,
                     .mod_word = int64_t{word}});
    ++n;
  };
  const uint32_t all = 0xffu << 24; // row and bank masks 0xf
  if (pc.modifier.find("dpp") != std::string::npos) {
    static const std::pair<const char *, uint32_t> ctls[] = {
        {"quad_perm_id", 0x0e4},    {"quad_perm_rev", 0x01b},  {"quad_perm_bcast", 0x000},
        {"quad_perm_mix", 0x093},   {"row_shl1", 0x101},       {"row_shl8", 0x108},
        {"row_shl15", 0x10f},       {"row_shr1", 0x111},       {"row_shr8", 0x118},
        {"row_shr15", 0x11f},       {"row_ror1", 0x121},       {"row_ror8", 0x128},
        {"row_ror15", 0x12f},       {"wave_shl1", 0x130},      {"wave_rol1", 0x134},
        {"wave_shr1", 0x138},       {"wave_ror1", 0x13c},      {"row_mirror", 0x140},
        {"row_half_mirror", 0x141}, {"row_bcast15", 0x142},    {"row_bcast31", 0x143},
        {"row_newbcast0", 0x150},   {"row_newbcast15", 0x15f}, {"reserved_100", 0x100},
        {"reserved_120", 0x120},    {"reserved_131", 0x131},   {"reserved_160", 0x160},
        {"reserved_1ff", 0x1ff}};
    unsigned j = 0;
    for (const auto &[name, ctl] : ctls) {
      add(1, name, all | ctl << 8 | (j % 3 == 0 ? 1u << 19 : 0u), j % 4 == 1 ? 4 : 0);
      ++j;
    }
    // Masks, bound_ctrl, modifiers and the unused bits, on controls with and without lanes
    // that have no source.
    static const std::tuple<const char *, uint32_t, uint32_t, uint32_t> masks[] = {
        {"row_mask5", 0x111, 0x5, 0xf},     {"row_maska", 0x0e4, 0xa, 0xf},
        {"bank_mask3", 0x101, 0xf, 0x3},    {"bank_maskc", 0x01b, 0xf, 0xc},
        {"masks_partial", 0x121, 0x6, 0x9}, {"masks_zero", 0x111, 0x0, 0x0}};
    for (const auto &[name, ctl, row, bank] : masks)
      add(1, name, row << 28 | bank << 24 | ctl << 8, 4);
    for (uint32_t ctl : {0x101u, 0x11fu, 0x130u, 0x138u, 0x142u})
      for (uint32_t bound = 0; bound < 2; ++bound)
        add(1, "bound_ctrl" + std::to_string(bound) + "_" + std::to_string(ctl),
            all | ctl << 8 | bound << 19, bound ? 2 : 4);
    for (uint32_t mods : {0x1u, 0x2u, 0x4u, 0x8u, 0x5u, 0xfu})
      add(1, "mods" + std::to_string(mods), all | 0x0e4u << 8 | mods << 20, 0);
    add(1, "unused_bits", all | 0x111u << 8 | 3u << 17, 0);
    add(1, "unused_bits_bound", all | 0x111u << 8 | 3u << 17 | 1u << 19, 4);
    for (int e = 1; e <= 4; ++e)
      add(1, "exec" + std::to_string(e), all | 0x121u << 8, e);
    add(1, "wmask", all | 0x111u << 8, 4, true);
    add(1, "wmask_rowmask", 0x5u << 28 | 0xfu << 24 | 0x0e4u << 8, 0, true);
    add(1, "issue", all | 0x134u << 8, 0, false, true);
    add(1, "issue_exec", all | 0x111u << 8, 4, false, true);
  }
  if (pc.modifier.find("sdwa") != std::string::npos) {
    const bool vopc = pc.encoding == "VOPC";
    const uint32_t dword = 6u << 16 | 6u << 24; // src0_sel, src1_sel DWORD
    const uint32_t dst = vopc ? 0u : 6u << 8;   // dst_sel DWORD
    if (vopc) {
      add(2, "vcc", dword, 4);
      add(2, "sdst", dword | 1u << 15, 4);
      add(2, "sdst_sel", dword | 1u << 15 | 2u << 16, 2);
    } else {
      for (uint32_t sel = 0; sel < 8; ++sel)
        for (uint32_t unused = 0; unused < 3; ++unused)
          if (sel < 7 || unused == 0)
            add(2, "dst_sel" + std::to_string(sel) + "_unused" + std::to_string(unused),
                dword | sel << 8 | unused << 11, (sel + unused) % 3 == 0 ? 4 : 0);
      add(2, "dst_unused3", dword | 1u << 8 | 3u << 11, 0);
      for (uint32_t c = 0; c < 2; ++c)
        add(2, "clamp" + std::to_string(c + 1), dword | 6u << 8 | 1u << 13 | c << 14,
            c ? 4 : 0);
      for (uint32_t o = 1; o < 4; ++o)
        add(2, "omod" + std::to_string(o), dword | 6u << 8 | o << 14, o == 2 ? 4 : 0);
      add(2, "clamp_omod_word1", dword | 5u << 8 | 1u << 13 | 1u << 14, 4);
    }
    for (uint32_t sel = 0; sel < 8; ++sel)
      for (uint32_t sext = 0; sext < 2; ++sext)
        add(2, "src_sel" + std::to_string(sel) + "_sext" + std::to_string(sext),
            dst | sel << 16 | sext << 19 | (sel == 7 ? 6u : 6u - sel) << 24 | sext << 27,
            sel % 2 ? 4 : 0);
    for (uint32_t mods : {0x1u, 0x2u, 0x4u, 0x8u, 0x5u, 0xau, 0xfu})
      add(2, "neg_abs" + std::to_string(mods),
          dst | 4u << 16 | 4u << 24 | (mods & 3) << 20 | (mods >> 2) << 28, mods % 2 ? 4 : 0);
    add(2, "s0", dst | dword | 1u << 23, 4);
    add(2, "s0_sel", (vopc ? 0u : 4u << 8) | 1u << 16 | 1u << 19 | 6u << 24 | 1u << 23, 0);
    add(2, "s1", dst | dword | 1u << 31, 4);
    add(2, "s1_sel", (vopc ? 0u : 5u << 8) | 6u << 16 | 2u << 24 | 1u << 27 | 1u << 31, 0);
    for (int e = 1; e <= 4; ++e)
      add(2, "exec" + std::to_string(e), (vopc ? 0u : 4u << 8 | 2u << 11) | dword, e);
    add(2, "wmask", (vopc ? 0u : 4u << 8 | 2u << 11) | dword, 4, true);
    add(2, "issue", dst | dword, 0, false, true);
    add(2, "issue_exec", (vopc ? 0u : 4u << 8 | 2u << 11) | dword, 4, false, true);
  }
}

// The pilot budget (plan unit 1e): every semantics mode on the paths the Lean pilot bodies
// distinguish. Per mode 0, 1, 2, 3: EXEC = 0 (ordered before the mode-3 rejection), boundary
// sweeps (NaN-heavy tables for the loose modes), random sources, VOP3 modifiers, a random VGPR
// write mask under random EXEC, and the issue boundary; MODE variants in modes 0 and 2; the write
// mask also in mode 7.
static void add_pilot_budget(const PlanClass &pc, unsigned S7, std::vector<Control> &out) {
  auto lab = [](std::string a, int m, unsigned i) {
    return a + "/m" + std::to_string(m) + "/" + std::to_string(i);
  };
  for (int m : {0, 1, 2, 3}) {
    out.push_back({.label = lab("pilot_exec_zero", m, 0), .mode = m, .exec = 1});
    const unsigned np = std::min(S7, m == 3 ? 4u : 12u);
    for (unsigned p = 0; p < np; ++p)
      out.push_back({.label = lab("pilot_sweep", m, p), .mode = m, .mode_reg = kModeBase, .phase = p});
    for (unsigned i = 0; i < 4; ++i)
      out.push_back({.label = lab("pilot_random", m, i), .mode = m, .exec = i % 2 ? 4 : 0,
                     .random = true});
    if (is_vop3(pc))
      for (unsigned i = 0; i < 6; ++i)
        out.push_back({.label = lab("pilot_mods", m, i), .mode = m, .phase = i, .mods = true});
    for (unsigned i = 0; i < 2; ++i)
      out.push_back({.label = lab("pilot_wmask", m, i), .mode = m, .exec = i == 0 ? 4 : 0,
                     .random = true, .wmask = true});
    out.push_back({.label = lab("pilot_issue", m, 0), .boundary = "issue", .mode = m,
                   .random = true});
  }
  if (pc.fp)
    for (int m : {0, 2})
      for (const ModeVariant &v : kModeVariants)
        out.push_back({.label = lab(std::string("pilot_mode_") + v.name, m, 0), .mode = m,
                       .mode_reg = v.mode, .random = true});
  for (unsigned i = 0; i < 2; ++i)
    out.push_back({.label = lab("pilot_wmask", 7, i), .mode = 7, .exec = i == 0 ? 4 : 0,
                   .random = true, .wmask = true});
}

// The VFP family budget (p2-vfp, after the pilot budget): MODE trap enables (EXCP_EN [18:12])
// at the callback boundary in modes 0, 2 and 7 (sweeps and random sources) with two single
// enables in mode 7, and at the issue boundary in modes 0 and 2; MODE variants in mode 1 (the
// pilot budget covers 0 and 2, the common schedule 3 and 7); VOP3P modifiers (op_sel, op_sel_hi,
// neg_lo, neg_hi, clamp) in modes 0-3, which the pilot budget leaves out; two more VOP3 modifier
// cases (op_sel halves and byte selects) in modes 2 and 7; a random VGPR write mask under random
// EXEC in modes 0, 2 and 7; TRAPSTS causes already set on entry in modes 0 and 7.
static void add_vfp_budget(const PlanClass &pc, unsigned S7, std::vector<Control> &out) {
  auto lab = [](std::string a, int m, unsigned i) {
    return a + "/m" + std::to_string(m) + "/" + std::to_string(i);
  };
  constexpr uint32_t kExcpEn = kModeBase | 0x7fu << 12;
  for (int m : {0, 2, 7}) {
    const unsigned np = std::min(S7, 2u);
    for (unsigned p = 0; p < np; ++p)
      out.push_back({.label = lab("vfp_excp_en", m, p), .mode = m, .mode_reg = kExcpEn, .phase = p});
    out.push_back({.label = lab("vfp_excp_en", m, np), .mode = m, .mode_reg = kExcpEn, .exec = 4,
                   .random = true});
    out.push_back({.label = lab("vfp_wmask", m, 0), .mode = m, .exec = 4, .random = true,
                   .wmask = true});
  }
  for (unsigned b : {12u, 17u}) // invalid, inexact
    out.push_back({.label = lab("vfp_excp_en_" + std::to_string(b), 7, 0), .mode = 7,
                   .mode_reg = kModeBase | 1u << b, .random = true});
  for (int m : {0, 2})
    out.push_back({.label = lab("vfp_issue_excp_en", m, 0), .boundary = "issue", .mode = m,
                   .mode_reg = kExcpEn, .random = true});
  if (pc.fp)
    for (const ModeVariant &v : kModeVariants)
      out.push_back({.label = lab(std::string("vfp_mode_") + v.name, 1, 0), .mode = 1,
                     .mode_reg = v.mode, .random = true});
  if (pc.ir_encoding == "ENC_VOP3P")
    for (int m : {0, 1, 2, 3})
      for (unsigned i = 0; i < 6; ++i)
        out.push_back({.label = lab("vfp_mods", m, i), .mode = m, .phase = i, .mods = true});
  if (is_vop3(pc))
    for (int m : {2, 7})
      out.push_back({.label = lab("vfp_mods", m, 0), .mode = m, .random = true, .mods = true});
  for (int m : {0, 7})
    out.push_back({.label = lab("vfp_trapsts", m, 0), .mode = m, .random = true,
                   .trapsts = 0x5});
}

// The U-VINT budget: per semantics mode 0, 1, 2, 3 the EXEC patterns (EXEC = 0, alternating,
// one lane, random), a narrowed VGPR write mask under random and full EXEC, VOP3 modifiers and
// the issue boundary; in mode 7 the write mask under every EXEC pattern, under M0 GPR indexing
// and with the destination outside a small allocation; a nonzero TRAPSTS (float-compare causes
// accumulate into it, V_CLREXCP clears it); for FP classes the MODE variants (denormals, IEEE,
// DX10_CLAMP) on the sweep tables in every mode.
static void add_vint_budget(const PlanClass &pc, std::vector<Control> &out) {
  auto lab = [](std::string a, int m, unsigned i) {
    return "vint_" + a + "/m" + std::to_string(m) + "/" + std::to_string(i);
  };
  for (int m : {0, 1, 2, 3}) {
    for (int e = 1; e <= 4; ++e)
      out.push_back({.label = lab("exec", m, e), .mode = m, .exec = e, .phase = unsigned(e),
                     .random = e == 4});
    for (unsigned i = 0; i < 2; ++i)
      out.push_back({.label = lab("wmask", m, i), .mode = m, .exec = i == 0 ? 4 : 0,
                     .random = true, .wmask = true});
    if (is_vop3(pc))
      for (unsigned i = 0; i < 4; ++i)
        out.push_back({.label = lab("mods", m, i), .mode = m, .exec = i % 2 ? 4 : 0, .phase = i,
                       .random = i >= 2, .mods = true});
    for (unsigned i = 0; i < 2; ++i)
      out.push_back({.label = lab("issue", m, i), .boundary = "issue", .mode = m,
                     .exec = i == 0 ? 0 : 4, .random = true});
  }
  for (int e = 0; e <= 4; ++e)
    out.push_back({.label = lab("wmask", 7, 2 + e), .mode = 7, .exec = e, .random = true,
                   .wmask = true});
  for (unsigned i = 0; i < 2; ++i) {
    out.push_back({.label = lab("wmask_gpr_idx", 7, i), .mode = 7, .exec = 4, .phase = i,
                   .random = true, .gpr_idx = true, .wmask = true});
    out.push_back({.label = lab("wmask_discard", 7, i), .mode = 7, .exec = 4, .random = true,
                   .discard = true, .wmask = true});
  }
  for (int m : {3, 7})
    for (uint32_t t : {0x7fu, 0x55u})
      out.push_back({.label = lab("trapsts", m, t), .mode = m, .exec = 4, .random = true,
                     .trapsts = t});
  if (pc.fp)
    for (int m : {0, 1, 2, 3, 7}) {
      unsigned p = 0;
      for (const ModeVariant &v : kModeVariants)
        out.push_back({.label = lab(std::string("mode_") + v.name, m, 0), .mode = m,
                       .mode_reg = v.mode, .phase = p++});
    }
}

// The U-VINT scalar-destination budget (kind vint_sdst): the class's OPR_SREG operands (the VOP3
// compare and carry-out SGPR pair, the VOP3 carry-in and condition) or its VALU OPR_SDST
// destination (the VOP3 V_CMPX SGPR pair) at fixed selectors: SGPRs (0, the last pair 100, the
// pair 101 crossing into FLAT_SCRATCH), FLAT_SCRATCH, XNACK_MASK, VCC, the odd pair 107, TTMP
// pairs (also the last pair 122 and the crossing 123) without and with STATUS.PRIV; OPR_SDST also
// takes M0 and EXEC (OPR_SREG decodes 0-123 only, cdna4 operand.cpp). Random sources under random
// EXEC in mode 7, VCC, TTMP (and EXEC) in mode 3, and FLAT_SCRATCH, TTMP (and EXEC) at the issue
// boundary.
static void add_vint_sdst_budget(const PlanClass &pc, std::vector<Control> &out) {
  auto has = [&](const char *t) {
    return std::any_of(pc.operands.begin(), pc.operands.end(),
                       [&](const PlanOperand &o) { return o.type == t; });
  };
  const bool sreg = has("OPR_SREG"), sdst = !is_salu(pc) && has("OPR_SDST");
  if (!sreg && !sdst)
    return;
  auto lab = [](std::string a, int m, unsigned i) {
    return "vint_" + a + "/m" + std::to_string(m) + "/" + std::to_string(i);
  };
  std::vector<int> sels = {0, 100, 101, 102, 104, 106, 107, 108, 110, 122, 123};
  std::vector<int> m3 = {106, 108}, issue = {102, 108};
  if (sdst) {
    sels.insert(sels.end(), {124, 126});
    m3.push_back(126);
    issue.push_back(126);
  }
  for (unsigned i = 0; i < sels.size(); ++i)
    for (unsigned v = 0; v < 2; ++v)
      out.push_back({.label = lab("sdst", 7, 2 * i + v), .mode = 7, .exec = 4, .random = true,
                     .priv = v == 1, .sreg_sel = sels[i]});
  for (int sel : m3)
    out.push_back({.label = lab("sdst", 3, static_cast<unsigned>(sel)), .mode = 3, .exec = 4,
                   .random = true, .sreg_sel = sel});
  for (int sel : issue)
    out.push_back({.label = lab("sdst_issue", 7, static_cast<unsigned>(sel)),
                   .boundary = "issue", .mode = 7, .exec = 4, .random = true, .priv = true,
                   .sreg_sel = sel});
}

// The mfma budget (unit p2-mfma): the MFMA paths the Lean bodies distinguish
// (RjIsa/Glue/Mfma.lean). Mode 7: every CBSZ/ABID/BLGP value, valid and invalid, with every
// ACC/ACC_CD combination (F8F6F4: every format pair and three encodings the decoder rejects),
// inline-constant C, M0 GPR indexing, the unallocated destination, D tuples across v255 and past
// a255, and C in place. Per mode 0-3: a sweep, random sources with drawn and with explicit control
// fields (outside F8F6F4 mostly invalid), EXEC = 0, a random VGPR write mask, an inline-constant
// C, the issue boundary, and flush-all and FP16_OVFL MODE variants.
static void add_mfma_budget(const PlanClass &pc, std::vector<Control> &out) {
  auto lab = [](std::string a, int m, unsigned i) {
    return a + "/m" + std::to_string(m) + "/" + std::to_string(i);
  };
  const bool f8f6f4 = pc.mnemonic.find("F8F6F4") != std::string::npos;
  bool const_c = false, sparse = false;
  for (const PlanOperand &o : pc.operands) {
    const_c |= o.type == "OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST";
    sparse |= o.name == "src2" && o.type == "OPR_SRC_VGPR";
  }
  // F8F6F4: the 25 (CBSZ, BLGP) format pairs, then three the decoder rejects (formats 5-7, ABID).
  const unsigned nf = f8f6f4 ? 28 : 16;
  for (unsigned i = 0; i < nf; ++i) {
    int cbsz = static_cast<int>(f8f6f4 ? i / 5 : i % 8);
    int blgp = static_cast<int>(f8f6f4 ? i % 5 : (5 * i + 3) % 8);
    int abid = f8f6f4 ? -1 : static_cast<int>(i);
    if (f8f6f4 && i >= 25) {
      cbsz = i == 25 ? 5 : 0;
      blgp = i == 26 ? 7 : 0;
      abid = i == 27 && pc.ir_encoding != "-" ? 15 : -1;
    }
    out.push_back({.label = lab("mfma_fields", 7, i), .mode = 7, .random = true, .mods = true,
                   .cbsz = cbsz, .abid = abid, .blgp = blgp, .acc = static_cast<int>(i % 4),
                   .acc_cd = static_cast<int>(i / 4 % 2)});
  }
  for (int m : {0, 1, 2, 3}) {
    const unsigned u = static_cast<unsigned>(m);
    out.push_back({.label = lab("mfma_sweep", m, 1), .mode = m, .mode_reg = kModeBase, .phase = 1});
    out.push_back({.label = lab("mfma_random", m, 0), .mode = m, .exec = 4, .random = true,
                   .mods = true});
    out.push_back({.label = lab("mfma_random", m, 1), .mode = m, .random = true, .mods = true,
                   .cbsz = f8f6f4 ? 4 - m : (m + 5) % 8,
                   .abid = f8f6f4 ? -1 : static_cast<int>(3 * u + 7) % 16,
                   .blgp = f8f6f4 ? m : (3 * m + 5) % 8, .acc = m, .acc_cd = m % 2});
    if (m != 3)
      out.push_back({.label = lab("mfma_exec_zero", m, 0), .mode = m, .exec = 1});
    out.push_back({.label = lab("mfma_wmask", m, 0), .mode = m, .exec = 4, .random = true,
                   .wmask = true});
    if (const_c)
      out.push_back({.label = lab("mfma_inline", m, 0), .mode = m, .src = SrcMode::Inline,
                     .src_k = 8 + 2 * u});
    out.push_back({.label = lab("mfma_issue", m, 0), .boundary = "issue", .mode = m,
                   .random = true});
    if (pc.fp)
      for (uint32_t v : {0x300u, kModeBase | 1u << 23})
        out.push_back({.label = lab(v == 0x300u ? "mfma_mode_flush_all" : "mfma_mode_fp16_ovfl", m, 0),
                       .mode = m, .mode_reg = v, .random = true});
  }
  if (const_c)
    for (unsigned i = 0; i < 4; ++i) // 0.5, -0.5, 1.0, 1/(2pi): the F64 mode-7 widening
      out.push_back({.label = lab("mfma_inline", 7, i), .mode = 7, .src = SrcMode::Inline,
                     .src_k = i == 3 ? 16 : 8 + i});
  for (unsigned i = 0; i < 4; ++i)
    out.push_back({.label = lab("mfma_gpr_idx", i == 3 ? 3 : 7, i), .mode = i == 3 ? 3 : 7,
                   .phase = i, .random = true, .gpr_idx = true,
                   .acc = i < 2 ? 0 : -1, .acc_cd = i < 2 ? static_cast<int>(i) : -1});
  for (int cd : {0, 1})
    out.push_back({.label = lab("mfma_discard", 7, static_cast<unsigned>(cd)), .mode = 7,
                   .random = true, .discard = true, .acc_cd = cd});
  for (int place : {1, 2, 3})
    for (int cd : {0, 1}) {
      if ((place == 1 && cd == 1) || (place == 2 && cd == 0) || (place == 3 && sparse))
        continue;
      out.push_back({.label = lab("mfma_place" + std::to_string(place), 7, static_cast<unsigned>(cd)),
                     .mode = 7, .random = true, .acc_cd = cd, .place = place});
    }
}

// The U-SALU budgets (tools/isarec/budgets/salu.json); a class lists the kinds it takes:
//   salu_scc     STATUS.SCC forced to 0 and to 1 in every semantics mode (sweep and random
//                sources) and at the issue boundary;
//   salu_pair    every special selector on each scalar source; every special SDST destination
//                in modes 3 and 7, the TTMPs also with STATUS.PRIV and in the trap handler; fixed
//                OPR_SREG selectors (SGPRs, FLAT_SCRATCH, XNACK_MASK, VCC, TTMPs, odd pairs)
//                for the saveexec/wrexec and S_MOVREL operands (M0 and EXEC do not decode);
//   salu_lit     a literal on each scalar source in every mode, and random literal values;
//   salu_movrel  M0 for S_MOVRELS/S_MOVRELD: absolute values (in and out of range, wrapping),
//                and offsets from fixed SGPR/VCC/TTMP base selectors to region edges,
//                FLAT_SCRATCH, XNACK_MASK, the end of the SGPR allocation and below the base,
//                with and without STATUS.PRIV.
static void add_salu_budget(const PlanClass &pc, std::vector<Control> &out) {
  auto has = [&](const char *k) {
    return std::find(pc.budget.begin(), pc.budget.end(), k) != pc.budget.end();
  };
  auto lab = [](std::string a, int m, unsigned i) {
    return a + "/m" + std::to_string(m) + "/" + std::to_string(i);
  };
  // Scalar sources that take a source kind: (role, special selectors accepted); the plain
  // OPR_SDST/OPR_SREG sources take a role but no kind. Destinations: SDST width, any OPR_SREG.
  std::vector<std::pair<unsigned, unsigned>> srcs;
  unsigned role = 0, sdst_words = 0;
  bool sreg = false;
  for (const PlanOperand &o : pc.operands) {
    if (o.implicit)
      continue;
    const bool in = o.dir != "out";
    if (in && is_scalar_src(o.type)) {
      unsigned n = 0;
      for (const Special &s : kSpecialSrc)
        if ((dwords_of(o) == 1 || s.pair_ok) && s.sel != 254)
          ++n;
      srcs.push_back({role++, n});
    } else if (in && (o.type == "OPR_SDST" || o.type == "OPR_SREG")) {
      ++role;
    }
    if (!in && o.type == "OPR_SDST")
      sdst_words = dwords_of(o);
    if (o.type == "OPR_SREG")
      sreg = true;
  }
  const int modes[] = {0, 1, 2, 3, 7};
  if (has("salu_scc")) {
    for (int m : modes)
      for (int v = 0; v < 2; ++v)
        for (unsigned i = 0; i < 2; ++i)
          out.push_back({.label = lab("salu_scc" + std::to_string(v), m, i), .mode = m,
                         .phase = i, .random = i == 1, .scc = v});
    for (int v = 0; v < 2; ++v)
      out.push_back({.label = lab("salu_scc_issue" + std::to_string(v), 7, 0),
                     .boundary = "issue", .mode = 7, .random = true, .scc = v});
  }
  if (has("salu_lit"))
    for (const auto &s : srcs) {
      const std::string a = "salu_lit_r" + std::to_string(s.first);
      for (int m : modes)
        out.push_back({.label = lab(a, m, 0), .mode = m, .phase = static_cast<unsigned>(m),
                       .src = SrcMode::Literal, .src_role = s.first});
      for (unsigned i = 0; i < 4; ++i)
        out.push_back({.label = lab(a, 7, 1 + i), .mode = 7, .random = true,
                       .src = SrcMode::Literal, .src_k = i, .src_role = s.first});
    }
  if (has("salu_pair")) {
    for (const auto &s : srcs)
      for (unsigned k = 0; k < s.second; ++k)
        out.push_back({.label = lab("salu_src_special_r" + std::to_string(s.first), 7, k),
                       .mode = 7, .random = true, .src = SrcMode::Special, .src_k = k,
                       .src_role = s.first});
    if (sdst_words) {
      // kSpecialDst usable at this width; the TTMPs are its last entries.
      const unsigned n = sdst_words == 1 ? 6 : 4, ttmps = sdst_words == 1 ? 2 : 1;
      for (int m : {3, 7}) {
        for (unsigned k = 0; k < n; ++k)
          out.push_back({.label = lab("salu_dst_special", m, k), .mode = m, .random = true,
                         .special_dst = true, .src_k = k});
        for (unsigned k = n - ttmps; k < n; ++k)
          for (unsigned v = 0; v < 2; ++v)
            out.push_back({.label = lab("salu_dst_ttmp", m, 2 * k + v), .mode = m,
                           .random = true, .special_dst = true, .priv = v == 0,
                           .in_trap = v == 1, .src_k = k});
      }
    }
    if (sreg) {
      static constexpr int sels[] = {0, 100, 101, 102, 104, 106, 107, 108, 110, 122, 123};
      for (unsigned i = 0; i < std::size(sels); ++i)
        for (unsigned v = 0; v < 2; ++v)
          out.push_back({.label = lab("salu_sreg", 7, 2 * i + v), .mode = 7, .random = true,
                         .priv = v == 1, .sreg_sel = sels[i]});
      for (int sel : {0, 106, 108})
        out.push_back({.label = lab("salu_sreg", 3, static_cast<unsigned>(sel)), .mode = 3,
                       .random = true, .sreg_sel = sel});
    }
  }
  if (has("salu_movrel")) {
    static constexpr int64_t fixed[] = {0,          1,          2,          3,          4,
                                        5,          7,          8,          16,         33,
                                        64,         101,        0x10000,    0x7fffffff, 0x80000000,
                                        0xfffffffe, 0xffffffff};
    for (unsigned i = 0; i < std::size(fixed); ++i)
      out.push_back({.label = lab("salu_m0", 7, i), .mode = 7, .random = true, .m0 = fixed[i]});
    // (base selector, selector M0 indexes to).
    static constexpr std::pair<int, int> rel[] = {
        {0, 0},     {0, 1},     {0, 2},     {0, 101},   {0, 102},   {0, 104},   {0, 106},
        {0, 107},   {0, 108},   {10, 9},    {50, 51},   {99, 100},  {100, 101}, {100, 102},
        {101, 101}, {101, 106}, {101, 107}, {105, 106}, {106, 106}, {106, 107}, {107, 107},
        {106, 108}, {107, 108}, {106, 105}, {108, 108}, {108, 109}, {108, 111}, {108, 122},
        {108, 123}, {108, 124}, {110, 115}, {122, 123}, {123, 123}, {123, 124}, {108, 107},
        {109, 110}};
    for (unsigned i = 0; i < std::size(rel); ++i)
      for (unsigned v = 0; v < 2; ++v)
        out.push_back({.label = lab("salu_m0_rel", 7, 2 * i + v), .mode = 7, .random = true,
                       .priv = v == 1, .m0 = rel[i].second, .m0_rel = true,
                       .sreg_sel = rel[i].first});
    for (unsigned i = 0; i < 5; ++i)
      out.push_back({.label = lab("salu_m0_rel", 3, i), .mode = 3, .random = true,
                     .m0 = rel[i * 7].second, .m0_rel = true, .sreg_sel = rel[i * 7].first});
    out.push_back({.label = lab("salu_m0_issue", 7, 0), .boundary = "issue", .mode = 7,
                   .random = true, .m0 = 3});
  }
}

// The U-SCTRL budgets (tools/isarec/budgets/sctrl.json); a class lists the kinds it takes:
//   sctrl_branch   relative branches: each deciding condition (SCC, VCC, EXEC, STATUS.CDBG*)
//                  forced both ways, on edge and random offsets, at the callback and the issue
//                  boundary; PC edges (around 2^47, 2^48 and 2^64) at the callback boundary;
//   sctrl_pc       S_SETPC/S_SWAPPC/S_CALL/S_RFE*: edge targets (48-bit wrap, sign bit 47, the
//                  0x1FFFF relative form) and PC edges, the RFE forms in and out of the trap
//                  handler with random saved STATUS/EXEC and STATUS.HALT;
//   sctrl_fork     the branch stack: every MODE.CSP with uniform, divergent and random compare
//                  masks under full, random and zero EXEC (S_CBRANCH_JOIN: small saved CSPs);
//   sctrl_hwreg    every HWREG id 0-63 with the full field, bit 0, bit 31 and bits 19:8, the
//                  full field in the trap handler and with a trap handler; S_SETREG of MODE,
//                  STATUS and TRAPSTS at the issue boundary;
//   sctrl_gpr_idx  every GPR_IDX mode (SIMM4 / SIMM16[3:0]) and index edges, MODE.GPR_IDX_EN off
//                  and on, at both boundaries;
//   sctrl_vskip    S_SETVSKIP with MODE.VSKIP off and on, every inline bit index, sources 0, ~0
//                  and random, at both boundaries;
//   sctrl_halt     S_SETHALT/S_SENDMSG(HALT)/S_TRAP: immediates with STATUS.HALT/FATAL_HALT, the
//                  self-halt latch and the trap handler state, at both boundaries.
static void add_sctrl_budget(const PlanClass &pc, std::vector<Control> &out) {
  auto has = [&](const char *k) {
    return std::find(pc.budget.begin(), pc.budget.end(), k) != pc.budget.end();
  };
  auto lab = [](std::string a, int m, unsigned i) {
    return a + "/m" + std::to_string(m) + "/" + std::to_string(i);
  };
  auto base = [](std::string label, int mode, const char *boundary) {
    Control k;
    k.label = std::move(label);
    k.mode = mode;
    k.boundary = boundary;
    k.random = true;
    return k;
  };
  const std::string &mn = pc.mnemonic;
  auto mn_has = [&](const char *s) { return mn.find(s) != std::string::npos; };
  const char *bounds[] = {"callback", "issue"};
  static constexpr uint64_t kPcEdges[] = {0x0,
                                          0x7ffffffffffcull,
                                          0x800000000000ull,
                                          0xfffffffffffcull,
                                          0x1000000000000ull,
                                          0xfffffffffffffffcull};

  if (has("sctrl_branch")) {
    // The condition variants, as functions of a control.
    std::vector<std::function<void(Control &)>> conds;
    if (mn_has("SCC"))
      for (int v = 0; v < 2; ++v)
        conds.push_back([v](Control &k) { k.scc = v; });
    else if (mn_has("VCC"))
      for (uint64_t v : {0x0ull, 0x1ull, 0x8000000000000000ull, ~0ull, 0xffffffff00000000ull})
        conds.push_back([v](Control &k) { k.vcc = v; });
    else if (mn_has("EXEC"))
      for (int e : {0, 1, 3})
        conds.push_back([e](Control &k) { k.exec = e; });
    else if (mn_has("CDBG"))
      for (uint32_t v : {0u, 1u << 20, 1u << 21, 3u << 20})
        conds.push_back([v](Control &k) { k.status_set = v; });
    else
      conds.push_back([](Control &) {});
    static constexpr int64_t offs[] = {0, 1, 0xffff, 0xfffe, 0x7fff, 0x8000, -1};
    unsigned n = 0;
    for (const auto &cond : conds)
      for (int64_t off : offs)
        for (const char *b : bounds) {
          Control k = base("sctrl_branch", 7, b);
          k.label = lab(std::string("sctrl_branch_") + b, 7, n++);
          k.imm = off;
          cond(k);
          out.push_back(k);
        }
    n = 0;
    for (const auto &cond : conds)
      for (uint64_t p : kPcEdges)
        for (int64_t off : {0x7fff, 0x8000}) {
          Control k = base("", n % 4 == 3 ? 3 : 7, "callback");
          k.label = lab("sctrl_branch_pc", k.mode, n++);
          k.imm = off;
          k.pc = p;
          cond(k);
          out.push_back(k);
        }
  }
  if (has("sctrl_pc")) {
    const bool rfe = mn_has("RFE"), call = mn_has("CALL");
    std::vector<std::optional<uint64_t>> targets = {std::nullopt};
    if (!call)
      for (uint64_t v : {0x0ull, 0x4ull, 0xfffffffffffcull, 0x800000000000ull, 0xffff800000000000ull,
                         0x1fffffffffff0ull, 0x1ffff00000010ull, 0x1ffff80000000ull,
                         0xfffffffffffffffcull})
        targets.push_back(v);
    std::vector<int64_t> offs = {-1};
    if (call)
      offs = {-1, 0, 0x7fff, 0x8000, 0xffff};
    std::vector<std::optional<uint64_t>> pcs = {std::nullopt};
    for (uint64_t p : kPcEdges)
      pcs.push_back(p);
    unsigned n = 0;
    for (unsigned t = 0; t < (rfe ? 2u : 1u); ++t)
      for (const auto &tv : targets)
        for (int64_t off : offs) {
          for (const auto &p : pcs) {
            Control k = base("", n % 5 == 4 ? 3 : 7, "callback");
            k.label = lab("sctrl_pc", k.mode, n++);
            k.sval = tv;
            k.imm = off;
            k.pc = p;
            k.in_trap = t == 1;
            k.trap_saved = rfe;
            k.status_set = rfe && n % 3 == 0 ? 1u << 13 : 0u;
            out.push_back(k);
          }
          Control k = base("", 7, "issue");
          k.label = lab("sctrl_pc_issue", 7, n++);
          k.sval = tv;
          k.imm = off;
          k.in_trap = t == 1;
          k.trap_saved = rfe;
          k.trap_handler = n % 2 == 0;
          out.push_back(k);
        }
  }
  if (has("sctrl_fork")) {
    const bool join = mn_has("JOIN");
    std::vector<std::optional<uint64_t>> masks = {std::nullopt};
    if (join)
      for (uint64_t v : {0ull, 1ull, 2ull, 5ull, 6ull, 7ull, 8ull})
        masks.push_back(v);
    else
      for (uint64_t v : {0x0ull, ~0ull, 0x5555555555555555ull, 0xffffffff00000000ull})
        masks.push_back(v);
    unsigned n = 0;
    for (uint32_t csp = 0; csp < 8; ++csp)
      for (const auto &m : masks)
        for (int e : {0, 4, 1}) {
          Control k = base("", n % 7 == 6 ? 3 : 7, "callback");
          k.label = lab("sctrl_fork", k.mode, n++);
          k.mode_reg = kModeBase | csp << 29;
          k.sval = m;
          k.exec = e;
          out.push_back(k);
        }
    for (uint32_t csp = 0; csp < 8; ++csp)
      for (unsigned i = 0; i < 2; ++i) {
        Control k = base("", 7, "issue");
        k.label = lab("sctrl_fork_issue", 7, n++);
        k.mode_reg = kModeBase | csp << 29;
        k.exec = i == 0 ? 0 : 4;
        out.push_back(k);
      }
  }
  if (has("sctrl_hwreg")) {
    // (offset, size - 1) of each field shape.
    static constexpr std::pair<unsigned, unsigned> shapes[] = {{0, 31}, {0, 0}, {31, 0}, {8, 11}};
    unsigned n = 0;
    for (unsigned id = 0; id < 64; ++id) {
      for (const auto &[off, sz] : shapes) {
        Control k = base("", n % 9 == 8 ? 3 : 7, "callback");
        k.label = lab("sctrl_hwreg", k.mode, n++);
        k.imm = id | off << 6 | sz << 11;
        out.push_back(k);
      }
      for (unsigned v = 0; v < 2; ++v) {
        Control k = base("", 7, "callback");
        k.label = lab(v == 0 ? "sctrl_hwreg_in_trap" : "sctrl_hwreg_trap_handler", 7, id);
        k.imm = id | 31u << 11;
        k.in_trap = v == 0;
        k.trap_handler = v == 1;
        out.push_back(k);
      }
    }
    if (mn_has("SETREG"))
      for (unsigned id : {1u, 2u, 3u})
        for (unsigned i = 0; i < 4; ++i) {
          Control k = base("", 7, "issue");
          k.label = lab("sctrl_hwreg_issue", 7, 4 * id + i);
          k.imm = id | 31u << 11;
          k.in_trap = i >= 2;
          out.push_back(k);
        }
  }
  if (has("sctrl_gpr_idx")) {
    bool imm = false, src = false;
    for (const PlanOperand &o : pc.operands) {
      imm = imm || o.type == "OPR_SIMM4" || o.type == "OPR_SIMM16";
      src = src || is_scalar_src(o.type);
    }
    std::vector<int64_t> imms = {-1};
    if (imm) {
      imms.clear();
      for (int64_t v = 0; v < 16; ++v)
        imms.push_back(v);
      for (int64_t v : {0xfff0, 0x1235, 0x8009})
        imms.push_back(v);
    }
    std::vector<std::optional<uint64_t>> idxs = {std::nullopt};
    if (src)
      for (uint64_t v : {0x0ull, 0x1ull, 0xffull, 0x100ull, 0x1ffull, 0xffffffffull})
        idxs.push_back(v);
    unsigned n = 0;
    for (unsigned en = 0; en < 2; ++en)
      for (int64_t im : imms)
        for (const auto &ix : idxs)
          for (const char *b : bounds) {
            if (std::string(b) == "issue" && ix && im > 3)
              continue;
            Control k = base("", n % 6 == 5 ? 3 : 7, b);
            k.label = lab(std::string("sctrl_gpr_idx_") + b, k.mode, n++);
            k.mode_reg = kModeBase | en << 27;
            k.imm = im;
            k.sval = ix;
            out.push_back(k);
          }
  }
  if (has("sctrl_vskip")) {
    unsigned n = 0;
    for (unsigned on = 0; on < 2; ++on)
      for (unsigned bit = 0; bit < 17; ++bit)
        for (const std::optional<uint64_t> &v :
             {std::optional<uint64_t>{}, std::optional<uint64_t>{0}, std::optional<uint64_t>{~0ull}})
          for (const char *b : bounds) {
            if (std::string(b) == "issue" && v)
              continue;
            Control k = base("", n % 5 == 4 ? 3 : 7, b);
            k.label = lab(std::string("sctrl_vskip_") + b, k.mode, n++);
            k.mode_reg = kModeBase | on << 28;
            k.src = SrcMode::Inline;
            k.src_role = 1;
            k.src_k = bit;
            k.phase = 0;
            k.sval = v;
            out.push_back(k);
          }
  }
  if (has("sctrl_halt")) {
    std::vector<int64_t> imms;
    if (mn_has("SETHALT"))
      imms = {0, 1, 2, 3, 4, 5, 0xffff};
    else if (mn_has("SENDMSG"))
      imms = {1, 2, 3, 0x11, 0x21, 0xf, -1};
    else
      imms = {0, 1, 0xff, 0xffff};
    unsigned n = 0;
    for (int64_t im : imms)
      for (unsigned v = 0; v < 8; ++v) {
        Control k = base("", n % 4 == 3 ? 3 : 7, "callback");
        k.label = lab("sctrl_halt", k.mode, n++);
        k.imm = im;
        k.in_trap = v & 1;
        k.self_halted = v & 2;
        k.status_set = (v & 4 ? 1u << 13 : 0u) | (v == 6 ? 1u << 23 : 0u);
        out.push_back(k);
      }
    for (int64_t im : imms)
      for (unsigned v = 0; v < 4; ++v) {
        Control k = base("", 7, "issue");
        k.label = lab("sctrl_halt_issue", 7, n++);
        k.imm = im;
        k.in_trap = v & 1;
        k.trap_handler = v & 2;
        k.trap_saved = k.in_trap;
        out.push_back(k);
      }
  }
}

std::vector<Control> schedule(const PlanClass &pc) {
  std::vector<Control> out;
  auto add = [&](Control c) { out.push_back(std::move(c)); };
  const bool valu = is_valu(pc), mfma = is_mfma(pc), salu = is_salu(pc);
  const bool vector = valu || mfma || pc.encoding == "DS";
  // Value formats of the sources, for the sweep length.
  std::vector<ValueFormat> srcs;
  for (const PlanOperand &o : pc.operands)
    if (o.dir != "out" && !o.implicit && o.type.rfind("OPR_SRC", 0) == 0)
      srcs.push_back(parse_format(o.format, o.size));
    else if (o.dir != "out" && !o.implicit && (o.type == "OPR_SSRC" || o.type == "OPR_SSRC_NOLIT"))
      srcs.push_back(parse_format(o.format, o.size));
  const unsigned cap7 = mfma ? 4 : vector ? 48 : 48;
  const unsigned S7 = sweep_phases(srcs, vector, cap7);
  const unsigned S1 = sweep_phases({srcs.empty() ? ValueFormat{} : srcs[0]}, vector, mfma ? 1 : 4);
  const bool other = !valu && !mfma && !salu; // SOPP, SMEM, DS, MUBUF non-memory classes
  auto lab = [](std::string a, unsigned i) { return a + "/" + std::to_string(i); };

  // 1. The mandatory boundary sweep: every source format's table in every lane position,
  //    then (src0, src1) pairs, in Compatibility (7) and strict-with-status (3).
  const unsigned s7 = other ? std::max(S7, 8u) : S7;
  for (unsigned p = 0; p < s7; ++p)
    add({.label = lab("sweep", p), .mode = 7, .mode_reg = kModeBase, .phase = p});
  const unsigned s3 = mfma ? 2 : std::min(S7, 8u);
  for (unsigned p = 0; p < s3; ++p)
    add({.label = lab("sweep", p), .mode = 3, .mode_reg = kModeBase, .phase = p});
  for (int m : {0, 1, 2})
    for (unsigned p = 0; p < S1; ++p)
      add({.label = lab("sweep", p), .mode = m, .mode_reg = kModeBase, .phase = p});
  // 2. MODE variants (rounding, denormal flush in/out, IEEE, DX10_CLAMP, FP16_OVFL).
  unsigned vi = 0;
  for (const ModeVariant &v : kModeVariants) {
    if (!pc.fp && vi++ >= 2)
      break;
    const unsigned np = pc.fp && !mfma ? 2 : 1;
    for (unsigned p = 0; p < np; ++p)
      add({.label = lab(std::string("mode_") + v.name, p), .mode = 7, .mode_reg = v.mode, .phase = p});
    if (pc.fp && !mfma)
      add({.label = lab(std::string("mode_") + v.name, 0), .mode = 3, .mode_reg = v.mode});
  }
  // 3. EXEC patterns.
  const char *execs[] = {"all", "zero", "alt", "single", "random"};
  for (int e = 1; e <= 4; ++e)
    add({.label = std::string("exec_") + execs[e], .mode = 7, .exec = e, .phase = e % std::max(S7, 1u)});
  add({.label = "exec_zero", .mode = 3, .exec = 1});
  add({.label = "exec_random", .mode = 3, .exec = 4, .random = true});
  // 4. Source kinds: SGPR, inline constants, literal, special registers.
  if (valu || salu || mfma) {
    const unsigned k = mfma ? 2 : 6;
    for (unsigned i = 0; i < (salu ? 2u : 3u); ++i)
      add({.label = lab("src_sgpr", i), .mode = 7, .phase = i, .src = SrcMode::Sgpr, .src_k = i});
    for (unsigned i = 0; i < k; ++i)
      add({.label = lab("src_inline", i), .mode = 7, .src = SrcMode::Inline, .src_k = i * 3});
    for (unsigned i = 0; i < 3; ++i)
      add({.label = lab("src_literal", i), .mode = 7, .phase = i, .src = SrcMode::Literal, .src_k = i});
    for (unsigned i = 0; i < (mfma ? 0u : 6u); ++i)
      add({.label = lab("src_special", i), .mode = 7, .src = SrcMode::Special, .src_k = i * 3});
    add({.label = "src_inline/m3", .mode = 3, .src = SrcMode::Inline, .src_k = 7});
  }
  // 5. VOP3 / VOP3P / MFMA modifier fields (neg, abs, omod, clamp, op_sel, cbsz/abid/blgp).
  if (is_vop3(pc) || pc.ir_encoding == "ENC_VOP3P" || mfma) {
    const unsigned n = mfma ? 4 : 14;
    for (unsigned i = 0; i < n; ++i)
      add({.label = lab("mods", i), .mode = i % 4 == 3 ? 3 : 7, .phase = i, .mods = true});
  }
  // 6. Aliasing, M0 GPR indexing, the CDNA unallocated-destination discard.
  if (valu) {
    add({.label = "alias", .mode = 7, .alias = true});
    for (unsigned i = 0; i < 3; ++i)
      add({.label = lab("gpr_idx", i), .mode = 7, .phase = i, .gpr_idx = true});
    add({.label = "discard", .mode = 7, .discard = true});
  }
  // 7. SALU special destinations, protected TTMP destinations (SCC preserved) and STATUS.PRIV.
  if (salu) {
    for (unsigned i = 0; i < 6; ++i)
      add({.label = lab("dst_special", i), .mode = 7, .phase = i, .special_dst = true, .src_k = i});
    add({.label = "dst_ttmp_priv", .mode = 7, .special_dst = true, .priv = true, .src_k = 4});
    add({.label = "dst_ttmp_in_trap", .mode = 7, .special_dst = true, .in_trap = true, .src_k = 4});
  }
  // 8. DPP / SDWA on the modifier path.
  if (pc.modifier.find("dpp") != std::string::npos)
    for (unsigned i = 0; i < 10; ++i)
      add({.label = lab("dpp", i), .mode = i == 9 ? 3 : 7, .phase = i, .modpath = 1, .src_k = i});
  if (pc.modifier.find("sdwa") != std::string::npos)
    for (unsigned i = 0; i < 10; ++i)
      add({.label = lab("sdwa", i), .mode = i == 9 ? 3 : 7, .phase = i, .modpath = 2, .src_k = i});
  // 9. Random cases.
  const unsigned nr = mfma ? 4 : other ? 16 : 12;
  for (unsigned i = 0; i < nr; ++i)
    add({.label = lab("random", i), .mode = 7, .exec = i % 3 == 2 ? 4 : 0, .random = true});
  for (int m : {0, 1, 2, 3})
    add({.label = lab("random", m), .mode = m, .exec = 4, .random = true});
  if (pc.encoding == "SOPP" || pc.other_kind != "-")
    for (unsigned i = 0; i < 8; ++i) // control and program-state classes: other STATUS/trap
      add({.label = lab("random_trap", i), .mode = 7, .random = true, .priv = i % 2 == 1,
           .in_trap = i % 4 >= 2});
  // 10. Issue boundary: fetch from memory, VSKIP, PC advance, ALU trap delivery, trap entry.
  add({.label = "issue", .boundary = "issue", .mode = 7});
  add({.label = "issue_vskip", .boundary = "issue", .mode = 7, .mode_reg = kModeBase | 1u << 28});
  add({.label = "issue_excp_en", .boundary = "issue", .mode = 7, .mode_reg = kModeBase | 0x7fu << 12});
  add({.label = "issue_trap_handler", .boundary = "issue", .mode = 7, .trap_handler = true});
  add({.label = "issue_random", .boundary = "issue", .mode = 3, .random = true});
  // Modes the routes matrix rejects for this class (arith_routes.jsonl): two witnesses each.
  if (!pc.rejected_modes.empty()) {
    std::vector<Control> kept;
    std::map<int, unsigned> seen;
    for (Control &c : out) {
      const bool rejected = std::find(pc.rejected_modes.begin(), pc.rejected_modes.end(),
                                      c.mode) != pc.rejected_modes.end();
      if (!rejected || c.boundary != "callback" || seen[c.mode]++ < 2)
        kept.push_back(std::move(c));
    }
    out = std::move(kept);
  }
  // 11. Extra budgets (tools/isarec/gen.py BUDGETS), after the rejected-mode thinning.
  if (std::find(pc.budget.begin(), pc.budget.end(), "pilot") != pc.budget.end())
    add_pilot_budget(pc, S7, out);
  if (std::find(pc.budget.begin(), pc.budget.end(), "vfp") != pc.budget.end())
    add_vfp_budget(pc, S7, out);
  if (std::find(pc.budget.begin(), pc.budget.end(), "vint") != pc.budget.end())
    add_vint_budget(pc, out);
  if (std::find(pc.budget.begin(), pc.budget.end(), "vint_sdst") != pc.budget.end())
    add_vint_sdst_budget(pc, out);
  if (std::find(pc.budget.begin(), pc.budget.end(), "mfma") != pc.budget.end())
    add_mfma_budget(pc, out);
  add_salu_budget(pc, out);
  add_sctrl_budget(pc, out);
  if (std::find(pc.budget.begin(), pc.budget.end(), "dppsdwa") != pc.budget.end())
    add_dppsdwa_budget(pc, out);
  return out;
}

} // namespace isarec
