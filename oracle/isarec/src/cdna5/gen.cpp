// SPDX-License-Identifier: MIT
#include "gen.h"

#include "encode.h"
#include "values.h"

#include <algorithm>
#include <functional>
#include <map>
#include <set>

namespace isarec5 {
namespace {

// ---- class categories ----

bool is_wmma(const PlanClass &pc) {
  return pc.ir_encoding == "ENC_VOP3P" && (pc.mnemonic.rfind("V_WMMA", 0) == 0 ||
                                           pc.mnemonic.rfind("V_SWMMAC", 0) == 0);
}
bool is_px2(const PlanClass &pc) { return pc.encoding == "VOP3P" && pc.ir_encoding == "-"; }
bool is_vopd(const PlanClass &pc) { return pc.encoding == "VOPD"; }
bool is_valu(const PlanClass &pc) {
  return (pc.encoding == "VOP1" || pc.encoding == "VOP2" || pc.encoding == "VOPC" ||
          pc.encoding == "VOP3" || pc.encoding == "VOP3P") &&
         !is_wmma(pc) && !is_px2(pc);
}
bool is_salu(const PlanClass &pc) {
  return pc.encoding == "SOP1" || pc.encoding == "SOP2" || pc.encoding == "SOPC" ||
         pc.encoding == "SOPK";
}
bool is_vop3(const PlanClass &pc) {
  return pc.ir_encoding == "ENC_VOP3" || pc.ir_encoding == "VOP3_SDST_ENC";
}
bool is_scalar_src(const std::string &t) { return t == "OPR_SSRC" || t == "OPR_SSRC_LANESEL"; }
bool literal_allowed(const std::string &t) {
  return t == "OPR_SRC" || t == "OPR_SRC_NOINLINE" || t == "OPR_SSRC";
}
bool is_imm16(const std::string &t) {
  return t == "OPR_SIMM16" || t == "OPR_LABEL" || t == "OPR_HWREG" || t == "OPR_SENDMSG" ||
         t == "OPR_CLAUSE" || t == "OPR_DELAY" || t == "OPR_SET_VGPR_MSB" || t == "OPR_SLEEP" ||
         t == "OPR_WAIT_ALU" || t == "OPR_WAIT_MEM_DS" || t == "OPR_VERSION";
}
/// A destination operand (no source slot).
bool is_dst(const PlanOperand &o) { return o.dir == "out" && o.type.rfind("OPR_SRC", 0) != 0; }
bool has_budget(const PlanClass &pc, const char *k) {
  return std::find(pc.budget.begin(), pc.budget.end(), k) != pc.budget.end();
}

// MODE variants (FP_ROUND [3:0], FP_DENORM [7:4], DX10_CLAMP 8, IEEE 9, FP16_OVFL 23); the
// VGPR-MSB selectors [19:12] are set separately (Control::msb).
struct ModeVariant {
  const char *name;
  uint32_t mode;
};
constexpr uint32_t kModeBase = 0x3f0; // RNE, all denormals kept, DX10_CLAMP, IEEE
constexpr ModeVariant kModeVariants[] = {
    {"asm_default", 0x3c0},       {"flush_all", 0x300},          {"denorm_in_only", 0x350},
    {"denorm_out_only", 0x3a0},   {"rtp", kModeBase | 0x5},      {"rtn", kModeBase | 0xa},
    {"rtz", kModeBase | 0xf},     {"round_split", kModeBase | 0xd},
    {"ieee_off", kModeBase & ~0x200u}, {"dx10_off", kModeBase & ~0x100u},
    {"fp16_ovfl", kModeBase | (1u << 23)},
};
constexpr uint32_t kTrapCtrlAlu = 0x7f; ///< WAVE_TRAP_CTRL ALU exception enables

constexpr uint16_t kInline[] = {128, 129, 130, 136, 192, 193, 200, 208,
                                240, 241, 242, 243, 244, 245, 246, 247, 248};

struct Special {
  uint16_t sel;
  const char *name;
  bool pair_ok; ///< usable as a 64-bit source
};
// gfx1250 scalar selectors (generated/cdna5/operand_types.h, shared/scalar_operand_resolve.h).
constexpr Special kSpecialSrc[] = {
    {106, "vcc_lo", true},
    {107, "vcc_hi", false},
    {124, "null", true},
    {125, "m0", false},
    {126, "exec_lo", true},
    {127, "exec_hi", false},
    {110, "ttmp2", true},
    {113, "ttmp5", false},
    {230, "src_flat_scratch_base_lo", true},
    {231, "src_flat_scratch_base_hi", false},
    {235, "src_shared_base", true},
    {236, "src_shared_limit", true},
    {237, "src_private_base", true},
    {238, "src_private_limit", true},
    {239, "src_pops_exiting_wave_id", false},
    {251, "src_vccz", false},
    {252, "src_execz", false},
    {253, "src_scc", false},
};
// The selectors whose 64-bit pair crosses a register region on gfx1250 (the last SGPR, VCC_HI,
// TTMP15, EXEC_HI, SRC_FLAT_SCRATCH_BASE_HI; scalar_operand_resolve.h:26-35): a 64-bit source
// there reports UB and reads 0 (resolve_src_scalar64, :221-226).
constexpr Special kCross64[] = {
    {105, "s105", false},
    {107, "vcc_hi", false},
    {123, "ttmp15", false},
    {127, "exec_hi", false},
    {231, "src_flat_scratch_base_hi", false},
};
// Destinations; the TTMPs are the last entries (the SALU budget relies on it).
constexpr Special kSpecialDst[] = {
    {106, "vcc_lo", true}, {126, "exec_lo", true}, {124, "null", true},
    {125, "m0", false},    {108, "ttmp0", true},   {111, "ttmp3", false},
};

// VOPD opcodes (generated/cdna5/vopd.cpp kVopd*OpcodeMask).
constexpr uint8_t kVopdX[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11};
constexpr uint8_t kVopdY[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 20, 21, 22, 23, 24};
constexpr uint8_t kVopd3X[] = {0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 19, 20, 21, 22,
                               32, 33, 34, 35, 36};
constexpr uint8_t kVopd3Y[] = {0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24};
bool vopd_f64(unsigned op) { return op >= 32 && op <= 36; }
bool vopd_int(unsigned op) { return op == 8 || op == 9 || (op >= 16 && op <= 24 && op != 19); }

// Opcodes of the gate witness tails.
constexpr unsigned kSoppNop = 0, kSoppSetVgprMsb = 6;
constexpr unsigned kSopkSetregB32 = 18, kSopkSetregImm32 = 19;
constexpr unsigned kVop1MovB32 = 1;
/// Gate v_mov_b32 low fields: v[kGateDst] <- v[kGateSrc] in the banks in effect.
constexpr unsigned kGateSrc = 10, kGateDst = 20;
/// Gate MSB values in the MODE layout (dst [1:0], src0 [3:2]): A dst 1 src0 2, B dst 3 src0 0,
/// C dst 2 src0 1.
constexpr uint32_t kGateA = 0x09, kGateB = 0x03, kGateC = 0x06;
uint32_t mode_to_svm(uint32_t m) { return ((m >> 2) & 0x3f) | (m & 3) << 6; }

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
  std::vector<uint32_t> literal; ///< the literal dword(s): one, or two for a 64-bit literal
  std::vector<uint32_t> ctrl;    ///< DPP src0 low field
  std::set<unsigned> used_v, used_s;
  unsigned role = 0; ///< next value role
  std::string reason;
  int first_vsrc = -1; ///< first VGPR source (physical)
  bool literal_used = false;
  bool vsrc_forced = false;
  bool cross_used = false; ///< a source took the Special64Cross selector

  Builder(const PlanClass &p, const Control &k, uint64_t seed) : pc(p), ctl(k), rng(seed) {
    c.seed = seed;
  }

  bool fail(std::string why) {
    reason = std::move(why);
    return false;
  }

  // ---- registers ----

  /// The VGPR-MSB bank of a role (0 src0, 1 src1, 2 src2, 3 dst) in the pre-state MODE.
  unsigned bank(unsigned r) const {
    const unsigned byte = (c.pre.f.mode >> kMsbShift) & 0xff;
    return (byte >> (r == 3 ? 0 : 2 + 2 * r)) & 3;
  }
  bool overlaps(const std::set<unsigned> &u, unsigned b, unsigned n) const {
    for (unsigned i = b; i < b + n; ++i)
      if (u.count(i))
        return true;
    return false;
  }
  void mark_v(unsigned p, unsigned n) {
    for (unsigned i = p; i < p + n; ++i)
      used_v.insert(i);
  }
  /// A free physical VGPR range of @p n registers for role @p r: the encoded low field selects a
  /// register in the role's bank and the tuple runs on consecutively (Control::span crosses into
  /// the next bank, or past v1023). @p forced fixes the low field; @p may_span false keeps the
  /// tuple aligned inside its bank (an operand whose encoding requires an even register); the low
  /// field stays below @p lim (128 for a true16 operand).
  std::optional<unsigned> pick_vgpr(unsigned r, unsigned n, int forced = -1, bool may_span = true,
                                    unsigned lim = kBankRegs) {
    const unsigned base = bank(r) * kBankRegs;
    if (forced >= 0) {
      if (static_cast<unsigned>(forced) >= lim)
        return std::nullopt;
      mark_v(base + static_cast<unsigned>(forced), n);
      return base + static_cast<unsigned>(forced);
    }
    if (ctl.span && may_span && lim == kBankRegs && n >= 2) {
      for (int tries = 0; tries < 64; ++tries) {
        const unsigned k = 1 + rng.below(n - 1);
        const unsigned p = base + kBankRegs - k;
        if (!overlaps(used_v, p, n)) {
          mark_v(p, n);
          return p;
        }
      }
    }
    if (n > lim)
      return std::nullopt;
    const unsigned align = n >= 2 ? 2 : 1;
    for (int tries = 0; tries < 64; ++tries) {
      unsigned b = rng.below(lim - n + 1);
      b -= b % align;
      if (!overlaps(used_v, base + b, n)) {
        mark_v(base + b, n);
        return base + b;
      }
    }
    return std::nullopt;
  }
  unsigned low(unsigned r, unsigned p) const { return p - bank(r) * kBankRegs; }
  std::optional<unsigned> pick_s(unsigned n) {
    const unsigned align = n >= 4 ? 4 : (n == 2 ? 2 : 1);
    if (n > kMaxSgprs)
      return std::nullopt;
    for (int tries = 0; tries < 64; ++tries) {
      unsigned b = rng.below(kMaxSgprs - n + 1);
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
        if (locs[d].cls == 'v')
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
  /// In-block VGPRs of a tuple (registers past v1023 have no storage cell).
  static std::vector<SliceLoc> vlocs(unsigned b, unsigned n) {
    std::vector<SliceLoc> l;
    for (unsigned i = b; i < b + n && i < kVgprBlock; ++i)
      l.push_back({'v', i, ""});
    return l;
  }
  static std::vector<SliceLoc> slocs(unsigned b, unsigned n) {
    std::vector<SliceLoc> l;
    for (unsigned i = 0; i < n && b + i < kSgprBlock; ++i)
      l.push_back({'s', b + i, ""});
    return l;
  }
  static SliceLoc frame(const char *k) { return {'f', 0, k}; }

  /// Locations of a scalar selector (SGPR, TTMP or frame); empty for constants and NULL.
  std::vector<SliceLoc> sel_locs(unsigned sel, unsigned n) {
    if (sel < kMaxSgprs)
      return slocs(sel, std::min(n, kMaxSgprs - sel));
    if (sel >= 108 && sel <= 123) {
      std::vector<SliceLoc> l;
      for (unsigned i = 0; i < n && sel - 108 + i < 16; ++i)
        l.push_back({'t', sel - 108 + i, ""});
      return l;
    }
    if (sel == 106 || sel == 107 || sel == 251)
      return {frame("vcc")};
    if (sel == 126 || sel == 127 || sel == 252)
      return {frame("exec")};
    if (sel == 125)
      return {frame("m0")};
    if (sel == 230 || sel == 231)
      return {frame("flat_scratch")};
    if (sel == 253)
      return {frame("status")};
    return {};
  }

  // ---- operands ----

  /// A true16 operand: a 16-bit VGPR operand of a VOP1/VOP2/VOPC (e32, DPP16, DPP8) encoding.
  /// Its field holds the register in bits [6:0] and the half in bit 7 (.h); `decl.value` names
  /// the half (".l" or ".h") and the location is the 32-bit register.
  bool t16(const PlanOperand &o) const {
    return o.size == 16 &&
           (pc.encoding == "VOP1" || pc.encoding == "VOP2" || pc.encoding == "VOPC");
  }
  /// Place a true16 VGPR (low field < 128), choose its half and fill it: a value of the
  /// operand's format in the selected half (the other half keeps the stream's other bits).
  std::optional<unsigned> t16_vgpr(const PlanOperand &o, unsigned vrole, int forced, DeclOperand &d,
                                   std::optional<unsigned> r) {
    auto p = pick_vgpr(vrole, 1, forced, false, 128);
    if (!p)
      return std::nullopt;
    const unsigned hi = rng.below(2);
    d.kind = "vgpr";
    d.locs = vlocs(*p, 1);
    d.value = hi ? ".h" : ".l";
    if (r) {
      fill_vector(d.locs, parse_format(o.format, o.size), *r);
      if (hi)
        for (unsigned lane = 0; lane < kLanes; ++lane) {
          uint32_t &w = c.pre.v(*p, lane);
          w = w << 16 | w >> 16;
        }
    }
    return low(vrole, *p) | hi << 7;
  }

  /// A VGPR source: physical tuple in the role's bank, filled with the operand's format.
  bool vgpr_source(const PlanOperand &o, unsigned vrole, unsigned enc_base, DeclOperand &d,
                   unsigned r) {
    const unsigned n = dwords_of(o);
    const int forced = first_vsrc < 0 && ctl.vsrc >= 0 ? ctl.vsrc : -1;
    if (t16(o)) {
      auto f = t16_vgpr(o, vrole, forced, d, r);
      if (!f)
        return fail("no true16 VGPR");
      fields[o.name] = enc_base + *f;
      if (first_vsrc < 0)
        first_vsrc = static_cast<int>(bank(vrole) * kBankRegs + (*f & 127));
      return true;
    }
    auto p = pick_vgpr(vrole, n, forced);
    if (!p)
      return fail("no VGPR range");
    d.kind = "vgpr";
    d.locs = vlocs(*p, n);
    fields[o.name] = enc_base + low(vrole, *p);
    if (first_vsrc < 0)
      first_vsrc = static_cast<int>(*p);
    fill_vector(d.locs, parse_format(o.format, o.size), r);
    return true;
  }

  /// A source operand: choose its kind and selector and fill its value.
  bool source(const PlanOperand &o, unsigned bits, bool vector_ok, bool scalar_ok, bool lit_ok,
              bool inline_ok, unsigned vrole, DeclOperand &d) {
    const ValueFormat f = parse_format(o.format, o.size);
    const unsigned n = dwords_of(o);
    const unsigned r = role++;
    SrcMode m = ctl.src;
    if (m == SrcMode::Special64Cross) {
      // The first 64-bit source that takes a scalar selector; the others are the defaults.
      if (n != 2 || !scalar_ok || cross_used)
        m = SrcMode::Default;
    } else if (m != SrcMode::Default && r != ctl.src_role) {
      m = SrcMode::Default;
    }
    if (m == SrcMode::Special64Cross) {
      const Special &s = kCross64[ctl.src_k % std::size(kCross64)];
      cross_used = true;
      d.kind = "special";
      d.value = s.name;
      d.locs = sel_locs(s.sel, n);
      fields[o.name] = s.sel;
      if (s.sel < kMaxSgprs || (s.sel >= 108 && s.sel <= 123))
        fill_scalar(d.locs, f, r);
      return true;
    }
    if ((m == SrcMode::Literal || m == SrcMode::Literal64) && !lit_ok)
      return fail("literal not encodable");
    if (m == SrcMode::Literal64 && n != 2)
      return fail("64-bit literal needs a 64-bit source");
    if (m == SrcMode::Inline && !inline_ok)
      return fail("operand takes no inline constant");
    if (m == SrcMode::Default)
      m = vector_ok ? SrcMode::Default : SrcMode::Sgpr;
    if (m == SrcMode::Default)
      return vgpr_source(o, vrole, 256, d, r);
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
    if (m == SrcMode::Literal || m == SrcMode::Literal64) {
      // One literal per instruction: a source shares an existing literal of its own width.
      if (!literal.empty() && literal.size() != (m == SrcMode::Literal64 ? 2u : 1u))
        return fail("literal width differs from the instruction's literal");
      std::vector<uint32_t> buf(f.dwords);
      lane_value(f, ctl.phase + ctl.src_k, r, ctl.random, rng, buf.data());
      if (literal.empty()) {
        if (m == SrcMode::Literal64)
          literal = {buf[0], buf[1 % buf.size()]};
        else // a 32-bit literal of an FP64 source is its high dword
          literal = {buf.size() == 2 && f.elem == Elem::F64 ? buf[1] : buf[0]};
      }
      literal_used = true;
      d.kind = "literal";
      d.value = literal.size() == 2 ? hex(uint64_t{literal[1]} << 32 | literal[0]) : hex(literal[0]);
      fields[o.name] = m == SrcMode::Literal64 ? 254 : 255;
      return true;
    }
    std::vector<Special> ok;
    for (const Special &s : kSpecialSrc)
      if ((n == 1 || s.pair_ok) && (bits == 9 || s.sel < 256))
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

  /// The instruction's own literal operand (simm32, literal, literal64): one or two dwords,
  /// shared with a source that selects a literal.
  bool literal_operand(const PlanOperand &o, DeclOperand &d) {
    const ValueFormat f = parse_format(o.format, o.size);
    std::vector<uint32_t> buf(f.dwords);
    lane_value(f, ctl.phase, role++, ctl.random, rng, buf.data());
    if (pc.ir_encoding == "SOPK_INST_LITERAL" && ctl.sval)
      buf[0] = static_cast<uint32_t>(*ctl.sval);
    const unsigned width = o.size == 64 ? 2 : 1;
    if (!literal.empty() && literal.size() != width)
      return fail("literal width differs from the instruction's literal");
    if (literal.empty())
      literal = width == 2 ? std::vector<uint32_t>{buf[0], buf[1 % buf.size()]}
                           : std::vector<uint32_t>{buf[0]};
    literal_used = true;
    d.kind = "literal";
    d.value = literal.size() == 2 ? hex(uint64_t{literal[1]} << 32 | literal[0]) : hex(literal[0]);
    return true;
  }

  bool vgpr_dst(const PlanOperand &o, DeclOperand &d) {
    const unsigned n = dwords_of(o);
    std::optional<unsigned> p;
    if (t16(o) && !(ctl.alias && first_vsrc >= 0)) {
      auto f = t16_vgpr(o, 3, ctl.vdst, d, std::nullopt);
      if (!f)
        return fail("no true16 destination");
      fields[o.name] = *f;
      return true;
    }
    if (ctl.alias && first_vsrc >= 0) {
      const int l = first_vsrc - static_cast<int>(bank(3) * kBankRegs);
      if (l < 0 || l >= static_cast<int>(t16(o) ? 128 : kBankRegs))
        return fail("alias across VGPR banks");
      p = static_cast<unsigned>(first_vsrc);
      if (t16(o)) { // the source's register, either half
        const unsigned hi = rng.below(2);
        d.kind = "vgpr";
        d.locs = vlocs(*p, 1);
        d.value = hi ? ".h" : ".l";
        fields[o.name] = static_cast<unsigned>(l) | hi << 7;
        return true;
      }
    } else {
      p = pick_vgpr(3, n, ctl.vdst);
    }
    if (!p)
      return fail("no destination range");
    d.kind = "vgpr";
    d.locs = vlocs(*p, n);
    fields[o.name] = low(3, *p);
    return true;
  }

  bool scalar_dst(const PlanOperand &o, DeclOperand &d, bool specials_ok) {
    const unsigned n = dwords_of(o);
    if (ctl.sreg_sel >= 0) {
      forced_sreg(o, d, false);
      return true;
    }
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

  /// A fixed OPR_SREG/OPR_SDST selector (Control::sreg_sel); a source is filled like the others.
  void forced_sreg(const PlanOperand &o, DeclOperand &d, bool in) {
    const unsigned sel = static_cast<unsigned>(ctl.sreg_sel), n = dwords_of(o);
    d.kind = sel < kMaxSgprs ? "sgpr" : "special";
    d.value = sel < kMaxSgprs ? "" : hex(sel);
    d.locs = sel_locs(sel, n);
    for (unsigned i = sel; i < sel + n && i < kMaxSgprs; ++i)
      used_s.insert(i);
    fields[o.name] = sel;
    if (in)
      fill_scalar(d.locs, parse_format(o.format, o.size), role++);
  }

  /// A plain SGPR-tuple input (OPR_SDST/OPR_SREG/OPR_SGPR read): SMEM sbase (field = SGPR / 2),
  /// a global/flat saddr or tensor descriptor group (also NULL), or a register source.
  bool sgpr_input(const PlanOperand &o, DeclOperand &d) {
    const unsigned n = dwords_of(o);
    if (ctl.sreg_sel >= 0 && pc.encoding != "SMEM") {
      forced_sreg(o, d, true);
      return true;
    }
    const bool nullable = (o.name == "saddr") || o.name == "vaddr2" || o.name == "vaddr3";
    if (nullable && rng.chance(40)) {
      d.kind = "special";
      d.value = "null";
      fields[o.name] = 124;
      return true;
    }
    auto b = pick_s(pc.encoding == "SMEM" ? std::max(2u, n) : n);
    if (!b)
      return fail("no SGPR range");
    d.kind = "sgpr";
    d.locs = slocs(*b, n);
    fields[o.name] = pc.encoding == "SMEM" && o.name == "sbase" ? *b / 2 : *b;
    fill_scalar(d.locs, parse_format(o.format, o.size), role++);
    return true;
  }

  /// The 16-bit immediate of an SOPP/SOPK operand.
  uint32_t imm16(const PlanOperand &o) {
    if (ctl.imm >= 0)
      return static_cast<uint32_t>(ctl.imm) & 0xffffu;
    const std::string &t = o.type;
    if (t == "OPR_HWREG") {
      static constexpr unsigned ids[] = {1,  2,  4,  5,  6,  7,  10, 11, 12, 14, 15, 16, 17,
                                         18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 33, 34};
      const unsigned id = rng.chance(85) ? ids[rng.below(std::size(ids))] : rng.below(64);
      const unsigned off = rng.chance(50) ? 0 : rng.below(32);
      const unsigned size = rng.chance(50) ? 31 - off : rng.below(32 - off);
      return id | off << 6 | size << 11;
    }
    if (t == "OPR_SENDMSG") {
      static constexpr unsigned ids[] = {1, 2, 3, 4, 9, 10, 15};
      return rng.chance(80) ? ids[rng.below(std::size(ids))] | rng.below(4) << 4 | rng.below(4) << 8
                            : rng.u32() & 0xffff;
    }
    if (t == "OPR_LABEL")
      return static_cast<uint16_t>(static_cast<int16_t>(rng.below(129)) - 64);
    if (t == "OPR_SET_VGPR_MSB")
      return rng.chance(70) ? rng.below(256) : rng.u32() & 0xffff;
    if (t == "OPR_SIMM16" && pc.encoding == "SOPK") {
      const auto &tab = sweep_table(Elem::I16);
      return ctl.random ? rng.u32() & 0xffff : static_cast<uint32_t>(tab[ctl.phase % tab.size()]);
    }
    return rng.chance(50) ? rng.below(16) : rng.u32() & 0xffff;
  }

  /// U-SCTRL-style frame forcing, once the operands are chosen.
  void frame_overrides() {
    FullState &s = c.pre;
    if (ctl.scc >= 0)
      s.f.status = (s.f.status & ~1u) | static_cast<uint32_t>(ctl.scc);
    if (ctl.m0 >= 0)
      s.f.m0 = static_cast<uint32_t>(ctl.m0);
    if (ctl.pc && c.boundary == "callback")
      s.f.pc = *ctl.pc;
    if (ctl.vcc)
      s.f.vcc = *ctl.vcc;
    s.f.status |= ctl.status_set;
    if (ctl.sval)
      for (const DeclOperand &d : c.decl)
        if (d.dir != "out" && d.kind == "sgpr") {
          for (size_t k = 0; k < d.locs.size(); ++k)
            s.sgpr[d.locs[k].index] = static_cast<uint32_t>(*ctl.sval >> (32 * (k % 2)));
          break;
        }
  }

  bool modifiers(const std::string &enc) {
    if (!ctl.mods)
      return true;
    if (enc == "ENC_VOP3") {
      fields["abs"] = rng.below(8);
      fields["neg"] = rng.below(8);
      fields["omod"] = rng.below(4);
      fields["clamp"] = rng.below(2);
      fields["opsel"] = rng.below(16);
    } else if (enc == "VOP3_SDST_ENC") {
      fields["neg"] = rng.below(8);
      fields["omod"] = rng.below(4);
      fields["clamp"] = rng.below(2);
    } else if (enc == "ENC_VOP3P" && !is_wmma(pc)) {
      fields["opsel"] = rng.below(8);
      fields["opsel_hi"] = rng.below(4);
      fields["opsel_hi_2"] = rng.below(2);
      fields["neg"] = rng.below(8);
      fields["neg_hi"] = rng.below(8);
      fields["clamp"] = rng.below(2);
    } else if (is_wmma(pc)) {
      // neg: A/B sign (float inputs) or signedness (IU8/IU4), C negate; neg_hi: C abs.
      fields["neg"] = rng.below(8);
      fields["neg_hi"] = rng.below(8);
      fields["clamp"] = rng.below(2);
      if (pc.mnemonic.find("F8F6F4") == std::string::npos) {
        fields["opsel"] = rng.below(8);
        fields["opsel_hi"] = rng.below(4);
        fields["opsel_hi_2"] = rng.below(2);
      }
    } else {
      return fail("no modifier fields");
    }
    return true;
  }

  /// WMMA F8F6F4 matrix formats: A in opsel, B in opsel_hi | opsel_hi_2 << 2.
  void wmma_formats() {
    if (pc.mnemonic.find("F8F6F4") == std::string::npos)
      return;
    const unsigned a = ctl.fmt_a >= 0 ? static_cast<unsigned>(ctl.fmt_a)
                                      : (ctl.mods ? rng.below(5) : 0);
    const unsigned b = ctl.fmt_b >= 0 ? static_cast<unsigned>(ctl.fmt_b)
                                      : (ctl.mods ? rng.below(5) : 0);
    fields["opsel"] = a;
    fields["opsel_hi"] = b & 3;
    fields["opsel_hi_2"] = b >> 2;
  }

  std::optional<std::vector<uint32_t>> dpp_word() {
    if (ctrl.empty())
      return fail("DPP needs a VGPR src0"), std::nullopt;
    const uint32_t lo = ctrl[0] & 0xff;
    if (ctl.modpath == 1) {
      if (ctl.mod_word >= 0)
        return std::vector<uint32_t>{lo | (static_cast<uint32_t>(ctl.mod_word) & ~0xffu)};
      static constexpr uint16_t ctls[] = {0x0e4, 0x01b, 0x000, 0x0ff, 0x101, 0x108, 0x10f, 0x111,
                                          0x118, 0x11f, 0x121, 0x128, 0x12f, 0x140, 0x141, 0x150,
                                          0x157, 0x15f, 0x160, 0x167, 0x16f, 0x100, 0x110, 0x130,
                                          0x142, 0x170, 0x1ff};
      const uint32_t dpp = rng.chance(20) ? rng.below(512)
                                          : ctls[(ctl.phase + ctl.src_k) % std::size(ctls)];
      const uint32_t fi = rng.below(2), bound = rng.below(2);
      const uint32_t mods = rng.chance(40) ? rng.below(16) : 0;
      const uint32_t bank = rng.chance(70) ? 0xf : rng.below(16);
      const uint32_t row = rng.chance(70) ? 0xf : rng.below(16);
      return std::vector<uint32_t>{lo | dpp << 8 | fi << 18 | bound << 19 | mods << 20 |
                                   bank << 24 | row << 28};
    }
    // DPP8: eight 3-bit lane selects.
    if (ctl.mod_word >= 0)
      return std::vector<uint32_t>{lo | (static_cast<uint32_t>(ctl.mod_word) & ~0xffu)};
    static constexpr uint32_t sels[] = {0xfac688, 0x053977, 0x000000, 0xffffff, 0x688fac};
    const uint32_t sel = rng.chance(40) ? rng.u32() & 0xffffff
                                        : sels[(ctl.phase + ctl.src_k) % std::size(sels)];
    return std::vector<uint32_t>{lo | sel << 8};
  }

  void frame_setup();
  std::optional<Case> build();
  std::optional<Case> build_vopd();
  std::optional<Case> build_px2();
  bool gate_tail();
};

/// The frame and wave state of every case (before operands are chosen, so the VGPR-MSB banks are
/// known when VGPRs are placed).
void Builder::frame_setup() {
  FullState &s = c.pre;
  fill_background(s, c.seed);
  c.boundary = ctl.boundary;
  c.mode = ctl.mode;
  c.control = ctl.label;
  c.trap_handler = ctl.trap_handler;
  if (ctl.discard)
    c.cfg = {kMaxSgprs, kBankRegs, 0};
  s.f.pc = kCodePc;
  uint32_t lo;
  switch (ctl.exec) {
  case 0:
    lo = 0xffffffffu;
    break;
  case 1:
    lo = 0;
    break;
  case 2:
    lo = 0x55555555u;
    break;
  case 3:
    lo = 1u << rng.below(32);
    break;
  default:
    lo = rng.u32();
  }
  const auto hi = [&]() { return ctl.exec_hi == 1 ? 0u : ctl.exec_hi == 2 ? ~0u : rng.u32(); };
  s.f.exec = uint64_t{hi()} << 32 | lo;
  const uint32_t vcc_lo = rng.u32();
  s.f.vcc = uint64_t{hi()} << 32 | vcc_lo;
  s.f.m0 = rng.u32();
  s.f.status = (rng.u32() & 1u) | (ctl.priv ? 1u << 5 : 0u);
  uint32_t msb = ctl.msb == -2 ? rng.below(256) : ctl.msb >= 0 ? static_cast<uint32_t>(ctl.msb) : 0;
  if (ctl.discard)
    msb = 1 + rng.below(3); // sources in bank 0, destination in bank 1-3
  s.f.mode = (ctl.mode_reg & ~kMsbMask) | (msb & 0xff) << kMsbShift;
  s.f.trapsts = ctl.trapsts;
  s.f.trap_ctrl = ctl.trap_ctrl;
  s.f.flat_scratch = rng.next();
  s.f.vgpr_write_mask = ctl.wmask ? rng.u32() : 0xffffffffu;
  s.w = WaveMisc{};
  s.w.in_trap_handler = ctl.in_trap;
  s.w.setreg_msb_hazard = ctl.hazard;
}

std::optional<Case> Builder::build() {
  frame_setup();
  if (is_vopd(pc))
    return build_vopd();
  if (is_px2(pc))
    return build_px2();
  const std::string &enc = pc.ir_encoding;
  if (enc == "ENC_VOP3P" && !is_wmma(pc)) { // assembler default op_sel_hi
    fields["opsel_hi"] = 3;
    fields["opsel_hi_2"] = 1;
  }
  if (pc.encoding == "VDS") {
    fields["offset0"] = rng.below(256);
    fields["offset1"] = rng.below(256);
  }
  if (pc.encoding == "VGLOBAL" || pc.encoding == "VFLAT" || pc.encoding == "SMEM") {
    fields["ioffset"] = rng.chance(50) ? rng.below(64) * 4 : rng.u32() & 0xffffff;
    fields["scope"] = rng.below(4);
    fields["th"] = rng.below(8);
  }
  if (!modifiers(enc))
    return std::nullopt;
  if (is_wmma(pc))
    wmma_formats();
  if (pc.mnemonic == "V_WMMA_F64_16X16X4_F64") { // the F64 element layout: op_sel_hi [1,1]
    fields["opsel"] &= 4;
    fields["opsel_hi"] = 3;
    fields["neg_hi"] &= 4;
    fields["clamp"] = 0;
  }
  const auto ends = [&](const char *s) {
    const std::string t(s);
    return pc.mnemonic.size() > t.size() &&
           pc.mnemonic.compare(pc.mnemonic.size() - t.size(), t.size(), t) == 0;
  };
  if (enc == "ENC_VOP3P" && pc.mnemonic.rfind("V_PK_", 0) == 0 && (ends("_F64") || ends("_U64"))) {
    // Packed 64-bit layout: op_sel 0, op_sel_hi all ones; an unused src2 is inline 0.
    fields["opsel"] = 0;
    fields["opsel_hi"] = 3;
    fields["opsel_hi_2"] = 1;
    bool has_src2 = false;
    for (const PlanOperand &o : pc.operands)
      has_src2 = has_src2 || o.name == "src2";
    if (!has_src2) {
      fields["src2"] = 128;
      fields["neg"] &= 3;
      fields["neg_hi"] &= 3;
    }
  }

  // Source slots: the position of each source among the class's explicit sources (the VGPR-MSB
  // role of a VGPR in it: Src0, Src1, Src2), as rocjitsu's generated constructors assign them.
  std::vector<unsigned> slot(pc.operands.size(), 0);
  for (size_t i = 0, k = 0; i < pc.operands.size(); ++i)
    if (!pc.operands[i].implicit && !is_dst(pc.operands[i]))
      slot[i] = static_cast<unsigned>(std::min<size_t>(k++, 2));

  for (size_t oi = 0; oi < pc.operands.size(); ++oi) {
    const PlanOperand &o = pc.operands[oi];
    DeclOperand d;
    d.name = o.name;
    d.dir = o.dir;
    const std::string &t = o.type;
    const unsigned vrole = slot[oi];
    const bool in = o.dir != "out";
    if (o.implicit || t == "OPR_SDST_EXEC" || t == "OPR_SSRC_SPECIAL_SCC" || t == "OPR_SDST_M0" ||
        t == "OPR_PC" || t == "OPR_GPUMEM" || t == "OPR_VCC" || t == "OPR_EXEC") {
      d.kind = "implicit";
      const char *k = t == "OPR_VCC"                                 ? "vcc"
                      : t == "OPR_SDST_EXEC" || t == "OPR_EXEC"      ? "exec"
                      : t == "OPR_SDST_M0"                            ? "m0"
                      : t == "OPR_PC"                                 ? "pc"
                      : t == "OPR_SSRC_SPECIAL_SCC"                   ? "status"
                                                                      : nullptr;
      if (k)
        d.locs = {frame(k)};
      if (t == "OPR_EXEC" && !o.implicit && enc == "ENC_VOP3")
        fields["vdst"] = 126; // V_CMPX VOP3: the destination field names EXEC
      c.decl.push_back(d);
      continue;
    }
    bool ok = true;
    if (t == "OPR_SIMM32" || t == "OPR_SIMM64" || (t == "OPR_SIMM16" && o.name == "literal")) {
      ok = literal_operand(o, d);
    } else if (is_imm16(t)) {
      const uint32_t v = imm16(o);
      fields[o.name] = v;
      d.kind = "imm";
      d.value = hex(v);
    } else if (t == "OPR_SENDMSG_RTN") {
      static constexpr unsigned ids[] = {128, 129, 130, 131, 132, 133, 134, 135};
      const uint32_t v = ctl.imm >= 0       ? static_cast<uint32_t>(ctl.imm) & 0xff
                         : rng.chance(80) ? ids[rng.below(std::size(ids))]
                                          : rng.below(256);
      fields[o.name] = v;
      d.kind = "imm";
      d.value = hex(v);
    } else if (t == "OPR_SSRC_BARRIER_ID") {
      static constexpr unsigned sels[] = {128, 129, 130, 143, 159, 193, 194, 196, 125};
      const uint32_t v = sels[(ctl.src_k + ctl.phase + (ctl.random ? rng.below(9) : 0)) % 9];
      fields[o.name] = v;
      d.kind = v == 125 ? "special" : "const";
      d.value = v == 125 ? "m0" : hex(v);
      if (v == 125)
        d.locs = {frame("m0")};
    } else if (t == "OPR_SIMM24") {
      const uint32_t v = rng.chance(50) ? rng.below(64) * 4 : rng.u32() & 0xffffff;
      fields[o.name] = v;
      d.kind = "imm";
      d.value = hex(v);
    } else if (t == "OPR_SIMM5" || t == "OPR_SIMM8") {
      const uint32_t v = rng.below(t == "OPR_SIMM5" ? 32 : 128);
      fields[o.name] = v;
      d.kind = "imm";
      d.value = hex(v);
    } else if (t == "OPR_SMEM_OFFSET" || t == "OPR_SMEM_OFFSET_NOK") {
      const unsigned k = rng.below(3);
      if (k == 0) {
        fields[o.name] = 124;
        d.kind = "special";
        d.value = "null";
      } else if (k == 1) {
        fields[o.name] = 125;
        d.kind = "special";
        d.value = "m0";
        d.locs = {frame("m0")};
      } else {
        auto b = pick_s(1);
        ok = b.has_value();
        if (ok) {
          fields[o.name] = *b;
          d.kind = "sgpr";
          d.locs = slocs(*b, 1);
          fill_scalar(d.locs, ValueFormat{}, role++);
        }
      }
    } else if (is_scalar_src(t)) {
      ok = source(o, pc.encoding.rfind("SOP", 0) == 0 ? 8 : 9, false, true, literal_allowed(t),
                  true, vrole, d);
    } else if ((t == "OPR_SDST" || t == "OPR_SREG" || t == "OPR_SGPR") && in) {
      ok = sgpr_input(o, d);
    } else if (t == "OPR_SRC" || t == "OPR_SRC_NOINLINE") {
      if (ctl.modpath != 0 && o.name == "src0" && t16(o)) {
        auto f = t16_vgpr(o, 0, ctl.vsrc, d, role++);
        ok = f.has_value();
        if (ok) {
          fields["src0"] = ctl.modpath == 1 ? 250 : ctl.modpath == 2 ? 233 : 234;
          if (first_vsrc < 0)
            first_vsrc = static_cast<int>(bank(0) * kBankRegs + (*f & 127));
          ctrl = {*f};
        }
      } else if (ctl.modpath != 0 && o.name == "src0") {
        const unsigned n = dwords_of(o);
        auto p = pick_vgpr(0, n, ctl.vsrc);
        ok = p.has_value();
        if (ok) {
          d.kind = "vgpr";
          d.locs = vlocs(*p, n);
          fields["src0"] = ctl.modpath == 1 ? 250 : ctl.modpath == 2 ? 233 : 234;
          fill_vector(d.locs, parse_format(o.format, o.size), role++);
          if (first_vsrc < 0)
            first_vsrc = static_cast<int>(*p);
          ctrl = {low(0, *p)};
        }
      } else {
        ok = source(o, 9, true, true, literal_allowed(t), t == "OPR_SRC", vrole, d);
      }
    } else if (t == "OPR_SRC_VGPR" || t == "OPR_SRC_VGPR_OR_INLINE" || (t == "OPR_VGPR" && in)) {
      const unsigned r = role++;
      if (t == "OPR_SRC_VGPR_OR_INLINE" && ctl.src == SrcMode::Inline) {
        const uint16_t sel = kInline[(ctl.src_k + ctl.phase) % std::size(kInline)];
        fields[o.name] = sel;
        d.kind = "const";
        d.value = hex(sel);
      } else {
        ok = vgpr_source(o, vrole, t == "OPR_VGPR" ? 0 : 256, d, r);
        if (ok && t == "OPR_SRC_VGPR" && !in) // v_swap: the source is also written
          d.dir = "inout";
        // DPP on a VGPR-only src0 (v_movrels*): src0 selects DPP16/DPP8 and the VGPR moves to
        // the DPP dword's low byte.
        if (ok && ctl.modpath != 0 && o.name == "src0" && t == "OPR_SRC_VGPR") {
          ctrl = {fields["src0"] - 256};
          fields["src0"] = ctl.modpath == 1 ? 250 : ctl.modpath == 2 ? 233 : 234;
        }
      }
    } else if (t == "OPR_VGPR") {
      ok = vgpr_dst(o, d);
    } else if (t == "OPR_SDST" || t == "OPR_SREG") {
      ok = scalar_dst(o, d, t == "OPR_SDST" && is_salu(pc));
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
  frame_overrides();

  std::vector<uint32_t> extra;
  if (ctl.modpath != 0) {
    if (literal_used)
      return fail("DPP takes no literal"), std::nullopt;
    auto w = dpp_word();
    if (!w)
      return std::nullopt;
    extra = *w;
  }
  extra.insert(extra.end(), literal.begin(), literal.end());
  auto words = encode(enc, static_cast<unsigned>(std::max(pc.opcode, 0)), fields, extra);
  if (!words)
    return fail("no builder for " + enc), std::nullopt;
  c.words = *words;
  c.implicit = pc.implicit;
  if (ctl.gate >= 0 && !gate_tail())
    return std::nullopt;
  return c;
}

/// VOPD / VOPD3 (class 0): an X and a Y operation, drawn or forced (Control::vopd3/opx/opy).
std::optional<Case> Builder::build_vopd() {
  const bool v3 = ctl.vopd3 >= 0 ? ctl.vopd3 == 1 : rng.chance(50);
  const auto draw = [&](const uint8_t *tab, size_t n) { return tab[rng.below(static_cast<uint32_t>(n))]; };
  const unsigned opx = ctl.opx >= 0 ? static_cast<unsigned>(ctl.opx)
                       : v3        ? draw(kVopd3X, std::size(kVopd3X))
                                   : draw(kVopdX, std::size(kVopdX));
  const unsigned opy = ctl.opy >= 0 ? static_cast<unsigned>(ctl.opy)
                       : v3        ? draw(kVopd3Y, std::size(kVopd3Y))
                                   : draw(kVopdY, std::size(kVopdY));
  c.control += v3 ? "/vopd3" : "/vopd";
  VopdSlot x, y;
  x.op = opx;
  y.op = opy;
  std::optional<uint32_t> lit;
  // Destinations: Y's low bit is the complement of X's (VOPD); VOPD3 ranges must not overlap.
  const unsigned nx = vopd_f64(opx) ? 2 : 1, ny = vopd_f64(opy) ? 2 : 1;
  auto dx = pick_vgpr(3, nx, ctl.vdst);
  if (!dx)
    return fail("no VOPD destination"), std::nullopt;
  std::optional<unsigned> dy;
  for (int tries = 0; tries < 64 && !dy; ++tries) {
    unsigned l = rng.below(kBankRegs - 2);
    if (!v3)
      l = (l & ~1u) | (~low(3, *dx) & 1u);
    else if (ny == 2)
      l &= ~1u;
    const unsigned p = bank(3) * kBankRegs + l;
    if (!overlaps(used_v, p, ny)) {
      mark_v(p, ny);
      dy = p;
    }
  }
  if (!dy)
    return fail("no VOPD destination"), std::nullopt;
  x.vdst = low(3, *dx);
  y.vdst = low(3, *dy);
  // FMAC (op 0) accumulates into its destination: fill it.
  const auto fmt_of = [](unsigned op) {
    return vopd_f64(op) ? parse_format("FMT_NUM_F64", 64)
           : vopd_int(op) ? parse_format("FMT_NUM_B32", 32)
                          : parse_format("FMT_NUM_F32", 32);
  };
  const auto declare = [&](const char *name, const char *dir, unsigned p, unsigned n,
                           const ValueFormat &f, bool fill) {
    DeclOperand d{name, dir, "vgpr", vlocs(p, n), ""};
    if (fill)
      fill_vector(d.locs, f, role++);
    c.decl.push_back(d);
  };
  declare("dstx", opx == 0 ? "inout" : "out", *dx, nx, fmt_of(opx), opx == 0);
  declare("dsty", opy == 0 ? "inout" : "out", *dy, ny, fmt_of(opy), opy == 0);
  const auto src0 = [&](VopdSlot &s, const char *name, unsigned n, const ValueFormat &f,
                        unsigned which) -> bool {
    SrcMode m = ctl.src;
    if (m != SrcMode::Default && which != ctl.src_role)
      m = SrcMode::Default;
    if ((m == SrcMode::Literal && v3) || m == SrcMode::Literal64)
      return fail("VOPD source takes no such literal");
    if (m == SrcMode::Sgpr) {
      auto b = pick_s(n);
      if (!b)
        return fail("no SGPR range");
      s.src0 = *b;
      DeclOperand d{name, "in", "sgpr", slocs(*b, n), ""};
      fill_scalar(d.locs, f, role++);
      c.decl.push_back(d);
      return true;
    }
    if (m == SrcMode::Inline) {
      s.src0 = kInline[(ctl.src_k + ctl.phase + which) % std::size(kInline)];
      c.decl.push_back({name, "in", "const", {}, hex(s.src0)});
      return true;
    }
    if (m == SrcMode::Literal) {
      if (!lit) {
        std::vector<uint32_t> buf(f.dwords);
        lane_value(f, ctl.phase, role++, ctl.random, rng, buf.data());
        lit = buf[0];
      }
      s.src0 = 255;
      c.decl.push_back({name, "in", "literal", {}, hex(*lit)});
      return true;
    }
    if (m == SrcMode::Special) {
      const Special &sp = kSpecialSrc[(ctl.src_k + ctl.phase) % std::size(kSpecialSrc)];
      s.src0 = sp.sel;
      c.decl.push_back({name, "in", "special", sel_locs(sp.sel, n), sp.name});
      return true;
    }
    auto p = pick_vgpr(0, n, which == 0 ? ctl.vsrc : -1);
    if (!p)
      return fail("no VOPD source range");
    s.src0 = 256 + low(0, *p);
    declare(name, "in", *p, n, f, true);
    return true;
  };
  const auto vsrc = [&](const char *name, unsigned r, unsigned n, const ValueFormat &f)
      -> std::optional<unsigned> {
    auto p = pick_vgpr(r, n);
    if (!p)
      return fail("no VOPD source range"), std::nullopt;
    declare(name, "in", *p, n, f, true);
    return low(r, *p);
  };
  const auto slot = [&](VopdSlot &s, unsigned op, unsigned n, bool is_x) -> bool {
    const ValueFormat f = fmt_of(op);
    if (!src0(s, is_x ? "srcx0" : "srcy0", n, f, is_x ? 0 : 1))
      return false;
    if (op != 8) { // V_MOV_B32 reads src0 only
      auto v1 = vsrc(is_x ? "srcx1" : "srcy1", op == 2 ? 2 : 1, n, f);
      if (!v1)
        return false;
      s.vsrc1 = *v1;
    }
    if (op == 1 || op == 2) { // FMAAK / FMAMK: the literal constant
      if (v3)
        return fail("VOPD3 has no FMAAK/FMAMK");
      if (!lit) {
        std::vector<uint32_t> buf(1);
        lane_value(f, ctl.phase + 1, role++, ctl.random, rng, buf.data());
        lit = buf[0];
      }
    }
    if (v3) {
      if (op == 9) { // V_CNDMASK_B32: src2 is an SGPR lane mask (wave32: one SGPR)
        auto b = pick_s(1);
        if (!b)
          return fail("no SGPR range");
        s.vsrc2 = *b;
        DeclOperand d{is_x ? "srcx2" : "srcy2", "in", "sgpr", slocs(*b, 1), ""};
        fill_scalar(d.locs, ValueFormat{}, role++);
        c.decl.push_back(d);
      } else if (op == 18) { // V_BITOP2_B32: src2 is the 8-bit truth table
        s.vsrc2 = rng.below(256);
        c.decl.push_back({is_x ? "srcx2" : "srcy2", "in", "imm", {}, hex(s.vsrc2)});
      } else if (op == 19 || op == 32) { // FMA: a VGPR addend
        auto v2 = vsrc(is_x ? "srcx2" : "srcy2", 2, n, f);
        if (!v2)
          return false;
        s.vsrc2 = *v2;
      } else {
        s.vsrc2 = rng.below(kBankRegs);
      }
      if (ctl.mods)
        s.neg = rng.below(8);
    }
    return true;
  };
  if (!slot(x, opx, nx, true) || !slot(y, opy, ny, false))
    return std::nullopt;
  if (!v3 && (opx == 9 || opy == 9))
    c.decl.push_back({"vcc", "in", "implicit", {frame("vcc")}, ""});
  frame_overrides();
  c.words = encode_vopd(v3, x, y, lit);
  c.implicit = pc.implicit;
  return c;
}

/// VOP3PX2 (class 1260): V_WMMA_LD_SCALE(16)_PAIRED_B32/B64 then V_WMMA_SCALE(16)_F32 matrix op
/// (decoder.cpp isGfx1250WmmaScalePairValid).
std::optional<Case> Builder::build_px2() {
  const unsigned sop = ctl.scale_op >= 0 ? static_cast<unsigned>(ctl.scale_op)
                                         : (rng.chance(50) ? 0x35u : 0x3au);
  const unsigned mop = ctl.matrix_op >= 0 ? static_cast<unsigned>(ctl.matrix_op)
                                          : (rng.chance(50) ? 0x33u : 0x88u);
  const bool f4 = mop == 0x88;
  const unsigned fa = f4 ? 4 : ctl.fmt_a >= 0 ? static_cast<unsigned>(ctl.fmt_a) : rng.below(5);
  const unsigned fb = f4 ? 4 : ctl.fmt_b >= 0 ? static_cast<unsigned>(ctl.fmt_b) : rng.below(5);
  unsigned sa = 0, sb = 0;
  if (ctl.scale_a >= 0 || ctl.scale_b >= 0) {
    sa = static_cast<unsigned>(std::max(ctl.scale_a, 0));
    sb = static_cast<unsigned>(std::max(ctl.scale_b, 0));
  } else if (fa == 4 && fb == 4) {
    sa = sb = rng.below(3);
  } else if (fa == 4) {
    sa = rng.below(3);
  } else if (fb == 4) {
    sb = rng.below(3);
  }
  c.control += "/s" + hex(sop) + "/m" + hex(mop);
  const bool scale16 = sop == 0x3a;
  // Scale sources: an SGPR, inline 0 or a VGPR (scale16: an even VGPR pair).
  Fields sf;
  for (unsigned i = 0; i < 2; ++i) {
    const char *nm = i == 0 ? "scale_src0" : "scale_src1";
    const unsigned kind = ctl.src == SrcMode::Sgpr ? 1 : ctl.src == SrcMode::Inline ? 2 : rng.below(3);
    const unsigned n = scale16 ? 2 : 1;
    if (kind == 1) {
      auto b = pick_s(n);
      if (!b)
        return fail("no SGPR range"), std::nullopt;
      sf[i == 0 ? "src0" : "src1"] = *b;
      DeclOperand d{nm, "in", "sgpr", slocs(*b, n), ""};
      fill_scalar(d.locs, ValueFormat{}, role++);
      c.decl.push_back(d);
    } else if (kind == 2) {
      sf[i == 0 ? "src0" : "src1"] = 128;
      c.decl.push_back({nm, "in", "const", {}, "0x80"});
    } else {
      auto p = pick_vgpr(i, n, -1, false);
      if (!p)
        return fail("no scale VGPR"), std::nullopt;
      sf[i == 0 ? "src0" : "src1"] = 256 + low(i, *p);
      DeclOperand d{nm, "in", "vgpr", vlocs(*p, n), ""};
      fill_vector(d.locs, ValueFormat{}, role++);
      c.decl.push_back(d);
    }
  }
  sf["src2"] = rng.chance(80) ? 0x80u : 0x100u;
  sf["neg"] = sa;
  sf["neg_hi"] = sb;
  sf["opsel"] = ctl.mods ? rng.below(2) : 0;
  sf["opsel_hi"] = ctl.mods ? rng.below(2) : 0;
  // Matrix registers: D/C 8 (16x16) or 16 (32x16) VGPRs; A and B by format (FP8/BF8 16,
  // FP6/BF6 12, FP4 8; the 32x128 FP4 A is 16).
  const auto ab = [](unsigned fmt) { return fmt <= 1 ? 16u : fmt <= 3 ? 12u : 8u; };
  const unsigned nd = f4 ? 16 : 8, na = f4 ? 16 : ab(fa), nb = f4 ? 8 : ab(fb);
  Fields mf;
  auto d0 = pick_vgpr(3, nd, ctl.vdst);
  auto a0 = pick_vgpr(0, na, ctl.vsrc);
  auto b0 = pick_vgpr(1, nb);
  if (!d0 || !a0 || !b0)
    return fail("no matrix range"), std::nullopt;
  mf["vdst"] = low(3, *d0);
  mf["src0"] = 256 + low(0, *a0);
  mf["src1"] = 256 + low(1, *b0);
  c.decl.push_back({"vdst", "out", "vgpr", vlocs(*d0, nd), ""});
  DeclOperand da{"src0", "in", "vgpr", vlocs(*a0, na), ""};
  fill_vector(da.locs, ValueFormat{}, role++);
  c.decl.push_back(da);
  DeclOperand db{"src1", "in", "vgpr", vlocs(*b0, nb), ""};
  fill_vector(db.locs, ValueFormat{}, role++);
  c.decl.push_back(db);
  if (ctl.src == SrcMode::Inline) {
    const uint16_t sel = kInline[(ctl.src_k + ctl.phase) % std::size(kInline)];
    mf["src2"] = sel;
    c.decl.push_back({"src2", "in", "const", {}, hex(sel)});
  } else {
    auto c0 = pick_vgpr(2, nd);
    if (!c0)
      return fail("no matrix range"), std::nullopt;
    mf["src2"] = 256 + low(2, *c0);
    DeclOperand dc{"src2", "in", "vgpr", vlocs(*c0, nd), ""};
    fill_vector(dc.locs, parse_format("FMT_NUM_F32", 32), role++);
    c.decl.push_back(dc);
  }
  mf["opsel"] = fa;
  mf["opsel_hi"] = fb & 3;
  mf["opsel_hi_2"] = fb >> 2;
  if (ctl.mods) {
    mf["neg"] = rng.below(2) << 2;    // C negate
    mf["neg_hi"] = rng.below(2) << 2; // C abs
  }
  auto w0 = encode("ENC_VOP3P", sop, sf, {});
  auto w1 = encode("ENC_VOP3P", mop, mf, {});
  if (!w0 || !w1)
    return fail("no VOP3P builder"), std::nullopt;
  frame_overrides();
  c.words = *w0;
  c.words.insert(c.words.end(), w1->begin(), w1->end());
  c.implicit = pc.implicit;
  return c;
}

/// Gate witness tails (Control::gate), appended after the class's instruction at the sequence
/// boundary; a final v_mov_b32 v[kGateDst], v[kGateSrc] reveals the VGPR-MSB banks in effect
/// (the record's diff names the physical VGPR written). Ids:
///   0  S_SETREG_IMM32_B32 MODE=A; S_SET_VGPR_MSB B; v_mov        (B dropped by the hazard)
///   1  S_SETREG_IMM32_B32 MODE=A; S_NOP; S_SET_VGPR_MSB B; v_mov (B applies)
///   2  S_SETREG_IMM32_B32 MODE=A; S_SETREG_IMM32_B32 MODE=B; v_mov (back to back: B)
///   3  S_SETREG_IMM32_B32 A; S_SETREG_IMM32_B32 B; S_SET_VGPR_MSB C; v_mov (C dropped)
///   4  S_SETREG_IMM32_B32 hwreg(MODE,0,4), MSB bits in [19:12]; v_mov (unshifted source fixup)
///   5  S_SETREG_IMM32_B32 hwreg(MODE,12,8) = A; v_mov (field value vs unshifted bits)
///   6  S_SETREG_B32 MODE=A; S_SET_VGPR_MSB B; v_mov                (register form: B applies)
///   7  S_SETREG_B32 MODE=A; S_SETREG_B32 MODE=B; v_mov             (back to back: B)
///   8  S_SET_VGPR_MSB B (hazard latch armed on entry); v_mov       (B dropped)
///   9  S_SET_VGPR_MSB B; v_mov                                     (B applies)
///  10  S_SET_VGPR_MSB B; S_SET_VGPR_MSB C; v_mov                   (C)
///  11  S_SETREG_IMM32_B32 MODE=A; S_SETREG_B32 MODE=B; S_SET_VGPR_MSB C; v_mov
bool Builder::gate_tail() {
  auto sopp = [](unsigned op, uint32_t imm) {
    return *encode("ENC_SOPP", op, {{"simm16", imm & 0xffff}}, {});
  };
  auto setreg_imm32 = [](uint32_t hw, uint32_t v) {
    return *encode("SOPK_INST_LITERAL", kSopkSetregImm32, {{"simm16", hw}}, {v});
  };
  std::vector<uint32_t> tail;
  unsigned n = 1;
  auto add = [&](const std::vector<uint32_t> &w) {
    tail.insert(tail.end(), w.begin(), w.end());
    ++n;
  };
  const uint32_t mode_hw = 1 | 31u << 11; // hwreg(MODE, 0, 32)
  const uint32_t base = ctl.mode_reg & ~kMsbMask;
  auto setreg_b32 = [&](uint32_t v) -> bool {
    auto b = pick_s(1);
    if (!b)
      return fail("no SGPR range");
    c.pre.sgpr[*b] = v;
    c.decl.push_back({"gate_setreg_src", "in", "sgpr", slocs(*b, 1), hex(v)});
    add(*encode("ENC_SOPK", kSopkSetregB32, {{"simm16", mode_hw}, {"sdst", *b}}, {}));
    return true;
  };
  switch (ctl.gate) {
  case 0:
  case 6:
    add(sopp(kSoppSetVgprMsb, mode_to_svm(kGateB)));
    break;
  case 1:
    add(sopp(kSoppNop, 0));
    add(sopp(kSoppSetVgprMsb, mode_to_svm(kGateB)));
    break;
  case 2:
    add(setreg_imm32(mode_hw, base | kGateB << kMsbShift));
    break;
  case 3:
    add(setreg_imm32(mode_hw, base | kGateB << kMsbShift));
    add(sopp(kSoppSetVgprMsb, mode_to_svm(kGateC)));
    break;
  case 4:
  case 5:
  case 8:
  case 9:
    break;
  case 7:
    if (!setreg_b32(base | kGateB << kMsbShift))
      return false;
    break;
  case 10:
    add(sopp(kSoppSetVgprMsb, mode_to_svm(kGateC)));
    break;
  case 11:
    if (!setreg_b32(base | kGateB << kMsbShift))
      return false;
    add(sopp(kSoppSetVgprMsb, mode_to_svm(kGateC)));
    break;
  default:
    return fail("unknown gate " + std::to_string(ctl.gate));
  }
  add(*encode("ENC_VOP1", kVop1MovB32, {{"src0", 256 + kGateSrc}, {"vdst", kGateDst}}, {}));
  // Every bank's copy of the v_mov registers is declared, distinct values in each source bank.
  DeclOperand s{"gate_vmov_src", "in", "vgpr", {}, ""}, d{"gate_vmov_dst", "out", "vgpr", {}, ""};
  for (unsigned b = 0; b < 4; ++b) {
    s.locs.push_back({'v', b * kBankRegs + kGateSrc, ""});
    d.locs.push_back({'v', b * kBankRegs + kGateDst, ""});
    for (unsigned l = 0; l < kLanes; ++l)
      c.pre.v(b * kBankRegs + kGateSrc, l) = 0xb0000000u | b << 24 | l;
  }
  c.decl.push_back(s);
  c.decl.push_back(d);
  c.decl.push_back({"mode", "inout", "implicit", {frame("mode")}, ""});
  c.words.insert(c.words.end(), tail.begin(), tail.end());
  c.steps = n;
  return true;
}

// ---- schedule ----

using Controls = std::vector<Control>;

Control K(std::string label, int mode, const char *boundary = "callback") {
  Control k;
  k.label = std::move(label);
  k.mode = mode;
  k.boundary = boundary;
  return k;
}
std::string lab(const std::string &a, int m, unsigned i) {
  return a + "/m" + std::to_string(m) + "/" + std::to_string(i);
}
bool rejected(const PlanClass &pc, int m) {
  return std::find(pc.rejected_modes.begin(), pc.rejected_modes.end(), m) != pc.rejected_modes.end();
}
/// Largest VGPR tuple of the class (dwords).
unsigned max_vgpr_tuple(const PlanClass &pc) {
  unsigned n = 0;
  for (const PlanOperand &o : pc.operands)
    if (o.type == "OPR_SRC" || o.type == "OPR_VGPR" || o.type.rfind("OPR_SRC_VGPR", 0) == 0 ||
        o.type == "OPR_SRC_NOINLINE")
      n = std::max(n, dwords_of(o));
  if (is_px2(pc) || is_vopd(pc))
    n = std::max(n, 2u);
  return n;
}
bool has_vgprs(const PlanClass &pc) {
  if (is_vopd(pc) || is_px2(pc))
    return true;
  for (const PlanOperand &o : pc.operands)
    if (!o.implicit && (o.type == "OPR_SRC" || o.type == "OPR_VGPR" ||
                        o.type.rfind("OPR_SRC_VGPR", 0) == 0 || o.type == "OPR_SRC_NOINLINE"))
      return true;
  return false;
}
/// A 64-bit source that takes a literal (Literal64 applies).
bool has_lit64_source(const PlanClass &pc) {
  for (const PlanOperand &o : pc.operands)
    if (!o.implicit && o.dir != "out" && literal_allowed(o.type) && o.size == 64)
      return true;
  return false;
}
/// A 64-bit source that takes a scalar selector (Special64Cross applies).
bool has_scalar64_source(const PlanClass &pc) {
  for (const PlanOperand &o : pc.operands)
    if (!o.implicit && o.dir != "out" && o.size == 64 &&
        (is_scalar_src(o.type) || o.type == "OPR_SRC" || o.type == "OPR_SRC_NOINLINE"))
      return true;
  return false;
}

// The VALU budget (tools/isarec/budgets/cdna5/valu.json): per semantics mode 0-3 the EXEC
// patterns, EXEC_HI/VCC_HI all ones under random EXEC_LO, a narrowed VGPR write mask, VOP3/VOP3P
// modifiers, random VGPR-MSB banks and the issue boundary; for FP classes the MODE variants in
// modes 0 and 2; TRAP_CTRL ALU exception enables at the callback boundary in modes 0, 2, 7 and at
// the issue boundary in modes 0 and 2; EXCP flags already set on entry in modes 3 and 7.
void add_valu_budget(const PlanClass &pc, Controls &out) {
  const bool mods = is_vop3(pc) || pc.ir_encoding == "ENC_VOP3P";
  for (int m : {0, 1, 2, 3}) {
    for (int e = 1; e <= 4; ++e) {
      Control k = K(lab("valu_exec", m, static_cast<unsigned>(e)), m);
      k.exec = e;
      k.phase = static_cast<unsigned>(e);
      k.random = e == 4;
      out.push_back(k);
    }
    Control h = K(lab("valu_exec_hi", m, 0), m);
    h.exec = 4;
    h.exec_hi = 2;
    h.random = true;
    out.push_back(h);
    Control w = K(lab("valu_wmask", m, 0), m);
    w.exec = 4;
    w.random = true;
    w.wmask = true;
    out.push_back(w);
    if (mods)
      for (unsigned i = 0; i < 3; ++i) {
        Control k = K(lab("valu_mods", m, i), m);
        k.phase = i;
        k.random = i == 2;
        k.mods = true;
        out.push_back(k);
      }
    Control b = K(lab("valu_msb", m, 0), m);
    b.msb = -2;
    b.random = true;
    out.push_back(b);
    Control is = K(lab("valu_issue", m, 0), m, "issue");
    is.exec = 4;
    is.random = true;
    out.push_back(is);
  }
  if (pc.fp)
    for (int m : {0, 2}) {
      unsigned i = 0;
      for (const ModeVariant &v : kModeVariants) {
        Control k = K(lab(std::string("valu_mode_") + v.name, m, 0), m);
        k.mode_reg = v.mode;
        k.phase = i++;
        out.push_back(k);
      }
    }
  for (int m : {0, 2, 7}) {
    Control k = K(lab("valu_trap_ctrl", m, 0), m);
    k.trap_ctrl = kTrapCtrlAlu;
    k.random = true;
    out.push_back(k);
  }
  for (int m : {0, 2}) {
    Control k = K(lab("valu_trap_ctrl_issue", m, 0), m, "issue");
    k.trap_ctrl = kTrapCtrlAlu;
    k.random = true;
    out.push_back(k);
  }
  for (int m : {3, 7}) {
    Control k = K(lab("valu_trapsts", m, 0), m);
    k.trapsts = 0x55;
    k.exec = 4;
    k.random = true;
    out.push_back(k);
  }
}

// The DPP budget (dpp.json, a path budget): explicit DPP16 control dwords (quad_perm, row_shl/
// row_shr/row_ror by 1, 8 and 15, row_mirror, row_half_mirror, row_share and row_xmask 0/7/15,
// reserved controls), row and bank masks, bound_ctrl and FI under controls that leave lanes
// without a source, the source neg/abs bits, EXEC patterns, a write mask and the issue boundary;
// for DPP8 classes the lane selects (identity, reverse, broadcast, rotations, random) with and
// without FI, under EXEC patterns and at the issue boundary. Controls cycle through modes 0, 1, 2,
// 3 and 7; modes the class rejects keep two witnesses per path.
void add_dpp_budget(const PlanClass &pc, Controls &out) {
  static constexpr int kModes[] = {0, 1, 2, 3, 7};
  std::map<std::pair<int, int>, unsigned> seen;
  unsigned n = 0;
  // path 1 DPP16, 2 DPP8, 3 DPP8 with FI (selector 234).
  auto add = [&](int path, const std::string &name, uint32_t word, int exec, bool wmask = false,
                 bool issue = false) {
    const int m = issue ? 7 : kModes[n % 5];
    if (!rejected(pc, m) || issue || seen[{path == 3 ? 2 : path, m}]++ < 2) {
      Control k = K(std::string("dpp_") + (path == 1 ? "dpp16_" : "dpp8_") + name + "/m" +
                        std::to_string(m) + "/" + std::to_string(n),
                    m, issue ? "issue" : "callback");
      k.exec = exec;
      k.phase = n;
      k.random = n % 2 == 1;
      k.modpath = path;
      k.wmask = wmask;
      k.mod_word = int64_t{word};
      out.push_back(k);
    }
    ++n;
  };
  const uint32_t all = 0xffu << 24;
  static const std::pair<const char *, uint32_t> ctls[] = {
      {"quad_perm_id", 0x0e4}, {"quad_perm_rev", 0x01b}, {"quad_perm_bcast", 0x000},
      {"quad_perm_mix", 0x093}, {"row_shl1", 0x101},     {"row_shl8", 0x108},
      {"row_shl15", 0x10f},     {"row_shr1", 0x111},     {"row_shr8", 0x118},
      {"row_shr15", 0x11f},     {"row_ror1", 0x121},     {"row_ror8", 0x128},
      {"row_ror15", 0x12f},     {"row_mirror", 0x140},   {"row_half_mirror", 0x141},
      {"row_share0", 0x150},    {"row_share7", 0x157},   {"row_share15", 0x15f},
      {"row_xmask0", 0x160},    {"row_xmask7", 0x167},   {"row_xmask15", 0x16f},
      {"reserved_100", 0x100},  {"reserved_130", 0x130}, {"reserved_142", 0x142},
      {"reserved_170", 0x170},  {"reserved_1ff", 0x1ff}};
  unsigned j = 0;
  for (const auto &[name, c] : ctls) {
    add(1, name, all | c << 8 | (j % 3 == 0 ? 1u << 19 : 0u), j % 4 == 1 ? 4 : 0);
    ++j;
  }
  static const std::tuple<const char *, uint32_t, uint32_t, uint32_t> masks[] = {
      {"row_mask5", 0x111, 0x5, 0xf}, {"bank_mask3", 0x101, 0xf, 0x3},
      {"masks_partial", 0x121, 0x6, 0x9}, {"masks_zero", 0x111, 0x0, 0x0}};
  for (const auto &[name, c, row, bank] : masks)
    add(1, name, row << 28 | bank << 24 | c << 8, 4);
  for (uint32_t c : {0x101u, 0x11fu})
    for (uint32_t bf = 0; bf < 4; ++bf) // bound_ctrl [19], FI [18]
      add(1, "bound" + std::to_string(bf & 1) + "_fi" + std::to_string(bf >> 1) + "_" +
                 std::to_string(c),
          all | c << 8 | (bf & 1) << 19 | (bf >> 1) << 18, 4);
  for (uint32_t mods : {0x1u, 0x2u, 0x4u, 0x8u, 0xfu})
    add(1, "mods" + std::to_string(mods), all | 0x0e4u << 8 | mods << 20, 0);
  add(1, "pad_bit", all | 0x111u << 8 | 1u << 17, 0);
  for (int e = 1; e <= 4; ++e)
    add(1, "exec" + std::to_string(e), all | 0x121u << 8, e);
  add(1, "wmask", all | 0x111u << 8, 4, true);
  add(1, "issue", all | 0x141u << 8, 0, false, true);
  add(1, "issue_exec", all | 0x111u << 8, 4, false, true);
  if (pc.modifier.find("dpp8") != std::string::npos) {
    static const std::pair<const char *, uint32_t> sels[] = {
        {"identity", 0xfac688}, {"reverse", 0x053977}, {"bcast0", 0x000000},
        {"bcast7", 0xffffff},   {"rot1", 0x1ac688},      {"swap_pairs", 0x6b1c08}};
    for (const auto &[name, s] : sels) {
      add(2, name, s << 8, 0);
      add(3, std::string(name) + "_fi", s << 8, 4);
    }
    for (int e = 1; e <= 4; ++e)
      add(2, "exec" + std::to_string(e), 0x053977u << 8, e);
    add(2, "wmask", 0xfac688u << 8, 4, true);
    add(2, "issue", 0x053977u << 8, 0, false, true);
  }
}

// The SALU budget (salu.json): STATUS.SCC forced both ways in every mode and at the issue
// boundary; a literal and a 64-bit literal on each scalar source; every special source selector on
// each scalar source; every special destination in modes 3 and 7, the TTMPs with STATUS.PRIV and
// in the trap handler; EXEC_HI/VCC_HI forced to zero and to all ones (wave32 scratch halves).
void add_salu_budget(const PlanClass &pc, Controls &out) {
  std::vector<std::pair<unsigned, bool>> srcs; // (role, 64-bit)
  unsigned role = 0, sdst_words = 0;
  for (const PlanOperand &o : pc.operands) {
    if (o.implicit)
      continue;
    const bool in = o.dir != "out";
    if (in && is_scalar_src(o.type))
      srcs.push_back({role++, o.size == 64});
    else if (in && (o.type == "OPR_SDST" || o.type == "OPR_SREG" || o.type == "OPR_SIMM32"))
      ++role;
    if (!in && o.type == "OPR_SDST")
      sdst_words = dwords_of(o);
  }
  for (int m : {0, 1, 2, 3, 7})
    for (int v = 0; v < 2; ++v) {
      Control k = K(lab("salu_scc" + std::to_string(v), m, 0), m);
      k.random = true;
      k.scc = v;
      out.push_back(k);
    }
  for (int v = 0; v < 2; ++v) {
    Control k = K(lab("salu_scc_issue" + std::to_string(v), 7, 0), 7, "issue");
    k.random = true;
    k.scc = v;
    out.push_back(k);
  }
  for (const auto &[r, wide] : srcs) {
    for (int m : {0, 3, 7}) {
      Control k = K(lab("salu_lit_r" + std::to_string(r), m, 0), m);
      k.phase = static_cast<unsigned>(m);
      k.src = SrcMode::Literal;
      k.src_role = r;
      out.push_back(k);
    }
    if (wide)
      for (unsigned i = 0; i < 3; ++i) {
        Control k = K(lab("salu_lit64_r" + std::to_string(r), 7, i), 7);
        k.phase = i;
        k.random = i == 2;
        k.src = SrcMode::Literal64;
        k.src_role = r;
        out.push_back(k);
      }
    for (unsigned s = 0; s < std::size(kSpecialSrc); ++s) {
      Control k = K(lab("salu_src_special_r" + std::to_string(r), 7, s), 7);
      k.random = true;
      k.src = SrcMode::Special;
      k.src_k = s;
      k.src_role = r;
      k.exec_hi = s % 3;
      out.push_back(k);
    }
  }
  if (sdst_words) {
    const unsigned n = sdst_words == 1 ? 6 : 4, ttmps = sdst_words == 1 ? 2 : 1;
    for (int m : {3, 7}) {
      for (unsigned s = 0; s < n; ++s) {
        Control k = K(lab("salu_dst_special", m, s), m);
        k.random = true;
        k.special_dst = true;
        k.src_k = s;
        out.push_back(k);
      }
      for (unsigned s = n - ttmps; s < n; ++s)
        for (unsigned v = 0; v < 2; ++v) {
          Control k = K(lab("salu_dst_ttmp", m, 2 * s + v), m);
          k.random = true;
          k.special_dst = true;
          k.priv = v == 0;
          k.in_trap = v == 1;
          k.src_k = s;
          out.push_back(k);
        }
    }
  }
  for (int hi = 1; hi <= 2; ++hi) {
    Control k = K(lab("salu_exec_hi", 7, static_cast<unsigned>(hi)), 7);
    k.random = true;
    k.exec = 4;
    k.exec_hi = hi;
    out.push_back(k);
  }
}

// The SCTRL budget (sctrl.json): per mnemonic,
//   branches (S_BRANCH, S_CBRANCH_*): each deciding condition both ways, wave32 EXEC/VCC with the
//     low half zero and the high half all ones (and the reverse), on edge and random offsets at
//     both boundaries;
//   S_GETREG/S_SETREG/S_SETREG_IMM32: every HWREG id 0-63 with the full field, bit 0, bit 31 and
//     the VGPR-MSB bits 19:12 of MODE, in and out of the trap handler; MODE, TRAP_CTRL, EXCP_FLAG_*,
//     SCHED_MODE and the XNACK registers at the issue boundary;
//   S_SET_VGPR_MSB: every selector byte at both boundaries, with the setreg hazard latch armed
//     and not, and high immediate bits;
//   S_SENDMSG_RTN: every return message id; barrier operations: every barrier selector;
//   other SOPP: immediate edges (0, 1, 0xff, 0x100, 0x7fff, 0x8000, 0xffff) in and out of the
//     trap handler and at the issue boundary.
void add_sctrl_budget(const PlanClass &pc, Controls &out) {
  const std::string &mn = pc.mnemonic;
  auto mn_has = [&](const char *s) { return mn.find(s) != std::string::npos; };
  const char *bounds[] = {"callback", "issue"};
  unsigned n = 0;
  if (mn_has("BRANCH")) {
    std::vector<std::function<void(Control &)>> conds;
    if (mn_has("SCC"))
      for (int v = 0; v < 2; ++v)
        conds.push_back([v](Control &k) { k.scc = v; });
    else if (mn_has("VCC"))
      for (uint64_t v : {0x0ull, 0x1ull, 0xffffffff00000000ull, 0x00000000ffffffffull,
                         0x80000000ull})
        conds.push_back([v](Control &k) { k.vcc = v; });
    else if (mn_has("EXEC"))
      for (int e : {0, 1, 3})
        for (int hi : {1, 2})
          conds.push_back([e, hi](Control &k) {
            k.exec = e;
            k.exec_hi = hi;
          });
    else if (mn_has("CDBG"))
      for (uint32_t v : {0u, 1u << 20, 1u << 21, 3u << 20})
        conds.push_back([v](Control &k) { k.status_set = v; });
    else
      conds.push_back([](Control &) {});
    static constexpr int64_t offs[] = {0, 1, 0xffff, 0x7fff, 0x8000};
    for (const auto &cond : conds)
      for (int64_t off : offs)
        for (const char *b : bounds) {
          Control k = K(lab(std::string("sctrl_branch_") + b, 7, n++), 7, b);
          k.random = true;
          k.imm = off;
          cond(k);
          out.push_back(k);
        }
    for (const auto &cond : conds) {
      Control k = K(lab("sctrl_branch", 3, n++), 3);
      k.random = true;
      cond(k);
      out.push_back(k);
    }
  }
  if (mn_has("GETREG") || mn_has("SETREG")) {
    static constexpr std::pair<unsigned, unsigned> shapes[] = {{0, 31}, {0, 0}, {31, 0}, {12, 7}};
    for (unsigned id = 0; id < 64; ++id) {
      for (const auto &[off, sz] : shapes) {
        Control k = K("", n % 9 == 8 ? 3 : 7);
        k.label = lab("sctrl_hwreg", k.mode, n++);
        k.random = true;
        k.imm = id | off << 6 | sz << 11;
        k.msb = -2;
        out.push_back(k);
      }
      Control k = K(lab("sctrl_hwreg_in_trap", 7, id), 7);
      k.random = true;
      k.imm = id | 31u << 11;
      k.in_trap = true;
      out.push_back(k);
    }
    if (mn_has("SETREG"))
      for (unsigned id : {1u, 17u, 18u, 19u, 26u, 33u, 34u})
        for (unsigned i = 0; i < 2; ++i) {
          Control k = K(lab("sctrl_hwreg_issue", 7, 2 * id + i), 7, "issue");
          k.random = true;
          k.imm = id | 31u << 11;
          k.in_trap = i == 1;
          k.msb = -2;
          out.push_back(k);
        }
  }
  if (mn_has("SET_VGPR_MSB")) {
    for (unsigned v = 0; v < 256; v += 5)
      for (unsigned hz = 0; hz < 2; ++hz) {
        Control k = K(lab("sctrl_msb", 7, 2 * v + hz), 7, v % 3 == 0 ? "issue" : "callback");
        k.random = true;
        k.imm = v | (v % 7 == 0 ? 0xab00u : 0u);
        k.hazard = hz == 1;
        k.msb = -2;
        out.push_back(k);
      }
  }
  if (mn_has("SENDMSG_RTN"))
    for (unsigned id = 128; id < 140; ++id)
      for (const char *b : bounds) {
        Control k = K(lab(std::string("sctrl_msg_rtn_") + b, 7, id), 7, b);
        k.random = true;
        k.imm = id;
        out.push_back(k);
      }
  if (mn_has("BARRIER"))
    for (unsigned s = 0; s < 9; ++s)
      for (const char *b : bounds) {
        Control k = K(lab(std::string("sctrl_barrier_") + b, 7, s), 7, b);
        k.src_k = s;
        out.push_back(k);
      }
  if (pc.encoding == "SOPP" && !mn_has("BRANCH") && !mn_has("SET_VGPR_MSB"))
    for (int64_t im : {0, 1, 0xff, 0x100, 0x7fff, 0x8000, 0xffff})
      for (unsigned v = 0; v < 3; ++v) {
        Control k = K(lab("sctrl_imm", v == 2 ? 3 : 7, n++), v == 2 ? 3 : 7,
                      v == 1 ? "issue" : "callback");
        k.random = true;
        k.imm = im;
        k.in_trap = v == 0 && im % 2 == 1;
        out.push_back(k);
      }
}

// The VOPD budget (vopd.json, class 0): every valid VOPD X x Y opcode pair and every valid VOPD3
// pair in mode 7 with random sources; one pair in ten in modes 0-3; SGPR, inline and literal X/Y
// src0; VOPD3 source negates; random VGPR-MSB banks; the issue boundary.
void add_vopd_budget(Controls &out) {
  unsigned n = 0;
  for (unsigned v3 = 0; v3 < 2; ++v3) {
    const uint8_t *xs = v3 ? kVopd3X : kVopdX;
    const uint8_t *ys = v3 ? kVopd3Y : kVopdY;
    const size_t nx = v3 ? std::size(kVopd3X) : std::size(kVopdX);
    const size_t ny = v3 ? std::size(kVopd3Y) : std::size(kVopdY);
    for (size_t i = 0; i < nx; ++i)
      for (size_t j = 0; j < ny; ++j) {
        const int m = n % 10 == 9 ? static_cast<int>((n / 10) % 4) : 7;
        Control k = K(lab("vopd_pair", m, n), m);
        k.random = true;
        k.exec = n % 5 == 4 ? 4 : 0;
        k.vopd3 = static_cast<int>(v3);
        k.opx = xs[i];
        k.opy = ys[j];
        k.mods = v3 && n % 3 == 0;
        k.msb = n % 7 == 0 ? -2 : -1;
        if (n % 11 == 3)
          k.src = SrcMode::Sgpr;
        else if (n % 11 == 5)
          k.src = SrcMode::Inline;
        else if (n % 11 == 7 && !v3)
          k.src = SrcMode::Literal;
        k.src_role = (n / 11) % 2;
        out.push_back(k);
        ++n;
      }
  }
  for (unsigned i = 0; i < 4; ++i) {
    Control k = K(lab("vopd_issue", 7, i), 7, "issue");
    k.random = true;
    k.vopd3 = static_cast<int>(i % 2);
    out.push_back(k);
  }
}

// The WMMA budget (wmma.json): F8F6F4 every (A, B) format pair; the neg and neg_hi bits one at a
// time and clamp; inline-constant C; per mode 0-3 a sweep, random sources, EXEC zero and random,
// modifiers and the issue boundary; random VGPR-MSB banks; tuples across a bank boundary and past
// v1023.
void add_wmma_budget(const PlanClass &pc, Controls &out) {
  const bool f8f6f4 = pc.mnemonic.find("F8F6F4") != std::string::npos;
  bool const_c = false;
  for (const PlanOperand &o : pc.operands)
    const_c |= o.type == "OPR_SRC_VGPR_OR_INLINE";
  if (f8f6f4)
    for (unsigned i = 0; i < 25; ++i) {
      Control k = K(lab("wmma_fmt", 7, i), 7);
      k.random = true;
      k.fmt_a = static_cast<int>(i / 5);
      k.fmt_b = static_cast<int>(i % 5);
      out.push_back(k);
    }
  for (unsigned i = 0; i < 8; ++i) {
    Control k = K(lab("wmma_mods", 7, i), 7);
    k.random = true;
    k.mods = true;
    k.phase = i;
    out.push_back(k);
  }
  for (int m : {0, 1, 2, 3}) {
    Control s = K(lab("wmma_sweep", m, 1), m);
    s.phase = 1;
    out.push_back(s);
    Control r = K(lab("wmma_random", m, 0), m);
    r.random = true;
    r.exec = 4;
    out.push_back(r);
    Control z = K(lab("wmma_exec_zero", m, 0), m);
    z.exec = 1;
    out.push_back(z);
    Control md = K(lab("wmma_mods", m, 0), m);
    md.random = true;
    md.mods = true;
    out.push_back(md);
    Control is = K(lab("wmma_issue", m, 0), m, "issue");
    is.random = true;
    out.push_back(is);
    if (const_c) {
      Control in = K(lab("wmma_inline", m, 0), m);
      in.src = SrcMode::Inline;
      in.src_k = 8 + 2 * static_cast<unsigned>(m);
      out.push_back(in);
    }
  }
  for (unsigned i = 0; i < 4; ++i) {
    Control k = K(lab("wmma_msb", 7, i), 7);
    k.random = true;
    k.msb = -2;
    out.push_back(k);
  }
  for (unsigned i = 0; i < 2; ++i) {
    Control k = K(lab("wmma_span", 7, i), 7);
    k.random = true;
    k.span = 1;
    k.msb = i == 0 ? 0x00 : 0x55; // banks 0 (into bank 1) / all 1 (into bank 2)
    out.push_back(k);
  }
  Control e = K(lab("wmma_span_end", 7, 0), 7);
  e.random = true;
  e.span = 2;
  e.msb = 0xff;
  out.push_back(e);
}

// The VOP3PX2 budget (px2.json, class 1260): both scale ops with both matrix ops; for the 16x16
// F8F6F4 matrix every (A, B) format pair with zero scale formats and every legal nonzero scale
// format; for 32x16 F4 every equal scale format pair; SGPR, inline and VGPR scale sources; modes
// 0-3; modifiers; random banks; the issue boundary.
void add_px2_budget(Controls &out) {
  unsigned n = 0;
  for (unsigned sop : {0x35u, 0x3au}) {
    for (unsigned i = 0; i < 25; ++i) {
      Control k = K(lab("px2_fmt", 7, n++), 7);
      k.random = true;
      k.scale_op = static_cast<int>(sop);
      k.matrix_op = 0x33;
      k.fmt_a = static_cast<int>(i / 5);
      k.fmt_b = static_cast<int>(i % 5);
      k.scale_a = k.scale_b = 0;
      out.push_back(k);
    }
    for (unsigned s = 1; s < 3; ++s)
      for (unsigned which = 0; which < 3; ++which) { // A only, B only, both
        Control k = K(lab("px2_scale_fmt", 7, n++), 7);
        k.random = true;
        k.scale_op = static_cast<int>(sop);
        k.matrix_op = 0x33;
        k.fmt_a = which != 1 ? 4 : 0;
        k.fmt_b = which != 0 ? 4 : 0;
        k.scale_a = which != 1 ? static_cast<int>(s) : 0;
        k.scale_b = which != 0 ? static_cast<int>(s) : 0;
        out.push_back(k);
      }
    for (unsigned s = 0; s < 3; ++s) {
      Control k = K(lab("px2_f4", 7, n++), 7);
      k.random = true;
      k.scale_op = static_cast<int>(sop);
      k.matrix_op = 0x88;
      k.scale_a = k.scale_b = static_cast<int>(s);
      out.push_back(k);
    }
    for (SrcMode m : {SrcMode::Sgpr, SrcMode::Inline}) {
      Control k = K(lab("px2_scale_src", 7, n++), 7);
      k.random = true;
      k.scale_op = static_cast<int>(sop);
      k.src = m;
      out.push_back(k);
    }
  }
  for (int m : {0, 1, 2, 3}) {
    Control k = K(lab("px2_random", m, 0), m);
    k.random = true;
    k.exec = 4;
    out.push_back(k);
    Control is = K(lab("px2_issue", m, 0), m, "issue");
    is.random = true;
    out.push_back(is);
  }
  for (unsigned i = 0; i < 4; ++i) {
    Control k = K(lab("px2_mods_msb", 7, i), 7);
    k.random = true;
    k.mods = true;
    k.msb = -2;
    out.push_back(k);
  }
}

// The gate witnesses (gate.json, a path budget): see gen.h and docs (oracle/isarec/README.md
// "cdna5 gate witnesses").
void add_gate_budget(const PlanClass &pc, Controls &out) {
  const std::string &mn = pc.mnemonic;
  auto seq = [&](const char *name, int gate, uint32_t sval, int64_t imm, bool hazard) {
    Control k = K(std::string("gate_") + name + "/m7/" + std::to_string(gate), 7, "sequence");
    k.gate = gate;
    k.sval = sval;
    k.imm = imm;
    k.hazard = hazard;
    k.exec_hi = 2;
    out.push_back(k);
  };
  const uint32_t base = kModeBase;
  const int64_t mode_hw = 1 | 31 << 11;
  if (mn == "S_SETREG_IMM32_B32") {
    seq("setreg_then_msb", 0, base | kGateA << kMsbShift, mode_hw, false);
    seq("setreg_nop_msb", 1, base | kGateA << kMsbShift, mode_hw, false);
    seq("setreg_setreg", 2, base | kGateA << kMsbShift, mode_hw, false);
    seq("setreg_setreg_msb", 3, base | kGateA << kMsbShift, mode_hw, false);
    seq("setreg_slice", 4, 0x3u | kGateA << kMsbShift, 1 | 3 << 11, false);
    seq("setreg_field", 5, kGateA, 1 | 12 << 6 | 7 << 11, false);
    seq("setreg_imm_then_setreg_b32_msb", 11, base | kGateA << kMsbShift, mode_hw, false);
  } else if (mn == "S_SETREG_B32") {
    seq("setreg_b32_msb", 6, base | kGateA << kMsbShift, mode_hw, false);
    seq("setreg_b32_setreg_b32", 7, base | kGateA << kMsbShift, mode_hw, false);
  } else if (mn == "S_SET_VGPR_MSB") {
    seq("msb_hazard", 8, 0, mode_to_svm(kGateB), true);
    seq("msb_no_hazard", 9, 0, mode_to_svm(kGateB), false);
    seq("msb_msb", 10, 0, mode_to_svm(kGateB), false);
  } else if (mn.rfind("S_CBRANCH_EXEC", 0) == 0) {
    for (int e : {1, 0})
      for (int hi : {2, 1})
        for (const char *b : {"callback", "issue"}) {
          Control k = K(std::string("gate_w32_exec_lo") + (e == 1 ? "0" : "1") + "_hi" +
                            (hi == 2 ? "1" : "0") + "_" + b + "/m7/0",
                        7, b);
          k.exec = e;
          k.exec_hi = hi;
          k.imm = 4;
          out.push_back(k);
        }
  } else if (mn.rfind("S_CBRANCH_VCC", 0) == 0) {
    for (uint64_t v : {0xffffffff00000000ull, 0x00000000ffffffffull})
      for (const char *b : {"callback", "issue"}) {
        Control k = K(std::string("gate_w32_vcc_") + (v >> 32 ? "lo0_hi1" : "lo1_hi0") + "_" + b +
                          "/m7/0",
                      7, b);
        k.vcc = v;
        k.imm = 4;
        out.push_back(k);
      }
  } else if (mn == "V_MOV_B64" || mn == "V_ADD_F64" || mn == "V_PK_ADD_F32" ||
             mn == "V_LSHLREV_B64") {
    // Bank-spanning tuples: src0 v255:v256 (bank 0 -> 1), dst v511:v512 (bank 1 -> 2); then the
    // destination at v1023 (bank 3, low field 255) with its high half past the block.
    // Random operand values so the moved words are visible in the record.
    Control a = K("gate_span_cross/m7/0", 7);
    a.vsrc = 255;
    a.vdst = 255;
    a.msb = 0x01; // dst bank 1, sources bank 0
    a.random = true;
    out.push_back(a);
    Control b = K("gate_span_end/m7/0", 7);
    b.vsrc = 255;
    b.vdst = 255;
    b.msb = 0x03; // dst bank 3
    b.random = true;
    out.push_back(b);
    Control s = K("gate_span_end_src/m7/0", 7);
    s.vsrc = 255;
    s.msb = 0x0c; // src0 bank 3: v1023 and the word past the block; dst bank 0
    s.random = true;
    out.push_back(s);
    Control i = K("gate_span_cross_issue/m7/0", 7, "issue");
    i.vsrc = 255;
    i.vdst = 255;
    i.msb = 0x01;
    i.random = true;
    out.push_back(i);
  } else if (mn == "V_CMP_EQ_U32" || mn == "V_CMPX_EQ_U32" || mn == "S_AND_SAVEEXEC_B32" ||
             mn == "V_CNDMASK_B32" || mn == "V_READFIRSTLANE_B32" || mn == "S_MOV_B32") {
    // wave32: EXEC_HI and VCC_HI are scalar scratch; vector results leave them.
    for (int hi : {2, 1})
      for (int e : {0, 4}) {
        Control k = K(std::string("gate_w32_hi") + (hi == 2 ? "1" : "0") + "_exec" +
                          std::to_string(e) + "/m7/0",
                      7);
        k.exec = e;
        k.exec_hi = hi;
        k.random = true;
        out.push_back(k);
        // A scalar result written to EXEC_LO or VCC_LO: the high half stays (the
        // V_READFIRSTLANE_B32 destination is an OPR_SREG, 0-124: VCC_LO only).
        if (mn == "S_MOV_B32" || mn == "V_READFIRSTLANE_B32")
          for (int sel : {126, 106}) {
            if (sel == 126 && mn != "S_MOV_B32")
              continue;
            Control d = k;
            d.label = std::string("gate_w32_hi") + (hi == 2 ? "1" : "0") + "_exec" +
                      std::to_string(e) + "_sdst" + std::to_string(sel) + "/m7/0";
            d.sreg_sel = sel;
            out.push_back(d);
          }
      }
  }
}

} // namespace

std::optional<Case> build_case(const PlanClass &pc, const Control &ctl, uint64_t seed,
                               std::string &reason) {
  Builder b(pc, ctl, seed);
  auto c = b.build();
  reason = b.reason;
  return c;
}

std::vector<Control> schedule(const PlanClass &pc) {
  Controls out;
  const bool valu = is_valu(pc), wmma = is_wmma(pc), salu = is_salu(pc);
  const bool vopd = is_vopd(pc), px2 = is_px2(pc);
  const bool matrix = wmma || px2;
  const bool vector = valu || matrix || vopd || pc.encoding == "VDS";
  const bool vgprs = has_vgprs(pc);
  const unsigned tuple = max_vgpr_tuple(pc);
  std::vector<ValueFormat> srcs;
  for (const PlanOperand &o : pc.operands)
    if (o.dir != "out" && !o.implicit &&
        (o.type.rfind("OPR_SRC", 0) == 0 || o.type == "OPR_SSRC"))
      srcs.push_back(parse_format(o.format, o.size));
  const unsigned S7 = sweep_phases(srcs, vector, matrix ? 4 : 48);
  const unsigned S1 = sweep_phases({srcs.empty() ? ValueFormat{} : srcs[0]}, vector, matrix ? 1 : 4);
  const bool other = !valu && !matrix && !salu && !vopd;
  auto add = [&](Control k) { out.push_back(std::move(k)); };
  auto L = [](std::string a, unsigned i) { return a + "/" + std::to_string(i); };

  // 1. The mandatory boundary sweep (mode 7, then 3, then 0-2).
  const unsigned s7 = other ? std::max(S7, 8u) : S7;
  for (unsigned p = 0; p < s7; ++p) {
    Control k = K(L("sweep", p), 7);
    k.phase = p;
    add(k);
  }
  for (unsigned p = 0; p < (matrix ? 2 : std::min(S7, 8u)); ++p) {
    Control k = K(L("sweep", p), 3);
    k.phase = p;
    add(k);
  }
  for (int m : {0, 1, 2})
    for (unsigned p = 0; p < S1; ++p) {
      Control k = K(L("sweep", p), m);
      k.phase = p;
      add(k);
    }
  // 2. MODE variants.
  unsigned vi = 0;
  for (const ModeVariant &v : kModeVariants) {
    if (!pc.fp && vi++ >= 2)
      break;
    const unsigned np = pc.fp && !matrix ? 2 : 1;
    for (unsigned p = 0; p < np; ++p) {
      Control k = K(L(std::string("mode_") + v.name, p), 7);
      k.mode_reg = v.mode;
      k.phase = p;
      add(k);
    }
    if (pc.fp && !matrix) {
      Control k = K(L(std::string("mode_") + v.name, 0), 3);
      k.mode_reg = v.mode;
      add(k);
    }
  }
  // 3. EXEC patterns; wave32 EXEC_HI/VCC_HI (scalar scratch) zero and all ones.
  const char *execs[] = {"all", "zero", "alt", "single", "random"};
  for (int e = 1; e <= 4; ++e) {
    Control k = K(std::string("exec_") + execs[e], 7);
    k.exec = e;
    k.phase = static_cast<unsigned>(e) % std::max(S7, 1u);
    add(k);
  }
  {
    Control z = K("exec_zero", 3);
    z.exec = 1;
    add(z);
    Control r = K("exec_random", 3);
    r.exec = 4;
    r.random = true;
    add(r);
    Control h1 = K("exec_hi_ones", 7);
    h1.exec_hi = 2;
    h1.random = true;
    add(h1);
    Control h0 = K("exec_hi_zero", 7);
    h0.exec_hi = 1;
    h0.exec = 4;
    h0.random = true;
    add(h0);
    Control zh = K("exec_zero_hi_ones", 7);
    zh.exec = 1;
    zh.exec_hi = 2;
    add(zh);
  }
  // 4. Source kinds.
  if (valu || salu || matrix || vopd) {
    for (unsigned i = 0; i < (salu ? 2u : 3u); ++i) {
      Control k = K(L("src_sgpr", i), 7);
      k.phase = i;
      k.src = SrcMode::Sgpr;
      k.src_k = i;
      add(k);
    }
    for (unsigned i = 0; i < (matrix ? 2u : 6u); ++i) {
      Control k = K(L("src_inline", i), 7);
      k.src = SrcMode::Inline;
      k.src_k = i * 3;
      add(k);
    }
    for (unsigned i = 0; i < (matrix ? 0u : 3u); ++i) {
      Control k = K(L("src_literal", i), 7);
      k.phase = i;
      k.src = SrcMode::Literal;
      k.src_k = i;
      add(k);
    }
    if (has_lit64_source(pc))
      for (unsigned i = 0; i < 2; ++i) {
        Control k = K(L("src_literal64", i), 7);
        k.phase = i;
        k.src = SrcMode::Literal64;
        k.src_k = i;
        add(k);
      }
    for (unsigned i = 0; i < (matrix ? 0u : 8u); ++i) {
      Control k = K(L("src_special", i), 7);
      k.src = SrcMode::Special;
      k.src_k = i * 2;
      k.exec_hi = i % 3;
      add(k);
    }
    Control k = K("src_inline/m3", 3);
    k.src = SrcMode::Inline;
    k.src_k = 7;
    add(k);
  }
  // 5. Modifiers.
  if (is_vop3(pc) || pc.ir_encoding == "ENC_VOP3P" || matrix || vopd) {
    const unsigned n = matrix ? 4 : 14;
    for (unsigned i = 0; i < n; ++i) {
      Control k = K(L("mods", i), i % 4 == 3 ? 3 : 7);
      k.phase = i;
      k.mods = true;
      add(k);
    }
  }
  // 6. VGPR-MSB banks, bank-spanning tuples, aliasing, the unallocated destination.
  if (vgprs) {
    for (unsigned i = 0; i < 4; ++i) {
      Control k = K(L("msb", i), i == 3 ? 3 : 7);
      k.msb = -2;
      k.phase = i;
      k.random = i >= 2;
      add(k);
    }
    Control k3 = K("msb_all3", 7);
    k3.msb = 0xff;
    k3.random = true;
    add(k3);
    if (tuple >= 2) {
      for (unsigned i = 0; i < 2; ++i) {
        Control k = K(L("span", i), 7);
        k.span = 1;
        k.msb = i == 0 ? 0x00 : 0x55;
        k.random = true;
        add(k);
      }
      Control e = K("span_end", 7);
      e.span = 2;
      e.msb = 0xff;
      e.random = true;
      add(e);
    }
  }
  if (valu) {
    Control a = K("alias", 7);
    a.alias = true;
    add(a);
    Control d = K("discard", 7);
    d.discard = true;
    d.random = true;
    add(d);
  }
  // 7. SALU special destinations, protected TTMPs, STATUS.PRIV.
  if (salu) {
    for (unsigned i = 0; i < 6; ++i) {
      Control k = K(L("dst_special", i), 7);
      k.phase = i;
      k.special_dst = true;
      k.src_k = i;
      add(k);
    }
    Control p = K("dst_ttmp_priv", 7);
    p.special_dst = true;
    p.priv = true;
    p.src_k = 4;
    add(p);
    Control t = K("dst_ttmp_in_trap", 7);
    t.special_dst = true;
    t.in_trap = true;
    t.src_k = 4;
    add(t);
  }
  // 8. DPP16 / DPP8 on the modifier path.
  if (pc.modifier.find("dpp") != std::string::npos)
    for (unsigned i = 0; i < 10; ++i) {
      Control k = K(L("dpp", i), i == 9 ? 3 : 7);
      k.phase = i;
      k.modpath = 1;
      k.src_k = i;
      add(k);
    }
  if (pc.modifier.find("dpp8") != std::string::npos)
    for (unsigned i = 0; i < 6; ++i) {
      Control k = K(L("dpp8", i), i == 5 ? 3 : 7);
      k.phase = i;
      k.modpath = i % 2 ? 3 : 2;
      k.src_k = i;
      add(k);
    }
  // 9. Random cases.
  const unsigned nr = matrix ? 4 : other ? 16 : 12;
  for (unsigned i = 0; i < nr; ++i) {
    Control k = K(L("random", i), 7);
    k.exec = i % 3 == 2 ? 4 : 0;
    k.random = true;
    k.msb = i % 4 == 3 ? -2 : -1;
    add(k);
  }
  for (int m : {0, 1, 2, 3}) {
    Control k = K(L("random", static_cast<unsigned>(m)), m);
    k.exec = 4;
    k.random = true;
    add(k);
  }
  if (pc.encoding == "SOPP" || pc.other_kind != "-")
    for (unsigned i = 0; i < 8; ++i) {
      Control k = K(L("random_trap", i), 7);
      k.random = true;
      k.priv = i % 2 == 1;
      k.in_trap = i % 4 >= 2;
      add(k);
    }
  // 10. The setreg VGPR-MSB hazard latch armed on entry (every instruction clears it).
  {
    Control k = K("hazard", 7);
    k.hazard = true;
    k.random = true;
    add(k);
  }
  // 11. Issue boundary: fetch, VSKIP, PC advance, ALU trap delivery, trap entry, banks, hazard.
  {
    add(K("issue", 7, "issue"));
    Control v = K("issue_vskip", 7, "issue");
    v.mode_reg = kModeBase | 1u << 28;
    add(v);
    Control e = K("issue_excp_en", 7, "issue");
    e.trap_ctrl = kTrapCtrlAlu;
    add(e);
    Control t = K("issue_trap_handler", 7, "issue");
    t.trap_handler = true;
    add(t);
    Control r = K("issue_random", 3, "issue");
    r.random = true;
    add(r);
    Control m = K("issue_msb", 7, "issue");
    m.msb = -2;
    m.random = true;
    add(m);
    Control h = K("issue_hazard", 7, "issue");
    h.hazard = true;
    add(h);
    Control x = K("issue_exec_hi", 7, "issue");
    x.exec = 1;
    x.exec_hi = 2;
    add(x);
  }
  // Modes the routes matrix rejects for this class: two witnesses each.
  if (!pc.rejected_modes.empty()) {
    Controls kept;
    std::map<int, unsigned> seen;
    for (Control &k : out)
      if (!rejected(pc, k.mode) || k.boundary != "callback" || seen[k.mode]++ < 2)
        kept.push_back(std::move(k));
    out = std::move(kept);
  }
  // 12. Budgets (tools/isarec/budgets/cdna5), after the rejected-mode thinning.
  if (has_budget(pc, "valu"))
    add_valu_budget(pc, out);
  if (has_budget(pc, "salu"))
    add_salu_budget(pc, out);
  if (has_budget(pc, "sctrl"))
    add_sctrl_budget(pc, out);
  if (has_budget(pc, "wmma"))
    add_wmma_budget(pc, out);
  if (has_budget(pc, "vopd"))
    add_vopd_budget(out);
  if (has_budget(pc, "px2"))
    add_px2_budget(out);
  if (has_budget(pc, "dpp"))
    add_dpp_budget(pc, out);
  if (has_budget(pc, "gate"))
    add_gate_budget(pc, out);
  // 13. The first 64-bit scalar source at each region-crossing selector (kCross64): rocjitsu
  //     reports UB and reads 0. Last, so the earlier controls keep their record indices.
  if ((valu || salu) && has_scalar64_source(pc))
    for (unsigned i = 0; i < std::size(kCross64); ++i) {
      Control k = K(L("src_special64_cross", i), 7);
      k.src = SrcMode::Special64Cross;
      k.src_k = i;
      k.phase = i;
      add(k);
    }
  return out;
}

} // namespace isarec5
