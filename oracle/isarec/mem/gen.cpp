// SPDX-License-Identifier: MIT
// Memory case schedule and builder (docs/memory_oracle.md, "Inputs").
//
// Register roles (fixed so that cases of a class differ only by values): address v10 (v10:v11
// for 64-bit addresses and MUBUF index+offset pairs), store data / atomic source v20.., second
// DS source v24.., load / return destination v30.. (AccVGPRs a20/a24/a30 with acc=1); SMEM base
// s[4:5], buffer descriptor s[8:11], scalar offset s12, GLOBAL/SCRATCH saddr s[14:15], SMEM data
// s16... The "alias" variant points a destination or source at the address registers.
#include "gen.h"

#include "encode.h"

#include <algorithm>
#include <cstring>
#include <set>

namespace memrec {

namespace {

constexpr unsigned kAddrV = 10, kDataV = 20, kData1V = 24, kDstV = 30;
constexpr unsigned kSbase = 4, kSrsrc = 8, kSoff = 12, kSaddr = 14, kSdata = 16;
constexpr uint32_t kModeBase = 0x3f0; // RNE, denormals kept, DX10_CLAMP, IEEE
constexpr uint32_t kModeVariants[] = {kModeBase, 0x300 /* flush all */, 0x3c0 /* f32 flushed */,
                                      kModeBase | 0xf /* RTZ */};
constexpr unsigned kRwPages[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15};
/// rw pages whose successor is also rw (page-crossing accesses).
constexpr unsigned kRwPairs[] = {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14};

bool starts(const std::string &s, const char *p) { return s.rfind(p, 0) == 0; }
bool has(const std::string &s, const char *p) { return s.find(p) != std::string::npos; }

const PlanOperand *operand(const PlanClass &pc, const char *name) {
  for (const auto &o : pc.operands)
    if (o.name == name)
      return &o;
  return nullptr;
}
unsigned regs_of(const PlanOperand *o) { return o ? (o->size + 31) / 32 : 0; }

/// What the builder needs to know about a class.
struct Info {
  std::string enc;
  unsigned op = 0;
  bool atomic = false;
  std::string aop;
  bool load = false, store = false;
  unsigned esize = 0; ///< bytes per lane and element of the memory operand
  bool lds_load = false, scratch_lds = false;
  bool format = false; ///< MUBUF format op or MTBUF: conversion through a buffer format
  bool fp = false;     ///< FP atomic or format conversion
  bool acc_ok = false;
  bool returns = false; ///< has a register result
  bool ds2 = false;     ///< DS two-address form
  bool st64 = false;
  bool addtid = false, appcons = false, transpose = false, condxchg = false;
  bool smem_buffer = false, smem_scratch = false;
  const PlanOperand *addr = nullptr, *vaddr = nullptr, *data = nullptr, *data1 = nullptr,
                    *vdst = nullptr, *sdata = nullptr, *saddr = nullptr, *m0 = nullptr;
};

Info info_of(const PlanClass &pc) {
  Info in;
  in.enc = pc.encoding;
  in.op = static_cast<unsigned>(pc.opcode);
  in.aop = pc.atomic;
  in.atomic = pc.atomic != "-";
  const std::string &m = pc.mnemonic;
  in.addr = operand(pc, "addr");
  in.vaddr = operand(pc, "vaddr");
  in.data = operand(pc, "data") ? operand(pc, "data") : operand(pc, "data0");
  in.data1 = operand(pc, "data1");
  in.vdst = operand(pc, "vdst");
  in.sdata = operand(pc, "sdata");
  in.saddr = operand(pc, "saddr");
  in.m0 = operand(pc, "m0");
  const PlanOperand *vdata = operand(pc, "vdata");
  if (vdata) { // MUBUF/MTBUF: vdata is the load destination, store source or atomic both
    if (vdata->dir == "out" && !in.atomic)
      in.vdst = vdata;
    else
      in.data = vdata;
  }
  const PlanOperand *mem = operand(pc, "gpumem") ? operand(pc, "gpumem") : operand(pc, "dsmem");
  in.esize = mem ? mem->size / 8 : 0;
  if (in.enc == "SMEM" && in.atomic) // the data operand carries {src, cmp} for CMPSWAP
    in.esize = (in.sdata->size / 8) / (in.aop == "CMPSWAP" ? 2 : 1);
  in.lds_load = starts(m, "GLOBAL_LOAD_LDS") || starts(m, "SCRATCH_LOAD_LDS");
  in.scratch_lds = starts(m, "SCRATCH_LOAD_LDS");
  if (in.lds_load) // the payload goes to LDS: element size from the mnemonic
    in.esize = has(m, "DWORDX4") ? 16 : has(m, "DWORDX3") ? 12 : has(m, "DWORD") ? 4
               : has(m, "SHORT") ? 2 : 1;
  in.format = (in.enc == "MUBUF" && has(m, "FORMAT")) || in.enc == "MTBUF";
  in.fp = pc.fp || in.format ||
          (in.atomic && (starts(in.aop, "F") || starts(in.aop, "PK_ADD")));
  for (const auto &o : pc.operands)
    if (o.type == "OPR_VGPR_OR_ACCVGPR")
      in.acc_ok = true;
  in.returns = in.vdst != nullptr || (in.enc == "SMEM" && in.sdata && in.sdata->dir == "out") ||
               (vdata && in.atomic);
  in.load = pc.is_load == 1 && !in.atomic;
  in.store = pc.is_load == 0 && !in.atomic;
  in.ds2 = in.enc == "DS" && !has(m, "CONDXCHG") && (has(m, "2_") || has(m, "2ST64"));
  in.st64 = has(m, "ST64");
  in.addtid = has(m, "ADDTID");
  in.appcons = m == "DS_APPEND" || m == "DS_CONSUME";
  in.transpose = has(m, "_TR_");
  in.condxchg = has(m, "CONDXCHG");
  in.smem_buffer = starts(m, "S_BUFFER_");
  in.smem_scratch = starts(m, "S_SCRATCH_");
  return in;
}

// FP special values (bit patterns).
constexpr uint32_t kF32[] = {0x00000000, 0x80000000, 0x7f800000, 0xff800000, 0x7fc00000,
                             0x7f800001, 0xffc00001, 0x00000001, 0x807fffff, 0x3f800000,
                             0xbf800000, 0x7f7fffff, 0x00800000, 0x40490fdb};
constexpr uint64_t kF64[] = {0x0000000000000000, 0x8000000000000000, 0x7ff0000000000000,
                             0xfff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001,
                             0x0000000000000001, 0x800fffffffffffff, 0x3ff0000000000000,
                             0xbff0000000000000, 0x7fefffffffffffff, 0x400921fb54442d18};
constexpr uint16_t kF16[] = {0x0000, 0x8000, 0x7c00, 0xfc00, 0x7e00, 0x7c01, 0x0001,
                             0x83ff, 0x3c00, 0xbc00, 0x7bff, 0x0400};
constexpr uint16_t kBF16[] = {0x0000, 0x8000, 0x7f80, 0xff80, 0x7fc0, 0x7f81, 0x0001,
                              0x807f, 0x3f80, 0xbf80, 0x7f7f, 0x0080};

struct Builder {
  const PlanClass &pc;
  Info in;
  Sched s;
  std::string variant;
  unsigned k = 0;
  Case c;
  Rng rng;
  std::string why;
  EncFields enc;
  bool acc = false;
  std::set<std::string> declared;

  Builder(const PlanClass &p, const Sched &sch, uint64_t seed)
      : pc(p), in(info_of(p)), s(sch), rng(splitmix64(seed ^ 0x6d656d6f7279ull)) {
    c.seed = seed;
    const size_t slash = sch.label.find('/');
    variant = sch.label.substr(0, slash);
    if (slash != std::string::npos)
      k = static_cast<unsigned>(std::stoul(sch.label.substr(slash + 1)));
  }

  bool v(const char *name) const { return variant == name; }
  bool fail(const std::string &w) {
    why = w;
    return false;
  }

  // ---- registers and declarations ----
  void decl_v(const std::string &name, const std::string &dir, unsigned base, unsigned n,
              bool agpr) {
    DeclOperand d{name, dir, agpr ? "agpr" : "vgpr", {}, ""};
    for (unsigned i = 0; i < n; ++i)
      d.locs.push_back(vgpr_loc((agpr ? kAgprBase : 0) + base + i));
    c.decl.push_back(std::move(d));
  }
  void decl_s(const std::string &name, const std::string &dir, unsigned base, unsigned n) {
    DeclOperand d{name, dir, "sgpr", {}, ""};
    for (unsigned i = 0; i < n; ++i)
      d.locs.push_back(sgpr_loc(base + i));
    c.decl.push_back(std::move(d));
  }
  void decl_f(const std::string &name, const char *key) {
    c.decl.push_back({name, "in", "frame", {frame_loc(key)}, ""});
  }
  void decl_imm(const std::string &name, uint32_t value) {
    c.decl.push_back({name, "in", "imm", {}, hex32(value)});
  }
  static std::string hex32(uint32_t x) {
    char b[16];
    std::snprintf(b, sizeof b, "0x%08x", x);
    return b;
  }
  uint32_t &vreg(unsigned r, unsigned lane, bool agpr = false) {
    return c.pre.v((agpr ? kAgprBase : 0) + r, lane);
  }

  // ---- memory pre-image ----
  uint8_t mem_byte(uint64_t a) const {
    auto it = c.mem.init.upper_bound(a);
    if (it != c.mem.init.begin()) {
      --it;
      if (a - it->first < it->second.size())
        return it->second[a - it->first];
    }
    return mem_background(c.seed, a);
  }
  uint64_t mem_word(uint64_t a, unsigned bytes) const {
    uint64_t x = 0;
    for (unsigned i = 0; i < bytes; ++i)
      x |= uint64_t{mem_byte(a + i)} << (8 * i);
    return x;
  }
  void set_mem(uint64_t a, uint64_t x, unsigned bytes) {
    std::vector<uint8_t> b(bytes);
    for (unsigned i = 0; i < bytes; ++i)
      b[i] = static_cast<uint8_t>(x >> (8 * i));
    // Merge with an existing override at the same address.
    c.mem.init[a] = b;
  }
  uint8_t lds_byte(uint32_t off) const {
    for (auto it = c.mem.lds_init.rbegin(); it != c.mem.lds_init.rend(); ++it)
      if (off >= it->first && off - it->first < it->second.size())
        return it->second[off - it->first];
    return lds_background(c.seed, off);
  }
  uint64_t lds_word(uint32_t off, unsigned bytes) const {
    uint64_t x = 0;
    for (unsigned i = 0; i < bytes; ++i)
      x |= uint64_t{lds_byte(off + i)} << (8 * i);
    return x;
  }
  void set_lds(uint32_t off, uint64_t x, unsigned bytes) {
    std::vector<uint8_t> b(bytes);
    for (unsigned i = 0; i < bytes; ++i)
      b[i] = static_cast<uint8_t>(x >> (8 * i));
    c.mem.lds_init[off] = b;
  }

  // ---- values ----
  uint64_t exec_mask() {
    if (v("exec_zero"))
      return 0;
    if (v("single"))
      return uint64_t{1} << rng.below(64);
    if (v("exec_partial"))
      return rng.next() | 1;
    if (v("full") || v("dst_unowned") || in.transpose)
      return ~uint64_t{0};
    return rng.next() | rng.next() | (uint64_t{1} << rng.below(64));
  }
  uint64_t fp_special(unsigned bytes, bool bf16) {
    if (bytes == 8)
      return rng.chance(70) ? kF64[rng.below(std::size(kF64))] : rng.next();
    if (in.aop == "PK_ADD_F16" || in.aop == "PK_ADD_BF16" || bf16) {
      auto half = [&]() -> uint32_t {
        if (!rng.chance(70))
          return rng.u32() & 0xffff;
        return in.aop == "PK_ADD_BF16" ? kBF16[rng.below(std::size(kBF16))]
                                       : kF16[rng.below(std::size(kF16))];
      };
      return half() | half() << 16;
    }
    return rng.chance(70) ? kF32[rng.below(std::size(kF32))] : rng.u32();
  }
  /// An atomic source operand near the memory value @p old.
  uint64_t int_source(uint64_t old, unsigned bytes) {
    const uint64_t mask = bytes == 8 ? ~uint64_t{0} : 0xffffffffull;
    switch (rng.below(7)) {
    case 0:
      return old & mask;
    case 1:
      return (old + 1) & mask;
    case 2:
      return (old - 1) & mask;
    case 3:
      return 0;
    case 4:
      return mask;
    case 5:
      return (mask >> 1) + 1; // sign bit
    default:
      return rng.next() & mask;
    }
  }

  // ---- addresses ----
  uint64_t global_addr(unsigned bytes, unsigned align) {
    const unsigned page = kRwPages[rng.below(std::size(kRwPages))];
    const uint32_t span = static_cast<uint32_t>(kPage) - std::max(bytes, 1u) + 1;
    uint64_t off = rng.below(span);
    off &= ~uint64_t{std::max(align, 1u) - 1};
    return kGlobalBase + page * kPage + off;
  }
  uint64_t crossing_addr(unsigned bytes) {
    const unsigned page = kRwPairs[rng.below(std::size(kRwPairs))];
    const unsigned back = 1 + rng.below(std::max(bytes, 2u) - 1);
    return kGlobalBase + (page + 1) * kPage - back;
  }
  uint64_t hole_addr(unsigned bytes) {
    return kGlobalBase + kHolePage * kPage + (rng.below(kPage - bytes) & ~3u);
  }
  uint64_t ro_addr(unsigned bytes, unsigned align) {
    uint64_t off = rng.below(static_cast<uint32_t>(kPage) - bytes + 1);
    off &= ~uint64_t{std::max(align, 1u) - 1};
    return kGlobalBase + kReadOnlyPage * kPage + off;
  }

  /// One address per lane for global-memory variants (nullopt: the variant does not apply).
  bool lane_addresses(uint64_t exec, unsigned bytes, unsigned align, std::vector<uint64_t> &out) {
    out.assign(kLanes, 0);
    const bool writes = !in.load;
    if (v("page_cross") && (in.atomic || bytes < 2))
      return fail("page crossing needs a non-atomic multi-byte access");
    if (v("misaligned") && bytes < 2)
      return fail("misalignment needs a multi-byte access");
    const uint64_t shared = global_addr(bytes, align);
    // contig: lane l at base + l * bytes (sub-dword neighbours share dwords).
    const uint64_t contig = v("contig") ? global_addr(kLanes * bytes, 8) : 0;
    for (unsigned l = 0; l < kLanes; ++l) {
      uint64_t a;
      if (v("same_addr"))
        a = shared;
      else if (v("contig"))
        a = contig + uint64_t{l} * bytes;
      else if (v("pairs") && (l & 1))
        a = out[l - 1];
      else if (v("page_cross"))
        a = rng.chance(75) ? crossing_addr(bytes) : global_addr(bytes, align);
      else if (v("misaligned"))
        a = global_addr(bytes + 8, 8) + 1 + rng.below(std::min(bytes, 8u) - 1);
      else if (v("fault_hole"))
        a = rng.chance(40) ? hole_addr(bytes) : global_addr(bytes, align);
      else if (v("fault_ro"))
        a = rng.chance(writes ? 40 : 100) ? ro_addr(bytes, align) : global_addr(bytes, align);
      else if (v("fault_unmapped"))
        a = rng.chance(40) ? kGlobalBase + kGlobalPages * kPage + (rng.below(1u << 20) & ~7u)
                           : global_addr(bytes, align);
      else
        a = global_addr(bytes, align);
      out[l] = a;
    }
    (void)exec;
    return true;
  }

  /// Scripted backing responses of the retry / inject variants.
  void script() {
    if (v("retry")) {
      c.mem.script[0] = "unavailable";
      c.max_steps = 4;
    } else if (v("retry2")) {
      c.mem.script[0] = "unavailable";
      c.mem.script[1] = "unavailable";
      c.max_steps = 4;
    } else if (v("inject_fault")) {
      c.mem.script[k % 2] = "faulted";
    }
  }

  // ---- data registers ----
  /// Fill the data operand registers (and atomic memory targets) for lane addresses @p addrs:
  /// CU LDS byte offsets for the lanes in @p lds_lanes, global byte addresses otherwise.
  void fill_data(uint64_t exec, const std::vector<uint64_t> &addrs, uint64_t lds_lanes,
                 unsigned dregs, unsigned d1regs) {
    const unsigned bytes = in.esize;
    const bool fpv = in.fp && in.atomic;
    for (unsigned l = 0; l < kLanes; ++l) {
      const bool active = exec >> l & 1;
      const bool lds = lds_lanes >> l & 1;
      const uint64_t a = addrs.empty() ? 0 : addrs[l];
      // FP atomics: special values in memory too.
      if (active && fpv && (bytes == 4 || bytes == 8) && rng.chance(60)) {
        const uint64_t mv = fp_special(bytes, false);
        if (lds) {
          if (a + bytes <= kLdsBytes)
            set_lds(static_cast<uint32_t>(a), mv, bytes);
        } else if (a >= kGlobalBase && a < kGlobalBase + kGlobalPages * kPage) {
          set_mem(a, mv, bytes);
        }
      }
      uint64_t old = 0;
      if (active && in.atomic && (bytes == 4 || bytes == 8)) {
        if (lds)
          old = a + bytes <= kLdsBytes ? lds_word(static_cast<uint32_t>(a), bytes) : 0;
        else
          old = mem_word(a, bytes);
      }
      auto word = [&](unsigned i) -> uint32_t {
        if (fpv) {
          const uint64_t x = fp_special(bytes == 8 ? 8 : 4, false);
          return bytes == 8 ? static_cast<uint32_t>(x >> (32 * (i & 1))) : static_cast<uint32_t>(x);
        }
        return rng.u32();
      };
      for (unsigned i = 0; i < dregs; ++i)
        vreg(kDataV + i, l, acc) = word(i);
      for (unsigned i = 0; i < d1regs; ++i)
        vreg(kData1V + i, l, acc) = word(i);
      if (in.atomic && !fpv && (bytes == 4 || bytes == 8) && dregs) {
        // Integer sources near the memory value; CMPSWAP compares equal on some lanes.
        const uint64_t src = int_source(old, bytes);
        vreg(kDataV, l, acc) = static_cast<uint32_t>(src);
        if (bytes == 8 && dregs > 1)
          vreg(kDataV + 1, l, acc) = static_cast<uint32_t>(src >> 32);
        const bool cmp = in.aop == "CMPSWAP" || in.aop == "MSKOR" || in.aop == "FCMPSWAP";
        if (cmp && rng.chance(50)) {
          const unsigned w = bytes / 4;
          // FLAT/MUBUF/SMEM: {src, cmp} in one tuple; DS: data0 = cmp, data1 = src.
          if (in.enc == "DS") {
            vreg(kDataV, l, acc) = static_cast<uint32_t>(old);
            if (w == 2)
              vreg(kDataV + 1, l, acc) = static_cast<uint32_t>(old >> 32);
          } else if (dregs >= 2 * w) {
            vreg(kDataV + w, l, acc) = static_cast<uint32_t>(old);
            if (w == 2)
              vreg(kDataV + w + 1, l, acc) = static_cast<uint32_t>(old >> 32);
          }
        }
      }
      if (in.atomic && fpv && in.aop == "FCMPSWAP" && rng.chance(40) && in.enc == "DS") {
        vreg(kDataV, l, acc) = static_cast<uint32_t>(old);
        if (bytes == 8)
          vreg(kDataV + 1, l, acc) = static_cast<uint32_t>(old >> 32);
      }
    }
  }

  void frame_defaults() {
    FullState &st = c.pre;
    fill_background(st, c.seed);
    st.f.pc = kCodePc;
    st.f.vcc = rng.next();
    st.f.m0 = rng.u32();
    st.f.status = rng.u32() & 1u;
    st.f.mode = kModeBase;
    st.f.trapsts = 0;
    st.f.flat_scratch = kScratchBase;
    st.f.vgpr_write_mask = ~uint64_t{0};
    st.w = WaveMisc{};
    c.mode = s.mode;
    c.control = s.label;
    if (in.fp && (v("fp") || v("mode_reg")))
      st.f.mode = kModeVariants[k % std::size(kModeVariants)];
  }

  bool finish() {
    auto w = encode_mem(in.enc, in.op, enc);
    if (!w)
      return fail("no encoder for " + in.enc);
    c.words = *w;
    return true;
  }

  // ---- families ----
  bool build_ds();
  bool build_flat();
  bool build_buffer();
  bool build_smem();

  std::optional<Case> build() {
    frame_defaults();
    bool ok = false;
    if (in.enc == "DS")
      ok = build_ds();
    else if (in.enc == "FLAT")
      ok = build_flat();
    else if (in.enc == "MUBUF" || in.enc == "MTBUF")
      ok = build_buffer();
    else if (in.enc == "SMEM")
      ok = build_smem();
    else
      ok = fail("encoding " + in.enc);
    if (!ok)
      return std::nullopt;
    if (!finish())
      return std::nullopt;
    return c;
  }
};

// ---------------------------------------------------------------- DS

bool Builder::build_ds() {
  FullState &st = c.pre;
  acc = v("acc");
  if (acc && !in.acc_ok)
    return fail("no AccVGPR operand");
  const uint64_t exec = exec_mask();
  st.f.exec = exec;
  // The LDS window.
  if (v("window")) {
    c.mem.lds_base = 0x4000;
    c.mem.lds_size = 0x2000;
  } else if (v("oob")) {
    c.mem.lds_base = 0x8000;
    c.mem.lds_size = 0x1000;
  }
  const uint32_t win = c.mem.lds_size;
  const unsigned bytes = std::max(in.esize, 1u);
  const unsigned eb = in.ds2 ? (has(pc.mnemonic, "B64") ? 8 : 4) : bytes;
  const unsigned scale = in.ds2 ? eb * (in.st64 ? 64 : 1) : 1;
  // Offsets: one 16-bit offset, or two 8-bit element offsets for the two-address forms.
  uint32_t off0 = 0, off1 = 0;
  if (in.ds2) {
    off0 = rng.below(256);
    off1 = rng.below(256);
    if (v("same_addr") || v("ds2_same"))
      off1 = off0;
  } else {
    const uint32_t r = rng.below(4);
    const uint32_t o = r == 0 ? 0 : r == 1 ? rng.below(64) * bytes : rng.below(1024) & ~(bytes - 1);
    off0 = o & 0xff;
    off1 = o >> 8;
  }
  if (v("misaligned") && bytes >= 2 && !in.ds2)
    off0 |= 1 + rng.below(std::min(bytes, 4u) - 1);
  const uint32_t inst_off = in.ds2 ? 0 : (off1 << 8 | off0);
  const uint32_t reach = in.ds2 ? std::max(off0, off1) * scale + eb : inst_off + bytes;
  const uint32_t span = in.transpose ? bytes * 2 : bytes; // keep transposes aligned
  // Per-lane window offsets (the address VGPR).
  std::vector<uint64_t> addrs(kLanes, 0); // window offsets incl. the instruction offset
  const uint32_t limit = v("oob") ? win + 0x200 : win;
  const uint32_t room = limit > reach + 16 ? limit - reach - 16 : 1;
  const uint32_t shared = rng.below(room) & ~(eb - 1);
  const uint32_t step = std::max(span, eb);
  const uint32_t contig =
      v("contig") ? rng.below(room > kLanes * step ? room - kLanes * step : 1) & ~(eb - 1) : 0;
  for (unsigned l = 0; l < kLanes; ++l) {
    uint32_t a;
    if (v("same_addr"))
      a = shared;
    else if (v("contig"))
      a = contig + l * step;
    else if (v("pairs") && (l & 1))
      a = static_cast<uint32_t>(addrs[l - 1]) - inst_off;
    else if (v("wrap"))
      a = 0xffffffffu - rng.below(64) * 4;
    else if (v("misaligned"))
      a = (rng.below(room) & ~3u) + (in.ds2 ? 1 + rng.below(3) : 0);
    else
      a = rng.below(room) & ~(std::max(span, eb) - 1);
    if (v("oob") && rng.chance(30))
      a = win - (rng.below(16) & ~(eb - 1)); // straddles or passes the window end
    vreg(kAddrV, l) = a;
    addrs[l] = static_cast<uint64_t>(a) + inst_off;
  }
  // Absolute LDS byte offsets for the memory overrides (in-window lanes only).
  std::vector<uint64_t> lds_addrs(kLanes, 0);
  for (unsigned l = 0; l < kLanes; ++l)
    lds_addrs[l] = (c.mem.lds_base + addrs[l]) & 0xffffffffull;
  if (in.addtid || in.appcons) {
    // Address from M0 (and the lane id for ADDTID).
    st.f.m0 = (rng.below(win / 2) & ~3u);
    if (v("oob"))
      st.f.m0 = win - 8;
    decl_f("m0", "m0");
  }
  const unsigned dregs = regs_of(in.data);
  const unsigned d1regs = regs_of(in.data1);
  fill_data(exec, lds_addrs, ~uint64_t{0}, dregs, d1regs);
  if (in.addr)
    decl_v("addr", "in", kAddrV, 1, false);
  const bool alias_data = v("alias") && !in.vdst && in.data;
  if (in.data)
    decl_v("data0", "in", alias_data ? kAddrV : kDataV, dregs, acc && !alias_data);
  if (in.data1)
    decl_v("data1", "in", kData1V, d1regs, acc);
  unsigned dst = kDstV;
  if (in.vdst) {
    if (v("alias"))
      dst = kAddrV;
    decl_v("vdst", "out", dst, regs_of(in.vdst), acc && dst != kAddrV);
  } else if (alias_data) {
    // Store data from the address register.
    enc["data0"] = kAddrV;
  }
  if (v("alias") && !in.vdst && !in.data)
    return fail("nothing to alias");
  enc["addr"] = kAddrV;
  if (!enc.count("data0"))
    enc["data0"] = kDataV;
  enc["data1"] = kData1V;
  enc["vdst"] = dst;
  enc["acc"] = acc ? 1 : 0;
  enc["offset0"] = off0;
  enc["offset1"] = off1;
  enc["gds"] = v("gds") ? 1 : 0;
  if (v("alias") && dst == kAddrV && acc)
    return fail("alias with acc");
  return true;
}

// ---------------------------------------------------------------- FLAT / GLOBAL / SCRATCH

bool Builder::build_flat() {
  FullState &st = c.pre;
  acc = v("acc");
  if (acc && !in.acc_ok)
    return fail("no AccVGPR operand");
  const unsigned bytes = std::max(in.esize, 1u);
  const unsigned align = in.atomic ? bytes : (rng.chance(50) ? std::min(bytes, 4u) : 1);
  if (v("dst_unowned")) {
    if (!in.vdst)
      return fail("no destination");
    c.cfg = {102, 32, 0};
  }
  uint64_t exec = exec_mask();
  st.f.exec = exec;
  // Segment: 0 flat, 1 scratch, 2 global.
  unsigned seg = 0;
  bool use_saddr = false, sve = true;
  if (in.lds_load) {
    seg = in.scratch_lds ? 1 : 2;
    use_saddr = v("saddr") || (in.scratch_lds && v("scratch_saddr"));
  } else if (starts(variant, "global")) {
    seg = 2;
    use_saddr = v("global_saddr");
  } else if (starts(variant, "scratch")) {
    seg = 1;
    use_saddr = v("scratch_saddr") || v("scratch_both");
    sve = !v("scratch_saddr");
  }
  if (in.scratch_lds) {
    use_saddr = v("scratch_saddr") || v("scratch_both");
    sve = !v("scratch_saddr");
  }
  // Instruction offset: 12-bit unsigned (FLAT) or 13-bit signed (GLOBAL/SCRATCH).
  int32_t ioff = 0;
  if (rng.chance(60))
    ioff = static_cast<int32_t>(rng.below(seg == 0 ? 4096 : 4096) & ~(align - 1));
  if (seg != 0 && v("global_neg"))
    ioff = -static_cast<int32_t>(1 + rng.below(4095)) & ~static_cast<int32_t>(align - 1);
  enc["offset"] = static_cast<uint32_t>(ioff) & (seg == 0 ? 0xfffu : 0x1fffu);
  enc["seg"] = seg;
  std::vector<uint64_t> addrs;
  std::vector<uint64_t> lds_targets; // atomic memory override targets (global) / LDS offsets
  uint64_t lds_lanes = 0; // FLAT lanes in the shared aperture
  if (seg == 1) {
    // Private offsets: vaddr (with SVE) + saddr + offset, each non-negative (the VGPR part is an
    // unsigned 32-bit value) and the sum below scratch_lane_size; scratch_oob puts some lanes at
    // or just past it.
    const uint32_t lane_size = c.mem.scratch_lane_size;
    ioff = rng.chance(60) ? static_cast<int32_t>(rng.below(lane_size / 4) & ~(align - 1)) : 0;
    enc["offset"] = static_cast<uint32_t>(ioff) & 0x1fffu;
    uint32_t sbase = 0;
    if (use_saddr) {
      sbase = rng.below(lane_size / 4) & ~(align - 1);
      st.sgpr[kSaddr] = sbase;
      decl_s("saddr", "in", kSaddr, 1);
      enc["saddr"] = kSaddr;
    } else {
      enc["saddr"] = 0x7f;
    }
    enc["lds"] = sve ? 1 : 0; // SVE: the vaddr is used
    const uint32_t span = lane_size / 2 - bytes;
    const uint32_t shared = rng.below(span) & ~(align - 1);
    for (unsigned l = 0; l < kLanes; ++l) {
      uint32_t vaddr = v("same_addr") ? shared : rng.below(span) & ~(align - 1);
      if (v("misaligned"))
        vaddr |= 1;
      if (v("scratch_oob") && rng.chance(50))
        vaddr = lane_size - sbase - static_cast<uint32_t>(ioff) - rng.below(bytes) + rng.below(64);
      vreg(kAddrV, l) = sve ? vaddr : 0;
    }
    if (sve)
      decl_v("addr", "in", kAddrV, 1, false);
    decl_f("flat_scratch", "flat_scratch");
  } else if (seg == 2) {
    if (!lane_addresses(exec, bytes, align, addrs))
      return false;
    if (use_saddr) {
      // saddr = a common base; vaddr = 32-bit unsigned offset.
      const uint64_t base = kGlobalBase + (rng.chance(50) ? 0 : 0x100);
      st.sgpr[kSaddr] = static_cast<uint32_t>(base);
      st.sgpr[kSaddr + 1] = static_cast<uint32_t>(base >> 32);
      for (unsigned l = 0; l < kLanes; ++l)
        vreg(kAddrV, l) = static_cast<uint32_t>(addrs[l] - base - ioff);
      decl_v("addr", "in", kAddrV, 1, false);
      decl_s("saddr", "in", kSaddr, 2);
      enc["saddr"] = kSaddr;
    } else {
      for (unsigned l = 0; l < kLanes; ++l) {
        const uint64_t va = addrs[l] - ioff;
        vreg(kAddrV, l) = static_cast<uint32_t>(va);
        vreg(kAddrV + 1, l) = static_cast<uint32_t>(va >> 32);
      }
      decl_v("addr", "in", kAddrV, 2, false);
      enc["saddr"] = 0x7f;
    }
    lds_targets = addrs;
  } else {
    // FLAT: global, shared aperture (LDS) or private aperture (scratch) per lane.
    if (!lane_addresses(exec, bytes, align, addrs))
      return false;
    lds_targets = addrs;
    for (unsigned l = 0; l < kLanes; ++l) {
      unsigned space = 0; // 0 global 1 shared 2 private
      if (v("flat_lds"))
        space = 1;
      else if (v("flat_private"))
        space = 2;
      else if (v("flat_mixed"))
        space = rng.below(3);
      uint64_t a = addrs[l];
      if (space == 1) {
        const uint32_t o = rng.below(kLdsBytes - bytes - 8) & ~(align - 1);
        a = kSharedApertureBase + o;
        lds_targets[l] = c.mem.lds_base + o;
        lds_lanes |= uint64_t{1} << l;
      } else if (space == 2) {
        const uint32_t o = rng.below(c.mem.scratch_lane_size - bytes - 8) & ~(align - 1);
        a = kPrivateApertureBase + o;
        lds_targets[l] = ~uint64_t{0};
      }
      if (v("flat_null"))
        a = rng.chance(50) ? 0 : a;
      const uint64_t va = a - static_cast<uint64_t>(ioff);
      vreg(kAddrV, l) = static_cast<uint32_t>(va);
      vreg(kAddrV + 1, l) = static_cast<uint32_t>(va >> 32);
    }
    decl_v("addr", "in", kAddrV, 2, false);
    decl_f("flat_scratch", "flat_scratch");
    enc["saddr"] = 0x7f;
  }
  if (in.lds_load && v("window")) {
    c.mem.lds_base = 0x4000;
    c.mem.lds_size = 0x2000;
  }
  if (in.lds_load || in.m0) {
    // LDS destination base in M0 (LDS loads); FLAT reads M0 for the shared aperture bound.
    st.f.m0 = in.lds_load ? (v("lds_oob") ? c.mem.lds_size - 64 : rng.below(c.mem.lds_size / 2) & ~3u)
                          : st.f.m0;
    decl_f("m0", "m0");
  }
  script();
  const unsigned dregs = regs_of(in.data);
  std::vector<uint64_t> targets = lds_targets;
  for (auto &t : targets)
    if (t == ~uint64_t{0})
      t = 0;
  fill_data(exec, targets, lds_lanes, dregs, 0);
  const bool alias_data = v("alias") && in.data && !(in.vdst && !in.lds_load);
  if (in.data)
    decl_v("data", "in", alias_data ? kAddrV : kDataV, dregs, acc && !alias_data);
  unsigned dst = kDstV;
  if (in.vdst && !in.lds_load) {
    if (v("alias"))
      dst = kAddrV;
    if (v("dst_unowned"))
      dst = 32 - regs_of(in.vdst) / 2;
    decl_v("vdst", "out", dst, regs_of(in.vdst), acc && dst != kAddrV);
  } else if (alias_data) {
    enc["data"] = kAddrV;
  }
  if (v("alias") && !in.data && (!in.vdst || in.lds_load))
    return fail("nothing to alias");
  if (v("alias") && acc)
    return fail("alias with acc");
  enc["addr"] = kAddrV;
  if (!enc.count("data"))
    enc["data"] = kDataV;
  enc["vdst"] = in.lds_load ? 0 : dst;
  enc["acc"] = acc ? 1 : 0;
  if (in.atomic)
    enc["sc0"] = v("noret") ? 0 : 1; // GLC: return the pre-op value
  else if (v("cache_bits"))
    enc["sc0"] = rng.below(2);
  if (v("cache_bits")) {
    enc["sc1"] = rng.below(2);
    enc["nt"] = rng.below(2);
  }
  if (in.lds_load && seg == 2 && !use_saddr)
    enc["saddr"] = 0x7f;
  if (in.lds_load)
    enc["lds"] = in.scratch_lds ? (sve ? 1 : 0) : 0;
  return true;
}

// ---------------------------------------------------------------- MUBUF / MTBUF

bool Builder::build_buffer() {
  FullState &st = c.pre;
  acc = v("acc");
  if (acc && !in.acc_ok)
    return fail("no AccVGPR operand");
  if (v("lds") && !(in.enc == "MUBUF" && in.load && !in.format))
    return fail("LDS-destination buffer loads are MUBUF loads");
  if (v("dst_unowned")) {
    if (!in.vdst)
      return fail("no destination");
    c.cfg = {102, 32, 0};
  }
  const uint64_t exec = exec_mask();
  st.f.exec = exec;
  const unsigned bytes = std::max(in.esize, 1u);
  // Offsets keep this alignment (atomics: their width, so only `misaligned` is misaligned).
  const unsigned elem = in.atomic ? bytes : in.format ? 4 : std::min(bytes, 4u);
  // Descriptor.
  // Buffer format (DATA_FORMAT, NUM_FORMAT): a valid pair (buffer_format.cpp decode) for every
  // variant but fmt/k, which draws any pair, including the rejected ones.
  uint32_t dfmt = 4 /* 32 */, nfmt = 4 /* uint */;
  if (in.format) {
    static constexpr uint32_t kN[] = {0, 1, 2, 3, 4, 5, 7};
    auto valid = [](uint32_t d, uint32_t n) {
      return d >= 1 && d <= 14 && n <= 7 && n != 6 &&
             !(n == 7 && (d == 1 || d == 3 || d == 8 || d == 9 || d == 10));
    };
    if (v("fmt")) {
      dfmt = rng.below(16);
      nfmt = rng.below(8);
    } else if (v("fmt_float")) {
      static constexpr uint32_t kFd[] = {2, 4, 5, 6, 7, 11, 12, 13, 14};
      dfmt = kFd[rng.below(std::size(kFd))];
      nfmt = 7;
    } else {
      do {
        dfmt = 1 + rng.below(14);
        nfmt = kN[rng.below(std::size(kN))];
      } while (!valid(dfmt, nfmt));
    }
  }
  const bool idxen = v("idxen") || v("both") || v("swizzle") || v("oob_index");
  const bool offen = v("both") || !(v("raw") || v("idxen") || v("swizzle") || v("oob_index") ||
                                     v("soffset_inline") || v("dfmt0"));
  uint32_t stride = idxen ? std::max(16u, bytes) * (1 + rng.below(2)) : 0;
  uint64_t base = kGlobalBase + (rng.below(0x400) & ~7u);
  if (v("page_cross") || v("fault_hole") || v("fault_ro")) {
    const unsigned page = v("fault_hole") ? kHolePage - 1 : v("fault_ro") ? kReadOnlyPage - 1 : 3;
    base = kGlobalBase + page * kPage + kPage - 0x200;
  } else if (v("fault_unmapped")) {
    base = kGlobalBase + kGlobalPages * kPage - 0x100; // lanes run past the mapped pages
  }
  uint32_t num_records = v("oob") || v("oob_index") ? 0x40 + rng.below(0x100) : 0x00100000;
  const bool swizzle = v("swizzle");
  const bool add_tid = v("swizzle") || v("add_tid");
  // Swizzled and add-tid cases stay in the mapped pages: index stride 8 or 16, small indices
  // and offsets, and (add_tid/0, swizzle) DATA_FORMAT 0 for raw ops, which ADD_TID permits and
  // which keeps STRIDE from being extended by DATA_FORMAT << 14. add_tid/1 keeps the format.
  const bool compact = swizzle || add_tid;
  const uint32_t index_stride = compact ? rng.below(2) : rng.below(4);
  const uint32_t srd_dfmt =
      in.format ? dfmt : (v("dfmt0") || swizzle || (v("add_tid") && k == 0)) ? 0 : dfmt;
  if (compact)
    stride = 4 * (1 + rng.below(4));
  uint32_t srd[4];
  srd[0] = static_cast<uint32_t>(base);
  srd[1] = static_cast<uint32_t>(base >> 32) & 0xffff;
  srd[1] |= (stride & 0x3fff) << 16;
  srd[1] |= swizzle ? 1u << 31 : 0;
  srd[2] = num_records;
  // DST_SEL: identity XYZW, except that a MUBUF format store selects exactly the format's
  // channels (rocjitsu's gfx9 store selector allowlist rejects XYZW for 2 and 3 channels) and
  // fmt/k draws any selectors.
  uint32_t sel = 4u | (5u << 3) | (6u << 6) | (7u << 9);
  if (in.enc == "MUBUF" && in.format && in.store) {
    static constexpr unsigned kChannels[16] = {0, 1, 1, 2, 1, 2, 3, 3, 4, 4, 4, 2, 4, 3, 4, 0};
    sel = 0;
    for (unsigned ch = 0; ch < kChannels[dfmt & 15]; ++ch)
      sel |= (4u + ch) << (3 * ch);
  }
  if (in.enc == "MUBUF" && in.format && v("fmt"))
    sel = rng.chance(50) ? sel : rng.below(1u << 12);
  srd[3] = sel | (nfmt << 12) | (srd_dfmt << 15) | (index_stride << 21) | (add_tid ? 1u << 23 : 0);
  for (unsigned i = 0; i < 4; ++i)
    st.sgpr[kSrsrc + i] = srd[i];
  decl_s("srsrc", "in", kSrsrc, 4);
  // SOFFSET: an SGPR or an inline constant.
  uint32_t soff = 0;
  if (v("soffset_inline")) {
    const uint32_t kk = rng.below(17) & ~(elem - 1);
    enc["soffset"] = 128 + kk; // inline integer kk
    soff = kk;
    decl_imm("soffset", kk);
  } else {
    soff = rng.chance(50) ? 0 : (rng.below(64) & ~(elem - 1));
    st.sgpr[kSoff] = soff;
    enc["soffset"] = kSoff;
    decl_s("soffset", "in", kSoff, 1);
  }
  const uint32_t ioff = rng.chance(50) ? 0 : rng.below(0x100) & ~(elem - 1);
  enc["offset"] = ioff;
  // Per-lane index and offset.
  const uint32_t lane_span = v("oob") ? num_records + 0x40 : compact ? 0x40 : 0x180;
  std::vector<uint64_t> addrs(kLanes, 0);
  const uint32_t shared_off = rng.below(lane_span) & ~(elem - 1);
  for (unsigned l = 0; l < kLanes; ++l) {
    uint32_t idx = 0, vo = 0;
    if (idxen)
      idx = v("oob_index") ? rng.below(num_records + 8) : rng.below(compact ? 8 : 32);
    if (offen) {
      vo = v("same_addr") ? shared_off
           : v("contig")  ? (shared_off & 0xf0) + l * bytes
                          : (rng.below(lane_span) & ~(elem - 1));
      if (v("pairs") && (l & 1))
        vo = vreg(kAddrV + (idxen ? 1 : 0), l - 1);
      if (v("misaligned"))
        vo |= 1 + rng.below(3);
      if (v("page_cross") || v("fault_hole") || v("fault_ro"))
        vo = 0x200 - 8 + rng.below(16) - ioff - soff;
    }
    if (idxen && offen) {
      vreg(kAddrV, l) = idx;
      vreg(kAddrV + 1, l) = vo;
    } else if (idxen) {
      vreg(kAddrV, l) = idx;
    } else if (offen) {
      vreg(kAddrV, l) = vo;
    }
    addrs[l] = base + soff + ioff + vo + uint64_t{idx} * stride;
  }
  if (idxen || offen)
    decl_v("vaddr", "in", kAddrV, (idxen && offen) ? 2 : 1, false);
  enc["idxen"] = idxen;
  enc["offen"] = offen;
  enc["vaddr"] = kAddrV;
  enc["srsrc"] = kSrsrc / 4;
  if (in.enc == "MTBUF") {
    enc["dfmt"] = dfmt;
    enc["nfmt"] = nfmt;
  }
  if (v("lds")) {
    enc["lds"] = 1;
    st.f.m0 = rng.below(c.mem.lds_size / 2) & ~3u;
    decl_f("m0", "m0");
  }
  script();
  const unsigned dregs = regs_of(in.data);
  fill_data(exec, addrs, 0, dregs, 0);
  if (in.format && in.store && v("fmt_float"))
    for (unsigned l = 0; l < kLanes; ++l)
      for (unsigned i = 0; i < dregs; ++i)
        vreg(kDataV + i, l, acc) = static_cast<uint32_t>(fp_special(4, false));
  unsigned vd = kDataV;
  if (in.vdst) {
    // dst_unowned: the destination ends past the 32 allocated VGPRs.
    vd = v("alias") ? kAddrV : v("dst_unowned") ? 32 - regs_of(in.vdst) / 2 : kDstV;
    decl_v("vdata", "out", vd, regs_of(in.vdst), acc && vd != kAddrV);
  } else if (in.data) {
    vd = v("alias") ? kAddrV : kDataV;
    decl_v("vdata", in.atomic ? "inout" : "in", vd, dregs, acc && vd != kAddrV);
  }
  if (v("alias") && acc)
    return fail("alias with acc");
  if (v("alias") && !idxen && !offen)
    return fail("no address register");
  enc["vdata"] = vd;
  enc["acc"] = acc ? 1 : 0;
  if (in.atomic)
    enc["sc0"] = v("noret") ? 0 : 1;
  else if (v("cache_bits"))
    enc["sc0"] = rng.below(2);
  if (v("cache_bits")) {
    enc["sc1"] = rng.below(2);
    enc["nt"] = rng.below(2);
  }
  return true;
}

// ---------------------------------------------------------------- SMEM

bool Builder::build_smem() {
  FullState &st = c.pre;
  st.f.exec = rng.chance(80) ? ~uint64_t{0} : rng.next();
  const unsigned dregs = regs_of(in.sdata);
  const unsigned bytes = in.smem_buffer || in.atomic ? in.esize : dregs * 4;
  const unsigned salign = in.atomic ? in.esize : 4; // atomics: their width
  uint64_t addr;
  if (in.smem_scratch)
    addr = kScratchBase + (rng.below(kScratchPages * kPage - bytes - 0x400) & ~3u);
  else if (v("page_cross"))
    addr = kGlobalBase + (kRwPairs[rng.below(std::size(kRwPairs))] + 1) * kPage -
           4 * (1 + rng.below(std::max(dregs, 2u) - 1));
  else if (v("fault_hole"))
    addr = hole_addr(bytes);
  else if (v("fault_ro") && !in.load)
    addr = ro_addr(bytes, salign);
  else
    addr = global_addr(bytes + 0x40, salign);
  // Offsets: immediate (21-bit signed), SGPR (soffset_en, or the offset field), or both.
  int32_t imm = 0;
  uint32_t soff = 0;
  const bool use_imm = !v("sgpr_offset") && !v("soffset");
  const bool use_soff = v("soffset") || v("both") || v("sgpr_offset");
  const int32_t amask = ~static_cast<int32_t>(salign - 1);
  if (use_imm)
    imm = rng.chance(30) ? 0 : static_cast<int32_t>(rng.below(0x40)) & amask;
  if (v("neg"))
    imm = -static_cast<int32_t>(salign + (rng.below(0x40) & ~3u)) & amask;
  if (use_soff)
    soff = rng.below(0x20) & static_cast<uint32_t>(amask);
  if (in.smem_scratch && use_soff)
    soff = rng.below(4); // scaled by 64
  const uint64_t reg_part = in.smem_scratch ? uint64_t{soff} * 64 : soff;
  uint64_t base = addr - static_cast<int64_t>(imm) - reg_part;
  if (v("misaligned")) // SMEM drops the low two bits; a 64-bit atomic stays 4-misaligned
    base += in.atomic && in.esize == 8 ? 4 : 1 + rng.below(3);
  if (in.smem_buffer) {
    // V# in s[8:11]: base, stride 0, num_records.
    uint32_t nrec = v("oob") ? static_cast<uint32_t>(imm + reg_part) + rng.below(2 * bytes)
                             : 0x10000;
    st.sgpr[kSrsrc] = static_cast<uint32_t>(base);
    st.sgpr[kSrsrc + 1] = static_cast<uint32_t>(base >> 32) & 0xffff;
    st.sgpr[kSrsrc + 2] = nrec;
    st.sgpr[kSrsrc + 3] = (4u << 12) | (4u << 15);
    decl_s("sbase", "in", kSrsrc, 4);
    enc["sbase"] = kSrsrc / 2;
  } else {
    st.sgpr[kSbase] = static_cast<uint32_t>(base);
    st.sgpr[kSbase + 1] = static_cast<uint32_t>(base >> 32);
    decl_s("sbase", "in", kSbase, 2);
    enc["sbase"] = kSbase / 2;
  }
  if (use_soff) {
    st.sgpr[kSoff] = soff;
    decl_s("soffset", "in", kSoff, 1);
  }
  if (v("sgpr_offset")) {
    enc["imm"] = 0;
    enc["offset"] = kSoff;
  } else {
    enc["imm"] = 1;
    enc["offset"] = static_cast<uint32_t>(imm) & 0x1fffff;
    if (use_soff) {
      enc["soffset_en"] = 1;
      enc["soffset"] = kSoff;
    }
  }
  if (in.smem_scratch)
    decl_f("flat_scratch", "flat_scratch");
  script();
  // Data: store sources / atomic operands.
  unsigned sd = kSdata;
  if (v("alias"))
    sd = in.smem_buffer ? kSrsrc : kSbase;
  // alias: the data registers are the address registers and keep the address.
  if (in.atomic && v("alias")) {
    enc["glc"] = 1;
  } else if (in.atomic) {
    const uint64_t old = mem_word(addr, in.esize);
    const uint64_t src = int_source(old, in.esize);
    st.sgpr[sd] = static_cast<uint32_t>(src);
    if (in.esize == 8)
      st.sgpr[sd + 1] = static_cast<uint32_t>(src >> 32);
    if (in.aop == "CMPSWAP" && rng.chance(50)) {
      const unsigned w = in.esize / 4;
      st.sgpr[sd + w] = static_cast<uint32_t>(old);
      if (w == 2)
        st.sgpr[sd + w + 1] = static_cast<uint32_t>(old >> 32);
    }
    enc["glc"] = v("noret") ? 0 : 1;
  } else if (!in.load && !v("alias")) {
    for (unsigned i = 0; i < dregs; ++i)
      st.sgpr[sd + i] = rng.u32();
  }
  if (v("cache_bits") && !in.atomic)
    enc["glc"] = 1;
  if (sd + dregs > kSgprBlock)
    return fail("sdata beyond the SGPR block");
  decl_s("sdata", in.load ? "out" : in.atomic ? "inout" : "in", sd, dregs);
  enc["sdata"] = sd;
  return true;
}

} // namespace

std::vector<Sched> schedule(const PlanClass &pc) {
  const Info in = info_of(pc);
  std::vector<Sched> out;
  auto add = [&](const std::string &label, int mode = 7) { out.push_back({label, mode}); };
  auto common_global = [&]() {
    add("exec_zero");
    add("single");
    if (!in.atomic && in.esize >= 2)
      add("page_cross");
    if (in.esize >= 2)
      add("misaligned");
    add("fault_hole");
    add("fault_ro");
    add("fault_unmapped");
    add("retry");
    add("retry2");
    add("inject_fault/0");
    add("inject_fault/1");
    if (in.acc_ok)
      add("acc");
    add("alias");
    if (in.vdst || (in.enc != "FLAT" && in.load))
      add("dst_unowned");
    add("contig");
    if (in.atomic) {
      add("same_addr");
      add("pairs");
      add("noret");
    } else {
      add("cache_bits");
      if (in.store)
        add("same_addr");
    }
  };
  auto fp_modes = [&]() {
    if (!in.fp)
      return;
    for (int m : {0, 1, 2, 3, 7})
      add("fp/" + std::to_string(m), m);
    add("mode_reg/1", 7);
    add("mode_reg/2", 3);
    add("mode_reg/3", 7);
  };
  if (in.enc == "DS") {
    add("basic/0");
    add("basic/1");
    add("full");
    add("exec_zero");
    add("single");
    add("same_addr");
    add("pairs");
    add("contig");
    add("misaligned");
    add("window");
    add("oob/0");
    add("oob/1");
    add("wrap");
    if (in.acc_ok)
      add("acc");
    add("alias");
    add("gds");
    if (in.ds2)
      add("ds2_same");
    if (in.transpose)
      add("exec_partial");
    fp_modes();
  } else if (in.enc == "FLAT") {
    if (in.lds_load) {
      add("basic/0");
      add("basic/1");
      add("full");
      add("exec_zero");
      add("single");
      if (!in.scratch_lds) {
        add("saddr");
        if (in.esize >= 2) {
          add("page_cross");
          add("misaligned");
        }
        add("fault_hole");
        add("fault_unmapped");
        add("retry");
        add("inject_fault/0");
      } else {
        add("scratch_saddr");
        add("scratch_both");
        add("scratch_oob");
      }
      add("window");
      add("lds_oob");
      add("cache_bits");
    } else {
      add("flat_global/0");
      add("flat_global/1");
      add("full");
      add("flat_lds/0");
      add("flat_lds/1");
      add("flat_private");
      add("flat_mixed/0");
      add("flat_mixed/1");
      add("flat_null");
      add("global/0");
      add("global/1");
      add("global_saddr");
      add("global_neg");
      if (!in.atomic) { // no SCRATCH atomics
        add("scratch_vaddr");
        add("scratch_saddr");
        add("scratch_both");
        add("scratch_oob");
      }
      common_global();
      fp_modes();
    }
  } else if (in.enc == "MUBUF" || in.enc == "MTBUF") {
    add("basic/0");
    add("basic/1");
    add("full");
    add("raw");
    add("offen");
    add("idxen");
    add("both");
    add("soffset_inline");
    add("oob/0");
    add("oob/1");
    add("oob_index");
    add("swizzle/0");
    add("swizzle/1");
    add("add_tid/0");
    add("add_tid/1");
    if (!in.format)
      add("dfmt0");
    if (in.enc == "MUBUF" && in.load && !in.format && in.esize <= 4 && !has(pc.mnemonic, "D16"))
      add("lds");
    common_global();
    if (in.format) {
      add("fmt_float/0");
      add("fmt_float/1");
      for (unsigned i = 0; i < 4; ++i)
        add("fmt/" + std::to_string(i));
    }
    fp_modes();
  } else if (in.enc == "SMEM") {
    add("imm/0");
    add("imm/1");
    add("soffset");
    add("both");
    add("sgpr_offset");
    add("neg");
    add("misaligned");
    add("alias");
    add("retry");
    add("inject_fault/0");
    add("cache_bits");
    if (!in.smem_scratch) {
      if (!in.atomic)
        add("page_cross");
      add("fault_hole");
      if (!in.load)
        add("fault_ro");
    }
    if (in.smem_buffer) {
      add("oob/0");
      add("oob/1");
    }
    if (in.atomic)
      add("noret");
  }
  return out;
}

std::optional<Case> build_case(const PlanClass &pc, const Sched &s, uint64_t seed,
                               std::string &why) {
  Builder b(pc, s, seed);
  auto c = b.build();
  if (!c)
    why = b.why;
  return c;
}

} // namespace memrec
