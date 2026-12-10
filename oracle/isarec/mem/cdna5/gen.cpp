// SPDX-License-Identifier: MIT
// gfx1250 memory case schedule and builder (docs/memory_oracle.md, "cdna5 (gfx1250)").
//
// Register roles. VGPR operands are encoded as 8-bit register numbers; MODE[19:12] supplies the
// bank of each operand role (dst@12, src0@14, src1@16, src2@18) and the physical register is
// number + 256 * bank, continuing linearly for multi-dword operands (so a tuple encoded at 255
// spans into the next bank). rocjitsu's roles: VDS addr src0, data0 src1, data1 src2, vdst dst;
// VGLOBAL/VFLAT/VSCRATCH vaddr src0, vsrc src1, vdst dst (the async LDS address is vdst for
// loads, vsrc for stores); VBUFFER vaddr src0, vdata dst (loads and stores). Register numbers are
// fixed so cases of a class differ only by values: address v10 (v10:v11 for 64-bit addresses
// and VBUFFER index+offset pairs), store data / atomic source / async LDS address v20.., second
// VDS source v24.., load / return destination v30..; SMEM base s[4:5], buffer descriptor
// s[8:11], scalar offset s12, GLOBAL/FLAT saddr s[14:15] (SCRATCH s14), SMEM data s16.., tensor
// descriptor groups s[40:43] (D0) and s[48:55] (D1). The "alias" variant points a destination or
// source at the address registers; "msb_span" encodes a multi-dword destination (or store data)
// at 255 so that it crosses into the next bank.
#include "gen.h"

#include "encode.h"

#include <algorithm>
#include <cstring>
#include <set>

namespace memrec {

namespace {

constexpr unsigned kAddrV = 10, kDataV = 20, kData1V = 24, kDstV = 30;
constexpr unsigned kSbase = 4, kSrsrc = 8, kSoff = 12, kSaddr = 14, kSdata = 16;
constexpr unsigned kTensorD0 = 40, kTensorD1 = 48;
/// Misaligned SMEM tuples (MISALIGNED_SCALAR_DATA): data at s17/s19, a buffer descriptor at
/// s[34:37] (sbase field 17).
constexpr unsigned kSdataOdd[] = {17, 19};
constexpr unsigned kSrsrcOdd = 34;
constexpr unsigned kSNull = 124, kSM0 = 125;
constexpr uint32_t kModeBase = 0x0f0; // RNE, denormals kept
constexpr uint32_t kModeVariants[] = {kModeBase, 0x000 /* flush all */, 0x0c0 /* f32 flushed */,
                                      kModeBase | 0xf /* RTZ */};
constexpr unsigned kRwPages[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15};
/// rw pages whose successor is also rw (page-crossing accesses).
constexpr unsigned kRwPairs[] = {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14};
constexpr uint32_t kTfe = 1; // GFX12 TH_ATOMIC_RETURN

/// VGPR-MSB roles in MODE-layout order.
enum Role : unsigned { kDst = 0, kSrc0 = 1, kSrc1 = 2, kSrc2 = 3 };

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
  bool fp = false;    ///< FP atomic
  bool returns = false;
  // VDS
  bool ds2 = false, st64 = false, addtid = false, appcons = false, transpose = false;
  bool barrier = false;
  // VGLOBAL / VFLAT / VSCRATCH
  bool block = false, global_addtid = false, async_load = false, async_store = false;
  bool cluster = false, cluster_async = false;
  // SMEM / VIMAGE
  bool smem_buffer = false, tensor = false;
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
  in.data = operand(pc, "vsrc") ? operand(pc, "vsrc") : operand(pc, "data0");
  in.data1 = operand(pc, "data1");
  in.vdst = operand(pc, "vdst");
  in.sdata = operand(pc, "sdata");
  in.saddr = operand(pc, "saddr");
  in.m0 = operand(pc, "m0");
  const PlanOperand *vdata = operand(pc, "vdata");
  if (vdata) { // VBUFFER: vdata is the load destination, store source or atomic both
    if (vdata->dir == "out" && !in.atomic)
      in.vdst = vdata;
    else
      in.data = vdata;
  }
  const PlanOperand *mem = operand(pc, "gpumem") ? operand(pc, "gpumem") : operand(pc, "dsmem");
  in.esize = mem ? mem->size / 8 : 0;
  in.fp = pc.fp || (in.atomic && (starts(in.aop, "F") || starts(in.aop, "PK_ADD")));
  in.load = pc.is_load == 1 && !in.atomic;
  in.store = pc.is_load == 0 && !in.atomic;
  in.ds2 = in.enc == "VDS" && has(m, "2ADDR");
  in.st64 = has(m, "STRIDE64");
  in.addtid = in.enc == "VDS" && has(m, "ADDTID");
  in.appcons = m == "DS_APPEND" || m == "DS_CONSUME";
  in.transpose = has(m, "_TR");
  in.barrier = has(m, "BARRIER_ARRIVE");
  in.block = has(m, "_BLOCK");
  in.global_addtid = in.enc == "VGLOBAL" && has(m, "ADDTID");
  in.async_load = has(m, "LOAD_ASYNC_TO_LDS");
  in.async_store = has(m, "STORE_ASYNC_FROM_LDS");
  in.cluster = starts(m, "CLUSTER_");
  in.cluster_async = in.cluster && in.async_load;
  in.smem_buffer = starts(m, "S_BUFFER_");
  in.tensor = starts(m, "TENSOR_");
  if (in.async_load) // vdst carries the LDS address, not a destination
    in.vdst = nullptr;
  if (in.async_store) // vsrc carries the LDS address, not data
    in.data = nullptr;
  in.returns = in.vdst != nullptr || (in.enc == "SMEM" && in.sdata) || (vdata && in.atomic);
  return in;
}

bool has_vgpr_operand(const Info &in) {
  return in.addr || in.vaddr || in.data || in.data1 || in.vdst || in.async_load || in.async_store;
}
/// The multi-dword VGPR operand msb_span places at 255, if any.
bool has_span_operand(const Info &in) {
  return regs_of(in.vdst) >= 2 || regs_of(in.data) >= 2;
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
  std::array<unsigned, 4> bank{}; ///< VGPR-MSB bank per Role
  bool span = false;
  // Operand registers (8-bit numbers) and roles.
  unsigned addr_low = kAddrV, data_low = kDataV, data1_low = kData1V, dst_low = kDstV;
  Role data_role = kSrc1, data1_role = kSrc2, dst_role = kDst;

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
  unsigned phys(Role r, unsigned low) const { return low + 256 * bank[r]; }
  void decl_v(const std::string &name, const std::string &dir, Role r, unsigned low, unsigned n) {
    DeclOperand d{name, dir, "vgpr", {}, ""};
    for (unsigned i = 0; i < n; ++i)
      if (phys(r, low) + i < kVgprBlock)
        d.locs.push_back(vgpr_loc(phys(r, low) + i));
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
  /// Lane @p lane of the register @p i dwords past (@p r, @p low).
  void set_v(Role r, unsigned low, unsigned i, unsigned lane, uint32_t x) {
    const unsigned p = phys(r, low) + i;
    if (p < kVgprBlock)
      c.pre.v(p, lane) = x;
  }
  uint32_t get_v(Role r, unsigned low, unsigned i, unsigned lane) const {
    const unsigned p = phys(r, low) + i;
    return p < kVgprBlock ? c.pre.v(p, lane) : 0;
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
  /// The active lanes (EXEC[31:0]); EXEC[63:32] is random in every case.
  uint32_t exec_lo() {
    if (v("exec_zero"))
      return 0;
    if (v("single"))
      return 1u << rng.below(32);
    if (v("exec_partial"))
      return rng.u32() | 1u;
    if (v("full") || v("dst_unowned") || in.transpose || in.block)
      return 0xffffffffu;
    return rng.u32() | rng.u32() | (1u << rng.below(32));
  }
  void set_exec(uint32_t lo) { c.pre.f.exec = (uint64_t{rng.u32()} << 32) | lo; }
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
    const uint32_t span_bytes = static_cast<uint32_t>(kPage) - std::max(bytes, 1u) + 1;
    uint64_t off = rng.below(span_bytes);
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

  /// One global address per lane.
  bool lane_addresses(unsigned bytes, unsigned align, std::vector<uint64_t> &out) {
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
    return true;
  }

  /// Scripted backing responses of the retry / inject variants.
  void script() {
    if (v("retry") || v("tensor_retry")) {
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

  /// msb_span: the multi-dword destination (else store data) at register 255, so it crosses
  /// into the next bank (frame_defaults gave the address the same bank).
  bool apply_span() {
    if (!span)
      return true;
    if (regs_of(in.vdst) >= 2) {
      dst_low = 255;
    } else if (regs_of(in.data) >= 2) {
      data_low = 255;
    } else {
      return fail("no multi-dword VGPR operand");
    }
    return true;
  }

  // ---- data registers ----
  /// Fill the data operand registers (and atomic memory targets) for lane addresses @p addrs:
  /// CU LDS byte offsets for the lanes in @p lds_lanes, global byte addresses otherwise.
  void fill_data(uint32_t exec, const std::vector<uint64_t> &addrs, uint64_t lds_lanes,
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
        set_v(data_role, data_low, i, l, word(i));
      for (unsigned i = 0; i < d1regs; ++i)
        set_v(data1_role, data1_low, i, l, word(i));
      if (in.atomic && !fpv && (bytes == 4 || bytes == 8) && dregs) {
        // Integer sources near the memory value; CMPSWAP compares equal on some lanes.
        const uint64_t src = int_source(old, bytes);
        set_v(data_role, data_low, 0, l, static_cast<uint32_t>(src));
        if (bytes == 8 && dregs > 1)
          set_v(data_role, data_low, 1, l, static_cast<uint32_t>(src >> 32));
        const bool cmp = in.aop == "CMPSWAP" || in.aop == "MSKOR" || in.aop == "CONDXCHG32";
        if (cmp && rng.chance(50)) {
          const unsigned w = bytes / 4;
          // VGLOBAL/VFLAT/VBUFFER: {src, cmp} in one tuple; VDS: data0 = cmp, data1 = src.
          if (in.enc == "VDS") {
            set_v(data_role, data_low, 0, l, static_cast<uint32_t>(old));
            if (w == 2)
              set_v(data_role, data_low, 1, l, static_cast<uint32_t>(old >> 32));
          } else if (dregs >= 2 * w) {
            set_v(data_role, data_low, w, l, static_cast<uint32_t>(old));
            if (w == 2)
              set_v(data_role, data_low, w + 1, l, static_cast<uint32_t>(old >> 32));
          }
        }
      }
    }
  }

  void frame_defaults() {
    FullState &st = c.pre;
    fill_background(st, c.seed);
    st.f.pc = kCodePc;
    st.f.vcc = rng.next(); // VCC_HI random: wave32 keeps it
    st.f.m0 = rng.u32();
    st.f.status = rng.u32() & 1u;
    st.f.mode = kModeBase;
    st.f.trapsts = 0;
    st.f.flat_scratch = kScratchBase;
    st.f.vgpr_write_mask = 0xffffffffull;
    st.w = WaveMisc{};
    st.f.exec = (uint64_t{rng.u32()} << 32) | rng.u32();
    c.mode = s.mode;
    c.control = s.label;
    if (in.fp && (v("fp") || v("mode_reg")))
      st.f.mode = kModeVariants[k % std::size(kModeVariants)];
    if (v("msb")) {
      if (k < 3) {
        bank.fill(k + 1);
      } else {
        do
          for (auto &b : bank)
            b = rng.below(4);
        while (bank == std::array<unsigned, 4>{});
      }
    } else if (v("msb_span")) {
      for (auto &b : bank)
        b = rng.below(3);
      span = true;
      // The address shares the spanning operand's bank (it sits below 255 there, so the tuple
      // cannot overlap it); chosen before any register is written.
      const Role data_r = in.enc == "VBUFFER" ? kDst : kSrc1;
      bank[kSrc0] = regs_of(in.vdst) >= 2 ? bank[kDst] : bank[data_r];
    }
  }

  void finish_mode() {
    c.pre.f.mode |= bank[kDst] << 12 | bank[kSrc0] << 14 | bank[kSrc1] << 16 | bank[kSrc2] << 18;
  }

  bool finish() {
    auto w = encode_mem(in.enc, in.op, enc);
    if (!w)
      return fail("no encoder for " + in.enc);
    c.words = *w;
    finish_mode();
    return true;
  }

  /// Atomic return / cache bits (GFX12 SCOPE, TH).
  void cache_fields() {
    if (in.atomic) {
      enc["th"] = v("noret") ? 0 : kTfe;
    } else if (v("cache_bits")) {
      enc["scope"] = rng.below(4);
      enc["th"] = rng.below(8);
    }
  }

  // ---- families ----
  bool build_vds();
  bool build_global();
  bool build_async();
  bool build_flat();
  bool build_scratch();
  bool build_buffer();
  bool build_smem();
  bool build_tensor();

  std::optional<Case> build() {
    frame_defaults();
    bool ok = false;
    if (in.enc == "VDS")
      ok = build_vds();
    else if (in.enc == "VGLOBAL" && (in.async_load || in.async_store))
      ok = build_async();
    else if (in.enc == "VGLOBAL")
      ok = build_global();
    else if (in.enc == "VFLAT")
      ok = build_flat();
    else if (in.enc == "VSCRATCH")
      ok = build_scratch();
    else if (in.enc == "VBUFFER")
      ok = build_buffer();
    else if (in.enc == "SMEM")
      ok = build_smem();
    else if (in.enc == "VIMAGE" && in.tensor)
      ok = build_tensor();
    else
      ok = fail("encoding " + in.enc);
    if (!ok)
      return std::nullopt;
    if (!finish())
      return std::nullopt;
    return c;
  }
};

// ---------------------------------------------------------------- VDS

bool Builder::build_vds() {
  FullState &st = c.pre;
  const uint32_t exec = exec_lo();
  set_exec(exec);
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
  const unsigned eb = in.ds2 ? (has(pc.mnemonic, "B64") ? 8 : 4) : std::min(bytes, 8u);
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
    const uint32_t al = std::min(bytes, 16u);
    const uint32_t o = r == 0 ? 0 : r == 1 ? rng.below(64) * bytes : rng.below(1024) & ~(al - 1);
    off0 = o & 0xff;
    off1 = o >> 8;
  }
  if (v("misaligned") && bytes >= 2 && !in.ds2)
    off0 |= 1 + rng.below(std::min(bytes, 4u) - 1);
  const uint32_t inst_off = in.ds2 ? 0 : (off1 << 8 | off0);
  const uint32_t reach = in.ds2 ? std::max(off0, off1) * scale + eb : inst_off + bytes;
  const uint32_t lane_span = in.transpose ? bytes * 2 : bytes; // keep transposes aligned
  std::vector<uint64_t> addrs(kLanes, 0); // window offsets incl. the instruction offset
  const uint32_t limit = v("oob") ? win + 0x200 : win;
  const uint32_t room = limit > reach + 16 ? limit - reach - 16 : 1;
  const uint32_t shared = rng.below(room) & ~(eb - 1);
  const uint32_t step = std::max(lane_span, eb);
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
      a = rng.below(room) & ~(std::max(lane_span, eb) - 1);
    if (v("oob") && rng.chance(30))
      a = win - (rng.below(16) & ~(eb - 1)); // straddles or passes the window end
    if (in.addr)
      set_v(kSrc0, addr_low, 0, l, a);
    addrs[l] = static_cast<uint64_t>(a) + inst_off;
  }
  std::vector<uint64_t> lds_addrs(kLanes, 0);
  for (unsigned l = 0; l < kLanes; ++l)
    lds_addrs[l] = (c.mem.lds_base + addrs[l]) & 0xffffffffull;
  if (in.addtid || in.appcons) {
    // Address from M0 (and the lane id for ADDTID).
    st.f.m0 = (rng.below(win / 2) & ~3u) | (rng.u32() & 0xfff00000u);
    if (v("oob"))
      st.f.m0 = win - 8;
    decl_f("m0", "m0");
  }
  const unsigned dregs = regs_of(in.data);
  const unsigned d1regs = regs_of(in.data1);
  data_role = kSrc1;
  data1_role = kSrc2;
  dst_role = kDst;
  if (!apply_span())
    return false;
  if (v("alias") && in.vdst) {
    dst_low = kAddrV;
    bank[kDst] = bank[kSrc0];
  } else if (v("alias") && in.data) {
    data_low = kAddrV;
    bank[kSrc1] = bank[kSrc0];
  } else if (v("alias")) {
    return fail("nothing to alias");
  }
  if (!(v("alias") && !in.vdst))
    fill_data(exec, lds_addrs, ~uint64_t{0}, dregs, d1regs);
  else
    fill_data(exec, lds_addrs, ~uint64_t{0}, 0, d1regs); // store data = the address register
  if (in.addr)
    decl_v("addr", "in", kSrc0, addr_low, 1);
  if (in.data)
    decl_v("data0", "in", data_role, data_low, dregs);
  if (in.data1)
    decl_v("data1", "in", data1_role, data1_low, d1regs);
  if (in.vdst)
    decl_v("vdst", "out", dst_role, dst_low, regs_of(in.vdst));
  enc["addr"] = addr_low;
  enc["data0"] = data_low;
  enc["data1"] = data1_low;
  enc["vdst"] = dst_low;
  enc["offset0"] = off0;
  enc["offset1"] = off1;
  return true;
}

// ---------------------------------------------------------------- VGLOBAL

bool Builder::build_global() {
  FullState &st = c.pre;
  const unsigned bytes = std::max(in.esize, 1u);
  const unsigned align = in.atomic ? std::min(bytes, 8u) : (rng.chance(50) ? std::min(bytes, 4u) : 1);
  if (v("dst_unowned")) {
    if (!in.vdst)
      return fail("no destination");
    c.cfg = {kSgprCount, 32, 0};
  }
  const uint32_t exec = exec_lo();
  set_exec(exec);
  // IOFFSET: 24-bit signed.
  int32_t ioff = rng.chance(60) ? static_cast<int32_t>(rng.below(4096) & ~(align - 1)) : 0;
  if (v("global_neg"))
    ioff = -static_cast<int32_t>(1 + rng.below(4095)) & ~static_cast<int32_t>(align - 1);
  if (v("global_bigoff")) {
    ioff = static_cast<int32_t>(rng.below(1u << 23)) & ~static_cast<int32_t>(align - 1);
    if (rng.chance(50))
      ioff = -ioff;
  }
  const bool use_saddr =
      in.global_addtid || v("global_saddr") || v("scale_offset");
  std::vector<uint64_t> addrs(kLanes, 0);
  if (in.global_addtid) {
    // saddr + IOFFSET + 4 * lane.
    uint64_t a0 = global_addr(kLanes * 4, 4);
    if (v("fault_hole"))
      a0 = kGlobalBase + kHolePage * kPage - 64;
    const uint64_t base = a0 - static_cast<int64_t>(ioff);
    for (unsigned l = 0; l < kLanes; ++l)
      addrs[l] = a0 + 4 * l;
    st.sgpr[kSaddr] = static_cast<uint32_t>(base);
    st.sgpr[kSaddr + 1] = static_cast<uint32_t>(base >> 32);
    decl_s("saddr", "in", kSaddr, 2);
    enc["saddr"] = kSaddr;
  } else if (v("scale_offset")) {
    // saddr + VGPR * access size + IOFFSET.
    ioff = static_cast<int32_t>(rng.below(256) & ~(align - 1));
    const uint64_t base = kGlobalBase;
    for (unsigned l = 0; l < kLanes; ++l) {
      const uint32_t vo = rng.below(static_cast<uint32_t>((6 * kPage) / bytes));
      set_v(kSrc0, addr_low, 0, l, vo);
      addrs[l] = base + uint64_t{vo} * bytes + ioff;
    }
    st.sgpr[kSaddr] = static_cast<uint32_t>(base);
    st.sgpr[kSaddr + 1] = static_cast<uint32_t>(base >> 32);
    decl_v("vaddr", "in", kSrc0, addr_low, 1);
    decl_s("saddr", "in", kSaddr, 2);
    enc["saddr"] = kSaddr;
    enc["scale_offset"] = 1;
  } else {
    if (!lane_addresses(bytes, align, addrs))
      return false;
    if (use_saddr) {
      // saddr = a common base; the VGPR is a signed 32-bit offset (k = 1: base above every
      // address, so the offsets are negative).
      const uint64_t base =
          k == 1 ? kGlobalBase + 0x20000 : kGlobalBase + (rng.chance(50) ? 0 : 0x100);
      st.sgpr[kSaddr] = static_cast<uint32_t>(base);
      st.sgpr[kSaddr + 1] = static_cast<uint32_t>(base >> 32);
      for (unsigned l = 0; l < kLanes; ++l)
        set_v(kSrc0, addr_low, 0, l, static_cast<uint32_t>(addrs[l] - base - ioff));
      decl_v("vaddr", "in", kSrc0, addr_low, 1);
      decl_s("saddr", "in", kSaddr, 2);
      enc["saddr"] = kSaddr;
    } else {
      for (unsigned l = 0; l < kLanes; ++l) {
        const uint64_t va = addrs[l] - static_cast<int64_t>(ioff);
        set_v(kSrc0, addr_low, 0, l, static_cast<uint32_t>(va));
        set_v(kSrc0, addr_low, 1, l, static_cast<uint32_t>(va >> 32));
      }
      decl_v("vaddr", "in", kSrc0, addr_low, 2);
      enc["saddr"] = kSNull;
    }
  }
  enc["ioffset"] = static_cast<uint32_t>(ioff);
  if (in.m0) {
    // Block: M0 is the dword mask; cluster loads: the multicast mask.
    if (in.block)
      st.f.m0 = v("block_m0") ? (k == 0 ? 0xffffffffu : rng.u32() & rng.u32()) : rng.u32();
    decl_f("m0", "m0");
  }
  script();
  const unsigned dregs = regs_of(in.data);
  data_role = kSrc1;
  dst_role = kDst;
  if (!apply_span())
    return false;
  if (v("alias") && (in.vdst || in.data)) {
    if (in.vdst) {
      dst_low = addr_low;
      bank[kDst] = bank[kSrc0];
    } else {
      data_low = addr_low;
      bank[kSrc1] = bank[kSrc0];
    }
  } else if (v("alias")) {
    return fail("nothing to alias");
  }
  if (v("dst_unowned"))
    dst_low = 32 - regs_of(in.vdst) / 2;
  const bool alias_data = v("alias") && !in.vdst && in.data;
  fill_data(exec, addrs, 0, alias_data ? 0 : dregs, 0);
  if (in.data)
    decl_v("vsrc", "in", data_role, data_low, dregs);
  if (in.vdst)
    decl_v("vdst", "out", dst_role, dst_low, regs_of(in.vdst));
  enc["vaddr"] = addr_low;
  enc["vsrc"] = data_low;
  enc["vdst"] = dst_low;
  cache_fields();
  return true;
}

// ---------------------------------------------------------------- VGLOBAL async / cluster LDS

bool Builder::build_async() {
  FullState &st = c.pre;
  const unsigned bytes = std::max(in.esize, 1u);
  const unsigned align = rng.chance(50) ? std::min(bytes, 4u) : 1;
  const uint32_t exec = exec_lo();
  set_exec(exec);
  if (v("window")) {
    c.mem.lds_base = 0x4000;
    c.mem.lds_size = 0x2000;
  }
  const uint32_t win = c.mem.lds_size;
  // IOFFSET adds to both the global and the LDS address.
  const int32_t ioff = rng.chance(60) ? static_cast<int32_t>(rng.below(256) & ~(align - 1)) : 0;
  enc["ioffset"] = static_cast<uint32_t>(ioff);
  std::vector<uint64_t> addrs(kLanes, 0);
  if (!lane_addresses(bytes, align, addrs))
    return false;
  const bool use_saddr = v("saddr");
  if (use_saddr) {
    const uint64_t base = kGlobalBase + (rng.chance(50) ? 0 : 0x100);
    st.sgpr[kSaddr] = static_cast<uint32_t>(base);
    st.sgpr[kSaddr + 1] = static_cast<uint32_t>(base >> 32);
    for (unsigned l = 0; l < kLanes; ++l)
      set_v(kSrc0, addr_low, 0, l, static_cast<uint32_t>(addrs[l] - base - ioff));
    decl_v("vaddr", "in", kSrc0, addr_low, 1);
    decl_s("saddr", "in", kSaddr, 2);
    enc["saddr"] = kSaddr;
  } else {
    for (unsigned l = 0; l < kLanes; ++l) {
      const uint64_t va = addrs[l] - static_cast<int64_t>(ioff);
      set_v(kSrc0, addr_low, 0, l, static_cast<uint32_t>(va));
      set_v(kSrc0, addr_low, 1, l, static_cast<uint32_t>(va >> 32));
    }
    decl_v("vaddr", "in", kSrc0, addr_low, 2);
    enc["saddr"] = kSNull;
  }
  // The per-lane LDS address (window offset before IOFFSET): vdst for loads, vsrc for stores.
  const Role lds_role = in.async_load ? kDst : kSrc1;
  const unsigned lds_low = kDataV;
  const uint32_t room = win / 2 > bytes ? win / 2 - bytes : 1;
  for (unsigned l = 0; l < kLanes; ++l) {
    uint32_t rel = rng.below(room) & ~(std::min(bytes, 4u) - 1);
    if (v("lds_oob") && rng.chance(40))
      rel = win - rng.below(bytes + 8);
    uint32_t reg = rel - static_cast<uint32_t>(ioff);
    if (v("lds_wrap") && rng.chance(50))
      reg = 0u - static_cast<uint32_t>(ioff) - 4096 + rel; // wraps past 2^32 before the bound
    set_v(lds_role, lds_low, 0, l, reg);
  }
  decl_v(in.async_load ? "vdst" : "vsrc", "in", lds_role, lds_low, 1);
  if (in.cluster_async) {
    // M0[15:0] is the multicast rank mask; the gate places the wave in a cluster.
    uint32_t mask = rng.u32() & 0xffffu;
    if (v("gate_deferred")) {
      c.gate.on = true;
      switch (k) {
      case 0: // rank 1 of 4, mask selects it (and peers)
        c.gate.rank = 1;
        c.gate.size = 4;
        mask = 0x2u | (rng.u32() & 0xdu);
        break;
      case 1: // rank 0 of 2, mask selects both
        c.gate.rank = 0;
        c.gate.size = 2;
        mask = 0x3u;
        break;
      case 2: // rank 2 of 4, mask does not select the issuing rank
        c.gate.rank = 2;
        c.gate.size = 4;
        mask = 0xbu;
        break;
      default: // cluster of one: the multicast downgrades to an ordinary LDS load
        c.gate.rank = 0;
        c.gate.size = 1;
        mask = 0x1u | (rng.u32() & 0xeu);
        break;
      }
      c.tail = {encode_s_wait_asynccnt(0)};
    } else if (v("mcast")) {
      mask = k == 0 ? 0u : 0xffffu;
    }
    st.f.m0 = (rng.u32() & 0xffff0000u) | mask;
  }
  if (in.m0)
    decl_f("m0", "m0");
  script();
  enc["vaddr"] = addr_low;
  enc["vdst"] = in.async_load ? lds_low : 0;
  enc["vsrc"] = in.async_store ? lds_low : 0;
  cache_fields();
  return true;
}

// ---------------------------------------------------------------- VFLAT

bool Builder::build_flat() {
  FullState &st = c.pre;
  const unsigned bytes = std::max(in.esize, 1u);
  const unsigned align = in.atomic ? std::min(bytes, 8u) : (rng.chance(50) ? std::min(bytes, 4u) : 1);
  if (v("dst_unowned")) {
    if (!in.vdst)
      return fail("no destination");
    c.cfg = {kSgprCount, 32, 0};
  }
  const uint32_t exec = exec_lo();
  set_exec(exec);
  int32_t ioff = rng.chance(60) ? static_cast<int32_t>(rng.below(4096) & ~(align - 1)) : 0;
  if (v("global_neg"))
    ioff = -static_cast<int32_t>(1 + rng.below(4095)) & ~static_cast<int32_t>(align - 1);
  std::vector<uint64_t> addrs;
  if (!lane_addresses(bytes, align, addrs))
    return false;
  std::vector<uint64_t> targets = addrs; // atomic memory override targets (global) / LDS offsets
  uint64_t lds_lanes = 0;                // lanes in the shared aperture (local half)
  if (v("flat_saddr")) {
    ioff = static_cast<int32_t>(rng.below(256) & ~(align - 1));
    const uint64_t base = k == 1 ? kGlobalBase + 0x20000 : kGlobalBase;
    st.sgpr[kSaddr] = static_cast<uint32_t>(base);
    st.sgpr[kSaddr + 1] = static_cast<uint32_t>(base >> 32);
    for (unsigned l = 0; l < kLanes; ++l)
      set_v(kSrc0, addr_low, 0, l, static_cast<uint32_t>(addrs[l] - base - ioff));
    decl_v("vaddr", "in", kSrc0, addr_low, 1);
    decl_s("saddr", "in", kSaddr, 2);
    enc["saddr"] = kSaddr;
  } else {
    for (unsigned l = 0; l < kLanes; ++l) {
      unsigned space = 0; // 0 global 1 shared (local) 2 private 3 shared (distributed)
      if (v("flat_lds"))
        space = 1;
      else if (v("flat_private"))
        space = 2;
      else if (v("flat_dds"))
        space = rng.chance(75) ? 3 : 1;
      else if (v("flat_mixed"))
        space = rng.below(3);
      uint64_t a = addrs[l];
      if (space == 1 || space == 3) {
        const uint32_t o = rng.below(kLdsBytes - bytes - 8) & ~(align - 1);
        a = kSharedApertureBase + (space == 3 ? 0x80000000u : 0) + o;
        targets[l] = space == 1 ? c.mem.lds_base + o : ~uint64_t{0};
        if (space == 1)
          lds_lanes |= uint64_t{1} << l;
      } else if (space == 2) {
        // gfx1250 lane-encoded private address: scratch base + offset, lane in bits 56:52
        // (k = 1: another lane's slot).
        const uint32_t o = rng.below(c.mem.scratch_lane_size - bytes - 8) & ~(align - 1);
        const uint64_t lane = k == 1 ? rng.below(kLanes) : l;
        a = kScratchBase + o + (lane << 52);
        targets[l] = ~uint64_t{0};
      }
      if (v("flat_null"))
        a = rng.chance(50) ? 0 : a;
      const uint64_t va = a - static_cast<uint64_t>(static_cast<int64_t>(ioff));
      set_v(kSrc0, addr_low, 0, l, static_cast<uint32_t>(va));
      set_v(kSrc0, addr_low, 1, l, static_cast<uint32_t>(va >> 32));
    }
    decl_v("vaddr", "in", kSrc0, addr_low, 2);
    decl_f("flat_scratch", "flat_scratch");
    enc["saddr"] = kSNull;
  }
  enc["ioffset"] = static_cast<uint32_t>(ioff);
  script();
  for (auto &t : targets)
    if (t == ~uint64_t{0})
      t = 0;
  const unsigned dregs = regs_of(in.data);
  data_role = kSrc1;
  dst_role = kDst;
  if (!apply_span())
    return false;
  if (v("alias") && in.vdst) {
    dst_low = addr_low;
    bank[kDst] = bank[kSrc0];
  } else if (v("alias") && in.data) {
    data_low = addr_low;
    bank[kSrc1] = bank[kSrc0];
  } else if (v("alias")) {
    return fail("nothing to alias");
  }
  if (v("dst_unowned"))
    dst_low = 32 - regs_of(in.vdst) / 2;
  const bool alias_data = v("alias") && !in.vdst && in.data;
  fill_data(exec, targets, lds_lanes, alias_data ? 0 : dregs, 0);
  if (in.data)
    decl_v("vsrc", "in", data_role, data_low, dregs);
  if (in.vdst)
    decl_v("vdst", "out", dst_role, dst_low, regs_of(in.vdst));
  enc["vaddr"] = addr_low;
  enc["vsrc"] = data_low;
  enc["vdst"] = dst_low;
  cache_fields();
  return true;
}

// ---------------------------------------------------------------- VSCRATCH

bool Builder::build_scratch() {
  FullState &st = c.pre;
  const unsigned bytes = std::max(in.esize, 1u);
  const unsigned align = rng.chance(50) ? std::min(bytes, 4u) : 1;
  if (v("dst_unowned")) {
    if (!in.vdst)
      return fail("no destination");
    c.cfg = {kSgprCount, 32, 0};
  }
  if (v("misaligned") && bytes < 2)
    return fail("misalignment needs a multi-byte access");
  const uint32_t exec = exec_lo();
  set_exec(exec);
  // Private offset = VGPR (SVE; signed, scaled by the access size with scale_offset) + saddr
  // (signed 32-bit) + IOFFSET; per lane at base + (offset / 4) * 128 + lane * 4 + offset % 4.
  const bool sve = !v("scratch_saddr");
  const bool use_saddr = v("scratch_saddr") || v("scratch_both") || v("scratch_neg");
  const uint32_t lane_size = c.mem.scratch_lane_size;
  int32_t ioff = rng.chance(60) ? static_cast<int32_t>(rng.below(lane_size / 4) & ~(align - 1)) : 0;
  int32_t sbase = 0;
  if (use_saddr) {
    sbase = static_cast<int32_t>(rng.below(lane_size / 4) & ~(align - 1));
    if (v("scratch_neg"))
      sbase = -static_cast<int32_t>(4 + (rng.below(64) & ~(align - 1)));
    st.sgpr[kSaddr] = static_cast<uint32_t>(sbase);
    decl_s("saddr", "in", kSaddr, 1);
    enc["saddr"] = kSaddr;
  } else {
    enc["saddr"] = kSNull;
  }
  const bool scaled = v("scale_offset");
  const uint32_t lane_span = lane_size / 2 - bytes;
  const uint32_t shared = rng.below(lane_span) & ~(align - 1);
  for (unsigned l = 0; l < kLanes; ++l) {
    uint32_t vo = v("same_addr") ? shared : rng.below(lane_span) & ~(align - 1);
    if (scaled)
      vo = rng.below(lane_span / bytes);
    if (v("misaligned"))
      vo |= 1;
    if (v("scratch_neg") && rng.chance(50))
      vo = rng.below(4);
    if (v("scratch_oob") && rng.chance(50)) // past the 4 KiB per-lane slot backed by scratch
      vo = 4096 - static_cast<uint32_t>(ioff) - sbase + rng.below(256);
    set_v(kSrc0, addr_low, 0, l, sve ? vo : rng.u32());
  }
  if (sve)
    decl_v("vaddr", "in", kSrc0, addr_low, 1);
  enc["sve"] = sve ? 1 : 0;
  enc["scale_offset"] = scaled ? 1 : 0;
  enc["ioffset"] = static_cast<uint32_t>(ioff);
  decl_f("flat_scratch", "flat_scratch");
  if (in.m0) {
    st.f.m0 = v("block_m0") ? (k == 0 ? 0xffffffffu : rng.u32() & rng.u32()) : rng.u32();
    decl_f("m0", "m0");
  }
  script();
  const unsigned dregs = regs_of(in.data);
  data_role = kSrc1;
  dst_role = kDst;
  if (!apply_span())
    return false;
  if (v("alias") && in.vdst && sve) {
    dst_low = addr_low;
    bank[kDst] = bank[kSrc0];
  } else if (v("alias") && in.data && sve) {
    data_low = addr_low;
    bank[kSrc1] = bank[kSrc0];
  } else if (v("alias")) {
    return fail("nothing to alias");
  }
  if (v("dst_unowned"))
    dst_low = 32 - regs_of(in.vdst) / 2;
  const bool alias_data = v("alias") && !in.vdst && in.data;
  fill_data(exec, {}, 0, alias_data ? 0 : dregs, 0);
  if (in.data)
    decl_v("vsrc", "in", data_role, data_low, dregs);
  if (in.vdst)
    decl_v("vdst", "out", dst_role, dst_low, regs_of(in.vdst));
  enc["vaddr"] = addr_low;
  enc["vsrc"] = data_low;
  enc["vdst"] = dst_low;
  cache_fields();
  return true;
}

// ---------------------------------------------------------------- VBUFFER

bool Builder::build_buffer() {
  FullState &st = c.pre;
  if (v("dst_unowned")) {
    if (!in.vdst)
      return fail("no destination");
    c.cfg = {kSgprCount, 32, 0};
  }
  if (v("tfe") && !in.load)
    return fail("TFE status needs a load");
  const uint32_t exec = exec_lo();
  set_exec(exec);
  const unsigned bytes = std::max(in.esize, 1u);
  // Offsets keep this alignment (atomics: their width, so only `misaligned` is misaligned).
  const unsigned elem = in.atomic ? std::min(bytes, 8u) : std::min(bytes, 4u);
  const bool swizzle = v("swizzle");
  const bool idxen = v("idxen") || v("both") || swizzle || v("oob_index") || v("stride_scale") ||
                     v("oob_select");
  const bool offen = v("both") || v("oob_select") ||
                     !(v("raw") || v("idxen") || swizzle || v("oob_index") || v("stride_scale"));
  // CDNA5 SRD: base[56:0], NUM_RECORDS[44:0] (srd1[31:25] low 7 bits, srd2, srd3[5:0]),
  // STRIDE srd3[25:12], STRIDE_SCALE srd3[27:26], SWIZZLE srd3[28], OOB_SELECT srd3[29],
  // TYPE srd3[31:30].
  uint32_t stride = idxen ? std::max(16u, bytes) * (1 + rng.below(2)) : 0;
  uint32_t scale_enc = 0;
  if (v("stride_scale")) {
    scale_enc = 1 + k % 3;
    stride = 1 + rng.below(4);
  }
  if (swizzle)
    stride = 16 * (1 + rng.below(4));
  uint64_t base = kGlobalBase + (rng.below(0x400) & ~7u);
  if (v("page_cross") || v("fault_hole") || v("fault_ro")) {
    const unsigned page = v("fault_hole") ? kHolePage - 1 : v("fault_ro") ? kReadOnlyPage - 1 : 3;
    base = kGlobalBase + page * kPage + kPage - 0x200;
  } else if (v("fault_unmapped")) {
    base = kGlobalBase + kGlobalPages * kPage - 0x100; // lanes run past the mapped pages
  }
  uint64_t num_records = v("oob") || v("oob_index") ? 0x40 + rng.below(0x100) : 0x00100000;
  // SOFFSET: an SGPR, NULL or M0.
  uint32_t soff = 0;
  if (v("soffset_null")) {
    enc["soffset"] = kSNull;
    decl_imm("soffset", 0);
  } else if (v("soffset_m0")) {
    soff = rng.below(64) & ~(elem - 1);
    st.f.m0 = soff;
    enc["soffset"] = kSM0;
    decl_f("soffset", "m0");
  } else {
    soff = rng.chance(50) ? 0 : (rng.below(64) & ~(elem - 1));
    st.sgpr[kSoff] = soff;
    enc["soffset"] = kSoff;
    decl_s("soffset", "in", kSoff, 1);
  }
  int32_t ioff = rng.chance(50) ? 0 : static_cast<int32_t>(rng.below(0x100) & ~(elem - 1));
  if (v("neg_ioffset"))
    ioff = -static_cast<int32_t>(4 + (rng.below(0x40) & ~(elem - 1)));
  enc["ioffset"] = static_cast<uint32_t>(ioff);
  if (v("raw_cross")) {
    if (in.atomic || bytes < 8)
      return fail("raw crossing needs a multi-dword access");
    // Some lanes end 4 or 8 bytes past NUM_RECORDS.
    num_records = 0x100 + (rng.below(0x40) & ~3u);
  }
  if (v("oob_select"))
    stride = std::max(stride, 32u);
  const uint32_t lane_span = v("oob") ? static_cast<uint32_t>(num_records) + 0x40
                             : swizzle ? 0x40
                                       : 0x180;
  std::vector<uint64_t> addrs(kLanes, 0);
  const uint32_t shared_off = rng.below(lane_span) & ~(elem - 1);
  const uint32_t scaled_stride = stride * (scale_enc == 0 ? 1 : scale_enc == 1 ? 4 : scale_enc == 2 ? 8 : 32);
  for (unsigned l = 0; l < kLanes; ++l) {
    uint32_t idx = 0, vo = 0;
    if (idxen)
      idx = v("oob_index") ? rng.below(static_cast<uint32_t>(num_records) + 8)
                           : rng.below(swizzle || v("stride_scale") ? 8 : 32);
    if (offen) {
      vo = v("same_addr") ? shared_off
           : v("contig")  ? (shared_off & 0xf0) + l * bytes
                          : (rng.below(lane_span) & ~(elem - 1));
      if (v("pairs") && (l & 1))
        vo = get_v(kSrc0, addr_low, idxen ? 1 : 0, l - 1);
      if (v("misaligned"))
        vo |= 1 + rng.below(3);
      if (v("page_cross") || v("fault_hole") || v("fault_ro"))
        vo = 0x200 - 8 + rng.below(16) - ioff - soff;
      if (v("raw_cross") && rng.chance(50))
        vo = static_cast<uint32_t>(num_records) - soff - ioff - bytes + 4 * (1 + rng.below(2));
      if (v("oob_select") && rng.chance(50))
        vo = stride - rng.below(8);
    }
    if (idxen && offen) {
      set_v(kSrc0, addr_low, 0, l, idx);
      set_v(kSrc0, addr_low, 1, l, vo);
    } else if (idxen) {
      set_v(kSrc0, addr_low, 0, l, idx);
    } else if (offen) {
      set_v(kSrc0, addr_low, 0, l, vo);
    }
    addrs[l] = base + soff + ioff + vo + uint64_t{idx} * scaled_stride;
  }
  if (idxen || offen)
    decl_v("vaddr", "in", kSrc0, addr_low, (idxen && offen) ? 2 : 1);
  uint32_t srd[4];
  srd[0] = static_cast<uint32_t>(base);
  srd[1] = (static_cast<uint32_t>(base >> 32) & 0x01ffffffu) |
           (static_cast<uint32_t>(num_records & 0x7f) << 25);
  srd[2] = static_cast<uint32_t>(num_records >> 7);
  srd[3] = static_cast<uint32_t>((num_records >> 39) & 0x3f) | ((stride & 0x3fff) << 12) |
           (scale_enc << 26) | (swizzle ? 1u << 28 : 0) | (v("oob_select") ? 1u << 29 : 0) |
           (v("type_nonbuffer") ? (1 + rng.below(3)) << 30 : 0);
  for (unsigned i = 0; i < 4; ++i)
    st.sgpr[kSrsrc + i] = srd[i];
  decl_s("rsrc", "in", kSrsrc, 4);
  enc["idxen"] = idxen;
  enc["offen"] = offen;
  enc["vaddr"] = addr_low;
  enc["rsrc"] = kSrsrc;
  script();
  const unsigned dregs = regs_of(in.data);
  data_role = kDst; // rocjitsu resolves VBUFFER vdata with the dst bank for loads and stores
  dst_role = kDst;
  if (!apply_span())
    return false;
  unsigned vd = in.vdst ? dst_low : data_low;
  if (v("alias")) {
    if (!idxen && !offen)
      return fail("no address register");
    vd = addr_low;
    bank[kDst] = bank[kSrc0];
  }
  if (v("dst_unowned"))
    vd = 32 - regs_of(in.vdst) / 2;
  data_low = vd;
  dst_low = vd;
  if (!(v("alias") && in.data))
    fill_data(exec, addrs, 0, dregs, 0);
  if (in.vdst)
    decl_v("vdata", "out", kDst, vd, regs_of(in.vdst) + (v("tfe") ? 1 : 0));
  else if (in.data)
    decl_v("vdata", in.atomic ? "inout" : "in", kDst, vd, dregs);
  enc["vdata"] = vd;
  enc["tfe"] = v("tfe") ? 1 : 0;
  cache_fields();
  return true;
}

// ---------------------------------------------------------------- SMEM

bool Builder::build_smem() {
  FullState &st = c.pre;
  set_exec(rng.chance(80) ? 0xffffffffu : rng.u32());
  const unsigned dregs = regs_of(in.sdata);
  const unsigned bytes = in.esize;
  const unsigned salign = std::min(bytes, 4u);
  if (v("scale_offset") && in.smem_buffer)
    return fail("scale_offset applies to non-buffer loads");
  uint64_t addr;
  if (v("page_cross"))
    addr = kGlobalBase + (kRwPairs[rng.below(std::size(kRwPairs))] + 1) * kPage -
           4 * (1 + rng.below(std::max(dregs, 2u) - 1));
  else if (v("fault_hole"))
    addr = hole_addr(bytes);
  else if (v("fault_unmapped"))
    addr = kGlobalBase + kGlobalPages * kPage + (rng.below(1u << 16) & ~3u);
  else
    addr = global_addr(bytes + 0x40, salign);
  // Offsets: IOFFSET (24-bit signed) and SOFFSET (an SGPR, M0 or NULL), scaled by the access
  // size with scale_offset.
  int32_t imm = 0;
  uint32_t soff = 0;
  const bool use_soff = v("soffset") || v("both") || v("soffset_m0") || v("scale_offset");
  const bool use_imm = !v("soffset");
  const int32_t amask = ~static_cast<int32_t>(salign - 1);
  if (use_imm)
    imm = rng.chance(30) ? 0 : static_cast<int32_t>(rng.below(0x40)) & amask;
  if (v("neg"))
    imm = -static_cast<int32_t>(salign + (rng.below(0x40) & ~3u)) & amask;
  const uint32_t scale = v("scale_offset") ? bytes : 1;
  if (use_soff)
    soff = v("scale_offset") ? rng.below(0x10) : rng.below(0x20) & static_cast<uint32_t>(amask);
  const uint64_t reg_part = uint64_t{soff} * scale;
  uint64_t base = addr - static_cast<int64_t>(imm) - reg_part;
  if (v("misaligned")) // SMEM drops the low address bits below min(size, 4)
    base += 1 + rng.below(3);
  if (in.smem_buffer) {
    // V# in s[8:11]: base, NUM_RECORDS, STRIDE (buffer_stride: bound = NUM_RECORDS * STRIDE).
    uint64_t nrec = v("oob") ? static_cast<uint32_t>(imm + reg_part) + rng.below(2 * bytes)
                             : 0x10000;
    uint32_t stride = 0;
    if (v("buffer_stride")) {
      stride = 2 + rng.below(4);
      nrec = (static_cast<uint32_t>(imm + reg_part) + bytes) / stride + rng.below(2);
    }
    const unsigned rs = v("sbase_misaligned") ? kSrsrcOdd : kSrsrc;
    st.sgpr[rs] = static_cast<uint32_t>(base);
    st.sgpr[rs + 1] = (static_cast<uint32_t>(base >> 32) & 0x01ffffffu) |
                      (static_cast<uint32_t>(nrec & 0x7f) << 25);
    st.sgpr[rs + 2] = static_cast<uint32_t>(nrec >> 7);
    st.sgpr[rs + 3] = static_cast<uint32_t>((nrec >> 39) & 0x3f) | ((stride & 0x3fff) << 12);
    decl_s("sbase", "in", rs, 4);
    enc["sbase"] = rs / 2;
  } else {
    st.sgpr[kSbase] = static_cast<uint32_t>(base);
    st.sgpr[kSbase + 1] = static_cast<uint32_t>(base >> 32);
    decl_s("sbase", "in", kSbase, 2);
    enc["sbase"] = kSbase / 2;
  }
  if (v("soffset_m0")) {
    st.f.m0 = soff;
    enc["soffset"] = kSM0;
    decl_f("soffset", "m0");
  } else if (use_soff) {
    st.sgpr[kSoff] = soff;
    enc["soffset"] = kSoff;
    decl_s("soffset", "in", kSoff, 1);
  } else {
    enc["soffset"] = kSNull;
  }
  enc["ioffset"] = static_cast<uint32_t>(imm);
  enc["scale_offset"] = v("scale_offset") ? 1 : 0;
  script();
  unsigned sd = kSdata;
  if (v("alias"))
    sd = in.smem_buffer ? kSrsrc : kSbase;
  if (v("sdata_misaligned"))
    sd = kSdataOdd[k % std::size(kSdataOdd)];
  if (v("cache_bits")) {
    enc["scope"] = rng.below(4);
    enc["th"] = rng.below(4);
  }
  if (sd + dregs > kSgprCount)
    return fail("sdata beyond the SGPRs");
  decl_s("sdata", "out", sd, dregs);
  enc["sdata"] = sd;
  return true;
}

// ---------------------------------------------------------------- VIMAGE tensor DMA

bool Builder::build_tensor() {
  FullState &st = c.pre;
  set_exec(rng.u32() | 1u);
  if (v("tensor_window")) {
    c.mem.lds_base = 0x4000;
    c.mem.lds_size = 0x2000;
  }
  // A dense 2D tile (CDNA5 ISA 10.11.4): D0 in s[40:43], D1 in s[48:55], D2/D3 NULL.
  const uint32_t data_size = v("tensor") ? k % 4 : rng.below(4);
  const uint32_t esz = 1u << data_size;
  uint32_t tile0 = 1 + rng.below(16), tile1 = 1 + rng.below(8);
  uint32_t dim0 = tile0 + rng.below(4), dim1 = tile1 + rng.below(4);
  if (v("tensor_oob")) { // the tile reaches past the tensor in dimension k % 2
    if (k % 2 == 0)
      dim0 = std::max(1u, tile0 / 2);
    else
      dim1 = std::max(1u, tile1 / 2);
  }
  const uint32_t stride0 = dim0 + rng.below(8); // row pitch in elements
  const uint64_t extent = (uint64_t{dim1} * stride0 + dim0) * esz;
  uint64_t gbase = kGlobalBase + kPage * rng.below(4) + (rng.below(0x400) & ~(esz - 1));
  if (v("tensor_fault"))
    gbase = kGlobalBase + kHolePage * kPage - (extent / 2 & ~uint64_t{esz - 1});
  uint32_t lds_rel = rng.below(c.mem.lds_size / 2) & ~3u;
  if (v("tensor_lds_oob"))
    lds_rel = c.mem.lds_size - ((tile0 * tile1 * esz) / 2 & ~3u);
  std::array<uint32_t, 4> d0{};
  std::array<uint32_t, 8> d1{};
  d0[0] = v("tensor_null") ? 0 : 1; // count
  d0[1] = lds_rel;
  d0[2] = static_cast<uint32_t>(gbase);
  d0[3] = static_cast<uint32_t>(gbase >> 32) & 0x01ffffffu;
  auto put = [&d1](unsigned bit, unsigned n, uint64_t x) {
    for (unsigned i = 0; i < n; ++i)
      if (x >> i & 1)
        d1[(bit + i) / 32] |= 1u << ((bit + i) % 32);
  };
  put(16, 2, data_size);
  put(48, 32, dim0);
  put(80, 32, dim1);
  put(112, 16, tile0);
  put(128, 16, tile1);
  put(160, 48, stride0);
  for (unsigned i = 0; i < 4; ++i)
    st.sgpr[kTensorD0 + i] = d0[i];
  for (unsigned i = 0; i < 8; ++i)
    st.sgpr[kTensorD1 + i] = d1[i];
  decl_s("vaddr0", "in", kTensorD0, 4);
  decl_s("vaddr1", "in", kTensorD1, 8);
  enc["vaddr0"] = kTensorD0;
  enc["vaddr1"] = kTensorD1;
  enc["vaddr2"] = kSNull;
  enc["vaddr3"] = kSNull;
  script();
  return true;
}

} // namespace

std::vector<Sched> schedule(const PlanClass &pc) {
  const Info in = info_of(pc);
  std::vector<Sched> out;
  auto add = [&](const std::string &label, int mode = 7) { out.push_back({label, mode}); };
  auto msb = [&]() {
    if (!has_vgpr_operand(in))
      return;
    for (unsigned i = 0; i < 4; ++i)
      add("msb/" + std::to_string(i));
    if (has_span_operand(in))
      add("msb_span");
  };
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
    add("alias");
    if (in.vdst)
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
  if (in.enc == "VDS") {
    add("basic/0");
    add("basic/1");
    add("full");
    add("exec_zero");
    add("single");
    add("same_addr");
    add("pairs");
    add("contig");
    if (in.esize >= 2)
      add("misaligned");
    add("window");
    add("oob/0");
    add("oob/1");
    add("wrap");
    if (in.vdst || in.data)
      add("alias");
    if (in.ds2)
      add("ds2_same");
    if (in.transpose)
      add("exec_partial");
    msb();
    fp_modes();
  } else if (in.enc == "VGLOBAL" && (in.async_load || in.async_store)) {
    add("async/0");
    add("async/1");
    add("full");
    add("saddr");
    add("exec_zero");
    add("single");
    add("window");
    add("lds_oob");
    add("lds_wrap");
    if (in.esize >= 2) {
      add("page_cross");
      add("misaligned");
    }
    add("fault_hole");
    add("fault_unmapped");
    if (in.async_store)
      add("fault_ro");
    add("retry");
    add("inject_fault/0");
    add("cache_bits");
    msb();
    if (in.cluster_async) {
      add("mcast/0");
      add("mcast/1");
      for (unsigned i = 0; i < 4; ++i)
        add("gate_deferred/" + std::to_string(i));
    }
  } else if (in.enc == "VGLOBAL" && in.global_addtid) {
    add("addtid/0");
    add("addtid/1");
    add("full");
    add("exec_zero");
    add("single");
    add("fault_hole");
    add("retry");
    add("inject_fault/0");
    add("cache_bits");
    add("global_neg");
    msb();
  } else if (in.enc == "VGLOBAL") {
    add("global/0");
    add("global/1");
    add("full");
    add("global_saddr/0");
    add("global_saddr/1");
    add("global_neg");
    add("global_bigoff");
    add("scale_offset");
    if (in.block) {
      add("block_m0/0");
      add("block_m0/1");
    }
    if (in.transpose)
      add("exec_partial");
    common_global();
    msb();
    fp_modes();
  } else if (in.enc == "VFLAT") {
    add("flat_global/0");
    add("flat_global/1");
    add("full");
    add("flat_saddr/0");
    add("flat_saddr/1");
    add("global_neg");
    add("flat_lds/0");
    add("flat_lds/1");
    add("flat_dds");
    add("flat_private/0");
    add("flat_private/1");
    add("flat_mixed/0");
    add("flat_mixed/1");
    add("flat_null");
    common_global();
    msb();
    fp_modes();
  } else if (in.enc == "VSCRATCH") {
    add("scratch_vaddr/0");
    add("scratch_vaddr/1");
    add("full");
    add("scratch_saddr");
    add("scratch_both");
    add("scratch_neg");
    add("scratch_oob");
    add("scale_offset");
    add("exec_zero");
    add("single");
    if (in.esize >= 2)
      add("misaligned");
    add("retry");
    add("retry2");
    add("inject_fault/0");
    add("inject_fault/1");
    add("alias");
    if (in.vdst)
      add("dst_unowned");
    if (in.store)
      add("same_addr");
    add("cache_bits");
    if (in.block) {
      add("block_m0/0");
      add("block_m0/1");
    }
    msb();
  } else if (in.enc == "VBUFFER") {
    add("basic/0");
    add("basic/1");
    add("full");
    add("raw");
    add("offen");
    add("idxen");
    add("both");
    add("soffset_null");
    add("soffset_m0");
    add("oob/0");
    add("oob/1");
    add("oob_index");
    add("oob_select");
    add("stride_scale/0");
    add("stride_scale/1");
    add("swizzle/0");
    add("swizzle/1");
    add("type_nonbuffer");
    add("neg_ioffset");
    if (!in.atomic && in.esize >= 8)
      add("raw_cross");
    if (in.load)
      add("tfe");
    common_global();
    msb();
    fp_modes();
  } else if (in.enc == "SMEM") {
    add("imm/0");
    add("imm/1");
    add("soffset");
    add("both");
    add("soffset_m0");
    add("neg");
    if (!in.smem_buffer)
      add("scale_offset");
    add("misaligned");
    add("alias");
    add("retry");
    add("inject_fault/0");
    add("cache_bits");
    add("page_cross");
    add("fault_hole");
    add("fault_unmapped");
    if (in.smem_buffer) {
      add("oob/0");
      add("oob/1");
      add("buffer_stride");
    }
    // Misaligned data / descriptor tuples (MISALIGNED_SCALAR_DATA, smem.cpp:74,112): last, so
    // the earlier cases keep their record indices.
    if (regs_of(in.sdata) >= 2) {
      add("sdata_misaligned/0");
      add("sdata_misaligned/1");
    }
    if (in.smem_buffer)
      add("sbase_misaligned");
  } else if (in.tensor) {
    for (unsigned i = 0; i < 4; ++i)
      add("tensor/" + std::to_string(i));
    add("tensor_oob/0");
    add("tensor_oob/1");
    add("tensor_null");
    add("tensor_fault");
    add("tensor_lds_oob");
    add("tensor_window");
    add("tensor_retry");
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
