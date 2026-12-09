// SPDX-License-Identifier: MIT
/// @file memrec.h
/// @brief O1 memory recorder for gfx1250 (cdna5; lean-rj-isa plan §3 O1, Phase 8): shared
/// types.
///
/// One record = one execution of one encoded gfx1250 memory instruction on a one-wave (wave32)
/// compute unit whose wave owns a sparse identity address space (MemModel), an LDS window and
/// per-lane scratch, from a full pre-state (seeded register and memory backgrounds plus
/// overrides) to a full post-state. Self-contained: it shares no sources with the cdna4 memory
/// recorder (oracle/isarec/mem) or the ALU recorders, so every corpus identity moves
/// independently. The record is the cdna4 memory record with the gfx1250 register shapes
/// (docs/memory_oracle.md, "cdna5 (gfx1250)").
#pragma once

#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <tuple>
#include <vector>

namespace memrec {

inline constexpr unsigned kSgprBlock = 128; ///< SGPR storage words per wave slot
inline constexpr unsigned kSgprCount = 106; ///< architectural SGPRs s0..s105
inline constexpr unsigned kVgprBlock = 1024; ///< v0..v1023 (four 256-register MSB banks)
inline constexpr unsigned kLanes = 32;       ///< gfx1250 is wave32 only
inline constexpr uint64_t kCodePc = 0x100000;
inline constexpr uint64_t kTba = 0x200000, kTma = 0x300000;
inline constexpr uint32_t kSNop = 0xbf800000u;
inline constexpr uint64_t kPage = 4096;

// ---- the address space (identity VM, sparse pages) ----

/// Global data: 16 pages from kGlobalBase. Page kHolePage is unmapped; page kReadOnlyPage is
/// mapped read-only; every other page is read/write. Pages from kGlobalBase + 16 pages up are
/// unmapped.
inline constexpr uint64_t kGlobalBase = 0x0000000100000000ull;
inline constexpr unsigned kGlobalPages = 16;
inline constexpr unsigned kHolePage = 9;
inline constexpr unsigned kReadOnlyPage = 13;
/// Per-lane scratch (FLAT_SCRATCH points here): 32 read/write pages, swizzled by dword for
/// wave32 (base + (offset / 4) * 128 + lane * 4 + offset % 4), so 4 KiB of private space per
/// lane. gfx1250 FLAT reaches it through the lane-encoded private form (address bits 56:52 are
/// the lane).
inline constexpr uint64_t kScratchBase = 0x0000000200000000ull;
inline constexpr unsigned kScratchPages = 32;
/// FLAT shared aperture (wave apertures, override on): 4 GiB; offsets with bit 31 set are the
/// distributed (DDS) half on gfx1250. The private aperture is configured as on cdna4 but
/// gfx1250 FLAT does not use it.
inline constexpr uint64_t kSharedApertureBase = 0x0000100000000000ull;
inline constexpr uint64_t kSharedApertureLimit = 0x00001000ffffffffull;
inline constexpr uint64_t kPrivateApertureBase = 0x0000200000000000ull;
inline constexpr uint64_t kPrivateApertureLimit = 0x00002000ffffffffull;
inline constexpr uint32_t kVmid = 9;
inline constexpr uint32_t kLdsBytes = 64 * 1024; ///< the CU's LDS

struct PageRun {
  uint64_t base;
  unsigned pages;
  const char *perm; ///< "rw", "r", "rx"
};
/// Mapped page runs in address order (the record's mem.layout.pages).
std::vector<PageRun> page_runs();

/// SplitMix64 finalizer (Vigna), as isarec::splitmix64 and RjIsaTest/O1/Background.lean.
inline uint64_t splitmix64(uint64_t x) {
  uint64_t z = x + 0x9e3779b97f4a7c15ull;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}

/// Register background (the cdna5 ALU record scheme): SGPR i -> i, TTMP i -> 0x100 + i,
/// VGPR r lane l -> 0x10000 + 32 r + l; the word is the low 32 bits of splitmix64(seed + key).
inline uint32_t background(uint64_t seed, uint64_t key) {
  return static_cast<uint32_t>(splitmix64(seed + key));
}
inline uint64_t bg_key_sgpr(unsigned i) { return i; }
inline uint64_t bg_key_ttmp(unsigned i) { return 0x100 + i; }
inline uint64_t bg_key_vgpr(unsigned r, unsigned l) { return 0x10000 + uint64_t{r} * kLanes + l; }

/// Memory background: dword w of global memory (byte address 4w) has key 2^62 + w, dword w of
/// the CU's LDS has key 2^63 + w; byte k of a dword is bits [8k+7:8k]. Code pages (kCodePc,
/// kTba, kTma) hold s_nop everywhere except the recorded words at kCodePc.
inline constexpr uint64_t kMemKey = 1ull << 62, kLdsKey = 1ull << 63;
inline uint8_t mem_background(uint64_t seed, uint64_t addr) {
  return static_cast<uint8_t>(background(seed, kMemKey + (addr >> 2)) >> (8 * (addr & 3)));
}
inline uint8_t lds_background(uint64_t seed, uint32_t off) {
  return static_cast<uint8_t>(background(seed, kLdsKey + (off >> 2)) >> (8 * (off & 3)));
}

struct Rng {
  uint64_t s;
  explicit Rng(uint64_t seed) : s(seed) {}
  uint64_t next() {
    s += 0x9e3779b97f4a7c15ull;
    uint64_t z = s;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
  }
  uint32_t u32() { return static_cast<uint32_t>(next() >> 32); }
  uint32_t below(uint32_t n) { return static_cast<uint32_t>((next() >> 32) % n); }
  bool chance(unsigned percent) { return below(100) < percent; }
};

// ---- plan (tools/isarec/gen_mem_cdna5.py writes it) ----

struct PlanOperand {
  std::string name, dir, type;
  unsigned size = 32;
  std::string format;
  bool implicit = false;
};

struct PlanClass {
  unsigned id = 0;
  std::string cls, mnemonic, encoding;
  int opcode = -1;
  std::string family; ///< shard family (encoding; VGLOBAL async/LDS forms are VGLOBAL_LDS)
  std::string state;  ///< VectorMemState | ScalarMemState | TensorDmaState
  std::string atomic; ///< atomic op name or -
  int is_load = -1;   ///< 1 load, 0 store, -1 atomic/unknown
  bool fp = false;    ///< FP atomic (semantics modes matter)
  std::vector<PlanOperand> operands;
};

std::vector<PlanClass> read_plan(const std::string &path, std::string &error);

// ---- wave state (as the cdna5 ALU recorder) ----

struct Frame {
  uint64_t pc = kCodePc;
  uint64_t exec = ~uint64_t{0}; ///< raw 64 bits (EXEC_HI is kept but not a lane mask)
  uint64_t vcc = 0;             ///< raw 64 bits
  uint32_t m0 = 0;
  uint32_t status = 0;
  uint32_t mode = 0;
  uint32_t trapsts = 0;
  uint64_t flat_scratch = 0;
  uint64_t vgpr_write_mask = 0xffffffffull;
  uint32_t trap_ctrl = 0;           ///< Wavefront::gfx12_trap_ctrl_raw
  uint32_t excp_flag_user_extra = 0; ///< Wavefront::gfx12_excp_flag_user_extra_raw
  uint32_t xnack_state_priv = 0;    ///< Wavefront::gfx1250_xnack_state_priv_raw
  uint32_t xnack_mask = 0;          ///< Wavefront::gfx1250_xnack_mask_raw
  uint32_t sched_mode = 0;          ///< Wavefront::wave_sched_mode_raw
  bool operator==(const Frame &) const = default;
};

struct WaveMisc {
  uint8_t run = 1;
  uint32_t sleep_cycles = 0;
  std::array<uint8_t, 10> wait{};
  std::array<uint8_t, 10> wait_target{};
  bool in_trap_handler = false;
  uint32_t trap_id = 0;
  uint32_t trap_saved_status = 0;
  uint64_t trap_saved_exec = 0;
  uint32_t pending_alu = 0;
  uint8_t end_reason = 0;
  bool self_halted = false;
  bool setreg_msb_hazard = false; ///< Wavefront::setreg_vgpr_msb_hazard
  bool operator==(const WaveMisc &) const = default;
};

struct FullState {
  Frame f;
  std::array<uint32_t, 16> ttmp{};
  std::array<uint32_t, kSgprBlock> sgpr{};
  std::vector<uint32_t> vgpr = std::vector<uint32_t>(size_t{kVgprBlock} * kLanes);
  WaveMisc w;
  uint32_t &v(unsigned r, unsigned l) { return vgpr[size_t{r} * kLanes + l]; }
  uint32_t v(unsigned r, unsigned l) const { return vgpr[size_t{r} * kLanes + l]; }
};

void fill_background(FullState &s, uint64_t seed);

struct SliceLoc {
  char cls = 's'; ///< 's' SGPR, 'v' VGPR (v0..v1023: bank b register r = v(256 b + r)),
                  ///< 't' TTMP, 'f' frame scalar
  unsigned index = 0;
  std::string frame;
};
inline SliceLoc sgpr_loc(unsigned i) { return {'s', i, ""}; }
inline SliceLoc vgpr_loc(unsigned i) { return {'v', i, ""}; }
inline SliceLoc frame_loc(const char *k) { return {'f', 0, k}; }

struct DeclOperand {
  std::string name, dir;
  std::string kind; ///< sgpr vgpr imm frame
  std::vector<SliceLoc> locs;
  std::string value;
};

struct WaveConfig {
  unsigned sgprs = kSgprCount, vgprs = kVgprBlock, accum = 0;
};

/// The memory side of a case.
struct MemSetup {
  uint32_t lds_base = 0, lds_size = kLdsBytes; ///< the wave's LDS window
  /// Global-memory overrides on top of the background, address -> bytes.
  std::map<uint64_t, std::vector<uint8_t>> init;
  /// LDS overrides (CU byte offset -> bytes).
  std::map<uint32_t, std::vector<uint8_t>> lds_init;
  /// Injected backing responses: data access index (0-based, code fetches excluded) -> outcome
  /// ("unavailable", "faulted"); every other access completes.
  std::map<unsigned, std::string> script;
  uint32_t scratch_lane_size = 2048; ///< Wavefront::scratch_lane_size
};

/// The deferred cluster-multicast gate (CLUSTER_LOAD_ASYNC_TO_LDS_*): the wave's cluster
/// placement, cluster operations returning the issuing workgroup as its own LDS target, and a
/// recorder-owned multicast engine that defers every submitted transaction until the recorder
/// delivers it.
struct Gate {
  bool on = false;
  uint32_t rank = 0, size = 1;
};

struct Case {
  uint64_t seed = 0;
  std::string boundary = "issue"; ///< callback | issue
  int mode = 7;
  std::string control;
  WaveConfig cfg;
  std::vector<uint32_t> words;
  std::vector<uint32_t> tail; ///< code words after the instruction (gate cases)
  FullState pre;
  std::vector<DeclOperand> decl;
  MemSetup mem;
  Gate gate;
  bool trap_handler = true;
  unsigned max_steps = 4; ///< issue: step() calls while the wave stays in VM_RETRY
};

} // namespace memrec
