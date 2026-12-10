// SPDX-License-Identifier: MIT
/// @file rec.h
/// @brief O2 region recorder for gfx1250 (cdna5; lean-rj-isa plan §3 O2, Phase 8): shared types.
///
/// One record = one run of a region (encoded gfx1250 instructions at kCodePc) on a fresh one-wave
/// (wave32) compute unit, `ComputeUnitCore::step()` after `step()` until the wave halts, is
/// cancelled, or the step budget runs out. Self-contained: it shares no sources with the gfx950
/// region recorder (oracle/region/rec), so each corpus identity moves independently. The address
/// space, register shapes and backgrounds are the gfx1250 O1 memory recorder's
/// (oracle/isarec/mem/cdna5/memrec.h); the trap handler's words sit at kTba as in the gfx950
/// region recorder. docs/machine.md ("O2 region oracle, cdna5") describes the record format.
#pragma once

#include <array>
#include <cstdint>
#include <map>
#include <string>
#include <vector>

namespace regionrec5 {

inline constexpr unsigned kSgprBlock = 128;  ///< SGPR storage words per wave slot
inline constexpr unsigned kSgprCount = 106;  ///< architectural SGPRs s0..s105
inline constexpr unsigned kVgprBlock = 1024; ///< v0..v1023 (four 256-register MSB banks)
inline constexpr unsigned kLanes = 32;       ///< gfx1250 is wave32 only
inline constexpr uint64_t kCodePc = 0x100000;
inline constexpr uint64_t kTba = 0x200000, kTma = 0x300000;
inline constexpr uint32_t kSNop = 0xbf800000u;
inline constexpr uint64_t kPage = 4096;

// The address space: the gfx1250 O1 memory recorder's (oracle/isarec/mem/cdna5/memrec.h).
inline constexpr uint64_t kGlobalBase = 0x0000000100000000ull;
inline constexpr unsigned kGlobalPages = 16;
inline constexpr unsigned kHolePage = 9;
inline constexpr unsigned kReadOnlyPage = 13;
inline constexpr uint64_t kScratchBase = 0x0000000200000000ull;
inline constexpr unsigned kScratchPages = 32;
inline constexpr uint64_t kSharedApertureBase = 0x0000100000000000ull;
inline constexpr uint64_t kSharedApertureLimit = 0x00001000ffffffffull;
inline constexpr uint64_t kPrivateApertureBase = 0x0000200000000000ull;
inline constexpr uint64_t kPrivateApertureLimit = 0x00002000ffffffffull;
inline constexpr uint32_t kVmid = 9;
inline constexpr uint32_t kLdsBytes = 64 * 1024;

struct PageRun {
  uint64_t base;
  unsigned pages;
  const char *perm; ///< "rw", "r", "rx"
};
std::vector<PageRun> page_runs();

inline uint64_t splitmix64(uint64_t x) {
  uint64_t z = x + 0x9e3779b97f4a7c15ull;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}
/// Register background (the cdna5 O1 scheme): SGPR i -> i, TTMP i -> 0x100 + i, VGPR r lane l ->
/// 0x10000 + 32 r + l; the word is the low 32 bits of splitmix64(seed + key).
inline uint32_t background(uint64_t seed, uint64_t key) {
  return static_cast<uint32_t>(splitmix64(seed + key));
}
inline constexpr uint64_t kMemKey = 1ull << 62, kLdsKey = 1ull << 63;
inline uint8_t mem_background(uint64_t seed, uint64_t addr) {
  return static_cast<uint8_t>(background(seed, kMemKey + (addr >> 2)) >> (8 * (addr & 3)));
}
inline uint8_t lds_background(uint64_t seed, uint32_t off) {
  return static_cast<uint8_t>(background(seed, kLdsKey + (off >> 2)) >> (8 * (off & 3)));
}

struct Frame {
  uint64_t pc = kCodePc;
  uint64_t exec = ~uint64_t{0}; ///< raw 64 bits (EXEC_HI is kept but not a lane mask)
  uint64_t vcc = 0;             ///< raw 64 bits
  uint32_t m0 = 0;
  uint32_t status = 0;
  uint32_t mode = 0; ///< MODE[19:12] holds the VGPR-MSB banks
  uint32_t trapsts = 0;
  uint64_t flat_scratch = 0;
  uint64_t vgpr_write_mask = 0xffffffffull;
  uint32_t trap_ctrl = 0;            ///< Wavefront::gfx12_trap_ctrl_raw
  uint32_t excp_flag_user_extra = 0; ///< Wavefront::gfx12_excp_flag_user_extra_raw
  uint32_t xnack_state_priv = 0;     ///< Wavefront::gfx1250_xnack_state_priv_raw
  uint32_t xnack_mask = 0;           ///< Wavefront::gfx1250_xnack_mask_raw
  uint32_t sched_mode = 0;           ///< Wavefront::wave_sched_mode_raw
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
  bool debug_halted = false;        ///< stopped for the debugger (S_SETHALT, S_SENDMSGHALT)
  bool trap_interrupt_sent = false; ///< the trap handler issued MSG_INTERRUPT
  bool debug_single_step = false;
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

/// Every register word from the background of @p seed.
void fill_background(FullState &s, uint64_t seed);

struct MemSetup {
  uint32_t lds_base = 0, lds_size = kLdsBytes;
  std::map<uint64_t, std::vector<uint8_t>> init;     ///< global overrides
  std::map<uint32_t, std::vector<uint8_t>> lds_init; ///< LDS overrides
  std::map<unsigned, std::string> script;            ///< data access index -> outcome
  uint32_t scratch_lane_size = 2048;
};

/// A counter completion outside the wave (`Wavefront::release_wait_counter`) before a step.
struct Release {
  unsigned step = 0;
  std::string counter; ///< vmcnt lgkmcnt expcnt vscnt loadcnt storecnt dscnt kmcnt tensorcnt
                       ///< asynccnt samplecnt bvhcnt
};

/// The cluster of a case: the wave's placement (`Wavefront::set_cluster_info`), ClusterOperations
/// whose `lds_targets` returns one target per selected rank below the size (the issuing rank is
/// this CU's workgroup, the others have no CU), and a recorder-owned multicast engine that holds
/// every submitted transaction (`Deferred`) until a delivery step.
struct Cluster {
  bool on = false;
  uint32_t rank = 0, size = 1;
  std::vector<unsigned> deliver; ///< before these steps: deliver and complete every held one
};

struct Case {
  std::string id;     ///< region/variant/seed
  std::string region; ///< region name
  uint64_t seed = 0;
  int mode = 7;
  unsigned sgprs = kSgprCount, vgprs = kVgprBlock, accum = 0;
  std::vector<uint32_t> words;   ///< the region at kCodePc
  std::vector<uint32_t> handler; ///< the trap handler at kTba
  bool trap_handler = true;
  unsigned budget = 256;
  std::vector<Release> releases;
  Cluster cluster;
  FullState pre;
  std::vector<std::string> locs; ///< declared pre-slice locations (s3, t2, v1)
  MemSetup mem;
};

} // namespace regionrec5
