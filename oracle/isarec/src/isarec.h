// SPDX-License-Identifier: MIT
/// @file isarec.h
/// @brief O1 per-instruction recorder (lean-rj-isa, plan §3 O1): shared types.
///
/// One record = one execution of one encoded gfx950 instruction on a one-wave compute unit,
/// from a full pre-state (a seeded background plus explicit overrides) to a full post-state.
/// See oracle/isarec/README.md for the record format.
#pragma once

#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <tuple>
#include <vector>

namespace isarec {

inline constexpr unsigned kSgprBlock = 112; ///< gfx950 physical SGPR block (default sgprs_per_wf)
inline constexpr unsigned kVgprBlock = 512; ///< gfx950 unified VGPR block (256 VGPRs + 256 AGPRs)
inline constexpr unsigned kLanes = 64;
inline constexpr unsigned kAgprBase = 256;
inline constexpr uint64_t kCodePc = 0x100000; ///< PC of the recorded instruction (callback and issue)

/// SplitMix64 finalizer (Vigna); the same function is implemented in RjIsaTest/O1/Background.lean.
inline uint64_t splitmix64(uint64_t x) {
  uint64_t z = x + 0x9e3779b97f4a7c15ull;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}

/// Background cell keys: SGPR i -> i, TTMP i -> 0x100 + i, VGPR r lane l -> 0x10000 + 64 r + l.
inline uint32_t background(uint64_t seed, uint64_t key) {
  return static_cast<uint32_t>(splitmix64(seed + key));
}
inline uint64_t bg_key_sgpr(unsigned i) { return i; }
inline uint64_t bg_key_ttmp(unsigned i) { return 0x100 + i; }
inline uint64_t bg_key_vgpr(unsigned r, unsigned l) { return 0x10000 + uint64_t{r} * kLanes + l; }

/// Deterministic stream (SplitMix64 state).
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
  /// Uniform in [0, n) (n > 0).
  uint32_t below(uint32_t n) { return static_cast<uint32_t>((next() >> 32) % n); }
  bool chance(unsigned percent) { return below(100) < percent; }
};

// ---- plan (tools/isarec/gen.py writes it from forms.jsonl + execspec.jsonl) ----

struct PlanOperand {
  std::string name;
  std::string dir;  ///< in | out | - (unknown in the inventory)
  std::string type; ///< OPR_*
  unsigned size = 32;
  std::string format; ///< FMT_* or -
  bool implicit = false;
};

struct PlanClass {
  unsigned id = 0;
  std::string cls, mnemonic, encoding, ir_encoding; ///< ir_encoding "-" for the VOP3PX2 pair
  int opcode = -1;
  std::string kind, other_kind; ///< forms.jsonl kind / other_kind
  std::string modifier;         ///< dpp | sdwa | dpp+sdwa | -
  std::string family;           ///< shard family
  std::vector<PlanOperand> operands;
  std::vector<std::string> implicit; ///< frame locations the body reads or writes (execspec scan)
  std::vector<int> rejected_modes;   ///< modes the routes matrix marks rejected for this class
  bool fp = false;                   ///< has an FP operand format
  std::vector<std::string> budget;   ///< extra case budgets (tools/isarec/gen.py BUDGETS)
};

std::vector<PlanClass> read_plan(const std::string &path, std::string &error);

// ---- full wave state (what load() writes and capture() reads) ----

/// Wave-owned scalar state. Field names are the record's frame keys.
struct Frame {
  uint64_t pc = kCodePc;
  uint64_t exec = ~uint64_t{0};
  uint64_t vcc = 0;
  uint32_t m0 = 0;
  uint32_t status = 0;
  uint32_t mode = 0;
  uint32_t trapsts = 0;
  uint64_t flat_scratch = 0;
  uint64_t vgpr_write_mask = ~uint64_t{0};
  bool operator==(const Frame &) const = default;
};

/// Wave execution state outside the storage cells (Lean: run, sleep, wait, trap, ...).
struct WaveMisc {
  uint8_t run = 1; ///< WfState (1 RUNNING)
  uint32_t sleep_cycles = 0;
  /// WaitCounters and WaitTarget, in the order vmcnt lgkmcnt expcnt vscnt dscnt kmcnt tensorcnt
  /// asynccnt samplecnt bvhcnt.
  std::array<uint8_t, 10> wait{};
  std::array<uint8_t, 10> wait_target{};
  bool in_trap_handler = false;
  uint32_t trap_id = 0;
  uint32_t trap_saved_status = 0;
  uint64_t trap_saved_exec = 0;
  uint32_t pending_alu = 0;
  uint8_t end_reason = 0;
  bool self_halted = false;
  bool debug_halted = false;        ///< stopped by the debugger (S_SETHALT, S_SENDMSGHALT, RFE)
  bool trap_interrupt_sent = false; ///< the trap handler issued MSG_INTERRUPT
  bool debug_single_step = false;
  bool operator==(const WaveMisc &) const = default;
};

struct FullState {
  Frame f;
  std::array<uint32_t, 16> ttmp{};
  std::array<uint32_t, kSgprBlock> sgpr{};
  std::vector<uint32_t> vgpr = std::vector<uint32_t>(size_t{kVgprBlock} * kLanes); ///< r*64 + lane
  WaveMisc w;
  uint32_t &v(unsigned r, unsigned l) { return vgpr[size_t{r} * kLanes + l]; }
  uint32_t v(unsigned r, unsigned l) const { return vgpr[size_t{r} * kLanes + l]; }
};

/// Fill every storage cell from the background seed.
void fill_background(FullState &s, uint64_t seed);

// ---- one generated case ----

/// A register location of the declared slice.
struct SliceLoc {
  char cls = 's'; ///< 's' SGPR, 'v' VGPR (AGPR n = 256 + n), 't' TTMP, 'f' frame scalar
  unsigned index = 0;
  std::string frame; ///< frame key for cls 'f'
  bool operator<(const SliceLoc &o) const {
    return std::tie(cls, index, frame) < std::tie(o.cls, o.index, o.frame);
  }
  bool operator==(const SliceLoc &o) const = default;
};

struct DeclOperand {
  std::string name, dir;
  std::string kind; ///< sgpr vgpr ttmp special const literal imm implicit
  std::vector<SliceLoc> locs;
  std::string value; ///< const/literal/imm value (hex), special name
};

struct WaveConfig {
  unsigned sgprs = 102, vgprs = 512, accum = 256;
  bool operator==(const WaveConfig &) const = default;
};

struct Case {
  uint64_t seed = 0; ///< per-record seed: background and value streams
  std::string boundary = "callback";
  int mode = 7; ///< rj-arith semantics mode
  std::string control;
  WaveConfig cfg;
  std::vector<uint32_t> words;
  FullState pre;      ///< full pre-state (background + overrides)
  std::vector<DeclOperand> decl;
  std::vector<std::string> implicit;
  /// The generator writes values only into declared locations, so the full pre-state is the
  /// background plus the pre-slice (every declared location's value) plus the frame.
  bool trap_handler = false; ///< issue boundary: a trap handler (TBA) is configured
};

} // namespace isarec
