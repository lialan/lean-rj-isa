// SPDX-License-Identifier: MIT
/// @file isarec.h
/// @brief O1 per-instruction recorder for gfx1250 (cdna5): shared types.
///
/// One record = one execution of one encoded gfx1250 instruction on a one-wave compute unit,
/// from a full pre-state (a seeded background plus explicit overrides) to a full post-state.
/// Self-contained: it shares no sources with the cdna4 recorder (oracle/isarec/src/*.cpp|h), so
/// the frozen cdna4 corpus identity does not move. The record format is the cdna4 one
/// (oracle/isarec/README.md) plus the cdna5 additions of its "cdna5 (gfx1250)" section: wave32
/// VGPRs, 1,024 VGPRs in four VGPR-MSB banks, the gfx12 wave registers (TRAP_CTRL, ...), the
/// setreg VGPR-MSB hazard latch and multi-instruction gate witnesses.
#pragma once

#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <tuple>
#include <vector>

namespace isarec5 {

/// The CU's real `sgprs_per_wf` on gfx1250 (config_loader.cpp default_sgprs_per_wf(Cdna5)):
/// the physical SGPR block of one wave slot.
inline constexpr unsigned kSgprBlock = 128;
/// SGPRs a gfx1250 wave addresses (RdnaIsaBase::MAX_SGPRS_PER_WF): s0..s105.
inline constexpr unsigned kMaxSgprs = 106;
/// The wave's VGPR block (default `vgprs_per_wf` on Cdna5): four 256-register VGPR-MSB banks.
inline constexpr unsigned kVgprBlock = 1024;
inline constexpr unsigned kBankRegs = 256;
/// gfx1250 is wave32 only; a VGPR stores 32 lanes (cdna5::Isa::WF_SIZE_MAX).
inline constexpr unsigned kLanes = 32;
inline constexpr uint64_t kCodePc = 0x100000; ///< PC of the recorded instruction
inline constexpr uint64_t kTba = 0x200000, kTma = 0x300000;
inline constexpr uint32_t kSNop = 0xbf800000u; ///< s_nop 0 (SOPP op 0)
/// MODE[19:12]: the VGPR-MSB selectors, MODE layout dst,src0,src1,src2 at 12,14,16,18
/// (rocjitsu shared/vgpr_msb.h).
inline constexpr unsigned kMsbShift = 12;
inline constexpr uint32_t kMsbMask = 0xffu << kMsbShift;

/// SplitMix64 finalizer (Vigna), the cdna4 recorder's function.
inline uint64_t splitmix64(uint64_t x) {
  uint64_t z = x + 0x9e3779b97f4a7c15ull;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}

/// Background cell keys: SGPR i -> i, TTMP i -> 0x100 + i, VGPR r lane l -> 0x10000 + 32 r + l.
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

// ---- plan (tools/isarec/gen_cdna5.py writes it from forms.jsonl + execspec.jsonl) ----

struct PlanOperand {
  std::string name;
  std::string dir;  ///< in | out | - (unknown in the inventory)
  std::string type; ///< OPR_*
  unsigned size = 32; ///< bits; 0 when the inventory gives an expression (VOP3PX2)
  std::string format; ///< FMT_* or -
  bool implicit = false;
};

struct PlanClass {
  unsigned id = 0;
  std::string cls, mnemonic, encoding, ir_encoding; ///< ir_encoding "-" for VOPD and VOP3PX2
  int opcode = -1;
  std::string kind, other_kind; ///< forms.jsonl kind / other_kind
  std::string modifier;         ///< dpp | dpp+dpp8 | -
  std::string family;           ///< shard family
  std::vector<PlanOperand> operands;
  std::vector<std::string> implicit; ///< frame locations the body reads or writes (execspec scan)
  std::vector<int> rejected_modes;   ///< modes the routes matrix marks rejected for this class
  bool fp = false;                   ///< has an FP operand format
  std::vector<std::string> budget;   ///< extra case budgets (tools/isarec/budgets/cdna5)
};

std::vector<PlanClass> read_plan(const std::string &path, std::string &error);

// ---- full wave state (what load() writes and capture() reads) ----

/// Wave-owned scalar state. Field names are the record's frame keys; the last five are the
/// gfx12/gfx1250 wave registers that have no cdna4 counterpart.
struct Frame {
  uint64_t pc = kCodePc;
  uint64_t exec = 0xffffffffull; ///< raw: EXEC_HI is scalar scratch in wave32
  uint64_t vcc = 0;              ///< raw: VCC_HI is scalar scratch in wave32
  uint32_t m0 = 0;
  uint32_t status = 0;
  uint32_t mode = 0; ///< includes the VGPR-MSB selectors (MODE[19:12])
  uint32_t trapsts = 0;
  uint64_t flat_scratch = 0;
  uint64_t vgpr_write_mask = 0xffffffffull;
  uint32_t trap_ctrl = 0;            ///< WAVE_TRAP_CTRL (gfx12_trap_ctrl_raw)
  uint32_t excp_flag_user_extra = 0; ///< EXCP_FLAG_USER[31:30] (no TRAPSTS slot)
  uint32_t xnack_state_priv = 0;     ///< WAVE_XNACK_STATE_PRIV
  uint32_t xnack_mask = 0;           ///< WAVE_XNACK_MASK
  uint32_t sched_mode = 0;           ///< WAVE_SCHED_MODE
  bool operator==(const Frame &) const = default;
};

/// Wave execution state outside the storage cells.
struct WaveMisc {
  uint8_t run = 1; ///< WfState (1 RUNNING)
  uint32_t sleep_cycles = 0;
  /// WaitCounters and WaitTarget, in the order vmcnt(loadcnt) lgkmcnt expcnt vscnt(storecnt)
  /// dscnt kmcnt tensorcnt asynccnt samplecnt bvhcnt.
  std::array<uint8_t, 10> wait{};
  std::array<uint8_t, 10> wait_target{};
  bool in_trap_handler = false;
  uint32_t trap_id = 0;
  uint32_t trap_saved_status = 0;
  uint64_t trap_saved_exec = 0;
  uint32_t pending_alu = 0;
  uint8_t end_reason = 0;
  bool self_halted = false;
  bool debug_halted = false;
  bool trap_interrupt_sent = false;
  bool debug_single_step = false;
  /// gfx1250: the preceding instruction was an S_SETREG_IMM32_B32 MODE write, so an immediately
  /// following S_SET_VGPR_MSB is dropped (Wavefront::setreg_vgpr_msb_hazard()).
  bool setreg_msb_hazard = false;
  bool operator==(const WaveMisc &) const = default;
};

struct FullState {
  Frame f;
  std::array<uint32_t, 16> ttmp{};
  std::array<uint32_t, kSgprBlock> sgpr{};
  std::vector<uint32_t> vgpr = std::vector<uint32_t>(size_t{kVgprBlock} * kLanes); ///< r*32 + lane
  WaveMisc w;
  uint32_t &v(unsigned r, unsigned l) { return vgpr[size_t{r} * kLanes + l]; }
  uint32_t v(unsigned r, unsigned l) const { return vgpr[size_t{r} * kLanes + l]; }
};

/// Fill every storage cell from the background seed.
void fill_background(FullState &s, uint64_t seed);

// ---- one generated case ----

/// A register location of the declared slice.
struct SliceLoc {
  char cls = 's'; ///< 's' SGPR, 'v' VGPR (physical: 256 * bank + register), 't' TTMP, 'f' frame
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
  unsigned sgprs = kMaxSgprs, vgprs = kVgprBlock, accum = 0;
  bool operator==(const WaveConfig &) const = default;
};

struct Case {
  uint64_t seed = 0; ///< per-record seed: background and value streams
  std::string boundary = "callback"; ///< callback | issue | sequence
  int mode = 7; ///< rj-arith semantics mode
  std::string control;
  WaveConfig cfg;
  std::vector<uint32_t> words; ///< the instruction (sequence: every instruction, in order)
  FullState pre;
  std::vector<DeclOperand> decl;
  std::vector<std::string> implicit;
  bool trap_handler = false; ///< issue boundary: a trap handler (TBA) is configured
  /// sequence boundary: step() calls (one per instruction); every step's state is recorded.
  unsigned steps = 1;
};

} // namespace isarec5
