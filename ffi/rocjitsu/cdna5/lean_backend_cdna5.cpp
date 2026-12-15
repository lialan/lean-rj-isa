// SPDX-License-Identifier: MIT
// Level B adapter for gfx1250 and gfx1251 (cdna5): docs/ffi.md, "Wire version 5", "Shadow mode".
//
// The cdna4 adapter (../lean_backend_cdna4.cpp) on the cdna5 class table: one callback per cdna5
// class (cdna5_adapter_table.inc, generated from inventory/isa/cdna5/forms.jsonl; the ids are
// checked against rocjitsu's cdna5 InstructionExecutionId below). A callback gathers a wire
// version 5 request (the version 4 header with the CU's target, wave32, no AccVGPRs, and the
// register batch with every VGPR at its physical index: the operand's field plus 256 times the
// VGPR-MSB bank of its role, as the native operand accessors resolve it), calls RjIsaFfi's
// rjisa_lean_exec_cdna5 and, by mode:
//   lean    applies a served reply (writes, pending ALU causes, execution error, NaN allowance
//           representatives, the memory request record built into the native request state with
//           ../lean_mem_cdna4.h and attached with set_data, then the events in order, among them
//           the version 5 hazard latch event, arm_setreg_vgpr_msb_hazard) or runs the
//           native callback when Lean does not cover the class, answers "not covered" or "model
//           gap" (batch misses counted), or the record cannot be built (effect_memory);
//   shadow  calls Lean for every instruction; for a served reply snapshots the wave, runs the
//           native callback once (capturing its messages, trap completions and yield request and
//           counting its diagnostics), snapshots again and compares the native result with the
//           snapshot plus Lean's writes, causes and events: every SGPR, VGPR (all four banks) and
//           TTMP word, EXEC, VCC, M0, STATUS, MODE (with the VGPR-MSB bank), TRAPSTS, FLAT_SCRATCH,
//           PC, the pending ALU causes and execution error, the run state, end reason, wait target
//           and counters, sleep count, trap flags, the gfx12 words no served reply writes
//           (TRAP_CTRL, the exception, XNACK and scheduling words, IB_STS2, the VGPR allocation)
//           and the setreg VGPR-MSB hazard latch, which only the version 5 event
//           setreg_vgpr_msb_hazard arms; a native word inside a Lean NaN allowance is an
//           allowed difference, a clock read after the request's sample a clock allowance, any
//           other difference a mismatch, counted and the first N logged replayably. The request
//           the native callback attached is compared field by field with the one built from
//           Lean's record (mem::compare), as the cdna4 adapter does.
// A malformed reply, a rejected request or a write outside the wave is fatal in both modes.
#include "lean_backend_cdna5.h"
#include "lean_backend_access.h"
#include "lean_mem_cdna4.h"

#include "rjisa_runtime.h"
#include "rjisa_wire.hpp"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend.h"
#include "rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.h"
#include "rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h"
#include "rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h"
#include "rocjitsu/isa/arch/amdgpu/shared/scalar_operand_selectors.h"
#include "rocjitsu/isa/arch/amdgpu/shared/vgpr_msb.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/isa/operand.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/register_access.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iterator>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include <unistd.h>

namespace rjisa::cdna5 {
namespace {

namespace rj = ::rocjitsu;
namespace amd = ::rocjitsu::amdgpu;
using Wave = rj::cdna5::Isa::Context;
using rj::RegClass;

constexpr uint16_t kWire = RJISA_EXEC_WIRE_VERSION_CDNA5;

// ---------------------------------------------------------------------------------------------
// Class table

struct ClassInfo {
  const char *cls;
  const char *mnemonic;
  const char *enc;
};

constexpr ClassInfo kClasses[] = {
#define RJISA_CDNA5_CLASS(id, cls, mn, enc) {#cls, mn, enc},
#include "cdna5_adapter_table.inc"
#undef RJISA_CDNA5_CLASS
};
constexpr size_t kCount = RJISA_CDNA5_CLASS_COUNT;
static_assert(std::size(kClasses) == kCount);
static_assert(static_cast<size_t>(rj::cdna5::InstructionExecutionId::Count) == kCount,
              "cdna5_adapter_table.inc and rocjitsu's cdna5 class list differ in length");
#define RJISA_CDNA5_CLASS(id, cls, ...)                                                           \
  static_assert(static_cast<size_t>(rj::cdna5::InstructionExecutionId::cls) == id,               \
                "class id of " #cls);
#include "cdna5_adapter_table.inc"
#undef RJISA_CDNA5_CLASS

constexpr bool is_vop_e32(std::string_view enc) {
  return enc == "VOP1" || enc == "VOP2" || enc == "VOPC";
}

// ---------------------------------------------------------------------------------------------
// State and counters (the cdna4 adapter's, docs/ffi.md "Reports")

enum class Mode : uint8_t { Lean, Shadow };

enum Counter : unsigned {
  kCalls,
  kGuard,
  kNotCovered,
  kModelGap,
  kBatchMiss,
  kServed,
  kEffectUnsupported,
  kEffectMemory,
  kServedAllowance,
  kServedMemory,
  kServedEvents,
  kServedDpp, // served VOP1/VOP2/VOPC calls with a DPP16 or DPP8 word (src0 = 250, 233, 234)
  kServedSdwa, // always 0: gfx12 has no SDWA
  kCompared,
  kMismatched,
  kShadowAllowed,
  kShadowAllowedWords,
  kShadowClockAllowed,
  kShadowEventsUncompared,
  kUbLean,
  kUbNative,
  kUbDiffer,
  kCounters
};
const char *const kCounterNames[kCounters] = {"calls",
                                              "guard",
                                              "not_covered",
                                              "model_gap",
                                              "batch_miss",
                                              "served",
                                              "effect_unsupported",
                                              "effect_memory",
                                              "served_allowance",
                                              "served_memory",
                                              "served_events",
                                              "served_dpp",
                                              "served_sdwa",
                                              "shadow_compared",
                                              "shadow_mismatched",
                                              "shadow_allowed",
                                              "shadow_allowed_words",
                                              "shadow_clock_allowed",
                                              "shadow_events_uncompared",
                                              "ub_lean",
                                              "shadow_ub_native",
                                              "shadow_ub_differ"};

struct State {
  std::mutex mu;
  const ffi::Api5 *api5 = nullptr;
  const ffi::Api *api = nullptr;
  std::string lib;
  std::array<uint8_t, kCount> covered{};
  uint32_t covered_count = 0;
  std::unique_ptr<std::atomic<uint64_t>[]> counters =
      std::make_unique<std::atomic<uint64_t>[]>(kCount * kCounters);
  std::atomic<uint64_t> lean_ns{0};
  std::atomic<uint64_t> mismatches{0};
  std::unique_ptr<std::atomic<bool>[]> gap_seen = std::make_unique<std::atomic<bool>[]>(kCount);
  std::vector<std::string> gap_detail = std::vector<std::string>(kCount);
  std::unique_ptr<std::atomic<bool>[]> miss_seen = std::make_unique<std::atomic<bool>[]>(kCount);
  std::vector<std::string> miss_detail = std::vector<std::string>(kCount);
  struct DetailCount {
    const char *kind;
    std::string detail;
    uint64_t calls;
  };
  std::vector<std::vector<DetailCount>> details = std::vector<std::vector<DetailCount>>(kCount);
  std::vector<uint64_t> details_other = std::vector<uint64_t>(kCount);
  std::array<std::atomic<uint64_t>, 8> targets{}; // calls by rj_code_target_id_t (< 8)
  uint64_t logged = 0;
  uint64_t ub_logged = 0;
  uint64_t log_max = 16;
  std::FILE *log = nullptr;
  std::string log_path;
  std::string report_path;
  bool used[2] = {false, false};
};

State &state() {
  static State *s = new State;
  return *s;
}

void count(size_t id, Counter c, uint64_t n = 1) {
  if (n) {
    state().counters[id * kCounters + c].fetch_add(n, std::memory_order_relaxed);
  }
}

void note_first(std::atomic<bool> &seen, std::string &slot, const std::string &detail) {
  if (seen.load(std::memory_order_relaxed) || seen.exchange(true)) {
    return;
  }
  std::lock_guard<std::mutex> lock(state().mu);
  slot = detail;
}

void note_gap(size_t id, const std::string &detail) {
  note_first(state().gap_seen[id], state().gap_detail[id], detail);
}

void note_miss(size_t id, const std::string &detail) {
  note_first(state().miss_seen[id], state().miss_detail[id], detail);
}

constexpr size_t kMaxDetails = 16;
void note_detail(size_t id, const char *kind, const std::string &detail) {
  State &s = state();
  std::lock_guard<std::mutex> lock(s.mu);
  for (State::DetailCount &d : s.details[id]) {
    if (std::strcmp(d.kind, kind) == 0 && d.detail == detail) {
      ++d.calls;
      return;
    }
  }
  if (s.details[id].size() < kMaxDetails) {
    s.details[id].push_back({kind, detail, 1});
  } else {
    ++s.details_other[id];
  }
}

std::string json_escape(const std::string &in) {
  std::string out;
  for (char ch : in) {
    if (ch == '"' || ch == '\\') {
      out += '\\';
      out += ch;
    } else if (static_cast<unsigned char>(ch) < 0x20) {
      char b[8];
      std::snprintf(b, sizeof b, "\\u%04x", static_cast<unsigned char>(ch));
      out += b;
    } else {
      out += ch;
    }
  }
  return out;
}

[[noreturn]] void fatal(const std::string &what) {
  std::fprintf(stderr, "rjisa lean backend (cdna5): FATAL: %s\n", what.c_str());
  std::fflush(stderr);
  std::abort();
}

std::string hex(const void *p, size_t n) {
  static const char digits[] = "0123456789abcdef";
  std::string out(2 * n, '0');
  const auto *b = static_cast<const uint8_t *>(p);
  for (size_t i = 0; i < n; ++i) {
    out[2 * i] = digits[b[i] >> 4];
    out[2 * i + 1] = digits[b[i] & 15];
  }
  return out;
}

std::string hex64(uint64_t v) {
  char b[24];
  std::snprintf(b, sizeof b, "0x%llx", static_cast<unsigned long long>(v));
  return b;
}

uint64_t now_ns() {
  return static_cast<uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
                                   std::chrono::steady_clock::now().time_since_epoch())
                                   .count());
}

// ---------------------------------------------------------------------------------------------
// Request

// The request's target: the CU's concrete target (gfx1250 or gfx1251); a CU created from the
// cdna5 family decodes for gfx1250 (cdna5/target_provider.cpp create_target_decoder()).
uint32_t target_of(const Wave &wf) {
  const rj_code_target_id_t t = LeanBackendAccess::target(wf);
  return t == ROCJITSU_CODE_TARGET_INVALID ? RJISA_TARGET_GFX1250 : static_cast<uint32_t>(t);
}

uint32_t sgpr_at(const Wave &wf, uint32_t index) {
  return LeanBackendAccess::cu(wf).read_sgpr_storage(wf.sgpr_alloc().base + index);
}

uint32_t vgpr_at(const Wave &wf, uint32_t offset, uint32_t lane) {
  return LeanBackendAccess::cu(wf).read_vgpr_storage_bounded(wf.vgpr_alloc().base + offset, lane);
}

uint32_t addressable_sgprs(const Wave &wf) {
  return Wave::rounded_sgpr_count(wf.num_sgprs(), wf.cu().sgprs_per_wf());
}

// VGPRs of the wave: its whole allocation, all four VGPR-MSB banks (`Wavefront::vgpr_bank` caps
// the ordinary bank at ACC_VGPR_OFFSET, the cdna1-4 split, which gfx1250 does not have).
uint32_t wave_vgprs(const Wave &wf) {
  return std::min<uint32_t>(wf.num_vgprs(), wire::kVgprKeyBound5);
}

struct SourceRead {
  bool vector;
  uint32_t physical, width;
};

struct Request {
  wire::RequestHeader h;
  wire::Batch batch;
  std::vector<SourceRead> reads;
  const uint32_t *words = nullptr;
  uint32_t nwords = 0;
  std::vector<uint8_t> bytes;
};

// The physical VGPR offset the native body accesses for a VGPR operand at field `index`: the
// field plus 256 times the two-bit VGPR-MSB selector of the operand's role
// (Isa::resolved_vgpr_offset, generated/cdna5/operand_exec.cpp:106-113; the packed 16-bit paths
// the same, :238, :281), then the GPR index with the role (Dst for a destination of role None,
// :293-295; MODE has no GPR_IDX_EN on gfx1250, so apply_gpr_idx returns the offset).
uint32_t physical_vgpr(const Wave &wf, const rj::Operand *op, bool source, uint32_t index) {
  const amd::VgprMsbRole role = op->vgpr_msb_role();
  const uint32_t off = index + (wf.vgpr_msb_for_role(role) << 8);
  return amd::apply_gpr_idx(
      wf, off, !source && role == amd::VgprMsbRole::None ? amd::VgprMsbRole::Dst : role);
}

// Add the registers one decoded operand names to the batch, from raw storage (no observation
// callbacks): SGPRs inside the addressable allocation, whole VGPRs inside the wave's allocation at
// their physical index (`physical_vgpr`), TTMPs. The implicit registers are header fields and
// constants part of the encoding; a register outside the wave stays out of the batch (Lean reads
// 0 outside the wave's storage and reports any other read as a batch miss). A source operand that
// reads a value is published as a read in lean mode (`apply`) unless @p relative (the M0-relative
// classes read another register instead: `gather_relative`).
void gather_operand(const Wave &wf, const rj::Operand *op, bool source, Request &q,
                    bool relative = false) {
  if (!op) {
    return;
  }
  const std::optional<rj::RegisterRef> ref = op->to_register_ref();
  if (!ref) {
    return;
  }
  const uint32_t index = ref->index, n = ref->width;
  const bool publish = source && !relative && op->reads_value();
  const auto &cu = LeanBackendAccess::cu(wf);
  wire::Batch &b = q.batch;
  switch (ref->cls) {
  case RegClass::SGPR:
    if (index + n <= addressable_sgprs(wf)) {
      const uint32_t base = wf.sgpr_alloc().base + index;
      for (uint32_t k = 0; k < n; ++k) {
        b.add_scalar(wire::sgpr_key(index + k), cu.read_sgpr_storage(base + k));
      }
      if (publish) {
        q.reads.push_back({false, base, n});
      }
    }
    break;
  case RegClass::VGPR: {
    const uint32_t offset = physical_vgpr(wf, op, source, index);
    if (offset + n <= wave_vgprs(wf)) {
      const uint32_t base = wf.vgpr_alloc().base + offset;
      for (uint32_t k = 0; k < n; ++k) {
        if (uint32_t *lanes = b.add_vector(static_cast<uint16_t>(offset + k), wire::kVgprKeyBound5)) {
          std::memcpy(lanes, cu.raw_vgpr_data(base + k), 4 * size_t{b.lanes});
        }
      }
      if (publish) {
        q.reads.push_back({true, base, n});
      }
    }
    break;
  }
  case RegClass::TTMP:
    if (index + n <= 16) {
      for (uint32_t k = 0; k < n; ++k) {
        b.add_scalar(wire::ttmp_key(index + k), wf.ttmp(index + k));
      }
    }
    break;
  default:
    break;
  }
}

// The M0-relative classes: their source or destination register is the encoded register plus an
// M0 offset, which no decoded operand names.
enum class Relative : uint8_t { None, VS, VD, VSD, VSD2, VSwap, SS, SD, SSD2 };

Relative relative_of(size_t id) {
  using Id = rj::cdna5::InstructionExecutionId;
  switch (static_cast<Id>(id)) {
  case Id::VMovrelsB32Vop1:
  case Id::VMovrelsB32Vop3:
    return Relative::VS;
  case Id::VMovreldB32Vop1:
  case Id::VMovreldB32Vop3:
    return Relative::VD;
  case Id::VMovrelsdB32Vop1:
  case Id::VMovrelsdB32Vop3:
    return Relative::VSD;
  case Id::VMovrelsd2B32Vop1:
  case Id::VMovrelsd2B32Vop3:
    return Relative::VSD2;
  case Id::VSwaprelB32Vop1:
    return Relative::VSwap;
  case Id::SMovrelsB32Sop1:
  case Id::SMovrelsB64Sop1:
    return Relative::SS;
  case Id::SMovreldB32Sop1:
  case Id::SMovreldB64Sop1:
    return Relative::SD;
  case Id::SMovrelsd2B32Sop1:
    return Relative::SSD2;
  default:
    return Relative::None;
  }
}

// Whether the class reads source operand 0 at an M0 offset instead of directly.
bool relative_source(Relative r) {
  return r != Relative::None && r != Relative::VD && r != Relative::SD;
}

// The M0-relative registers of V_MOVREL*, V_SWAPREL and S_MOVREL*, resolved with rocjitsu's own
// helpers as the generated bodies do (generated/cdna5/vop1_exec.cpp:2430-2700, 4170-4192;
// sop1_exec.cpp:1049-1153): the VGPR source at its resolved offset (`physical_vgpr`) plus M0
// (M0[9:0] for V_MOVRELSD_2 and V_SWAPREL), or physical v0 when relative_vgpr_index rejects it,
// and the VGPR destination at M0 (M0[25:16]) when admitted; the scalar source at
// relative_scalar_selector, or selector 0 when rejected, and the scalar destination when
// admitted (SGPRs and TTMPs; VCC is a header field). The sources are published as reads.
void gather_relative(Relative rel, const rj::Instruction &inst, const Wave &wf, Request &q) {
  if (rel == Relative::None) {
    return;
  }
  const uint32_t m0 = wf.m0();
  const auto &cu = LeanBackendAccess::cu(wf);
  const rj::Operand *src = inst.num_src_operands() > 0 ? inst.src_operand(0) : nullptr;
  const rj::Operand *dst = inst.num_dst_operands() > 0 ? inst.dst_operand(0) : nullptr;
  if (rel == Relative::SS || rel == Relative::SD || rel == Relative::SSD2) {
    const rj::Operand *sized = src ? src : dst;
    const uint32_t width = sized && sized->size_bits() > 32 ? 2 : 1;
    const auto add = [&](uint32_t sel, bool publish) {
      if (sel + width <= addressable_sgprs(wf)) {
        const uint32_t base = wf.sgpr_alloc().base + sel;
        for (uint32_t k = 0; k < width; ++k) {
          q.batch.add_scalar(wire::sgpr_key(sel + k), cu.read_sgpr_storage(base + k));
        }
        if (publish) {
          q.reads.push_back({false, base, width});
        }
      }
      for (uint32_t k = 0; k < width; ++k) {
        if (sel + k >= amd::kTtmpSelectorFirst && sel + k <= amd::kTtmpSelectorLast) {
          const uint32_t t = sel + k - amd::kTtmpSelectorFirst;
          q.batch.add_scalar(wire::ttmp_key(t), wf.ttmp(t));
        }
      }
    };
    const bool split = rel == Relative::SSD2;
    if (rel != Relative::SD && src) {
      add(amd::relative_scalar_selector(wf, static_cast<uint32_t>(src->encoding_value()), m0,
                                        width, false, split)
              .value_or(0),
          true);
    }
    if (rel != Relative::SS && dst) {
      if (const std::optional<uint32_t> d = amd::relative_scalar_selector(
              wf, static_cast<uint32_t>(dst->encoding_value()), m0, width, true, split)) {
        add(*d, false);
      }
    }
    return;
  }
  const bool split = rel == Relative::VSD2 || rel == Relative::VSwap;
  const uint32_t s_off = split ? m0 & 0x3ffu : m0;
  const uint32_t d_off = split ? (m0 >> 16) & 0x3ffu : m0;
  const auto relative = [&](const rj::Operand *op, bool source,
                            uint32_t off) -> std::optional<uint32_t> {
    const std::optional<rj::RegisterRef> ref =
        op ? op->to_register_ref() : std::optional<rj::RegisterRef>();
    if (!ref || ref->cls != RegClass::VGPR) {
      return std::nullopt;
    }
    return amd::relative_vgpr_index(physical_vgpr(wf, op, source, ref->index), off, 1,
                                    wf.vgpr_alloc().count, wf.cu().arch());
  };
  const auto add = [&](uint32_t offset, bool publish) {
    if (offset >= wave_vgprs(wf)) {
      return;
    }
    const uint32_t base = wf.vgpr_alloc().base + offset;
    if (uint32_t *lanes = q.batch.add_vector(static_cast<uint16_t>(offset), wire::kVgprKeyBound5)) {
      std::memcpy(lanes, cu.raw_vgpr_data(base), 4 * size_t{q.batch.lanes});
    }
    if (publish) {
      q.reads.push_back({true, base, 1});
    }
  };
  if (rel != Relative::VD) {
    add(relative(src, true, s_off).value_or(0), true);
  }
  if (rel != Relative::VS) {
    if (const std::optional<uint32_t> d = relative(dst, false, d_off)) {
      add(*d, rel == Relative::VSwap);
    }
  }
}

// The tied accumulator of V_SWMMAC_BF16F32_16X16X64_BF16: exec_sparse_matrix reads C = 8
// registers from the destination and publishes D = 4 (generated/cdna5/vop3p_exec.cpp:1680,
// shared/rj_arith_dense_matrix_exec.h:119), so the destination operand names only half of what
// the body reads. The other SWMMAC classes have C = D. Like the destination operand, the read is
// not published.
void gather_tied(size_t id, const rj::Instruction &inst, const Wave &wf, Request &q) {
  using Id = rj::cdna5::InstructionExecutionId;
  constexpr uint32_t kTiedC = 8;
  if (static_cast<Id>(id) != Id::VSwmmacBf16f3216x16x64Bf16Vop3p ||
      inst.num_dst_operands() == 0) {
    return;
  }
  const rj::Operand *dst = inst.dst_operand(0);
  const std::optional<rj::RegisterRef> ref =
      dst ? dst->to_register_ref() : std::optional<rj::RegisterRef>();
  if (!ref || ref->cls != RegClass::VGPR) {
    return;
  }
  const uint32_t offset = physical_vgpr(wf, dst, false, ref->index);
  if (offset + kTiedC > wave_vgprs(wf)) {
    return;
  }
  const auto &cu = LeanBackendAccess::cu(wf);
  const uint32_t base = wf.vgpr_alloc().base + offset;
  for (uint32_t k = 0; k < kTiedC; ++k) {
    if (uint32_t *lanes =
            q.batch.add_vector(static_cast<uint16_t>(offset + k), wire::kVgprKeyBound5)) {
      std::memcpy(lanes, cu.raw_vgpr_data(base + k), 4 * size_t{q.batch.lanes});
    }
  }
}

void gather(size_t id, const rj::Instruction &inst, const Wave &wf, Request &q) {
  q.words = inst.raw_encoding();
  q.nwords = static_cast<uint32_t>(inst.size()) / 4;
  wire::RequestHeader &h = q.h;
  h = wire::RequestHeader{};
  h.target = target_of(wf);
  h.class_id = static_cast<uint32_t>(id);
  h.wave_size = static_cast<uint8_t>(wf.wf_size());
  h.nwords = static_cast<uint8_t>(q.nwords);
  h.in_trap_handler = wf.in_trap_handler();
  h.exec = wf.exec_raw();
  h.vcc = wf.vcc();
  h.vgpr_write_mask = wf.vgpr_write_mask();
  h.arithmetic_flags = wf.cu().arithmetic_flags();
  h.pc = wf.pc;
  h.flat_scratch = wf.scratch_base();
  h.m0 = wf.m0();
  h.status = wf.status_raw();
  h.mode = wf.mode_raw();
  h.trapsts = wf.trapsts();
  h.num_sgprs = static_cast<uint16_t>(wf.num_sgprs());
  h.num_vgprs = static_cast<uint16_t>(wf.num_vgprs());
  h.accum_offset = 0;
  h.sgprs_per_wf = static_cast<uint16_t>(wf.cu().sgprs_per_wf());
  h.shared_aperture_base = wf.shared_aperture_base();
  h.shared_aperture_limit = wf.shared_aperture_limit();
  h.private_aperture_base = wf.private_aperture_base();
  h.private_aperture_limit = wf.private_aperture_limit();
  h.code_load_bias = wf.code_load_bias();
  h.lds_base = wf.lds_base();
  h.lds_size = wf.lds_size();
  h.process_id = wf.process_id();
  h.wg_id = wf.wg_id();
  h.wave_slot = wf.wf_id();
  h.scratch_lane_size = wf.scratch_lane_size();
  h.run = static_cast<uint8_t>(wf.state());
  const amd::WaitCounters &wc = wf.wait_counters();
  const uint8_t wait[10] = {wc.vmcnt, wc.lgkmcnt,   wc.expcnt,   wc.vscnt,     wc.dscnt,
                            wc.kmcnt, wc.tensorcnt, wc.asynccnt, wc.samplecnt, wc.bvhcnt};
  std::copy(std::begin(wait), std::end(wait), std::begin(h.wait));
  h.trap_flags = static_cast<uint8_t>(
      (LeanBackendAccess::trap_resume_exec_edited(wf) ? wire::kTrapResumeExecEdited : 0) |
      (wf.self_halted() ? wire::kTrapSelfHalted : 0) |
      (wf.debug_halted() ? wire::kTrapDebugHalted : 0) |
      (wf.trap_interrupt_sent() ? wire::kTrapInterruptSent : 0));
  h.trap_saved_status = wf.trap_saved_status();
  h.trap_saved_exec = wf.trap_saved_exec();
  h.sgpr_base = wf.sgpr_alloc().base;
  h.vgpr_base = wf.vgpr_alloc().base;
  const amd::InstructionComputeUnitView &cu = wf.cu();
  h.shader_engine_id = cu.shader_engine_id();
  h.shader_array_cu_id = cu.shader_array_cu_id();
  h.cus_per_shader_array = cu.cus_per_shader_array();
  h.shader_engine_cu_count = cu.shader_engine_cu_count();
  if (const std::optional<uint32_t> xcc = cu.xcc_id()) {
    h.cu_flags |= wire::kCuXccPresent;
    h.xcc_id = *xcc;
  }
  if (cu.in_multiwave_workgroup()) {
    h.cu_flags |= wire::kCuMultiwaveWorkgroup;
  }
  if (const auto trap = LeanBackendAccess::cu(wf).trap_handler_config(wf)) {
    h.tba = trap->tba;
    h.tma = trap->tma;
    if (trap->debug_enabled) {
      h.cu_flags |= wire::kCuTrapDebugEnabled;
    }
  }
  h.shader_cycles = wf.shader_cycles();
  h.realtime = wf.realtime_clock();
  q.batch.clear(h.wave_size);
  q.reads.clear();
  const Relative rel = relative_of(id);
  for (int i = 0; i < inst.num_src_operands(); ++i) {
    gather_operand(wf, inst.src_operand(i), true, q, i == 0 && relative_source(rel));
  }
  for (int i = 0; i < inst.num_dst_operands(); ++i) {
    gather_operand(wf, inst.dst_operand(i), false, q);
  }
  gather_relative(rel, inst, wf, q);
  gather_tied(id, inst, wf, q);
  wire::encode_request_into(q.bytes, h, q.batch, kWire);
}

struct Scratch {
  Request q;
  wire::Reply r;
  std::string why;
  bool busy = false;
};

class ScratchLease {
public:
  ScratchLease() {
    thread_local Scratch tls;
    if (tls.busy) {
      own_ = std::make_unique<Scratch>();
      s_ = own_.get();
    } else {
      s_ = &tls;
    }
    s_->busy = true;
  }
  ~ScratchLease() { s_->busy = false; }
  ScratchLease(const ScratchLease &) = delete;
  ScratchLease &operator=(const ScratchLease &) = delete;
  Scratch &operator*() const { return *s_; }

private:
  Scratch *s_ = nullptr;
  std::unique_ptr<Scratch> own_;
};

void call_lean(const Request &q, ffi::Buf &b) {
  State &s = state();
  const uint64_t t0 = now_ns();
  if (s.api5->exec_cdna5(q.h.class_id, q.words, q.nwords, 0, q.bytes.data(), q.bytes.size(),
                         &b.b) != RJISA_FFI_OK) {
    fatal(std::string("rjisa_ffi_exec_cdna5 failed for ") + kClasses[q.h.class_id].cls);
  }
  s.lean_ns.fetch_add(now_ns() - t0, std::memory_order_relaxed);
}

// One JSON line: everything ffi5_contract_test --replay needs to re-run the call.
std::string record(const char *event, const Wave &wf, const Request &q,
                   const rjisa_ffi_buf &reply, const std::string &extra) {
  const ClassInfo &c = kClasses[q.h.class_id];
  return std::string("{\"event\":\"") + event + "\",\"arch\":\"cdna5\",\"target\":" +
         std::to_string(q.h.target) + ",\"class_id\":" + std::to_string(q.h.class_id) +
         ",\"class\":\"" + c.cls + "\",\"mnemonic\":\"" + c.mnemonic + "\",\"pc\":\"" +
         hex64(wf.pc) + "\",\"wave\":{\"dispatch_id\":" + std::to_string(wf.dispatch_id()) +
         ",\"wg_id\":" + std::to_string(wf.wg_id()) +
         ",\"wave_in_group\":" + std::to_string(wf.wave_in_group()) + "},\"words\":\"" +
         hex(q.words, size_t{q.nwords} * 4) + "\",\"literal\":\"0x0\",\"request\":\"" +
         hex(q.bytes.data(), q.bytes.size()) + "\",\"reply\":\"" + hex(reply.data, reply.size) +
         "\"" + extra + "}";
}

void log_line(const std::string &line) {
  State &s = state();
  if (!s.log) {
    return;
  }
  std::fputs(line.c_str(), s.log);
  std::fputc('\n', s.log);
  std::fflush(s.log);
}

[[noreturn]] void fail_reply(const char *event, const Wave &wf, const Request &q,
                             const rjisa_ffi_buf &reply, const std::string &why) {
  const std::string line = record(event, wf, q, reply, ",\"why\":\"" + json_escape(why) + "\"");
  {
    std::lock_guard<std::mutex> lock(state().mu);
    log_line(line);
  }
  std::fprintf(stderr, "%s\n", line.c_str());
  fatal(std::string(event) + ": " + why);
}

wire::WaveLimits limits(const Wave &wf) {
  return {wf.wf_size(), addressable_sgprs(wf), wave_vgprs(wf), 0};
}

// ---------------------------------------------------------------------------------------------
// Lean mode: apply a served reply

uint64_t replace_words(uint64_t old, const wire::Write &w) {
  for (uint32_t k = 0; k < w.width; ++k) {
    const uint32_t shift = 32 * (w.index + k);
    old = (old & ~(0xffffffffull << shift)) | (uint64_t{w.values[k]} << shift);
  }
  return old;
}

void apply(Wave &wf, const Request &q, const wire::Reply &r) {
  const amd::RegisterAccess regs(wf);
  for (const SourceRead &s : q.reads) {
    if (s.vector) {
      (void)regs.read_vgpr_region(s.physical, s.width, wf.exec());
    } else {
      (void)regs.read_sgpr_region(s.physical, s.width);
    }
  }
  const uint32_t lanes = wf.wf_size();
  for (const auto &w : r.writes) {
    switch (w.kind) {
    case wire::kSgpr:
      for (uint32_t k = 0; k < w.width; ++k) {
        if (regs.write_sgpr(wf.sgpr_alloc().base + w.index + k, w.values[k]).failed()) {
          fatal("SGPR write rejected by RegisterAccess");
        }
      }
      break;
    case wire::kVgpr: {
      // The physical VGPR (wire version 5): the reply names it with its bank applied.
      const auto region = regs.write_vgpr_region(wf.vgpr_alloc().base + w.index, w.width,
                                                 w.lane_mask);
      for (uint32_t k = 0; k < w.width; ++k) {
        for (uint32_t l = 0; l < lanes; ++l) {
          region.set_lane(k, l, w.values[size_t{k} * lanes + l]);
        }
      }
      break;
    }
    case wire::kExec:
      if (w.index == 0 && w.width == 2) {
        wf.write_exec(replace_words(0, w));
      } else if (w.index == 0) {
        wf.write_exec_lo(w.values[0]);
      } else {
        wf.write_exec_hi(w.values[0]);
      }
      break;
    case wire::kVcc:
      wf.set_vcc_raw(replace_words(wf.vcc(), w));
      break;
    case wire::kScc:
      wf.write_scc(w.values[0] & 1u);
      break;
    case wire::kM0:
      wf.set_m0(w.values[0]);
      break;
    case wire::kMode:
      // set_mode_raw also sets the VGPR-MSB bank from MODE[19:12].
      wf.set_mode_raw(w.values[0]);
      break;
    case wire::kTrapsts:
      wf.set_trapsts(w.values[0]);
      break;
    case wire::kStatus:
      wf.set_status_raw(w.values[0]);
      break;
    case wire::kTtmp:
      for (uint32_t k = 0; k < w.width; ++k) {
        wf.set_ttmp(w.index + k, w.values[k]);
      }
      break;
    case wire::kFlatScratch:
      wf.set_scratch_base(replace_words(wf.scratch_base(), w));
      break;
    case wire::kPc:
      wf.pc = replace_words(wf.pc, w);
      break;
    default:
      fatal("unexpected write kind " + std::to_string(w.kind));
    }
  }
  if (r.causes) {
    wf.raise_alu_causes(r.causes);
  }
  if (r.exec_error) {
    wf.report_instruction_execution_error(static_cast<amd::InstructionExecutionError>(r.exec_error),
                                          "lean-rj-isa reply");
  }
}

amd::WaitTarget wait_target_of(const std::vector<uint32_t> &p) {
  const auto b = [&](size_t i) { return static_cast<uint8_t>(p[i]); };
  return {.vmcnt = b(0),
          .lgkmcnt = b(1),
          .expcnt = b(2),
          .vscnt = b(3),
          .dscnt = b(4),
          .kmcnt = b(5),
          .tensorcnt = b(6),
          .asynccnt = b(7),
          .samplecnt = b(8),
          .bvhcnt = b(9)};
}

// The served reply's events in order, after its writes, causes and execution error, each through
// the rocjitsu call the native body makes (the cdna4 adapter's apply_events).
void apply_events(Wave &wf, const wire::Reply &r) {
  for (const wire::Event &e : r.events) {
    const std::vector<uint32_t> &p = e.payload;
    switch (e.kind) {
    case wire::kEvEnd:
      wf.end(static_cast<amd::Wavefront::EndReason>(p[0]));
      break;
    case wire::kEvWaitFor:
      wf.wait_for(wait_target_of(p));
      break;
    case wire::kEvSleepCycles:
      wf.set_sleep_cycles(p[0]);
      break;
    case wire::kEvFunctionalYield:
      wf.cu().request_functional_yield();
      break;
    case wire::kEvSetState:
      wf.set_state(static_cast<amd::WfState>(p[0]));
      break;
    case wire::kEvWakeWorkgroup:
      wf.cu().wake_sleeping_workgroup(wf);
      break;
    case wire::kEvSendmsg:
      (void)wf.cu().deliver_sendmsg(wf, p[0]);
      break;
    case wire::kEvTrapInterruptSent:
      wf.set_trap_interrupt_sent(p[0] != 0);
      break;
    case wire::kEvSelfHalted:
      wf.set_self_halted(p[0] != 0);
      break;
    case wire::kEvDebugHalted:
      wf.set_debug_halted(p[0] != 0);
      break;
    case wire::kEvDebugSingleStep:
      wf.set_debug_single_step(p[0] != 0);
      break;
    case wire::kEvInTrapHandler: {
      const uint64_t exec = wf.exec_raw();
      const uint32_t status = wf.status_raw();
      wf.set_in_trap_handler(p[0] != 0);
      if (wf.exec_raw() != exec) {
        wf.set_exec(exec);
      }
      if (wf.status_raw() != status) {
        wf.set_status_raw(status);
      }
      break;
    }
    case wire::kEvNotifyTrapComplete:
      wf.cu().notify_trap_complete(wf);
      break;
    case wire::kEvIcacheInvalidate:
      wf.cu().instruction_cache().invalidate_all();
      break;
    case wire::kEvScalarInvalidate:
      wf.cu().l1_scalar().invalidate_all();
      break;
    case wire::kEvScalarWriteback:
      wf.cu().l1_scalar().writeback_all(p[0]);
      break;
    case wire::kEvScalarDiscard:
      wf.cu().l1_scalar().discard(p[0] | uint64_t{p[1]} << 32, p[2], p[3]);
      break;
    case wire::kEvVectorInvalidate:
      wf.cu().l1_vector().invalidate_all();
      break;
    case wire::kEvL2Flush:
      if (auto *l2 = wf.cu().l2()) {
        (void)l2->flush_all(p[0]);
      }
      break;
    case wire::kEvL2InvalidateBuffer:
      if (auto *l2 = wf.cu().l2()) {
        (void)l2->invalidate_buffer_scope(p[0] != 0);
      }
      break;
    case wire::kEvUndefinedBehavior:
      wf.report_undefined_behavior(wire::event_reason(e));
      break;
    case wire::kEvSetregVgprMsbHazard:
      wf.arm_setreg_vgpr_msb_hazard();
      break;
    case wire::kEvShaderCycles:
    case wire::kEvRealtimeClock:
      break;
    default:
      fatal("unexpected event kind " + std::to_string(e.kind));
    }
  }
}

uint64_t count_events(const wire::Reply &r, uint16_t kind) {
  return static_cast<uint64_t>(std::count_if(r.events.begin(), r.events.end(),
                                             [&](const wire::Event &e) { return e.kind == kind; }));
}

// ---------------------------------------------------------------------------------------------
// Shadow mode: snapshots and comparison

// The gfx12 wave words a served reply never writes (no write kind names them): a native callback
// that changes one is a mismatch unless Lean's reply explains it. Only the hazard latch has an
// explanation, the event kEvSetregVgprMsbHazard.
enum Ext : unsigned {
  kExtTrapCtrl,
  kExtExcpFlagUserExtra,
  kExtXnackStatePriv,
  kExtXnackMask,
  kExtWaveSchedMode,
  kExtIbSts2,
  kExtNumVgprs,
  kExtSetregHazard,
  kExtVgprMsb,
  kExtCount
};
const char *const kExtNames[kExtCount] = {"trap_ctrl",       "excp_flag_user_extra",
                                          "xnack_state_priv", "xnack_mask",
                                          "wave_sched_mode", "ib_sts2",
                                          "num_vgprs",       "setreg_vgpr_msb_hazard",
                                          "vgpr_msb_mode"};

struct Snapshot {
  uint64_t exec = 0, vcc = 0, pc = 0, flat_scratch = 0;
  uint32_t m0 = 0, status = 0, mode = 0, trapsts = 0, wf_state = 0, error = 0, causes = 0;
  uint32_t ttmp[16] = {};
  amd::WaitCounters counters{};
  uint32_t end_reason = 0, sleep = 0;
  amd::WaitTarget target{};
  bool interrupt_sent = false, self_halted = false, debug_halted = false, single_step = false;
  bool in_trap = false, resume_edited = false;
  uint64_t icache_epoch = 0, diagnostics = 0;
  bool data = false;
  uint32_t ext[kExtCount] = {};
  std::vector<uint32_t> sgpr;
  std::vector<uint32_t> vgpr; // [register * lanes + lane] over the wave's VGPRs (all banks)
};

uint64_t counter_word(const amd::WaitCounters &c, int i) {
  const uint8_t v[10] = {c.vmcnt, c.lgkmcnt,   c.expcnt,   c.vscnt,     c.dscnt,
                         c.kmcnt, c.tensorcnt, c.asynccnt, c.samplecnt, c.bvhcnt};
  return v[i];
}

Snapshot snapshot(const Wave &wf, const rj::Instruction &inst) {
  Snapshot s;
  s.exec = wf.exec_raw();
  s.vcc = wf.vcc();
  s.pc = wf.pc;
  s.flat_scratch = wf.scratch_base();
  s.m0 = wf.m0();
  s.status = wf.status_raw();
  s.mode = wf.mode_raw();
  s.trapsts = wf.trapsts();
  s.wf_state = static_cast<uint32_t>(wf.state());
  s.error = static_cast<uint32_t>(wf.instruction_execution_error());
  s.causes = wf.pending_alu_causes();
  for (uint32_t i = 0; i < 16; ++i) {
    s.ttmp[i] = wf.ttmp(i);
  }
  s.counters = wf.wait_counters();
  s.end_reason = static_cast<uint32_t>(wf.end_reason());
  s.sleep = wf.sleep_cycles();
  s.target = wf.wait_target();
  s.interrupt_sent = wf.trap_interrupt_sent();
  s.self_halted = wf.self_halted();
  s.debug_halted = wf.debug_halted();
  s.single_step = wf.debug_single_step();
  s.in_trap = wf.in_trap_handler();
  s.resume_edited = LeanBackendAccess::trap_resume_exec_edited(wf);
  s.icache_epoch = LeanBackendAccess::icache_epoch(wf);
  s.diagnostics = LeanBackendAccess::cu(wf).isa_diagnostic_count();
  s.data = inst.data() != nullptr;
  s.ext[kExtTrapCtrl] = wf.gfx12_trap_ctrl_raw();
  s.ext[kExtExcpFlagUserExtra] = wf.gfx12_excp_flag_user_extra_raw();
  s.ext[kExtXnackStatePriv] = wf.gfx1250_xnack_state_priv_raw();
  s.ext[kExtXnackMask] = wf.gfx1250_xnack_mask_raw();
  s.ext[kExtWaveSchedMode] = wf.wave_sched_mode_raw();
  s.ext[kExtIbSts2] = wf.ib_sts2_gfx11();
  s.ext[kExtNumVgprs] = wf.num_vgprs();
  s.ext[kExtSetregHazard] = wf.setreg_vgpr_msb_hazard();
  s.ext[kExtVgprMsb] = wf.vgpr_msb_mode();
  s.sgpr.resize(addressable_sgprs(wf));
  for (uint32_t i = 0; i < s.sgpr.size(); ++i) {
    s.sgpr[i] = sgpr_at(wf, i);
  }
  const uint32_t lanes = wf.wf_size(), nv = wave_vgprs(wf);
  s.vgpr.resize(size_t{nv} * lanes);
  for (uint32_t r = 0; r < nv; ++r) {
    for (uint32_t l = 0; l < lanes; ++l) {
      s.vgpr[size_t{r} * lanes + l] = vgpr_at(wf, r, l);
    }
  }
  return s;
}

struct Diff {
  uint64_t count = 0;
  uint64_t allowed = 0;
  bool clock_allowed = false;
  uint64_t uncompared = 0;
  uint64_t ub_lean = 0, ub_native = 0;
  std::string details;
  int shown = 0;

  void add(const char *what, const std::string &loc, uint64_t pre, uint64_t lean, uint64_t native) {
    ++count;
    if (shown >= 8) {
      return;
    }
    details += std::string(shown++ ? "," : "") + "{\"what\":\"" + what + "\",\"loc\":\"" +
               json_escape(loc) + "\",\"pre\":\"" + hex64(pre) + "\",\"lean\":\"" + hex64(lean) +
               "\",\"native\":\"" + hex64(native) + "\"}";
  }
};

const wire::Allowance *allowance_of(const wire::Reply &r, uint8_t kind, uint32_t index,
                                    uint32_t lane) {
  for (const auto &a : r.allowances) {
    if (a.kind == kind && a.index == index && a.lane == lane) {
      return &a;
    }
  }
  return nullptr;
}

bool unit_get(const Snapshot &s, uint8_t kind, uint32_t index, uint32_t &out) {
  switch (kind) {
  case wire::kSgpr:
    if (index >= s.sgpr.size()) {
      return false;
    }
    out = s.sgpr[index];
    return true;
  case wire::kTtmp:
    if (index >= 16) {
      return false;
    }
    out = s.ttmp[index];
    return true;
  case wire::kM0:
    out = s.m0;
    return index == 0;
  case wire::kExec:
  case wire::kVcc:
  case wire::kFlatScratch: {
    const uint64_t v = kind == wire::kExec ? s.exec : kind == wire::kVcc ? s.vcc : s.flat_scratch;
    out = static_cast<uint32_t>(v >> (32 * (index & 1)));
    return index < 2;
  }
  default:
    return false;
  }
}

void unit_set(Snapshot &s, uint8_t kind, uint32_t index, uint32_t v) {
  const auto word = [&](uint64_t &x) {
    x = (x & ~(0xffffffffull << (32 * index))) | (uint64_t{v} << (32 * index));
  };
  switch (kind) {
  case wire::kSgpr:
    s.sgpr[index] = v;
    break;
  case wire::kTtmp:
    s.ttmp[index] = v;
    break;
  case wire::kM0:
    s.m0 = v;
    break;
  case wire::kExec:
    word(s.exec);
    break;
  case wire::kVcc:
    word(s.vcc);
    break;
  case wire::kFlatScratch:
    word(s.flat_scratch);
    break;
  default:
    break;
  }
}

// The clock allowance (the cdna4 adapter's, docs/ffi.md "Shadow mode"), by event rather than by
// class: a reply that carries exactly one clock event (kEvShaderCycles: Wavefront::shader_cycles,
// kEvRealtimeClock: realtime_clock) and writes exactly that sample as two 32-bit units (low word
// first) is allowed a later native value (unsigned, 64 bits); `want` takes the native words. On
// gfx1250 the 64-bit clock reads are s_get_shader_cycles_u64 (sop1) and the s_sendmsg_rtn_b64
// clock messages.
bool clock_allowance(const wire::RequestHeader &h, const wire::Reply &r, const Snapshot &post,
                     Snapshot &want) {
  const uint64_t cycles = count_events(r, wire::kEvShaderCycles);
  const uint64_t real = count_events(r, wire::kEvRealtimeClock);
  if (cycles + real != 1) {
    return false;
  }
  const uint64_t sample = cycles ? h.shader_cycles : h.realtime;
  struct Unit {
    uint8_t kind;
    uint32_t index, lean;
  };
  std::vector<Unit> units;
  for (const auto &w : r.writes) {
    for (uint32_t k = 0; k < w.width && k < w.values.size(); ++k) {
      units.push_back({w.kind, uint32_t{w.index} + k, w.values[k]});
    }
  }
  uint32_t lo = 0, hi = 0;
  if (units.size() != 2 || (uint64_t{units[1].lean} << 32 | units[0].lean) != sample ||
      !unit_get(post, units[0].kind, units[0].index, lo) ||
      !unit_get(post, units[1].kind, units[1].index, hi)) {
    return false;
  }
  const uint64_t native = uint64_t{hi} << 32 | lo;
  if (native <= sample) {
    return false;
  }
  unit_set(want, units[0].kind, units[0].index, lo);
  unit_set(want, units[1].kind, units[1].index, hi);
  return true;
}

uint64_t target_word(const amd::WaitTarget &t, int i) {
  const uint8_t v[10] = {t.vmcnt, t.lgkmcnt,   t.expcnt,   t.vscnt,     t.dscnt,
                         t.kmcnt, t.tensorcnt, t.asynccnt, t.samplecnt, t.bvhcnt};
  return v[i];
}

// Compare the native post-state with the pre-state plus Lean's writes, causes and events (the
// cdna4 adapter's compare, without AccVGPRs, with every VGPR bank, the ten wait counters and the
// gfx12 words of `Ext`). The presence of a request is compared, and the native request
// (`native_req`) field by field with the state built from Lean's record (`lean_req`, null when the
// adapter cannot build it, then only the presence is compared).
Diff compare(const wire::RequestHeader &h, const Snapshot &pre, const Snapshot &post,
             const wire::Reply &r, uint32_t lanes, const rj::DynamicInstState *native_req,
             const rj::DynamicInstState *lean_req, const LeanBackendAccess::CuEvents &cu) {
  Diff d;
  Snapshot want = pre;
  LeanBackendAccess::CuEvents want_cu;
  uint64_t want_icache = 0;
  for (const wire::Event &e : r.events) {
    const std::vector<uint32_t> &p = e.payload;
    switch (e.kind) {
    case wire::kEvEnd:
      want.end_reason = p[0];
      want.wf_state = static_cast<uint32_t>(pre.counters.empty() ? amd::WfState::HALTED
                                                                 : amd::WfState::ENDING);
      break;
    case wire::kEvWaitFor:
      want.target = wait_target_of(p);
      if (!want.target.satisfied(pre.counters)) {
        want.wf_state = static_cast<uint32_t>(amd::WfState::WAITCNT);
      }
      break;
    case wire::kEvSleepCycles:
      want.sleep = p[0];
      break;
    case wire::kEvFunctionalYield:
      want_cu.yield = true;
      break;
    case wire::kEvSetState:
      want.wf_state = p[0];
      break;
    case wire::kEvSendmsg:
      want_cu.sendmsg.emplace_back(p[0], p[1]);
      break;
    case wire::kEvTrapInterruptSent:
      want.interrupt_sent = p[0] != 0;
      break;
    case wire::kEvSelfHalted:
      want.self_halted = p[0] != 0;
      break;
    case wire::kEvDebugHalted:
      want.debug_halted = p[0] != 0;
      break;
    case wire::kEvDebugSingleStep:
      want.single_step = p[0] != 0;
      break;
    case wire::kEvInTrapHandler:
      if (want.in_trap != (p[0] != 0)) {
        want.in_trap = p[0] != 0;
        want.resume_edited = false;
      }
      break;
    case wire::kEvNotifyTrapComplete:
      ++want_cu.trap_complete;
      break;
    case wire::kEvIcacheInvalidate:
      ++want_icache;
      break;
    case wire::kEvUndefinedBehavior:
      ++d.ub_lean;
      break;
    case wire::kEvSetregVgprMsbHazard:
      want.ext[kExtSetregHazard] = 1;
      break;
    case wire::kEvWakeWorkgroup:
    case wire::kEvScalarInvalidate:
    case wire::kEvScalarWriteback:
    case wire::kEvScalarDiscard:
    case wire::kEvVectorInvalidate:
    case wire::kEvL2Flush:
    case wire::kEvL2InvalidateBuffer:
      ++d.uncompared;
      break;
    default:
      break;
    }
  }
  d.ub_native = post.diagnostics - pre.diagnostics;
  if (d.ub_lean != d.ub_native) {
    d.add("undefined_behavior", "report_undefined_behavior calls", 0, d.ub_lean, d.ub_native);
  }
  if (cu.sendmsg != want_cu.sendmsg) {
    const auto first = [](const auto &v) {
      return v.empty() ? uint64_t{0} : uint64_t{v[0].first} | uint64_t{v[0].second} << 32;
    };
    d.add("sendmsg", std::to_string(want_cu.sendmsg.size()) + " lean, " +
                         std::to_string(cu.sendmsg.size()) + " native (message | m0 << 32)",
          0, first(want_cu.sendmsg), first(cu.sendmsg));
  }
  if (cu.trap_complete != want_cu.trap_complete) {
    d.add("notify_trap_complete", "trap completions", 0, want_cu.trap_complete, cu.trap_complete);
  }
  if (cu.yield != want_cu.yield) {
    d.add("functional_yield", "request_functional_yield", 0, want_cu.yield, cu.yield);
  }
  if (post.icache_epoch - pre.icache_epoch != want_icache) {
    d.add("icache_invalidate", "instruction cache epoch", pre.icache_epoch,
          pre.icache_epoch + want_icache, post.icache_epoch);
  }
  const auto halted = static_cast<uint32_t>(amd::WfState::HALTED);
  if (post.wf_state == halted && pre.wf_state != halted) {
    if (want.wf_state != halted) {
      d.add("wf_state", "wf_state (native halted the wave)", pre.wf_state, want.wf_state,
            post.wf_state);
    }
    return d;
  }
  std::vector<uint8_t> ts(pre.sgpr.size()), tv(pre.vgpr.size());
  uint32_t special = 0;
  for (const auto &w : r.writes) {
    special |= 1u << w.kind;
    switch (w.kind) {
    case wire::kSgpr:
      for (uint32_t k = 0; k < w.width; ++k) {
        want.sgpr[w.index + k] = w.values[k];
        ts[w.index + k] = 1;
      }
      break;
    case wire::kVgpr:
      for (uint32_t k = 0; k < w.width; ++k) {
        for (uint32_t l = 0; l < lanes; ++l) {
          if (w.lane_mask >> l & 1) {
            const size_t i = size_t{w.index + k} * lanes + l;
            want.vgpr[i] = w.values[size_t{k} * lanes + l];
            tv[i] = 1;
          }
        }
      }
      break;
    case wire::kExec:
      want.exec = replace_words(want.exec, w);
      break;
    case wire::kVcc:
      want.vcc = replace_words(want.vcc, w);
      break;
    case wire::kFlatScratch:
      want.flat_scratch = replace_words(want.flat_scratch, w);
      break;
    case wire::kPc:
      want.pc = replace_words(want.pc, w);
      break;
    case wire::kScc:
      want.status = (want.status & ~1u) | (w.values[0] & 1u);
      break;
    case wire::kM0:
      want.m0 = w.values[0];
      break;
    case wire::kMode:
      want.mode = w.values[0];
      break;
    case wire::kTrapsts:
      want.trapsts = w.values[0];
      break;
    case wire::kStatus:
      want.status = w.values[0];
      break;
    case wire::kTtmp:
      for (uint32_t k = 0; k < w.width; ++k) {
        want.ttmp[w.index + k] = w.values[k];
      }
      break;
    default:
      d.add("unsupported_write", "kind " + std::to_string(w.kind), 0, 0, 0);
    }
  }
  d.clock_allowed = clock_allowance(h, r, post, want);
  auto cmp = [&](bool touched, const std::string &loc, uint64_t p, uint64_t l, uint64_t n) {
    if (l != n) {
      d.add(touched ? "value" : "unexpected", loc, p, l, n);
    }
  };
  auto word = [&](uint8_t kind, uint32_t index, uint32_t lane, bool touched,
                  const std::string &loc, uint32_t p, uint32_t l, uint32_t n, const auto &bank) {
    if (l == n) {
      return;
    }
    if (touched && !r.allowances.empty()) {
      const wire::Allowance *a = allowance_of(r, kind, index, lane);
      if (a && wire::allowed_in_bank(r, *a, bank, wire::is_vector(kind) ? lanes : 1)) {
        ++d.allowed;
        return;
      }
    }
    d.add(touched ? "value" : "unexpected", loc, p, l, n);
  };
  for (size_t i = 0; i < want.sgpr.size(); ++i) {
    word(wire::kSgpr, static_cast<uint32_t>(i), 0, ts[i], "s" + std::to_string(i), pre.sgpr[i],
         want.sgpr[i], post.sgpr[i], post.sgpr);
  }
  for (size_t i = 0; i < want.vgpr.size() && i < post.vgpr.size(); ++i) {
    if (want.vgpr[i] == post.vgpr[i]) {
      continue;
    }
    word(wire::kVgpr, static_cast<uint32_t>(i / lanes), static_cast<uint32_t>(i % lanes), tv[i],
         "v" + std::to_string(i / lanes) + "[" + std::to_string(i % lanes) + "]", pre.vgpr[i],
         want.vgpr[i], post.vgpr[i], post.vgpr);
  }
  if (want.vgpr.size() != post.vgpr.size()) {
    d.add("unexpected", "VGPR count", pre.vgpr.size() / lanes, want.vgpr.size() / lanes,
          post.vgpr.size() / lanes);
  }
  const auto w = [&](unsigned kind) { return (special >> kind & 1) != 0; };
  cmp(w(wire::kExec), "exec", pre.exec, want.exec, post.exec);
  cmp(w(wire::kVcc), "vcc", pre.vcc, want.vcc, post.vcc);
  cmp(w(wire::kM0), "m0", pre.m0, want.m0, post.m0);
  cmp(w(wire::kStatus) || w(wire::kScc), "status", pre.status, want.status, post.status);
  cmp(w(wire::kMode), "mode", pre.mode, want.mode, post.mode);
  cmp(w(wire::kTrapsts), "trapsts", pre.trapsts, want.trapsts, post.trapsts);
  for (uint32_t i = 0; i < 16; ++i) {
    word(wire::kTtmp, i, 0, w(wire::kTtmp), "ttmp" + std::to_string(i), pre.ttmp[i], want.ttmp[i],
         post.ttmp[i], post.ttmp);
  }
  want.causes = pre.causes | r.causes;
  cmp(r.causes != 0, "pending_alu_causes", pre.causes, want.causes, post.causes);
  cmp(w(wire::kFlatScratch), "flat_scratch", pre.flat_scratch, want.flat_scratch,
      post.flat_scratch);
  cmp(w(wire::kPc), "pc", pre.pc, want.pc, post.pc);
  cmp(false, "wf_state", pre.wf_state, want.wf_state, post.wf_state);
  cmp(false, "end_reason", pre.end_reason, want.end_reason, post.end_reason);
  cmp(false, "sleep_cycles", pre.sleep, want.sleep, post.sleep);
  static const char *const targets[10] = {"vmcnt",    "lgkmcnt",  "expcnt",    "vscnt",
                                          "dscnt",    "kmcnt",    "tensorcnt", "asynccnt",
                                          "samplecnt", "bvhcnt"};
  for (int i = 0; i < 10; ++i) {
    cmp(false, std::string("wait_target.") + targets[i], target_word(pre.target, i),
        target_word(want.target, i), target_word(post.target, i));
    // The class callback changes no wait counter (the compute unit counts a request at issue).
    cmp(false, std::string("wait_counter.") + targets[i], counter_word(pre.counters, i),
        counter_word(want.counters, i), counter_word(post.counters, i));
  }
  cmp(false, "trap_interrupt_sent", pre.interrupt_sent, want.interrupt_sent, post.interrupt_sent);
  cmp(false, "self_halted", pre.self_halted, want.self_halted, post.self_halted);
  cmp(false, "debug_halted", pre.debug_halted, want.debug_halted, post.debug_halted);
  cmp(false, "debug_single_step", pre.single_step, want.single_step, post.single_step);
  cmp(false, "in_trap_handler", pre.in_trap, want.in_trap, post.in_trap);
  cmp(false, "trap_resume_exec_edited", pre.resume_edited, want.resume_edited,
      post.resume_edited);
  // MODE[19:12] carries the VGPR-MSB bank: a MODE write sets it (Wavefront::set_mode_raw).
  if (w(wire::kMode)) {
    want.ext[kExtVgprMsb] = amd::mode_layout_to_set_vgpr_msb(
        static_cast<uint8_t>((want.mode & amd::VGPR_MSB_MODE_MASK) >> amd::VGPR_MSB_MODE_SHIFT));
  }
  for (unsigned i = 0; i < kExtCount; ++i) {
    cmp(false, kExtNames[i], pre.ext[i], want.ext[i], post.ext[i]);
  }
  const uint32_t lean_error = pre.error ? pre.error : r.exec_error;
  if (lean_error != post.error) {
    d.add("exec_error", "instruction_execution_error", pre.error, lean_error, post.error);
  }
  const bool lean_mem = !r.mem.empty();
  if ((native_req != nullptr) != lean_mem) {
    d.add("memory_request", "memory request", 0, lean_mem, native_req != nullptr);
  } else if (lean_mem && lean_req) {
    for (const mem::FieldDiff &f : mem::compare(*lean_req, *native_req)) {
      d.add("memory_field", f.loc, 0, f.lean, f.native);
    }
  }
  return d;
}

// ---------------------------------------------------------------------------------------------
// Dispatch

template <Mode M> void dispatch(size_t id, rj::Instruction &inst, void *ctx) {
  State &s = state();
  const rj::Instruction::ExecuteFn native = rj::cdna5::execution_backend().instruction_callbacks[id];
  count(id, kCalls);
  if (M == Mode::Lean && !s.covered[id]) {
    count(id, kNotCovered);
    native(inst, ctx);
    return;
  }
  Wave &wf = *static_cast<Wave *>(ctx);
  // The native callback owns delegated operands (execute_with_backend in
  // G/cdna5/execution_backend_exec.cpp).
  if (rj::ScopedOperandDelegate::active()) {
    count(id, kGuard);
    native(inst, ctx);
    return;
  }
  if (!ffi::enter_thread(*s.api)) {
    fatal("rjisa_ffi_thread_enter failed");
  }
  const ScratchLease lease;
  Scratch &sc = *lease;
  Request &q = sc.q;
  gather(id, inst, wf, q);
  if (q.h.target < s.targets.size()) {
    s.targets[q.h.target].fetch_add(1, std::memory_order_relaxed);
  }
  ffi::Buf reply(*s.api);
  call_lean(q, reply);
  const rjisa_ffi_buf &bytes = reply.b;
  wire::Reply &r = sc.r;
  std::string &why = sc.why;
  if (!wire::parse_reply(bytes.data, bytes.size, static_cast<uint32_t>(id), wf.wf_size(), r, why,
                         kWire)) {
    fail_reply("malformed_reply", wf, q, bytes, why);
  }
  switch (r.status) {
  case wire::kRejected:
    fail_reply("rejected_request", wf, q, bytes, r.detail);
  case wire::kNotCovered:
    count(id, kNotCovered);
    native(inst, ctx);
    return;
  case wire::kModelGap:
    count(id, kModelGap);
    note_gap(id, r.detail);
    note_detail(id, r.batch_miss ? "batch_miss" : "model_gap", r.detail);
    if (r.batch_miss) {
      count(id, kBatchMiss);
      note_miss(id, r.detail);
    }
    native(inst, ctx);
    return;
  default:
    break;
  }
  if (!wire::check_writes(r, limits(wf), why)) {
    fail_reply("malformed_reply", wf, q, bytes, why);
  }
  // A class callback hands over at most one request (set_data).
  if (r.mem.size() > 1) {
    fail_reply("malformed_reply", wf, q, bytes,
               std::to_string(r.mem.size()) + " memory request records");
  }
  const uint32_t src0 = q.nwords == 2 && is_vop_e32(kClasses[id].enc) ? q.words[0] & 0x1ffu : 0u;
  const bool dpp = src0 == 250 || src0 == 233 || src0 == 234;
  if (M == Mode::Lean) {
    // Build the request state before any effect, so a state the adapter cannot build falls back
    // to the native callback with nothing applied.
    std::unique_ptr<rj::DynamicInstState> req;
    if (!r.mem.empty()) {
      req = mem::build(r.mem[0], wf.vgpr_alloc().base, &inst, why);
      if (!req) {
        count(id, kEffectUnsupported);
        count(id, kEffectMemory);
        note_gap(id, why);
        note_detail(id, "effect_unsupported", why);
        native(inst, ctx);
        return;
      }
    }
    apply(wf, q, r);
    if (req) {
      inst.set_data(std::move(req));
      count(id, kServedMemory);
    }
    count(id, kServed);
    if (!r.allowances.empty()) {
      count(id, kServedAllowance);
    }
    if (!r.events.empty()) {
      count(id, kServedEvents);
      count(id, kUbLean, count_events(r, wire::kEvUndefinedBehavior));
    }
    count(id, kServedDpp, dpp);
    // Last on the wave: an end with nothing outstanding frees and resets the wave.
    apply_events(wf, r);
    return;
  }
  // A record the adapter cannot build is counted as in lean mode; the rest is still compared.
  std::unique_ptr<rj::DynamicInstState> lean_req;
  if (!r.mem.empty()) {
    lean_req = mem::build(r.mem[0], wf.vgpr_alloc().base, nullptr, why);
    if (!lean_req) {
      count(id, kEffectUnsupported);
      count(id, kEffectMemory);
      note_gap(id, why);
      note_detail(id, "effect_unsupported", why);
    }
  }
  const uint32_t lanes = wf.wf_size();
  const Snapshot pre = snapshot(wf, inst);
  const LeanBackendAccess::CuEvents cu = LeanBackendAccess::capture(wf, [&] { native(inst, ctx); });
  const Snapshot post = snapshot(wf, inst);
  const rj::DynamicInstState *native_req = post.data && !pre.data ? inst.data() : nullptr;
  const Diff d = compare(q.h, pre, post, r, lanes, native_req, lean_req.get(), cu);
  count(id, kServed);
  count(id, kCompared);
  if (lean_req) {
    count(id, kServedMemory);
  }
  if (!r.allowances.empty()) {
    count(id, kServedAllowance);
  }
  if (!r.events.empty()) {
    count(id, kServedEvents);
  }
  count(id, kServedDpp, dpp);
  count(id, kShadowEventsUncompared, d.uncompared);
  count(id, kUbLean, d.ub_lean);
  count(id, kUbNative, d.ub_native);
  if (d.ub_lean != d.ub_native) {
    count(id, kUbDiffer);
    std::lock_guard<std::mutex> lock(s.mu);
    if (s.ub_logged < s.log_max) {
      ++s.ub_logged;
      log_line(record("shadow_ub_differ", wf, q, bytes,
                      ",\"ub_lean\":" + std::to_string(d.ub_lean) +
                          ",\"ub_native\":" + std::to_string(d.ub_native)));
    }
  }
  if (d.allowed) {
    s.counters[id * kCounters + kShadowAllowedWords].fetch_add(d.allowed,
                                                               std::memory_order_relaxed);
    if (!d.count) {
      count(id, kShadowAllowed);
    }
  }
  if (d.clock_allowed && !d.count) {
    count(id, kShadowClockAllowed);
  }
  if (!d.count) {
    return;
  }
  count(id, kMismatched);
  s.mismatches.fetch_add(1, std::memory_order_relaxed);
  std::lock_guard<std::mutex> lock(s.mu);
  if (s.logged < s.log_max) {
    ++s.logged;
    log_line(record("shadow_mismatch", wf, q, bytes,
                    ",\"mismatches\":" + std::to_string(d.count) + ",\"details\":[" + d.details +
                        "]"));
  }
}

template <Mode M, size_t Id> void adapter(rj::Instruction &inst, void *ctx) {
  dispatch<M>(Id, inst, ctx);
}

template <Mode M, size_t... I>
constexpr std::array<rj::Instruction::ExecuteFn, kCount> make_table(std::index_sequence<I...>) {
  return {{&adapter<M, I>...}};
}

constexpr auto kLeanTable = make_table<Mode::Lean>(std::make_index_sequence<kCount>{});
constexpr auto kShadowTable = make_table<Mode::Shadow>(std::make_index_sequence<kCount>{});

const rj::IsaExecutionBackend &adapter_backend(Mode m) {
  static const rj::IsaExecutionBackend lean{
      .instruction_callbacks = kLeanTable.data(),
      .instruction_callback_count = kLeanTable.size(),
      .operand_backend = rj::cdna5::Operand::full_execution_backend(),
  };
  static const rj::IsaExecutionBackend shadow{
      .instruction_callbacks = kShadowTable.data(),
      .instruction_callback_count = kShadowTable.size(),
      .operand_backend = rj::cdna5::Operand::full_execution_backend(),
  };
  return m == Mode::Lean ? lean : shadow;
}

// ---------------------------------------------------------------------------------------------
// Loading and the exit report

// An environment path: `<name>_CDNA5` when set (a process that runs both adapters), else
// `<name>`, the cdna4 adapter's variable; `%p` stands for the process id.
std::string env_path(const char *name) {
  const std::string own = std::string(name) + "_CDNA5";
  const char *p = std::getenv(own.c_str());
  if (!p || !*p) {
    p = std::getenv(name);
  }
  if (!p || !*p) {
    return {};
  }
  std::string path = p;
  for (size_t at; (at = path.find("%p")) != std::string::npos;) {
    path.replace(at, 2, std::to_string(::getpid()));
  }
  return path;
}

void load_library() {
  State &s = state();
  std::lock_guard<std::mutex> lock(s.mu);
  if (s.api5) {
    return;
  }
  const char *lib = std::getenv("RJ_LEAN_BACKEND_LIB");
  if (!lib || !*lib) {
    fatal("the lean and shadow execution backends need RJ_LEAN_BACKEND_LIB (libRjIsaFfi.so)");
  }
  std::string err;
  const ffi::Api5 *api5 = ffi::load_cdna5(lib, err);
  if (!api5) {
    fatal(err);
  }
  const ffi::Api *api = api5->base;
  {
    ffi::Buf probe(*api);
    if (api5->exec_cdna5(0, nullptr, 0, 0, nullptr, 0, &probe.b) != RJISA_FFI_OK) {
      fatal("rjisa_ffi_exec_cdna5 failed on the wire version probe");
    }
    const uint16_t v = wire::reply_version(probe.b.data, probe.b.size);
    if (v != kWire) {
      fatal(std::string(lib) + " speaks cdna5 wire version " + std::to_string(v) +
            ", this adapter wire version " + std::to_string(kWire) +
            ": build the library and rocjitsu from one checkout");
    }
  }
  uint32_t n = 0;
  uint64_t digest = 0;
  if (api5->cdna5_table(&n, &digest) != RJISA_FFI_OK || n != kCount ||
      digest != RJISA_CDNA5_TABLE_DIGEST) {
    char b[200];
    std::snprintf(b, sizeof b,
                  "cdna5 class table mismatch: library %u classes digest %016llx, rocjitsu "
                  "adapter %zu classes digest %016llx",
                  n, static_cast<unsigned long long>(digest), kCount,
                  static_cast<unsigned long long>(RJISA_CDNA5_TABLE_DIGEST));
    fatal(b);
  }
  ffi::Buf cov(*api);
  if (api5->cdna5_coverage(&cov.b) != RJISA_FFI_OK || cov.b.size != kCount) {
    fatal("rjisa_ffi_cdna5_coverage returned a table of the wrong size");
  }
  for (size_t i = 0; i < kCount; ++i) {
    s.covered[i] = cov.b.data[i] != 0;
    s.covered_count += s.covered[i];
  }
  s.report_path = env_path("RJISA_FFI_REPORT");
  s.log_path = env_path("RJISA_SHADOW_LOG");
  if (!s.log_path.empty()) {
    s.log = std::fopen(s.log_path.c_str(), "a");
    if (!s.log) {
      fatal("cannot open the shadow log " + s.log_path);
    }
  }
  if (const char *p = std::getenv("RJISA_SHADOW_LOG_MAX"); p && *p) {
    s.log_max = std::strtoull(p, nullptr, 10);
  }
  s.lib = lib;
  s.api = api;
  s.api5 = api5;
  std::fprintf(stderr, "rjisa lean backend: %s: %zu cdna5 classes, %u covered by Lean\n", lib,
               kCount, s.covered_count);
}

void write_report() {
  State &s = state();
  if (!s.api5) {
    return;
  }
  uint64_t tot[kCounters] = {};
  std::string rows;
  uint32_t classes = 0;
  for (size_t id = 0; id < kCount; ++id) {
    const uint64_t calls = s.counters[id * kCounters + kCalls].load();
    if (!calls) {
      continue;
    }
    ++classes;
    std::string row = std::string("  {\"class_id\":") + std::to_string(id) + ",\"class\":\"" +
                      kClasses[id].cls + "\",\"covered\":" + (s.covered[id] ? "true" : "false");
    for (unsigned c = 0; c < kCounters; ++c) {
      const uint64_t v = s.counters[id * kCounters + c].load();
      tot[c] += v;
      row += std::string(",\"") + kCounterNames[c] + "\":" + std::to_string(v);
    }
    if (s.gap_seen[id].load()) {
      std::lock_guard<std::mutex> lock(s.mu);
      row += ",\"first_model_gap\":\"" + json_escape(s.gap_detail[id]) + "\"";
    }
    if (s.miss_seen[id].load()) {
      std::lock_guard<std::mutex> lock(s.mu);
      row += ",\"first_batch_miss\":\"" + json_escape(s.miss_detail[id]) + "\"";
    }
    {
      std::lock_guard<std::mutex> lock(s.mu);
      if (!s.details[id].empty()) {
        row += ",\"fallback_details\":[";
        for (size_t k = 0; k < s.details[id].size(); ++k) {
          const State::DetailCount &d = s.details[id][k];
          row += std::string(k ? "," : "") + "{\"kind\":\"" + d.kind + "\",\"detail\":\"" +
                 json_escape(d.detail) + "\",\"calls\":" + std::to_string(d.calls) + "}";
        }
        row += "],\"fallback_details_other\":" + std::to_string(s.details_other[id]);
      }
    }
    rows += (rows.empty() ? "" : ",\n") + row + "}";
  }
  std::string totals = "{\"classes_executed\":" + std::to_string(classes);
  for (unsigned c = 0; c < kCounters; ++c) {
    totals += std::string(",\"") + kCounterNames[c] + "\":" + std::to_string(tot[c]);
  }
  totals += ",\"shadow_logged\":" + std::to_string(s.logged) +
            ",\"shadow_ub_logged\":" + std::to_string(s.ub_logged) +
            ",\"lean_ns\":" + std::to_string(s.lean_ns.load()) + "}";
  std::string targets;
  for (size_t t = 0; t < s.targets.size(); ++t) {
    if (const uint64_t v = s.targets[t].load()) {
      targets += (targets.empty() ? "\"" : ",\"") + std::to_string(t) + "\":" + std::to_string(v);
    }
  }
  std::string modes = std::string(s.used[0] ? "\"lean\"" : "") +
                      (s.used[0] && s.used[1] ? "," : "") + (s.used[1] ? "\"shadow\"" : "");
  std::fprintf(stderr, "rjisa lean backend (cdna5): modes [%s], %s\n", modes.c_str(),
               totals.c_str());
  if (!s.report_path.empty()) {
    std::FILE *f = std::fopen(s.report_path.c_str(), "w");
    if (!f) {
      fatal("cannot write the report " + s.report_path);
    }
    std::fprintf(f,
                 "{\"schema\":\"lean-rj-isa/lean-backend-report/v6\",\"arch\":\"cdna5\","
                 "\"wire_version\":%u,\"library\":\"%s\",\"modes\":[%s],\"classes\":%zu,"
                 "\"covered\":%u,\"targets\":{%s},\"shadow_log\":\"%s\",\n"
                 "\"totals\":%s,\n\"per_class\":[\n%s\n]}\n",
                 static_cast<unsigned>(kWire), s.lib.c_str(), modes.c_str(), kCount,
                 s.covered_count, targets.c_str(), s.log_path.c_str(), totals.c_str(),
                 rows.c_str());
    std::fclose(f);
  }
  if (s.log) {
    std::fflush(s.log);
  }
}

struct Reporter {
  ~Reporter() { write_report(); }
} reporter;

} // namespace

const rj::IsaExecutionBackend *select_execution_backend(std::string_view configured) {
  // RJ_EXECUTION_BACKEND_CDNA5 selects the cdna5 backend alone (the cdna4 decoders of the same
  // process keep RJ_EXECUTION_BACKEND or their key); otherwise as the cdna4 adapter.
  const char *env = std::getenv("RJ_EXECUTION_BACKEND_CDNA5");
  if (!env || !*env) {
    env = std::getenv("RJ_EXECUTION_BACKEND");
  }
  const std::string_view mode = env && *env ? std::string_view(env) : configured;
  if (mode.empty() || mode == "native") {
    return &rj::cdna5::execution_backend();
  }
  if (mode != "lean" && mode != "shadow") {
    fatal("execution backend '" + std::string(mode) + "' is not native, lean or shadow");
  }
  load_library();
  const Mode m = mode == "lean" ? Mode::Lean : Mode::Shadow;
  {
    std::lock_guard<std::mutex> lock(state().mu);
    state().used[m == Mode::Shadow] = true;
  }
  return &adapter_backend(m);
}

} // namespace rjisa::cdna5
