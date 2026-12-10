// SPDX-License-Identifier: MIT
// Level B adapter for gfx950 (cdna4): docs/ffi.md, "Level B", "Shadow mode" (wire version 4).
//
// One callback per cdna4 class (cdna4_adapter_table.inc, generated from forms.jsonl; the ids are
// checked against rocjitsu's InstructionExecutionId below). A callback gathers the request
// (encoding, implicit wave state, apertures, LDS window, wave identity, run state, wait counters,
// trap fields, register block bases, the CU view with the clocks as rocjitsu returns them at the
// call, and the register batch: the values of every register the decoded operands name), calls
// RjIsaFfi's rjisa_lean_exec_cdna4 and, by mode:
//   lean    applies a served reply (writes including PC and FLAT_SCRATCH, pending ALU causes,
//           execution error; the representative of every NaN allowance; the memory request,
//           built into the native request state and attached with set_data, so rocjitsu's
//           pipeline completes it: lean_mem_cdna4.h; then the events in order, each through the
//           rocjitsu call the native body makes: apply_events) or runs the native callback when
//           Lean does not cover the class (no gather), answers "not covered" or "model gap" (a
//           batch miss, a read outside the batch, is a model gap counted as `batch_miss`), or
//           the reply carries a request state the adapter cannot build;
//   shadow  calls Lean for every instruction; for a served reply snapshots the wave, runs the
//           native callback once (capturing the messages, trap completions and yield request it
//           makes and the diagnostics it reports), snapshots again and compares the native result
//           with the snapshot plus Lean's writes, causes and events (values, writes outside
//           Lean's set, pending ALU causes, execution error, wait counters, run state, end
//           reason, wait target, sleep count, trap flags, messages, yield request, trap
//           completions, instruction cache invalidations, and the memory request field by field:
//           presence, kind and every `exact` field, per-lane fields in the exec_mask lanes); a
//           native word inside a Lean NaN allowance is an allowed difference, a clock read
//           (s_memtime, s_memrealtime) whose native value is at or after the request's sample a
//           clock allowance (`clock_allowance`), any other difference a mismatch; every
//           mismatch is counted, the first N are logged replayably.
//           Diagnostics (undefinedBehavior events against report_undefined_behavior calls) are
//           counted per class and logged, not mismatches.
// A malformed reply, a rejected request or a write outside the wave is fatal in both modes.
#include "lean_backend_cdna4.h"
#include "lean_mem_cdna4.h"
#include "lean_profile_cdna4.h"

#include "rjisa_runtime.h"
#include "rjisa_wire.hpp"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna4/execution_backend.h"
#include "rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.h"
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

namespace rjisa {

// Friend of amdgpu::Wavefront and amdgpu::ComputeUnitCore (patch 0001): the owning compute unit,
// whose raw register storage the request gather and the shadow snapshots read without producing
// observation callbacks, the trap state no getter returns, and the shadow capture of the CU-side
// events of one native callback.
struct LeanBackendAccess {
  using Wf = ::rocjitsu::amdgpu::Wavefront;
  using Cu = ::rocjitsu::amdgpu::ComputeUnitCore;

  static const Cu &cu(const Wf &wf) { return wf.raw_cu(); }
  static bool trap_resume_exec_edited(const Wf &wf) { return wf.trap_resume_exec_edited_; }
  static uint64_t icache_epoch(const Wf &wf) { return wf.raw_cu().inst_cache_.epoch(); }

  // What a native callback made the CU do: messages with the live M0, trap completions, the
  // functional-yield request.
  struct CuEvents {
    std::vector<std::pair<uint32_t, uint32_t>> sendmsg;
    uint32_t trap_complete = 0;
    bool yield = false;
  };

  // Run `body` with the CU's message and trap-completion handlers wrapped (each call recorded,
  // then forwarded to the installed handler) and the yield request cleared; restore all three
  // afterwards (the yield request ORed with the body's).
  template <typename F> static CuEvents capture(Wf &wf, F &&body) {
    Cu &cu = wf.raw_cu();
    CuEvents ev;
    struct Restore {
      Cu &cu;
      Cu::SendmsgHandler send;
      Cu::TrapCompletionHandler done;
      bool yield;
      ~Restore() {
        cu.functional_yield_requested_ = yield || cu.functional_yield_requested_;
        cu.sendmsg_handler_ = std::move(send);
        cu.trap_completion_handler_ = std::move(done);
      }
    } restore{cu, std::move(cu.sendmsg_handler_), std::move(cu.trap_completion_handler_),
              std::exchange(cu.functional_yield_requested_, false)};
    cu.sendmsg_handler_ = [&restore, &ev](Wf &w, uint32_t message) {
      ev.sendmsg.emplace_back(message, w.m0());
      return restore.send && restore.send(w, message);
    };
    cu.trap_completion_handler_ = [&restore, &ev](Wf &w) {
      ++ev.trap_complete;
      if (restore.done) {
        restore.done(w);
      }
    };
    body();
    ev.yield = cu.functional_yield_requested_;
    return ev;
  }
};

namespace cdna4 {
namespace {

namespace rj = ::rocjitsu;
namespace amd = ::rocjitsu::amdgpu;
using Wave = rj::cdna4::Isa::Context;
using rj::RegClass;

// ---------------------------------------------------------------------------------------------
// Class table

struct ClassInfo {
  const char *cls;
  const char *mnemonic;
  const char *enc;
  uint8_t base_words;
  bool implied_literal;
};

constexpr ClassInfo kClasses[] = {
#define RJISA_CDNA4_CLASS(id, cls, mn, enc, base, implied, nout, nin, outs, ins, implicit)        \
  {#cls, mn, enc, base, implied != 0},
#include "cdna4_adapter_table.inc"
#undef RJISA_CDNA4_CLASS
};
constexpr size_t kCount = RJISA_CDNA4_CLASS_COUNT;
static_assert(std::size(kClasses) == kCount);
static_assert(static_cast<size_t>(rj::cdna4::InstructionExecutionId::Count) == kCount,
              "cdna4_adapter_table.inc and rocjitsu's class list differ in length");
#define RJISA_CDNA4_CLASS(id, cls, ...)                                                           \
  static_assert(static_cast<size_t>(rj::cdna4::InstructionExecutionId::cls) == id,               \
                "class id of " #cls);
#include "cdna4_adapter_table.inc"
#undef RJISA_CDNA4_CLASS

constexpr bool is_vop_e32(std::string_view enc) {
  return enc == "VOP1" || enc == "VOP2" || enc == "VOPC";
}

// ---------------------------------------------------------------------------------------------
// State and counters

enum class Mode : uint8_t { Lean, Shadow };

enum Counter : unsigned {
  kCalls,
  kGuard,
  kNotCovered,
  kModelGap,
  kBatchMiss,         //   of which: reads outside the request's batch (wire version 4)
  kServed,
  kEffectUnsupported, // lean mode: served, but carries effects the adapter cannot apply (fallback)
  kEffectMemory,      //   of which: memory requests the adapter cannot build
  kServedAllowance,   // served replies carrying at least one NaN allowance
  kServedMemory,      // served replies with a memory request (lean: attached; shadow: compared)
  kServedEvents,      // served replies carrying events (lean: applied; shadow: compared)
  kServedDpp,         // served VOP1/VOP2/VOPC calls with a DPP word (src0 = 250)
  kServedSdwa,        // served VOP1/VOP2/VOPC calls with an SDWA word (src0 = 249)
  kCompared,
  kMismatched,
  kShadowAllowed,      // compared calls whose only differences are allowed NaN payloads
  kShadowAllowedWords, // words that differed inside their allowance
  kShadowClockAllowed, // compared clock reads (s_memtime, s_memrealtime) whose only difference is
                       // a native clock after the request's sample (`clock_allowance`)
  kShadowEventsUncompared, // events of compared calls no wave or CU state shows (per event)
  kUbLean,                 // Lean undefinedBehavior events (lean: reported; shadow: compared)
  kUbNative,               // shadow: native report_undefined_behavior calls of compared calls
  kUbDiffer,               // shadow: compared calls whose two diagnostic counts differ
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
  std::mutex mu; // loading, logging
  const ffi::Api *api = nullptr;
  std::string lib;
  std::array<uint8_t, kCount> covered{};
  uint32_t covered_count = 0;
  std::unique_ptr<std::atomic<uint64_t>[]> counters =
      std::make_unique<std::atomic<uint64_t>[]>(kCount * kCounters);
  std::atomic<uint64_t> lean_ns{0};
  std::atomic<uint64_t> mismatches{0};
  // The first model-gap detail of each class (set once, under mu).
  std::unique_ptr<std::atomic<bool>[]> gap_seen = std::make_unique<std::atomic<bool>[]>(kCount);
  std::vector<std::string> gap_detail = std::vector<std::string>(kCount);
  // The same for batch misses.
  std::unique_ptr<std::atomic<bool>[]> miss_seen = std::make_unique<std::atomic<bool>[]>(kCount);
  std::vector<std::string> miss_detail = std::vector<std::string>(kCount);
  // Every fallback detail of each class with its call count, by kind (model_gap, batch_miss,
  // effect_unsupported): the first kMaxDetails distinct (kind, detail) pairs of a class, the calls
  // of any further pair in `details_other` (under mu).
  struct DetailCount {
    const char *kind;
    std::string detail;
    uint64_t calls;
  };
  std::vector<std::vector<DetailCount>> details = std::vector<std::vector<DetailCount>>(kCount);
  std::vector<uint64_t> details_other = std::vector<uint64_t>(kCount);
  uint64_t logged = 0;    // shadow_mismatch records
  uint64_t ub_logged = 0; // shadow_ub_differ records (their own RJISA_SHADOW_LOG_MAX budget)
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

// Keep the first model-gap (or batch-miss) detail of a class for the report.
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

// Count one fallback call of class `id` under its kind and detail (the report's
// `fallback_details`).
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
  std::fprintf(stderr, "rjisa lean backend: FATAL: %s\n", what.c_str());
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

uint32_t sgpr_at(const Wave &wf, uint32_t index) {
  return LeanBackendAccess::cu(wf).read_sgpr_storage(wf.sgpr_alloc().base + index);
}

// `offset` in the wave's unified VGPR space: VGPR n at n, AccVGPR n at ACC_VGPR_OFFSET + n.
uint32_t vgpr_at(const Wave &wf, uint32_t offset, uint32_t lane) {
  return LeanBackendAccess::cu(wf).read_vgpr_storage_bounded(wf.vgpr_alloc().base + offset, lane);
}

// SGPRs an operand may address: the 16-rounded allocation (`Wavefront::rounded_sgpr_count`,
// `exceeds_rounded_sgpr_allocation`), as the operand layer's `sgprRangeAddressable`.
uint32_t addressable_sgprs(const Wave &wf) {
  return Wave::rounded_sgpr_count(wf.num_sgprs(), wf.cu().sgprs_per_wf());
}

// A source register region the native callback reads through RegisterAccess; `apply` publishes
// it before the writes, as the native body's reads.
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
  uint64_t literal = 0;
  std::vector<uint8_t> bytes;
};

// The literal of a base-1 encoding: the second word, unless it is an SDWA or DPP extension word
// (src0 = 249 or 250). Lean checks the result against its own decode.
uint64_t literal_of(size_t id, const uint32_t *w, uint32_t nwords) {
  const ClassInfo &c = kClasses[id];
  return wire::cdna4_literal(c.base_words, c.implied_literal, is_vop_e32(c.enc), w, nwords);
}

// The unified VGPR offset the native body accesses for a VGPR or AccVGPR operand at unified
// offset `offset`: the wave's GPR index (MODE.GPR_IDX_EN, M0[7:0] offset, M0[15:12] roles) applied
// for the operand's role, as Operand::read_lane_chunk_exec and the other reads do with
// vgpr_msb_role() and write_lane_chunk_exec and the other writes with vgpr_msb_role(), Dst when
// that is None (generated/cdna4/operand_exec.cpp:126-127, :158-160; amdgpu::apply_gpr_idx,
// vm/amdgpu/wavefront.h:1737-1753).
uint32_t indexed_vgpr_offset(const Wave &wf, const rj::Operand *op, bool source,
                             uint32_t offset) {
  const amd::VgprMsbRole role = op->vgpr_msb_role();
  return amd::apply_gpr_idx(
      wf, offset, !source && role == amd::VgprMsbRole::None ? amd::VgprMsbRole::Dst : role);
}

// Add the registers one decoded operand names to the batch, read from raw storage (no
// observation callbacks): SGPRs inside the addressable allocation, whole VGPRs and AccVGPRs inside
// their bank (one copy of the register's lanes) at the GPR-indexed offset the native body
// accesses (`indexed_vgpr_offset`), TTMPs. The implicit registers (EXEC, VCC, SCC, M0,
// FLAT_SCRATCH, PC) are header fields and constants are part of the encoding. A register outside
// the wave stays out of the batch: Lean reads 0 outside the wave's storage and reports any other
// read of it as a batch miss.
void gather_operand(const Wave &wf, const rj::Operand *op, bool source, Request &q) {
  if (!op) {
    return;
  }
  const std::optional<rj::RegisterRef> ref = op->to_register_ref();
  if (!ref) {
    return;
  }
  const uint32_t index = ref->index, n = ref->width;
  const bool publish = source && op->reads_value();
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
  case RegClass::VGPR:
  case RegClass::ACC_VGPR: {
    const uint32_t offset = indexed_vgpr_offset(
        wf, op, source,
        (ref->cls == RegClass::ACC_VGPR ? amd::ACC_VGPR_OFFSET : 0u) + index);
    const bool acc = offset >= amd::ACC_VGPR_OFFSET;
    if (wf.vgpr_bank(acc).contains(offset, n)) {
      const uint32_t base = wf.vgpr_alloc().base + offset;
      const uint32_t key =
          acc ? wire::kAccKeyBase + (offset - amd::ACC_VGPR_OFFSET) : offset;
      for (uint32_t k = 0; k < n; ++k) {
        if (uint32_t *lanes = b.add_vector(static_cast<uint16_t>(key + k))) {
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

// Fill `q` (its vectors reused) with the request of one call: the header and the batch of every
// source and destination operand.
void gather(size_t id, const rj::Instruction &inst, const Wave &wf, Request &q) {
  q.words = inst.raw_encoding();
  q.nwords = static_cast<uint32_t>(inst.size()) / 4;
  q.literal = literal_of(id, q.words, q.nwords);
  wire::RequestHeader &h = q.h;
  h = wire::RequestHeader{};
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
  h.accum_offset = static_cast<uint16_t>(wf.accum_vgpr_base());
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
  h.run = static_cast<uint8_t>(wf.state());
  const amd::WaitCounters &wc = wf.wait_counters();
  const uint8_t wait[10] = {wc.vmcnt, wc.lgkmcnt,   wc.expcnt,   wc.vscnt,     wc.dscnt,
                            wc.kmcnt, wc.tensorcnt, wc.asynccnt, wc.samplecnt, wc.bvhcnt};
  std::copy(std::begin(wait), std::end(wait), std::begin(h.wait));
  h.trap_flags =
      static_cast<uint8_t>((LeanBackendAccess::trap_resume_exec_edited(wf) ? wire::kTrapResumeExecEdited : 0) |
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
  // The clocks as the native body reads them (Wavefront::shader_cycles, realtime_clock).
  h.shader_cycles = wf.shader_cycles();
  h.realtime = wf.realtime_clock();
  q.batch.clear(h.wave_size);
  q.reads.clear();
  for (int i = 0; i < inst.num_src_operands(); ++i) {
    gather_operand(wf, inst.src_operand(i), true, q);
  }
  for (int i = 0; i < inst.num_dst_operands(); ++i) {
    gather_operand(wf, inst.dst_operand(i), false, q);
  }
  wire::encode_request_into(q.bytes, h, q.batch);
}

// Per-thread request and reply storage reused across calls; a nested call on the same thread
// (none is known) gets its own.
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

// Call Lean; the reply stays in `b` (freed with it).
void call_lean(const Request &q, ffi::Buf &b) {
  State &s = state();
  const uint64_t t0 = now_ns();
  if (s.api->exec_cdna4(q.h.class_id, q.words, q.nwords, q.literal, q.bytes.data(), q.bytes.size(),
                        &b.b) != RJISA_FFI_OK) {
    fatal(std::string("rjisa_ffi_exec_cdna4 failed for ") + kClasses[q.h.class_id].cls);
  }
  s.lean_ns.fetch_add(now_ns() - t0, std::memory_order_relaxed);
}


// One JSON line: everything ffi_contract_test --replay needs to re-run the call.
std::string record(const char *event, const Wave &wf, const Request &q,
                   const rjisa_ffi_buf &reply, const std::string &extra) {
  const ClassInfo &c = kClasses[q.h.class_id];
  return std::string("{\"event\":\"") + event + "\",\"class_id\":" +
         std::to_string(q.h.class_id) + ",\"class\":\"" + c.cls + "\",\"mnemonic\":\"" +
         c.mnemonic + "\",\"pc\":\"" + hex64(wf.pc) + "\",\"wave\":{\"dispatch_id\":" +
         std::to_string(wf.dispatch_id()) + ",\"wg_id\":" + std::to_string(wf.wg_id()) +
         ",\"wave_in_group\":" + std::to_string(wf.wave_in_group()) + "},\"words\":\"" +
         hex(q.words, size_t{q.nwords} * 4) + "\",\"literal\":\"" + hex64(q.literal) +
         "\",\"request\":\"" + hex(q.bytes.data(), q.bytes.size()) + "\",\"reply\":\"" +
         hex(reply.data, reply.size) + "\"" + extra + "}";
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
  return {wf.wf_size(), addressable_sgprs(wf), wf.vgpr_bank(false).count, wf.vgpr_bank(true).count};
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
  // Publish the source reads the native callback would have made, then apply the writes in reply
  // order (the order of the body's first write of each unit, each with its final value).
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
    case wire::kVgpr:
    case wire::kAccVgpr: {
      const uint32_t base = wf.vgpr_alloc().base +
                            (w.kind == wire::kAccVgpr ? amd::ACC_VGPR_OFFSET : 0u) + w.index;
      // One region: one write callback per register with the lane mask, as native bodies do.
      const auto region = regs.write_vgpr_region(base, w.width, w.lane_mask);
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
      // As the native body: `wf.pc = target - size`; the issue loop then advances by the size.
      wf.pc = replace_words(wf.pc, w);
      break;
    default:
      fatal("unexpected write kind " + std::to_string(w.kind));
    }
  }
  if (r.causes) {
    // raise_alu_causes, as the native body's cause classifiers: the issue loop takes its slow
    // path on pending causes (compute_unit.cpp:3866-3871) and delivers enabled ones.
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

// Apply a served reply's events in order, after its writes, causes and execution error (as
// Step.afterBody), each through the rocjitsu call the native body makes (docs/control.md, "Event
// vocabulary"). A clock read changes nothing: the request carried the value rocjitsu returned.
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
      // The flag part of set_in_trap_handler. The call also restores EXEC and STATUS.PRIV; those
      // are storage words, which Lean's writes already hold, so they keep the written values.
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
    case wire::kEvShaderCycles:
    case wire::kEvRealtimeClock:
      break;
    default:
      fatal("unexpected event kind " + std::to_string(e.kind)); // parse_reply rejects it
    }
  }
}

uint64_t count_events(const wire::Reply &r, uint16_t kind) {
  return static_cast<uint64_t>(std::count_if(r.events.begin(), r.events.end(),
                                             [&](const wire::Event &e) { return e.kind == kind; }));
}

// ---------------------------------------------------------------------------------------------
// Shadow mode: snapshots and comparison

struct Snapshot {
  uint64_t exec = 0, vcc = 0, pc = 0, flat_scratch = 0;
  uint32_t m0 = 0, status = 0, mode = 0, trapsts = 0, wf_state = 0, error = 0, causes = 0;
  uint32_t ttmp[16] = {};
  uint32_t wait[4] = {}; // vmcnt, lgkmcnt, expcnt, vscnt
  amd::WaitCounters counters{};
  // What events change: end reason, wait target, sleep count, trap flags; the CU's instruction
  // cache epoch and ISA diagnostic count.
  uint32_t end_reason = 0, sleep = 0;
  amd::WaitTarget target{};
  bool interrupt_sent = false, self_halted = false, debug_halted = false, single_step = false;
  bool in_trap = false, resume_edited = false;
  uint64_t icache_epoch = 0, diagnostics = 0;
  bool data = false;
  std::vector<uint32_t> sgpr;
  std::vector<uint32_t> vgpr; // [register * lanes + lane] over vgpr_bank(false)
  std::vector<uint32_t> agpr; // [register * lanes + lane] over vgpr_bank(true)
};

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
  const amd::WaitCounters &wc = wf.wait_counters();
  s.wait[0] = wc.vmcnt;
  s.wait[1] = wc.lgkmcnt;
  s.wait[2] = wc.expcnt;
  s.wait[3] = wc.vscnt;
  s.counters = wc;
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
  s.sgpr.resize(addressable_sgprs(wf));
  for (uint32_t i = 0; i < s.sgpr.size(); ++i) {
    s.sgpr[i] = sgpr_at(wf, i);
  }
  const uint32_t lanes = wf.wf_size();
  for (const bool acc : {false, true}) {
    const amd::RegAllocation bank = wf.vgpr_bank(acc);
    auto &v = acc ? s.agpr : s.vgpr;
    v.resize(size_t{bank.count} * lanes);
    for (uint32_t r = 0; r < bank.count; ++r) {
      for (uint32_t l = 0; l < lanes; ++l) {
        v[size_t{r} * lanes + l] = vgpr_at(wf, bank.base + r, l);
      }
    }
  }
  return s;
}

struct Diff {
  uint64_t count = 0;      // mismatching locations
  uint64_t allowed = 0;    // words that differ inside their NaN allowance
  bool clock_allowed = false; // a clock read inside the clock allowance (`clock_allowance`)
  uint64_t uncompared = 0; // events no wave or CU state shows
  uint64_t ub_lean = 0, ub_native = 0;
  std::string details;  // JSON objects, the first few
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

// The allowance of word (kind, index, lane), if the reply carries one.
const wire::Allowance *allowance_of(const wire::Reply &r, uint8_t kind, uint32_t index,
                                    uint32_t lane) {
  for (const auto &a : r.allowances) {
    if (a.kind == kind && a.index == index && a.lane == lane) {
      return &a;
    }
  }
  return nullptr;
}

// A 32-bit scalar unit of a snapshot by write kind and index: an SGPR, a TTMP, M0 or a word of
// EXEC, VCC or FLAT_SCRATCH (the destinations of write_scalar_selector); false for any other kind
// or an index outside the snapshot.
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

// The clock allowance of shadow mode (docs/ffi.md, "Shadow mode"). The cdna4 callbacks that
// sample a clock are s_memtime (Wavefront::shader_cycles) and s_memrealtime
// (Wavefront::realtime_clock), which write the 64-bit value to SDATA and SDATA + 1 through
// write_scalar_selector (generated/shared/execute_shared.h:347-361, called from
// generated/cdna4/smem_exec.cpp:516 and :520); the CDNA3/4 HWREG table has no clock register
// (vm/amdgpu/hwreg.cpp:246, :442-443). Lean writes the request's sample of the same counter
// (`shader_cycles`, `realtime`; RjIsa/Exec/Hand/Cdna4/Sctrl/Memory.lean sClockRead), the native
// callback samples again later (realtime_clock is the host clock for KFD-queue dispatches,
// vm/amdgpu/wavefront.cpp:243-251). When the reply carries the class's clock event and writes
// exactly the sample in two 32-bit units (low word first), a native value after the sample
// (unsigned, 64 bits; an equal value compares equal) is allowed: `want` takes the native words
// and the call returns true. Any other difference, a Lean value other than the sample or a
// native value before it included, stays a mismatch.
bool clock_allowance(size_t id, const wire::RequestHeader &h, const wire::Reply &r,
                     const Snapshot &post, Snapshot &want) {
  constexpr size_t kMemtime = static_cast<size_t>(rj::cdna4::InstructionExecutionId::SMemtimeSmem);
  constexpr size_t kMemrealtime =
      static_cast<size_t>(rj::cdna4::InstructionExecutionId::SMemrealtimeSmem);
  if (id != kMemtime && id != kMemrealtime) {
    return false;
  }
  const uint16_t clock = id == kMemtime ? wire::kEvShaderCycles : wire::kEvRealtimeClock;
  if (std::none_of(r.events.begin(), r.events.end(),
                   [&](const wire::Event &e) { return e.kind == clock; })) {
    return false;
  }
  const uint64_t sample = id == kMemtime ? h.shader_cycles : h.realtime;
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

// Compare the native post-state with the pre-state plus Lean's writes, causes and events. A
// written word whose native value differs from Lean's but lies in its NaN allowance counts as
// allowed. The presence of a request is compared; the native request (`native_req`, the state the
// callback attached) is compared field by field with the state built from Lean's record
// (`lean_req`, mem::compare; null when the adapter cannot build it, then only the presence is
// compared). The events are compared through the state they change (run state, end reason, wait
// target, sleep count, trap flags, instruction cache epoch) and the CU-side calls the native
// callback made (`cu`: messages with M0, trap completions, the yield request). The diagnostics
// are compared as counts: Lean's undefined-behavior events against the callback's
// report_undefined_behavior calls (the CU's isa_diagnostic_count delta). When the native
// callback halted the wave (Wavefront::end with nothing outstanding frees and resets it), only
// the halt and the CU-side events and diagnostics are compared.
Diff compare(size_t id, const wire::RequestHeader &h, const Snapshot &pre,
             const Snapshot &post, const wire::Reply &r, uint32_t lanes,
             const rj::DynamicInstState *native_req, const rj::DynamicInstState *lean_req,
             const LeanBackendAccess::CuEvents &cu) {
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
    case wire::kEvWakeWorkgroup:
    case wire::kEvScalarInvalidate:
    case wire::kEvScalarWriteback:
    case wire::kEvScalarDiscard:
    case wire::kEvVectorInvalidate:
    case wire::kEvL2Flush:
    case wire::kEvL2InvalidateBuffer:
      ++d.uncompared;
      break;
    default: // clock reads: the written value is compared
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
  std::vector<uint8_t> ts(pre.sgpr.size()), tv(pre.vgpr.size()), ta(pre.agpr.size());
  uint32_t special = 0; // bit per kind written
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
    case wire::kAccVgpr: {
      auto &v = w.kind == wire::kVgpr ? want.vgpr : want.agpr;
      auto &t = w.kind == wire::kVgpr ? tv : ta;
      for (uint32_t k = 0; k < w.width; ++k) {
        for (uint32_t l = 0; l < lanes; ++l) {
          if (w.lane_mask >> l & 1) {
            const size_t i = size_t{w.index + k} * lanes + l;
            v[i] = w.values[size_t{k} * lanes + l];
            t[i] = 1;
          }
        }
      }
      break;
    }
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
  d.clock_allowed = clock_allowance(id, h, r, post, want);
  auto cmp = [&](bool touched, const std::string &loc, uint64_t p, uint64_t l, uint64_t n) {
    if (l != n) {
      d.add(touched ? "value" : "unexpected", loc, p, l, n);
    }
  };
  // A word: equal, written by Lean and inside its allowance, or a mismatch.
  auto word = [&](uint8_t kind, uint32_t index, uint32_t lane, bool touched,
                  const std::string &loc, uint32_t p, uint32_t l, uint32_t n) {
    if (l == n) {
      return;
    }
    if (touched && !r.allowances.empty()) {
      const wire::Allowance *a = allowance_of(r, kind, index, lane);
      if (a && wire::allowed(*a, n)) {
        ++d.allowed;
        return;
      }
    }
    d.add(touched ? "value" : "unexpected", loc, p, l, n);
  };
  for (size_t i = 0; i < want.sgpr.size(); ++i) {
    word(wire::kSgpr, static_cast<uint32_t>(i), 0, ts[i], "s" + std::to_string(i), pre.sgpr[i],
         want.sgpr[i], post.sgpr[i]);
  }
  for (int bank = 0; bank < 2; ++bank) {
    const auto &v = bank ? want.agpr : want.vgpr;
    const auto &t = bank ? ta : tv;
    const auto &p = bank ? pre.agpr : pre.vgpr;
    const auto &n = bank ? post.agpr : post.vgpr;
    for (size_t i = 0; i < v.size() && i < n.size(); ++i) {
      if (v[i] == n[i]) {
        continue;
      }
      word(bank ? wire::kAccVgpr : wire::kVgpr, static_cast<uint32_t>(i / lanes),
           static_cast<uint32_t>(i % lanes), t[i],
           std::string(bank ? "a" : "v") + std::to_string(i / lanes) + "[" +
               std::to_string(i % lanes) + "]",
           p[i], v[i], n[i]);
    }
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
         post.ttmp[i]);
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
  }
  cmp(false, "trap_interrupt_sent", pre.interrupt_sent, want.interrupt_sent, post.interrupt_sent);
  cmp(false, "self_halted", pre.self_halted, want.self_halted, post.self_halted);
  cmp(false, "debug_halted", pre.debug_halted, want.debug_halted, post.debug_halted);
  cmp(false, "debug_single_step", pre.single_step, want.single_step, post.single_step);
  cmp(false, "in_trap_handler", pre.in_trap, want.in_trap, post.in_trap);
  cmp(false, "trap_resume_exec_edited", pre.resume_edited, want.resume_edited,
      post.resume_edited);
  const uint32_t lean_error = pre.error ? pre.error : r.exec_error;
  if (lean_error != post.error) {
    d.add("exec_error", "instruction_execution_error", pre.error, lean_error, post.error);
  }
  // The class callback changes no wait counter (the compute unit counts a request at issue).
  static const char *const names[4] = {"vmcnt", "lgkmcnt", "expcnt", "vscnt"};
  for (int i = 0; i < 4; ++i) {
    cmp(false, names[i], pre.wait[i], want.wait[i], post.wait[i]);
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
  const rj::Instruction::ExecuteFn native = rj::cdna4::execution_backend().instruction_callbacks[id];
  const prof::Flags &pf = prof::flags();
  // The native callback, timed when profiling (tools/perf/README.md, "Adapter profiling").
  const auto run_native = [&] {
    if (!pf.profile) {
      native(inst, ctx);
      return;
    }
    const uint64_t t = prof::now_ns();
    native(inst, ctx);
    prof::add(id, prof::kNativeNs, prof::now_ns() - t);
    prof::add(id, prof::kNativeCalls, 1);
  };
  count(id, kCalls);
  if (M == Mode::Lean && pf.native_only) {
    if (s.covered[id] && prof::want_capture(id)) {
      const ScratchLease lease;
      Request &q = (*lease).q;
      gather(id, inst, *static_cast<Wave *>(ctx), q);
      prof::capture(id, q.words, q.nwords, q.literal, q.bytes.data(), q.bytes.size());
    }
    run_native();
    return;
  }
  if (M == Mode::Lean && !s.covered[id]) {
    count(id, kNotCovered);
    run_native();
    return;
  }
  Wave &wf = *static_cast<Wave *>(ctx);
  // The native callback owns delegated operands and the empty-mask path for memory destinations
  // outside the allocation (execute_with_backend in G/cdna4/execution_backend_exec.cpp).
  if (rj::ScopedOperandDelegate::active() ||
      (inst.is_memory_op() && wf.memory_destination_out_of_range(inst))) {
    count(id, kGuard);
    run_native();
    return;
  }
  if (!ffi::enter_thread(*s.api)) {
    fatal("rjisa_ffi_thread_enter failed");
  }
  const uint64_t t0 = pf.profile ? prof::now_ns() : 0;
  const ScratchLease lease;
  Scratch &sc = *lease;
  Request &q = sc.q;
  gather(id, inst, wf, q);
  if (pf.capture) {
    prof::capture(id, q.words, q.nwords, q.literal, q.bytes.data(), q.bytes.size());
  }
  const uint64_t t1 = pf.profile ? prof::now_ns() : 0;
  ffi::Buf reply(*s.api);
  call_lean(q, reply);
  const rjisa_ffi_buf &bytes = reply.b;
  const uint64_t t2 = pf.profile ? prof::now_ns() : 0;
  wire::Reply &r = sc.r;
  std::string &why = sc.why;
  if (!wire::parse_reply(bytes.data, bytes.size, static_cast<uint32_t>(id), wf.wf_size(), r,
                         why)) {
    fail_reply("malformed_reply", wf, q, bytes, why);
  }
  switch (r.status) {
  case wire::kRejected:
    fail_reply("rejected_request", wf, q, bytes, r.detail);
  case wire::kNotCovered:
    count(id, kNotCovered);
    run_native();
    return;
  case wire::kModelGap:
    count(id, kModelGap);
    note_gap(id, r.detail);
    note_detail(id, r.batch_miss ? "batch_miss" : "model_gap", r.detail);
    if (r.batch_miss) {
      count(id, kBatchMiss);
      note_miss(id, r.detail);
    }
    run_native();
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
  const uint32_t src0 = kClasses[id].base_words == 1 && q.nwords == 2 && is_vop_e32(kClasses[id].enc)
                            ? q.words[0] & 0x1ffu
                            : 0u;
  const bool dpp = src0 == 250, sdwa = src0 == 249;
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
        run_native();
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
    count(id, kServedSdwa, sdwa);
    // Last on the wave: an end with nothing outstanding frees and resets the wave.
    apply_events(wf, r);
    if (pf.profile) {
      const uint64_t t3 = prof::now_ns();
      prof::add(id, prof::kLeanCalls, 1);
      prof::add(id, prof::kGatherNs, t1 - t0);
      prof::add(id, prof::kCallNs, t2 - t1);
      prof::add(id, prof::kReplyNs, t3 - t2);
      prof::add(id, prof::kTotalNs, t3 - t0);
    }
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
  const Diff d = compare(id, q.h, pre, post, r, lanes, native_req, lean_req.get(), cu);
  count(id, kServed);
  count(id, kCompared);
  if (!r.allowances.empty()) {
    count(id, kServedAllowance);
  }
  if (lean_req) {
    count(id, kServedMemory);
  }
  if (!r.events.empty()) {
    count(id, kServedEvents);
  }
  count(id, kServedDpp, dpp);
  count(id, kServedSdwa, sdwa);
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
      .operand_backend = rj::cdna4::Operand::full_execution_backend(),
  };
  static const rj::IsaExecutionBackend shadow{
      .instruction_callbacks = kShadowTable.data(),
      .instruction_callback_count = kShadowTable.size(),
      .operand_backend = rj::cdna4::Operand::full_execution_backend(),
  };
  return m == Mode::Lean ? lean : shadow;
}

// ---------------------------------------------------------------------------------------------
// Loading and the exit report

void load_library() {
  State &s = state();
  std::lock_guard<std::mutex> lock(s.mu);
  if (s.api) {
    return;
  }
  const char *lib = std::getenv("RJ_LEAN_BACKEND_LIB");
  if (!lib || !*lib) {
    fatal("the lean and shadow execution backends need RJ_LEAN_BACKEND_LIB (libRjIsaFfi.so)");
  }
  std::string err;
  const ffi::Api *api = ffi::load(lib, err);
  if (!api) {
    fatal(err);
  }
  // The library's Level B wire version: the reply to an empty request (rejected) carries it. A
  // library of another version would reject every request, or send replies this adapter rejects.
  {
    ffi::Buf probe(*api);
    if (api->exec_cdna4(0, nullptr, 0, 0, nullptr, 0, &probe.b) != RJISA_FFI_OK) {
      fatal("rjisa_ffi_exec_cdna4 failed on the wire version probe");
    }
    const uint16_t v = wire::reply_version(probe.b.data, probe.b.size);
    if (v != RJISA_EXEC_WIRE_VERSION) {
      fatal(std::string(lib) + " speaks Level B wire version " + std::to_string(v) +
            ", this adapter wire version " + std::to_string(RJISA_EXEC_WIRE_VERSION) +
            ": build the library and rocjitsu from one checkout");
    }
  }
  uint32_t n = 0;
  uint64_t digest = 0;
  if (api->cdna4_table(&n, &digest) != RJISA_FFI_OK || n != kCount ||
      digest != RJISA_CDNA4_TABLE_DIGEST) {
    char b[200];
    std::snprintf(b, sizeof b,
                  "cdna4 class table mismatch: library %u classes digest %016llx, rocjitsu "
                  "adapter %zu classes digest %016llx",
                  n, static_cast<unsigned long long>(digest), kCount,
                  static_cast<unsigned long long>(RJISA_CDNA4_TABLE_DIGEST));
    fatal(b);
  }
  ffi::Buf cov(*api);
  if (api->cdna4_coverage(&cov.b) != RJISA_FFI_OK || cov.b.size != kCount) {
    fatal("rjisa_ffi_cdna4_coverage returned a table of the wrong size");
  }
  for (size_t i = 0; i < kCount; ++i) {
    s.covered[i] = cov.b.data[i] != 0;
    s.covered_count += s.covered[i];
  }
  if (const char *p = std::getenv("RJISA_FFI_REPORT"); p && *p) {
    // `%p` stands for the process id, so that each process of a run writes its own report (the
    // report is written once, at exit, and replaces the file).
    s.report_path = p;
    for (size_t at; (at = s.report_path.find("%p")) != std::string::npos;) {
      s.report_path.replace(at, 2, std::to_string(::getpid()));
    }
  }
  if (const char *p = std::getenv("RJISA_SHADOW_LOG"); p && *p) {
    s.log_path = p;
    s.log = std::fopen(p, "a");
    if (!s.log) {
      fatal(std::string("cannot open RJISA_SHADOW_LOG ") + p);
    }
  }
  if (const char *p = std::getenv("RJISA_SHADOW_LOG_MAX"); p && *p) {
    s.log_max = std::strtoull(p, nullptr, 10);
  }
  s.lib = lib;
  s.api = api;
  std::fprintf(stderr, "rjisa lean backend: %s: %zu cdna4 classes, %u covered by Lean\n", lib,
               kCount, s.covered_count);
}

void write_report() {
  State &s = state();
  if (!s.api) {
    return;
  }
  {
    std::vector<const char *> names(kCount);
    for (size_t id = 0; id < kCount; ++id) {
      names[id] = kClasses[id].cls;
    }
    prof::write(names.data(), kCount, s.covered.data());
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
  std::string modes = std::string(s.used[0] ? "\"lean\"" : "") +
                      (s.used[0] && s.used[1] ? "," : "") + (s.used[1] ? "\"shadow\"" : "");
  std::fprintf(stderr, "rjisa lean backend: modes [%s], %s\n", modes.c_str(), totals.c_str());
  if (!s.report_path.empty()) {
    std::FILE *f = std::fopen(s.report_path.c_str(), "w");
    if (!f) {
      fatal("cannot write RJISA_FFI_REPORT " + s.report_path);
    }
    std::fprintf(f,
                 "{\"schema\":\"lean-rj-isa/lean-backend-report/v6\",\"library\":\"%s\","
                 "\"modes\":[%s],\"classes\":%zu,\"covered\":%u,\"shadow_log\":\"%s\",\n"
                 "\"totals\":%s,\n\"per_class\":[\n%s\n]}\n",
                 s.lib.c_str(), modes.c_str(), kCount, s.covered_count, s.log_path.c_str(),
                 totals.c_str(), rows.c_str());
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
  const char *env = std::getenv("RJ_EXECUTION_BACKEND");
  const std::string_view mode = env && *env ? std::string_view(env) : configured;
  if (mode.empty() || mode == "native") {
    return &rj::cdna4::execution_backend();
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

} // namespace cdna4
} // namespace rjisa
