// SPDX-License-Identifier: MIT
// Level B adapter for gfx950 (cdna4): docs/ffi.md, "Level B", "Shadow mode" (wire version 2).
//
// One callback per cdna4 class (cdna4_adapter_table.inc, generated from forms.jsonl; the ids are
// checked against rocjitsu's InstructionExecutionId below). A callback gathers the request
// (encoding, implicit wave state, apertures, LDS window, wave identity, every decoded operand with
// its register reference and value), calls RjIsaFfi's rjisa_lean_exec_cdna4 and, by mode:
//   lean    applies a served reply (writes including PC and FLAT_SCRATCH, pending ALU causes,
//           execution error; the representative of every NaN allowance; the memory request,
//           built into the native request state and attached with set_data, so rocjitsu's
//           pipeline completes it: lean_mem_cdna4.h) or runs the native callback when Lean does
//           not cover the class (no gather), answers "not covered" or "model gap", or the reply
//           carries effects this adapter cannot apply yet (events, a request state it cannot
//           build);
//   shadow  calls Lean for every instruction; for a served reply snapshots the wave, runs the
//           native callback once, snapshots again and compares the native result with the
//           snapshot plus Lean's writes and causes (values, writes outside Lean's set, pending
//           ALU causes, execution error, wait counters, and the memory request field by field:
//           presence, kind and every `exact` field, per-lane fields in the exec_mask lanes); a
//           native word inside a Lean NaN allowance is an allowed difference, any other
//           difference a mismatch; every mismatch is counted, the first N are logged replayably.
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
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace rjisa {

// Friend of amdgpu::Wavefront (patch 0001): the owning compute unit, whose raw register storage
// the request gather and the shadow snapshots read without producing observation callbacks.
struct LeanBackendAccess {
  static const ::rocjitsu::amdgpu::ComputeUnitCore &cu(const ::rocjitsu::amdgpu::Wavefront &wf) {
    return wf.raw_cu();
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
  kServed,
  kEffectUnsupported, // lean mode: served, but carries effects the adapter cannot apply (fallback)
  kEffectEvent,       //   of which: events
  kEffectMemory,      //   of which: memory requests the adapter cannot build
  kServedAllowance,   // served replies carrying at least one NaN allowance
  kServedMemory,      // served replies with a memory request (lean: attached; shadow: compared)
  kCompared,
  kMismatched,
  kShadowAllowed,      // compared calls whose only differences are allowed NaN payloads
  kShadowAllowedWords, // words that differed inside their allowance
  kShadowEvents,       // compared calls whose reply carries events (contents not compared)
  kCounters
};
const char *const kCounterNames[kCounters] = {
    "calls",           "guard",           "not_covered",          "model_gap",
    "served",          "effect_unsupported", "effect_event",      "effect_memory",
    "served_allowance", "served_memory",  "shadow_compared",      "shadow_mismatched",
    "shadow_allowed",  "shadow_allowed_words", "shadow_events_uncompared"};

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
  uint64_t logged = 0;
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

void count(size_t id, Counter c) {
  state().counters[id * kCounters + c].fetch_add(1, std::memory_order_relaxed);
}

// Keep the first model-gap detail of a class for the report.
void note_gap(size_t id, const std::string &detail) {
  State &s = state();
  if (s.gap_seen[id].load(std::memory_order_relaxed) || s.gap_seen[id].exchange(true)) {
    return;
  }
  std::lock_guard<std::mutex> lock(s.mu);
  s.gap_detail[id] = detail;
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

uint32_t word_of(uint64_t v, uint32_t i) { return static_cast<uint32_t>(v >> (32 * i)); }

// SGPRs an operand may address: the 16-rounded allocation (`Wavefront::rounded_sgpr_count`,
// `exceeds_rounded_sgpr_allocation`), as the operand layer's `sgprRangeAddressable`.
uint32_t addressable_sgprs(const Wave &wf) {
  return Wave::rounded_sgpr_count(wf.num_sgprs(), wf.cu().sgprs_per_wf());
}

void gather_operand(const Wave &wf, const rj::Operand *op, uint8_t dir, uint8_t position,
                    wire::OperandRecord &r) {
  r.dir = dir;
  r.position = position;
  if (!op) {
    return;
  }
  r.size_bits = static_cast<uint16_t>(op->size_bits());
  r.encoding_value = static_cast<uint32_t>(op->encoding_value());
  r.flags = (dir == 0 && op->reads_value() ? wire::kOperandReads : 0u) |
            (op->is_writable() ? wire::kOperandWritable : 0u);
  const uint32_t lanes = wf.wf_size();
  const auto words = static_cast<uint8_t>(std::max(1, op->size_bits() / 32));
  std::optional<rj::RegisterRef> ref = op->to_register_ref();
  if (!ref) {
    if (const auto special = op->to_special_reg_class()) {
      ref = rj::RegisterRef{*special, 0, words};
    }
  }
  bool resolved = false;
  if (ref) {
    const uint32_t index = ref->index, n = ref->width;
    r.index = ref->index;
    r.width = ref->width;
    switch (ref->cls) {
    case RegClass::SGPR:
      r.kind = wire::kSgpr;
      if (index + n <= addressable_sgprs(wf)) {
        r.physical = wf.sgpr_alloc().base + index;
        for (uint32_t k = 0; k < n; ++k) {
          r.values.push_back(sgpr_at(wf, index + k));
        }
        resolved = true;
      }
      break;
    case RegClass::VGPR:
    case RegClass::ACC_VGPR: {
      const bool acc = ref->cls == RegClass::ACC_VGPR;
      r.kind = acc ? wire::kAccVgpr : wire::kVgpr;
      const uint32_t offset = (acc ? amd::ACC_VGPR_OFFSET : 0u) + index;
      if (wf.vgpr_bank(acc).contains(offset, n)) {
        r.physical = wf.vgpr_alloc().base + offset;
        for (uint32_t k = 0; k < n; ++k) {
          for (uint32_t l = 0; l < lanes; ++l) {
            r.values.push_back(vgpr_at(wf, offset + k, l));
          }
        }
        resolved = true;
      }
      break;
    }
    case RegClass::TTMP:
      r.kind = wire::kTtmp;
      if (index + n <= 16) {
        for (uint32_t k = 0; k < n; ++k) {
          r.values.push_back(wf.ttmp(index + k));
        }
        resolved = true;
      }
      break;
    case RegClass::EXEC:
    case RegClass::VCC:
    case RegClass::PC: {
      r.kind = ref->cls == RegClass::EXEC ? wire::kExec
               : ref->cls == RegClass::VCC ? wire::kVcc
                                           : wire::kPc;
      const uint64_t v = ref->cls == RegClass::EXEC ? wf.exec_raw()
                         : ref->cls == RegClass::VCC ? wf.vcc()
                                                     : wf.pc;
      if (index + n <= 2) {
        for (uint32_t k = 0; k < n; ++k) {
          r.values.push_back(word_of(v, index + k));
        }
        resolved = true;
      }
      break;
    }
    case RegClass::SCC:
      r.kind = wire::kScc;
      r.width = 1;
      r.values.push_back(wf.status_raw() & 1u);
      resolved = true;
      break;
    case RegClass::M0:
      r.kind = wire::kM0;
      r.width = 1;
      r.values.push_back(wf.m0());
      resolved = true;
      break;
    case RegClass::FLAT_SCRATCH:
      r.kind = wire::kFlatScratch;
      break;
    }
  } else if (const auto c = op->const_value()) {
    r.kind = wire::kConst;
    r.width = op->size_bits() > 32 ? 2 : 1;
    r.values.push_back(word_of(*c, 0));
    if (r.width == 2) {
      r.values.push_back(word_of(*c, 1));
    }
    resolved = true;
  }
  if (resolved) {
    r.flags |= wire::kOperandResolved;
  } else {
    r.values.clear();
  }
}

struct Request {
  wire::RequestHeader h;
  std::vector<wire::OperandRecord> ops;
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

Request gather(size_t id, const rj::Instruction &inst, const Wave &wf) {
  Request q;
  q.words = inst.raw_encoding();
  q.nwords = static_cast<uint32_t>(inst.size()) / 4;
  q.literal = literal_of(id, q.words, q.nwords);
  wire::RequestHeader &h = q.h;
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
  q.ops.resize(static_cast<size_t>(inst.num_src_operands() + inst.num_dst_operands()));
  size_t k = 0;
  for (int i = 0; i < inst.num_src_operands(); ++i) {
    gather_operand(wf, inst.src_operand(i), 0, static_cast<uint8_t>(i), q.ops[k++]);
  }
  for (int i = 0; i < inst.num_dst_operands(); ++i) {
    gather_operand(wf, inst.dst_operand(i), 1, static_cast<uint8_t>(i), q.ops[k++]);
  }
  q.bytes = wire::encode_request(h, q.ops);
  return q;
}

std::vector<uint8_t> call_lean(const Request &q) {
  State &s = state();
  ffi::Buf b(*s.api);
  const uint64_t t0 = now_ns();
  if (s.api->exec_cdna4(q.h.class_id, q.words, q.nwords, q.literal, q.bytes.data(), q.bytes.size(),
                        &b.b) != RJISA_FFI_OK) {
    fatal(std::string("rjisa_ffi_exec_cdna4 failed for ") + kClasses[q.h.class_id].cls);
  }
  s.lean_ns.fetch_add(now_ns() - t0, std::memory_order_relaxed);
  return std::vector<uint8_t>(b.b.data, b.b.data + b.b.size);
}

// One JSON line: everything ffi_contract_test --replay needs to re-run the call.
std::string record(const char *event, const Wave &wf, const Request &q,
                   const std::vector<uint8_t> &reply, const std::string &extra) {
  const ClassInfo &c = kClasses[q.h.class_id];
  return std::string("{\"event\":\"") + event + "\",\"class_id\":" +
         std::to_string(q.h.class_id) + ",\"class\":\"" + c.cls + "\",\"mnemonic\":\"" +
         c.mnemonic + "\",\"pc\":\"" + hex64(wf.pc) + "\",\"wave\":{\"dispatch_id\":" +
         std::to_string(wf.dispatch_id()) + ",\"wg_id\":" + std::to_string(wf.wg_id()) +
         ",\"wave_in_group\":" + std::to_string(wf.wave_in_group()) + "},\"words\":\"" +
         hex(q.words, size_t{q.nwords} * 4) + "\",\"literal\":\"" + hex64(q.literal) +
         "\",\"request\":\"" + hex(q.bytes.data(), q.bytes.size()) + "\",\"reply\":\"" +
         hex(reply.data(), reply.size()) + "\"" + extra + "}";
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
                             const std::vector<uint8_t> &reply, const std::string &why) {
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
  // Publish the source reads the native callback would have made.
  for (const auto &o : q.ops) {
    if (!(o.flags & wire::kOperandReads) || !(o.flags & wire::kOperandResolved)) {
      continue;
    }
    if (o.kind == wire::kSgpr) {
      (void)regs.read_sgpr_region(o.physical, o.width);
    } else if (wire::is_vector(o.kind)) {
      (void)regs.read_vgpr_region(o.physical, o.width, wf.exec());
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

// ---------------------------------------------------------------------------------------------
// Shadow mode: snapshots and comparison

struct Snapshot {
  uint64_t exec = 0, vcc = 0, pc = 0, flat_scratch = 0;
  uint32_t m0 = 0, status = 0, mode = 0, trapsts = 0, wf_state = 0, error = 0, causes = 0;
  uint32_t ttmp[16] = {};
  uint32_t wait[4] = {}; // vmcnt, lgkmcnt, expcnt, vscnt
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
  uint64_t count = 0;   // mismatching locations
  uint64_t allowed = 0; // words that differ inside their NaN allowance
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

// Compare the native post-state with the pre-state plus Lean's writes and causes. A written word
// whose native value differs from Lean's but lies in its NaN allowance counts as allowed. The
// presence of a request is compared; the native request (`native_req`, the state the callback
// attached) is compared field by field with the state built from Lean's record (`lean_req`,
// mem::compare; null when the adapter cannot build it, then only the presence is compared).
Diff compare(const Snapshot &pre, const Snapshot &post, const wire::Reply &r, uint32_t lanes,
             const rj::DynamicInstState *native_req, const rj::DynamicInstState *lean_req) {
  Diff d;
  Snapshot want = pre;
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
      const Request q = gather(id, inst, *static_cast<Wave *>(ctx));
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
  const Request q = gather(id, inst, wf);
  if (pf.capture) {
    prof::capture(id, q.words, q.nwords, q.literal, q.bytes.data(), q.bytes.size());
  }
  const uint64_t t1 = pf.profile ? prof::now_ns() : 0;
  const std::vector<uint8_t> bytes = call_lean(q);
  const uint64_t t2 = pf.profile ? prof::now_ns() : 0;
  wire::Reply r;
  std::string why;
  if (!wire::parse_reply(bytes.data(), bytes.size(), static_cast<uint32_t>(id), wf.wf_size(), r,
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
  if (M == Mode::Lean) {
    if (!r.events.empty()) {
      count(id, kEffectUnsupported);
      count(id, kEffectEvent);
      run_native();
      return;
    }
    // Build the request state before any effect, so a state the adapter cannot build falls back
    // to the native callback with nothing applied.
    std::unique_ptr<rj::DynamicInstState> req;
    if (!r.mem.empty()) {
      req = mem::build(r.mem[0], wf.vgpr_alloc().base, &inst, why);
      if (!req) {
        count(id, kEffectUnsupported);
        count(id, kEffectMemory);
        note_gap(id, why);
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
    }
  }
  const Snapshot pre = snapshot(wf, inst);
  native(inst, ctx);
  const Snapshot post = snapshot(wf, inst);
  const rj::DynamicInstState *native_req = post.data && !pre.data ? inst.data() : nullptr;
  const Diff d = compare(pre, post, r, wf.wf_size(), native_req, lean_req.get());
  count(id, kServed);
  count(id, kCompared);
  if (!r.allowances.empty()) {
    count(id, kServedAllowance);
  }
  if (lean_req) {
    count(id, kServedMemory);
  }
  if (!r.events.empty()) {
    count(id, kShadowEvents);
  }
  if (d.allowed) {
    s.counters[id * kCounters + kShadowAllowedWords].fetch_add(d.allowed,
                                                               std::memory_order_relaxed);
    if (!d.count) {
      count(id, kShadowAllowed);
    }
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
    s.report_path = p;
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
    rows += (rows.empty() ? "" : ",\n") + row + "}";
  }
  std::string totals = "{\"classes_executed\":" + std::to_string(classes);
  for (unsigned c = 0; c < kCounters; ++c) {
    totals += std::string(",\"") + kCounterNames[c] + "\":" + std::to_string(tot[c]);
  }
  totals += ",\"shadow_logged\":" + std::to_string(s.logged) +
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
                 "{\"schema\":\"lean-rj-isa/lean-backend-report/v3\",\"library\":\"%s\","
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
