// SPDX-License-Identifier: MIT
// FFI contract tests (docs/ffi.md, "Contract tests"), standalone: no rocjitsu.
//
//   ffi_contract_test LIB                  the production library (libRjIsaFfi.so): every test;
//                                          RJISA_STUB_INJECT must have no effect on it
//   ffi_contract_test --test-lib LIB       the test library (libRjIsaFfiTest.so): every test, with
//                                          the expectations of RJISA_STUB_INJECT=<class>:<mode>
//   ffi_contract_test [--test-lib] LIB --replay F
//                                          re-run the shadow mismatch records of F (JSON lines) and
//                                          require Lean to reproduce each logged reply byte for byte
//
// scripts/ci_ffi.sh runs the production library with and without the variable and the test
// library under each injection mode.
#include "rjisa_arith_table.h"
#include "rjisa_runtime.h"
#include "rjisa_wire.hpp"

#include <dlfcn.h>

#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iterator>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using namespace rjisa;
using wire::Reply;

namespace {

// Encoding facts of every cdna4 class (base words, implied literal, encoding), for the literal.
struct ClassRow {
  uint8_t base_words;
  bool implied_literal;
  const char *enc;
};
#define RJISA_CDNA4_CLASS(id, cls, mn, enc, base, implied, nout, nin, outs, ins, implicit)        \
  {base, implied != 0, enc},
const ClassRow kClassRows[] = {
#include "../rocjitsu/cdna4_adapter_table.inc"
};
#undef RJISA_CDNA4_CLASS

// One encoding rocjitsu decodes per class (tools/ffi/gen_probe_table.py, from the O0 corpus).
struct Probe {
  uint32_t cls, nwords;
  uint32_t w[4];
};
#define RJISA_PROBE(cls, n, ...) {cls, n, {__VA_ARGS__}},
const Probe kProbes[] = {
#include "cdna4_probe_table.inc"
};
#undef RJISA_PROBE

int failures = 0;
int checks = 0;

void check(bool ok, const std::string &what) {
  ++checks;
  if (!ok) {
    ++failures;
    std::fprintf(stderr, "FAIL %s\n", what.c_str());
  }
}

const ffi::Api *api = nullptr;
bool test_lib = false;
std::string inject_mode;
uint32_t inject_class = UINT32_MAX;
std::vector<uint8_t> coverage;

// The classes Lean covers at least (the pilot forms of docs/pilot.md).
constexpr uint32_t kPilotClasses[] = {127, 265, 551, 805};

bool pilot_class(uint32_t c) {
  for (uint32_t p : kPilotClasses) {
    if (p == c) {
      return true;
    }
  }
  return false;
}

// v_mov_b32 v1, v0 (VOP1, class 265); s_mov_b32 s0, s1 (SOP1) for the decode cross-check;
// v_add_f32 v2, v0, v1 (VOP2, class 551).
constexpr uint32_t kVMovClass = 265;
constexpr uint32_t kVMovWord = 0x7E020300u;
constexpr uint32_t kSMovWord = 0xBE800001u;
constexpr uint32_t kVAddClass = 551;
constexpr uint32_t kVAddWord = 0x02040300u;
constexpr uint64_t kPc = 0x0000123456789abcull;
constexpr uint64_t kCompat = 7ull << 16, kLoose = 0ull << 16;
constexpr uint32_t kCauseInvalid = 1u; // TRAPSTS.EXCP bit 0 (alu_exceptions.h)
constexpr uint32_t kModeExcpEnAll = 0x7fu << 12;

bool injecting(uint32_t cls) { return test_lib && inject_class == cls; }

wire::OperandRecord vgpr_operand(uint8_t dir, uint8_t position, uint16_t index,
                                 const std::vector<uint32_t> &values, bool resolved = true) {
  wire::OperandRecord o;
  o.dir = dir;
  o.position = position;
  o.kind = wire::kVgpr;
  o.width = 1;
  o.size_bits = 32;
  o.index = index;
  o.encoding_value = 256u + index;
  o.physical = index;
  o.flags = (dir == 0 ? wire::kOperandReads : wire::kOperandWritable) |
            (resolved ? wire::kOperandResolved : 0u);
  if (resolved) {
    o.values = values;
  }
  return o;
}

std::vector<uint32_t> lanes_of(const std::function<uint32_t(uint32_t)> &f) {
  std::vector<uint32_t> v(64);
  for (uint32_t l = 0; l < 64; ++l) {
    v[l] = f(l);
  }
  return v;
}

wire::RequestHeader header(uint32_t class_id, uint64_t exec, uint64_t arithmetic_flags,
                           uint32_t mode = 0) {
  wire::RequestHeader h;
  h.class_id = class_id;
  h.nwords = 1;
  h.exec = exec;
  h.vgpr_write_mask = ~0ull;
  h.arithmetic_flags = arithmetic_flags;
  h.pc = kPc;
  h.mode = mode;
  h.num_sgprs = 16;
  h.num_vgprs = 8;
  h.sgprs_per_wf = 104;
  h.shared_aperture_base = 0x1000000000000ull;
  h.shared_aperture_limit = 0x10000ffffffffull;
  h.private_aperture_base = 0x2000000000000ull;
  h.private_aperture_limit = 0x20000ffffffffull;
  h.lds_size = 0x10000;
  h.process_id = 3;
  h.wg_id = 5;
  h.wave_slot = 1;
  return h;
}

// The request of v_mov_b32 v1, v0 in a wave of 16 SGPRs and 8 VGPRs (the Mock below), with
// v0[l] = src(l) and v1[l] = 0xdead0000 + l. `with_src = false` leaves v0 out of the request.
std::vector<uint8_t> vmov_request(uint32_t class_id, uint64_t exec,
                                  uint16_t version = RJISA_EXEC_WIRE_VERSION,
                                  uint64_t arithmetic_flags = kCompat, bool with_src = true,
                                  const std::function<uint32_t(uint32_t)> &src =
                                      [](uint32_t l) { return 0x1000u + l; },
                                  uint8_t nwords = 1) {
  auto h = header(class_id, exec, arithmetic_flags);
  h.nwords = nwords;
  return wire::encode_request(
      h,
      {vgpr_operand(0, 0, 0, lanes_of(src), with_src),
       vgpr_operand(1, 0, 1, lanes_of([](uint32_t l) { return 0xdead0000u + l; }))},
      version);
}

// v_add_f32 v2, v0, v1 with v0[l] = a(l), v1[l] = b(l).
std::vector<uint8_t> vadd_request(uint64_t exec, uint64_t arithmetic_flags, uint32_t mode,
                                  const std::function<uint32_t(uint32_t)> &a,
                                  const std::function<uint32_t(uint32_t)> &b) {
  const auto h = header(kVAddClass, exec, arithmetic_flags, mode);
  return wire::encode_request(h, {vgpr_operand(0, 0, 0, lanes_of(a)), vgpr_operand(0, 1, 1, lanes_of(b)),
                                  vgpr_operand(1, 0, 2, lanes_of([](uint32_t) { return 7u; }))});
}

// The wire version 1 request layout (96-byte header, no apertures, LDS window or wave identity),
// as a host built before wire version 2 would send it.
std::vector<uint8_t> v1_request(uint32_t class_id, uint64_t exec) {
  wire::Writer w;
  w.u32(RJISA_SLICE_MAGIC);
  w.u16(1);
  w.u16(96);
  w.u32(RJISA_TARGET_GFX950);
  w.u32(class_id);
  w.u32(0);
  w.u8(64);
  w.u8(1);
  w.u8(1);
  w.u8(0);
  w.u64(exec);
  w.u64(0);
  w.u64(~0ull);
  w.u64(kCompat);
  w.u64(kPc);
  w.u64(0);
  for (int i = 0; i < 4; ++i) {
    w.u32(0);
  }
  w.u16(16);
  w.u16(8);
  w.u16(0);
  w.u16(0);
  const auto src = vgpr_operand(0, 0, 0, lanes_of([](uint32_t l) { return 0x1000u + l; }));
  w.u8(src.dir);
  w.u8(src.position);
  w.u8(src.kind);
  w.u8(src.width);
  w.u16(src.size_bits);
  w.u16(src.index);
  w.u32(src.encoding_value);
  w.u32(src.physical);
  w.u32(static_cast<uint32_t>(src.values.size()));
  w.u32(src.flags);
  w.words(src.values.data(), src.values.size());
  return std::move(w.bytes);
}

// The wire version 3 request of v_mov_b32 v1, v0 (248-byte header, operand count at byte 21,
// then operand records), as a v3 adapter sends it.
std::vector<uint8_t> v3_request(uint32_t class_id, uint64_t exec) {
  auto bytes = wire::encode_request(header(class_id, exec, kCompat), wire::Batch{});
  bytes.resize(248);
  bytes[4] = 3;
  bytes[5] = 0;
  bytes[6] = 248;
  bytes[7] = 0;
  bytes[21] = 1;
  const auto src = vgpr_operand(0, 0, 0, lanes_of([](uint32_t l) { return 0x1000u + l; }));
  wire::Writer w;
  w.bytes = std::move(bytes);
  w.u8(src.dir);
  w.u8(src.position);
  w.u8(src.kind);
  w.u8(src.width);
  w.u16(src.size_bits);
  w.u16(src.index);
  w.u32(src.encoding_value);
  w.u32(src.physical);
  w.u32(static_cast<uint32_t>(src.values.size()));
  w.u32(src.flags);
  w.words(src.values.data(), src.values.size());
  return std::move(w.bytes);
}

// The v_mov_b32 request with SGPR s3 in its batch too (an odd scalar key count, so the key
// list is padded).
std::vector<uint8_t> scalar_request() {
  wire::Batch b;
  b.clear(64);
  for (uint16_t k = 0; k < 2; ++k) {
    uint32_t *lanes = b.add_vector(k);
    for (uint32_t l = 0; l < 64; ++l) {
      lanes[l] = (k ? 0xdead0000u : 0x1000u) + l;
    }
  }
  b.add_scalar(wire::sgpr_key(3), 0x55);
  return wire::encode_request(header(kVMovClass, ~0ull, kCompat), b);
}

bool exec_call(uint32_t cls, const uint32_t *words, uint32_t nwords, uint64_t literal,
               const std::vector<uint8_t> &req, std::vector<uint8_t> &out) {
  ffi::Buf b(*api);
  if (api->exec_cdna4(cls, words, nwords, literal, req.data(), req.size(), &b.b) != RJISA_FFI_OK) {
    return false;
  }
  out.assign(b.b.data, b.b.data + b.b.size);
  return true;
}

bool exec_call(uint32_t cls, uint32_t word, const std::vector<uint8_t> &req,
               std::vector<uint8_t> &out) {
  return exec_call(cls, &word, 1, 0, req, out);
}

uint64_t replace_words(uint64_t old, const wire::Write &w) {
  for (uint32_t k = 0; k < w.width; ++k) {
    const uint32_t shift = 32 * (w.index + k);
    old = (old & ~(0xffffffffull << shift)) | (uint64_t{w.values[k]} << shift);
  }
  return old;
}

// A mock wave: VGPRs [reg][lane], SGPRs, PC, FLAT_SCRATCH, pending ALU causes, and the events
// applied (kind, payload) in order.
struct Mock {
  std::vector<std::vector<uint32_t>> v = std::vector<std::vector<uint32_t>>(8, std::vector<uint32_t>(64, 7));
  std::vector<uint32_t> s = std::vector<uint32_t>(16, 9);
  uint64_t pc = kPc, flat_scratch = 0;
  uint32_t causes = 0;
  std::vector<std::pair<uint16_t, std::vector<uint32_t>>> events;
  bool operator==(const Mock &o) const = default;
};

// The lean-mode pipeline of the adapter on a mock wave without a memory pipeline: parse -> check
// -> fall back on memory requests -> apply writes and causes, then the events in reply order.
bool commit(Mock &m, const std::vector<uint8_t> &bytes, uint32_t cls, std::string &why) {
  Reply r;
  if (!wire::parse_reply(bytes.data(), bytes.size(), cls, 64, r, why)) {
    return false;
  }
  if (r.status != wire::kServed) {
    why = "not served";
    return false;
  }
  if (!wire::check_writes(r, {64, 16, 8, 0}, why)) {
    return false;
  }
  if (!r.mem.empty()) {
    why = "memory requests: the native callback runs";
    return false;
  }
  for (const auto &w : r.writes) {
    if (wire::is_vector(w.kind)) {
      for (uint32_t k = 0; k < w.width; ++k) {
        for (uint32_t l = 0; l < 64; ++l) {
          if (w.lane_mask >> l & 1) {
            m.v[w.index + k][l] = w.values[k * 64 + l];
          }
        }
      }
    } else if (w.kind == wire::kSgpr) {
      for (uint32_t k = 0; k < w.width; ++k) {
        m.s[w.index + k] = w.values[k];
      }
    } else if (w.kind == wire::kPc) {
      m.pc = replace_words(m.pc, w);
    } else if (w.kind == wire::kFlatScratch) {
      m.flat_scratch = replace_words(m.flat_scratch, w);
    }
  }
  m.causes |= r.causes;
  for (const auto &e : r.events) {
    m.events.emplace_back(e.kind, e.payload);
  }
  return true;
}

void test_startup(const std::string &lib) {
  std::string err;
  // A host expecting another ABI must refuse the library before initializing it.
  check(ffi::load(lib, err, RJISA_FFI_ABI_VERSION + 1) == nullptr, "load rejects ABI version + 1");
  check(err.find("ABI mismatch") != std::string::npos, "ABI mismatch is reported: " + err);
  api = ffi::load(lib, err);
  check(api != nullptr, "load: " + err);
  if (!api) {
    return;
  }
  check(api->abi_version() == RJISA_FFI_ABI_VERSION, "glue ABI version");
  check(api->lean_abi_version() == RJISA_FFI_ABI_VERSION, "Lean ABI version");
  // The adapter's start-up probe: an empty request is rejected with the library's wire version.
  {
    ffi::Buf b(*api);
    check(api->exec_cdna4(0, nullptr, 0, 0, nullptr, 0, &b.b) == RJISA_FFI_OK &&
              wire::reply_version(b.b.data, b.b.size) == RJISA_EXEC_WIRE_VERSION,
          "the empty request's reply carries Level B wire version " +
              std::to_string(RJISA_EXEC_WIRE_VERSION));
  }
  // Only the test library carries the injection hook (docs/ffi.md, "The test library").
  void *h = dlopen(lib.c_str(), RTLD_NOW | RTLD_NOLOAD);
  check(h != nullptr, "the library is loaded");
  if (h) {
    for (const char *sym : {"rjisa_lean_test_exec_cdna4", "rjisa_lean_test_cdna4_coverage",
                            "initialize_lean_x2drj_x2disa_RjIsaFfiTest"}) {
      check((dlsym(h, sym) != nullptr) == test_lib,
            std::string(test_lib ? "the test library exports " : "the production library has no ") +
                sym);
    }
    dlclose(h);
  }
  uint32_t count = 0, registered = 0;
  uint64_t digest = 0;
  check(api->arith_table(&count, &digest, &registered) == 0, "arith_table");
  check(count == RJISA_ARITH_ENTRY_COUNT, "arith entry count " + std::to_string(count));
  check(digest == RJISA_ARITH_TABLE_DIGEST, "arith table digest");
  check(digest == wire::fnv1a64(rjisa_arith_entry_names, RJISA_ARITH_ENTRY_COUNT),
        "arith digest recomputed from the C table");
  check(registered > 4000, "registered mirrors " + std::to_string(registered));
  std::printf("startup: %s library, %u arith entries (%u with a mirror), digest %016llx\n",
              test_lib ? "test" : "production", count, registered,
              static_cast<unsigned long long>(digest));
  check(api->cdna4_table(&count, &digest) == 0, "cdna4_table");
  check(count == RJISA_CDNA4_CLASS_COUNT, "cdna4 class count");
  check(digest == RJISA_CDNA4_TABLE_DIGEST, "cdna4 table digest");
  check(std::size(kClassRows) == RJISA_CDNA4_CLASS_COUNT, "adapter table rows");
  ffi::Buf cov(*api);
  check(api->cdna4_coverage(&cov.b) == 0 && cov.b.size == RJISA_CDNA4_CLASS_COUNT, "coverage size");
  coverage.assign(cov.b.data, cov.b.data + cov.b.size);
  uint32_t covered = 0;
  for (size_t i = 0; i < coverage.size(); ++i) {
    covered += coverage[i] != 0;
    if (pilot_class(uint32_t(i)) || injecting(uint32_t(i)))
      check(coverage[i] != 0,
            "the pilot classes and the injected class are covered (class " + std::to_string(i) + ")");
  }
  check(covered >= std::size(kPilotClasses), "covered class count");
  std::printf("startup: %u cdna4 classes, %u covered\n", count, covered);
}

void test_level_a() {
  // rj_arith_v_add_f32_w64(flags, exec_mask, instruction_flags, d, a, b, trapsts)
  uint32_t id = UINT32_MAX;
  for (uint32_t i = 0; i < RJISA_ARITH_ENTRY_COUNT; ++i) {
    if (std::strcmp(rjisa_arith_entry_names[i], "rj_arith_v_add_f32_w64") == 0) {
      id = i;
    }
  }
  check(id != UINT32_MAX, "rj_arith_v_add_f32_w64 has an entry id");
  wire::Writer w;
  w.u32(RJISA_ARITH_FRAME_MAGIC);
  w.u16(RJISA_ARITH_WIRE_VERSION);
  w.u16(4);
  w.u32(id);
  w.u32(64);
  w.u64(kCompat); // compatibility, CPU level 0
  w.u64(0);
  w.u64(0x00000000ffffffffull); // lanes 0..31 active
  w.u8(1);
  w.u8(1);
  w.u16(0);
  auto vgpr = [&](const char *name, uint32_t v0) {
    w.u8(static_cast<uint8_t>(std::strlen(name)));
    w.raw(name, std::strlen(name));
    w.u8(wire::kTagVgprs);
    w.u16(1);
    w.u16(64);
    for (int l = 0; l < 64; ++l) {
      w.u32(v0);
    }
  };
  vgpr("d", 0xdeadbeefu);
  vgpr("a", 0x3f800000u); // 1.0f
  vgpr("b", 0x40000000u); // 2.0f
  w.u8(7);
  w.raw("trapsts", 7);
  w.u8(wire::kTagWord);
  w.u64(0);
  ffi::Buf b(*api);
  check(api->arith_call(id, w.bytes.data(), w.bytes.size(), &b.b) == 0, "arith_call");
  wire::ArithReply r;
  std::string why;
  check(wire::parse_arith_reply(b.b.data, b.b.size, r, why), "Level A reply parses: " + why);
  check(r.status == wire::kArithOk, "v_add_f32_w64 served: status " + std::to_string(r.status) + " " + r.detail);
  bool d_ok = false;
  for (const auto &o : r.outputs) {
    if (o.operand == 0 && o.tag == wire::kOutVgprs && o.regs == 1 && o.lanes == 64) {
      d_ok = true;
      for (int l = 0; l < 64; ++l) {
        d_ok &= o.values[l] == (l < 32 ? 0x40400000u : 0xdeadbeefu);
      }
    }
  }
  check(d_ok, "v_add_f32_w64: 1+2 = 3 in active lanes, inactive lanes keep d");
  std::printf("level A: v_add_f32_w64 through its mirror, %zu outputs\n", r.outputs.size());
  // A frame of another wire version is rejected, not executed.
  w.bytes[4] = RJISA_ARITH_WIRE_VERSION + 1;
  ffi::Buf b2(*api);
  check(api->arith_call(id, w.bytes.data(), w.bytes.size(), &b2.b) == 0, "arith_call v2");
  check(wire::parse_arith_reply(b2.b.data, b2.b.size, r, why) && r.status == wire::kArithRejected,
        "Level A frame of another wire version is rejected");
}

void test_level_b() {
  std::vector<uint8_t> rep;
  std::string why;
  Reply r;
  constexpr uint64_t kExec = 0x00000000ffffffffull; // lanes 0..31
  auto req = vmov_request(kVMovClass, kExec);
  check(exec_call(kVMovClass, kVMovWord, req, rep), "exec_cdna4 v_mov_b32");
  const bool parsed = wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why);
  // Without an injection for the class (always, for the production library), the pilot handler
  // serves v_mov_b32 as `copy` does.
  const std::string mode = injecting(kVMovClass) ? inject_mode : "copy";
  if (mode == "malformed") {
    check(!parsed, "the injected malformed reply is rejected by the parser");
    std::printf("level B: injected malformed reply rejected: %s\n", why.c_str());
    Mock m, m0;
    check(!commit(m, rep, kVMovClass, why) && m == m0, "a malformed Lean reply commits nothing");
  } else if (mode == "copy" || mode == "value" || mode == "mask" || mode == "pc" ||
             mode == "causes" || mode == "nanflip" || mode == "event" || mode == "ub") {
    // The PC is one write of both words, after the vector write: replies list writes in the
    // order the body first wrote each register (RjIsaFfi.Exec.Batch.reply).
    const size_t nwrites = mode == "pc" ? 2 : 1;
    check(parsed && r.status == wire::kServed && r.writes.size() == nwrites,
          "served reply (" + mode + "): " + why + r.detail);
    if (parsed && r.writes.size() == nwrites) {
      // The operand layer reads v0 from the request and writes v1 in the lanes of EXEC (copy,
      // value) or outside it (mask).
      const auto &w = r.writes[0];
      const uint64_t lanes = mode == "mask" ? ~kExec : kExec;
      bool ok = w.kind == wire::kVgpr && w.index == 1 && w.width == 1 && w.lane_mask == lanes;
      for (uint32_t l = 0; l < 64; ++l) {
        if (lanes >> l & 1) {
          ok &= w.values[l] == ((0x1000u + l) ^ (mode == "value" ? 1u : 0u));
        }
      }
      check(ok, "the reply carries the " + mode + " write");
      check(r.causes == (mode == "causes" ? kCauseInvalid : 0u), "pending ALU causes (" + mode + ")");
      check(r.allowances.empty() && r.events.size() == (mode == "event" || mode == "ub" ? 1u : 0u) &&
                r.mem.empty(),
            "no allowances or memory requests, events only when injected (" + mode + ")");
      if (mode == "event") {
        check(r.events[0].kind == wire::kEvSleepCycles && r.events[0].payload == std::vector<uint32_t>{7},
              "the injected event: sleep cycles 7");
      } else if (mode == "ub") {
        check(r.events[0].kind == wire::kEvUndefinedBehavior &&
                  wire::event_reason(r.events[0]) == "RJISA_STUB_INJECT ub",
              "the injected event: a diagnostic");
      }
      Mock m;
      check(commit(m, rep, kVMovClass, why) && m.v[1][0] == (mode == "mask" ? 7u : w.values[0]) &&
                m.v[1][63] == (mode == "mask" ? w.values[63] : 7u) &&
                m.causes == r.causes && m.pc == kPc && m.events.size() == r.events.size(),
            "the reply commits only its lanes, its causes, the PC it writes and its events: " + why);
      if (mode == "pc") {
        // The injected PC write: the instruction's own PC (pcLo, pcHi).
        const auto &p = r.writes[1];
        check(p.kind == wire::kPc && p.index == 0 && p.width == 2 && p.lane_mask == 0 &&
                  p.values[0] == static_cast<uint32_t>(kPc) &&
                  p.values[1] == static_cast<uint32_t>(kPc >> 32),
              "the injected PC write");
      }
    }
    // A body that reads a register outside the batch is a batch miss (a model gap with the
    // batch-miss flag), not a guess.
    check(exec_call(kVMovClass, kVMovWord,
                    vmov_request(kVMovClass, kExec, RJISA_EXEC_WIRE_VERSION, kCompat, false), rep) &&
              wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
              r.status == wire::kModelGap && r.batch_miss &&
              r.detail.find("does not hold") != std::string::npos,
          "a read outside the batch is a batch miss: " + r.detail);
    std::printf("level B: batch miss: %s\n", r.detail.c_str());
    // A body that writes a register outside the batch (v1 not gathered) is served: the write
    // carries the written lanes and their values.
    if (mode == "copy") {
      const auto h = header(kVMovClass, kExec, kCompat);
      check(exec_call(kVMovClass, kVMovWord,
                      wire::encode_request(h, {vgpr_operand(0, 0, 0, lanes_of([](uint32_t l) {
                                                 return 0x1000u + l;
                                               }))}),
                      rep) &&
                wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
                r.status == wire::kServed && r.writes.size() == 1 &&
                r.writes[0].kind == wire::kVgpr && r.writes[0].index == 1 &&
                r.writes[0].lane_mask == kExec && r.writes[0].values[0] == 0x1000u &&
                r.writes[0].values[31] == 0x1000u + 31 && r.writes[0].values[32] == 0,
            "a write of a register outside the batch is served: " + why + r.detail);
    }
    // So is a wave configuration WaveConfig cannot express (reserved semantics 5).
    check(exec_call(kVMovClass, kVMovWord,
                    vmov_request(kVMovClass, kExec, RJISA_EXEC_WIRE_VERSION, 5ull << 16), rep) &&
              wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
              r.status == wire::kModelGap && r.detail.find("wave configuration") != std::string::npos,
          "an unmodelled wave configuration is a model gap: " + r.detail);
    std::printf("level B: configuration gap: %s\n", r.detail.c_str());
    // And an SGPR block (sgprs_per_wf, header bytes 94-95) smaller than the wave's 16 SGPRs.
    auto small_block = vmov_request(kVMovClass, kExec);
    small_block[94] = 8;
    small_block[95] = 0;
    check(exec_call(kVMovClass, kVMovWord, small_block, rep) &&
              wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
              r.status == wire::kModelGap && r.detail.find("numSgprs 16 outside 1..8") != std::string::npos,
          "an SGPR block below num_sgprs is a model gap: " + r.detail);
  } else if (mode == "gap") {
    check(parsed && r.status == wire::kModelGap, "injected model gap");
  } else {
    check(parsed && r.status == wire::kModelGap, "the wmask injection is a model gap for class 265");
  }
  // The C++ class id is checked against the Lean decode of the words.
  check(exec_call(kVMovClass, kSMovWord, req, rep), "exec_cdna4 with s_mov_b32 words");
  check(wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected && r.detail.find("class mismatch") != std::string::npos,
        "class id / decode mismatch is a rejected request: " + r.detail);
  std::printf("level B: decode cross-check: %s\n", r.detail.c_str());
  // Requests of another wire version are rejected: wire version 1 and 3 requests (their own
  // layouts), versions 2 and 5.
  check(exec_call(kVMovClass, kVMovWord, v1_request(kVMovClass, kExec), rep) &&
            wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected &&
            r.detail.find("request wire version 1, expected 4") != std::string::npos,
        "a wire version 1 request is rejected as a version mismatch: " + r.detail);
  std::printf("level B: v1 request: %s\n", r.detail.c_str());
  check(exec_call(kVMovClass, kVMovWord, v3_request(kVMovClass, kExec), rep) &&
            wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected &&
            r.detail.find("request wire version 3, expected 4") != std::string::npos,
        "a wire version 3 request (a v3 adapter) is rejected as a version mismatch: " + r.detail);
  std::printf("level B: v3 request: %s\n", r.detail.c_str());
  check(exec_call(kVMovClass, kVMovWord, vmov_request(kVMovClass, ~0ull, 2), rep) &&
            wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected &&
            r.detail.find("request wire version 2, expected 4") != std::string::npos,
        "a wire version 2 request is rejected: " + r.detail);
  check(exec_call(kVMovClass, kVMovWord, vmov_request(kVMovClass, ~0ull, RJISA_EXEC_WIRE_VERSION + 1),
                  rep) &&
            wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected && r.detail.find("wire version 5") != std::string::npos,
        "a wire version 5 request is rejected: " + r.detail);
  // Truncated requests, non-zero reserved header fields (bytes 21, 156, 163, 174, 175, 252 and
  // 255), out-of-range wire version 3 fields (run state 10, trap flags 16, CU flags 8, an XCC id
  // without the XCC flag), an SGPR block of 0 and malformed batches are rejected.
  auto cut = vmov_request(kVMovClass, ~0ull);
  cut.resize(cut.size() - 5);
  check(exec_call(kVMovClass, kVMovWord, cut, rep) &&
            wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected,
        "truncated request is rejected");
  const std::pair<size_t, uint8_t> bad_bytes[] = {{21, 1},  {156, 1},  {163, 1}, {174, 1},
                                                  {175, 1}, {252, 1},  {255, 1}, {160, 10},
                                                  {161, 16}, {162, 8}, {204, 1}};
  for (const auto &[at, value] : bad_bytes) {
    auto bad = vmov_request(kVMovClass, ~0ull);
    bad[at] = value;
    check(exec_call(kVMovClass, kVMovWord, bad, rep) &&
              wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
              r.status == wire::kRejected,
          "a request with header byte " + std::to_string(at) + " = " + std::to_string(value) +
              " is rejected: " + r.detail);
  }
  {
    auto no_block = vmov_request(kVMovClass, ~0ull);
    no_block[94] = 0;
    no_block[95] = 0;
    check(exec_call(kVMovClass, kVMovWord, no_block, rep) &&
              wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
              r.status == wire::kRejected && r.detail.find("sgprs_per_wf") != std::string::npos,
          "a request with SGPR block (sgprs_per_wf) 0 is rejected: " + r.detail);
  }
  // Batch layout of `scalar_request`: vector keys at 256 (v0, v1), the scalar key of s3 at 260,
  // its padding at 262, v0's lanes from 264.
  const std::vector<std::pair<std::string, std::function<void(std::vector<uint8_t> &)>>> bad_batches = {
      {"513 vector registers", [](auto &b) { b[248] = 1, b[249] = 2; }},
      {"513 scalar words", [](auto &b) { b[250] = 1, b[251] = 2; }},
      {"vector key 512", [](auto &b) { b[256] = 0, b[257] = 2; }},
      {"scalar key 33 (TTMP 16)", [](auto &b) { b[260] = 33; }},
      {"scalar key padding", [](auto &b) { b[262] = 1; }},
      {"a trailing word", [](auto &b) { b.insert(b.end(), 4, 0); }},
      {"a missing word", [](auto &b) { b.resize(b.size() - 4); }},
  };
  for (const auto &[what, edit] : bad_batches) {
    auto bad = scalar_request();
    edit(bad);
    check(exec_call(kVMovClass, kVMovWord, bad, rep) &&
              wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
              r.status == wire::kRejected,
          "a request with " + what + " is rejected: " + r.detail);
  }
  // In range: scalar keys of TTMP 15 and SGPR 100.
  for (const uint8_t key : {uint8_t{31}, uint8_t{200}}) {
    auto ok = scalar_request();
    ok[260] = key;
    check(exec_call(kVMovClass, kVMovWord, ok, rep) &&
              (mode == "malformed" || (wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
                                       r.status != wire::kRejected)),
          "a request with scalar key " + std::to_string(key) + " is accepted: " + r.detail);
  }
  // The same fields in range are accepted: run state 9, every trap and CU flag, an XCC id with
  // the flag (the malformed injection garbles every reply of the class).
  auto in_range = vmov_request(kVMovClass, ~0ull);
  in_range[160] = 9;
  in_range[161] = 15;
  in_range[162] = 7;
  in_range[204] = 3;
  check(exec_call(kVMovClass, kVMovWord, in_range, rep) &&
            (mode == "malformed" || (wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
                                     r.status != wire::kRejected)),
        "a request with every wire version 3 flag set is accepted: " + r.detail);
}

// Every class the library reports uncovered answers "not covered" for a valid encoding of it.
void test_uncovered_classes() {
  std::vector<uint8_t> rep;
  std::string why;
  uint32_t probed = 0, not_covered = 0;
  std::string first_bad;
  for (const Probe &p : kProbes) {
    if (p.cls >= coverage.size() || coverage[p.cls] || injecting(p.cls)) {
      continue;
    }
    const ClassRow &c = kClassRows[p.cls];
    const uint64_t literal = wire::cdna4_literal(
        c.base_words, c.implied_literal,
        !std::strcmp(c.enc, "VOP1") || !std::strcmp(c.enc, "VOP2") || !std::strcmp(c.enc, "VOPC"),
        p.w, p.nwords);
    Reply r;
    ++probed;
    const auto req = vmov_request(p.cls, ~0ull, RJISA_EXEC_WIRE_VERSION, kCompat, true,
                                  [](uint32_t l) { return 0x1000u + l; },
                                  static_cast<uint8_t>(p.nwords));
    if (exec_call(p.cls, p.w, p.nwords, literal, req, rep) &&
        wire::parse_reply(rep.data(), rep.size(), p.cls, 64, r, why) &&
        r.status == wire::kNotCovered) {
      ++not_covered;
    } else if (first_bad.empty()) {
      first_bad = "class " + std::to_string(p.cls) + ": status " + std::to_string(r.status) + " " +
                  r.detail + why;
    }
  }
  size_t uncovered = 0;
  for (uint8_t c : coverage) {
    uncovered += !c;
  }
  if (uncovered == 0) {
    // Every class is covered: probe the first id outside the table. Lean checks the id before the
    // coverage lookup (RjIsaFfi.Cdna4.execWith), so the reply is "rejected", not "not covered".
    const uint32_t cls = RJISA_CDNA4_CLASS_COUNT;
    Reply r;
    check(exec_call(cls, kVMovWord, vmov_request(cls, ~0ull), rep) &&
              wire::parse_reply(rep.data(), rep.size(), cls, 64, r, why) &&
              r.status == wire::kRejected &&
              r.detail.find("outside the cdna4 table") != std::string::npos,
          "a class id outside the table is rejected: " + r.detail + why);
    std::printf("level B: no uncovered class; class %u: %s\n", cls, r.detail.c_str());
  }
  check(uncovered == 0 || probed > 0, "at least one uncovered class is probed");
  check(not_covered == probed, "every uncovered class answers not covered (" +
                                   std::to_string(not_covered) + " of " + std::to_string(probed) +
                                   "; " + first_bad + ")");
  std::printf("level B: %u uncovered classes probed with corpus encodings, %u not covered\n",
              probed, not_covered);
}

// Lean's v2 effects on a production body (v_add_f32): its pending ALU causes are the mirror's
// TRAPSTS status, independent of MODE's trap enables (delivery is the issue loop's job), and they
// commit with the writes; in loose semantics every NaN result carries an allowance.
void test_v2_effects() {
  if (injecting(kVAddClass)) {
    return;
  }
  std::vector<uint8_t> rep;
  std::string why;
  Reply r;
  constexpr uint64_t kExec = 0x0000ffff0000ffffull;
  constexpr uint32_t kSnan = 0x7f800001u, kOne = 0x3f800000u, kTwo = 0x40000000u;
  auto serve = [&](uint64_t flags, uint32_t mode, uint32_t a) {
    return exec_call(kVAddClass, kVAddWord,
                     vadd_request(kExec, flags, mode, [&](uint32_t) { return a; },
                                  [&](uint32_t) { return kTwo; }),
                     rep) &&
           wire::parse_reply(rep.data(), rep.size(), kVAddClass, 64, r, why) &&
           r.status == wire::kServed && r.writes.size() == 1;
  };
  // 1 + 2: no causes, no allowance.
  check(serve(kCompat, 0, kOne) && r.causes == 0 && r.allowances.empty() &&
            r.writes[0].values[0] == 0x40400000u,
        "v_add_f32 1 + 2: 3, no causes, no allowances: " + why + r.detail);
  // sNaN + 2 in compatibility semantics: a NaN without an allowance; the same reply with every
  // MODE trap enable set.
  check(serve(kCompat, 0, kSnan) && r.allowances.empty(),
        "v_add_f32 sNaN + 2 (compatibility): served, no allowance: " + why + r.detail);
  const std::vector<uint8_t> compat = rep;
  const uint32_t compat_causes = r.causes;
  check(serve(kCompat, kModeExcpEnAll, kSnan) && rep == compat,
        "v_add_f32 sNaN + 2 with every MODE trap enabled: the same reply");
  Mock m;
  check(commit(m, rep, kVAddClass, why) && m.causes == compat_causes,
        "causes commit with the writes: " + why);
  // Loose semantics: the NaN payload is free; every written lane carries an allowance.
  check(serve(kLoose, 0, kSnan), "v_add_f32 sNaN + 2 (loose) served: " + why + r.detail);
  size_t lanes_ok = 0;
  for (uint32_t l = 0; l < 64; ++l) {
    if (!(kExec >> l & 1)) {
      continue;
    }
    for (const auto &a : r.allowances) {
      if (a.kind == wire::kVgpr && a.index == 2 && a.lane == l) {
        const uint32_t rep_word = r.writes[0].values[l];
        lanes_ok += a.format == wire::kF32 && a.reps.size() == 1 && a.reps[0] == rep_word &&
                    a.free == 1 && wire::allowed(a, {rep_word}) && wire::allowed(a, {0x7fc00000u}) &&
                    wire::allowed(a, {0xffbfffffu}) && !wire::allowed(a, {0x7f800000u}) &&
                    !wire::allowed(a, {kOne});
      }
    }
  }
  check(r.allowances.size() == 32 && lanes_ok == 32,
        "loose v_add_f32 sNaN + 2: an f32 NaN allowance per active lane (" +
            std::to_string(r.allowances.size()) + " allowances, " + std::to_string(lanes_ok) +
            " as expected)");
  std::printf("level B: v_add_f32 sNaN + 2: causes %u (compatibility), %u (loose); %zu NaN "
              "allowances in loose mode\n",
              compat_causes, r.causes, r.allowances.size());
}

// ---------------------------------------------------------------------------------------------
// Memory request records from production bodies (docs/ffi.md, "Memory requests").

wire::OperandRecord sgpr_operand(uint8_t dir, uint8_t position, uint16_t index,
                                 const std::vector<uint32_t> &values) {
  wire::OperandRecord o;
  o.dir = dir;
  o.position = position;
  o.kind = wire::kSgpr;
  o.width = static_cast<uint8_t>(values.size());
  o.size_bits = static_cast<uint16_t>(32 * values.size());
  o.index = index;
  o.encoding_value = index;
  o.physical = index;
  o.flags = (dir == 0 ? wire::kOperandReads : wire::kOperandWritable) | wire::kOperandResolved;
  o.values = values;
  return o;
}

// A VGPR tuple record: `regs` registers, register-major, value(r, l).
wire::OperandRecord vgprs_operand(uint8_t dir, uint8_t position, uint16_t index, uint8_t regs,
                                  const std::function<uint32_t(uint32_t, uint32_t)> &value) {
  wire::OperandRecord o = vgpr_operand(dir, position, index, {});
  o.width = regs;
  o.size_bits = static_cast<uint16_t>(32 * regs);
  o.values.clear();
  for (uint32_t r = 0; r < regs; ++r) {
    for (uint32_t l = 0; l < 64; ++l) {
      o.values.push_back(value(r, l));
    }
  }
  return o;
}

// The value of field `key` of record `m` (nullptr when absent).
const wire::MemField *mem_field(const wire::MemRecord &m, const char *key) {
  uint32_t n = 0;
  const wire::MemFieldInfo *schema = wire::mem_schema(m.kind, n);
  for (const auto &f : m.fields) {
    if (schema && f.field < n && !std::strcmp(schema[f.field].key, key)) {
      return &f;
    }
  }
  return nullptr;
}

uint64_t mem_u(const wire::MemRecord &m, const char *key, size_t off = 0, size_t bytes = 8) {
  const wire::MemField *f = mem_field(m, key);
  if (!f || f->value.size() < off + bytes) {
    return ~0ull;
  }
  uint64_t x = 0;
  for (size_t i = 0; i < bytes; ++i) {
    x |= uint64_t{f->value[off + i]} << (8 * i);
  }
  return x;
}

// Served memory bodies (pilot memory classes) reply with exactly one record holding the prepared
// request, no write: global_load_dword v7, v1, s[6:7] (class 1448, SADDR), flat_store_dword
// v[4:5], v2 (class 1456) and s_load_dword s10, s[0:1], 0x18 (class 180). VGPR bases are relative
// to the wave's allocation; an unset dst_reg_base is absent.
void test_memory_requests() {
  constexpr uint32_t kFlatLoad = 1448, kFlatStore = 1456, kSLoad = 180;
  constexpr uint64_t kExec = 0xf0f0f0f00f0f0f0full;
  constexpr uint64_t kBase = 0x0000000000300000ull;
  std::vector<uint8_t> rep;
  std::string why;
  Reply r;
  auto serve = [&](uint32_t cls, const uint32_t *w, uint32_t nw, wire::RequestHeader h,
                   const std::vector<wire::OperandRecord> &ops) {
    h.nwords = static_cast<uint8_t>(nw);
    h.num_vgprs = 16;
    return exec_call(cls, w, nw, 0, wire::encode_request(h, ops), rep) &&
           wire::parse_reply(rep.data(), rep.size(), cls, 64, r, why) &&
           r.status == wire::kServed && r.writes.empty() && r.mem.size() == 1;
  };
  if (!injecting(kFlatLoad)) {
    const uint32_t w[2] = {0xDC508000u, 0x07060001u};
    const bool ok = serve(kFlatLoad, w, 2, header(kFlatLoad, kExec, kCompat),
                          {vgpr_operand(0, 0, 1, lanes_of([](uint32_t l) { return 4 * l; })),
                           sgpr_operand(0, 1, 6, {static_cast<uint32_t>(kBase), 0}),
                           vgpr_operand(1, 0, 7, lanes_of([](uint32_t) { return 0u; }))});
    check(ok, "global_load_dword served with one memory request record: " + why + r.detail);
    if (ok) {
      const wire::MemRecord &m = r.mem[0];
      bool addrs = true;
      for (uint32_t l = 0; l < 64; ++l) {
        if (kExec >> l & 1) {
          addrs &= mem_u(m, "per_lane_addr", 8 * l) == kBase + 4 * l;
        }
      }
      check(m.kind == wire::kMemGlobal && m.schema == wire::kMemSchema &&
                mem_u(m, "exec_mask") == kExec && mem_u(m, "lane_mask") == kExec &&
                mem_u(m, "dst_reg_base") == 7 && mem_u(m, "elem_size") == 4 &&
                mem_u(m, "num_elems") == 1 && mem_u(m, "is_load", 0, 1) == 1 &&
                mem_u(m, "wait_counter_type") == 0 && mem_u(m, "wf_size") == 64 &&
                !mem_field(m, "ds2_dst_reg_base") && !mem_field(m, "block_dword_mask") && addrs,
            "global_load_dword record: kind global, masks, relative dst_reg_base 7, element, "
            "per-lane addresses SADDR + VADDR");
      std::printf("level B: global_load_dword: one record, %zu fields, %zu bytes\n",
                  m.fields.size(), rep.size());
    }
  }
  if (!injecting(kFlatStore)) {
    const uint32_t w[2] = {0xDC700000u, 0x00000204u};
    const bool ok =
        serve(kFlatStore, w, 2, header(kFlatStore, kExec, kCompat),
              {vgprs_operand(0, 0, 4, 2,
                             [](uint32_t r, uint32_t l) {
                               return r ? 0u : static_cast<uint32_t>(kBase) + 8 * l;
                             }),
               vgpr_operand(0, 1, 2, lanes_of([](uint32_t l) { return 0xC0DE0000u + l; }))});
    check(ok, "flat_store_dword served with one memory request record: " + why + r.detail);
    if (ok) {
      const wire::MemRecord &m = r.mem[0];
      const wire::MemField *data = mem_field(m, "store_data");
      bool bytes = data && data->value.size() == 64 * 4;
      for (uint32_t l = 0; bytes && l < 64; ++l) {
        if (kExec >> l & 1) {
          bytes &= mem_u(m, "store_data", 4 * l, 4) == 0xC0DE0000u + l &&
                   mem_u(m, "per_lane_addr", 8 * l) == kBase + 8 * l;
        }
      }
      check(m.kind == wire::kMemGlobal && mem_u(m, "is_load", 0, 1) == 0 &&
                !mem_field(m, "dst_reg_base") && mem_u(m, "exec_mask") == kExec && bytes,
            "flat_store_dword record: a store, no dst_reg_base, lane-major store data and "
            "addresses in the active lanes");
    }
  }
  if (!injecting(kSLoad)) {
    const uint32_t w[2] = {0xC0020280u, 0x00000018u};
    const bool ok = serve(kSLoad, w, 2, header(kSLoad, kExec, kCompat),
                          {sgpr_operand(0, 0, 0, {static_cast<uint32_t>(kBase), 0}),
                           sgpr_operand(1, 0, 10, {0})});
    check(ok, "s_load_dword served with one memory request record: " + why + r.detail);
    if (ok) {
      const wire::MemRecord &m = r.mem[0];
      check(m.kind == wire::kMemScalar && mem_u(m, "addr") == kBase + 0x18 &&
                mem_u(m, "dst_register", 0) == 0 && mem_u(m, "dst_register", 8) == 10 &&
                mem_u(m, "dst_register", 16) == 1 && mem_u(m, "num_dwords") == 1 &&
                mem_u(m, "wait_counter_type") == 1,
            "s_load_dword record: kind scalar, address, SGPR destination s10, one dword, lgkmcnt");
    }
  }
}

// Events, the HWREG view and the clocks of production bodies (docs/ffi.md, "Events"): s_endpgm
// ends the wave; s_waitcnt waits; s_getreg_b32 reads HW_ID from the request's CU view (and gets 0
// when the view cannot express CU_ID); s_setreg_imm32_b32 writes a MODE field; s_memtime writes
// the request's shader clock and reports the read; s_dcache_discard with a negative combined
// offset reports undefined behavior and discards; s_sleep and s_sendmsg report their values.
void test_v3_events() {
  std::vector<uint8_t> rep;
  std::string why;
  Reply r;
  auto serve = [&](uint32_t cls, const std::vector<uint32_t> &w, wire::RequestHeader h,
                   const std::vector<wire::OperandRecord> &ops) {
    h.nwords = static_cast<uint8_t>(w.size());
    const ClassRow &c = kClassRows[cls];
    const uint64_t literal = wire::cdna4_literal(c.base_words, c.implied_literal, false, w.data(),
                                                 static_cast<uint32_t>(w.size()));
    return exec_call(cls, w.data(), static_cast<uint32_t>(w.size()), literal,
                     wire::encode_request(h, ops), rep) &&
           wire::parse_reply(rep.data(), rep.size(), cls, 64, r, why) && r.status == wire::kServed;
  };
  auto event = [&](size_t i, uint16_t kind, const std::vector<uint32_t> &payload) {
    return i < r.events.size() && r.events[i].kind == kind && r.events[i].payload == payload;
  };
  // The reply's writes and events, for a failure message.
  auto seen = [&]() {
    std::string s = why + "status " + std::to_string(r.status) + " " + r.detail + " writes";
    for (const auto &w : r.writes) {
      s += " " + std::to_string(w.kind) + ":" + std::to_string(w.index) + "x" +
           std::to_string(w.width) + "=" + (w.values.empty() ? "" : std::to_string(w.values[0]));
    }
    s += " events";
    for (const auto &e : r.events) {
      s += std::string(" ") + wire::event_name(e.kind) + "[";
      for (uint32_t v : e.payload) {
        s += std::to_string(v) + ",";
      }
      s += "]";
    }
    return s;
  };
  // A check whose message shows the reply (built after `ok` is evaluated).
  auto verify = [&](bool ok, const std::string &what) { check(ok, what + ": " + seen()); };
  constexpr uint32_t kEndpgm = 75, kSleep = 88, kSendmsg = 90, kWaitcnt = 86, kGetreg = 123,
                     kSetregImm = 125, kMemtime = 206, kDiscard = 210;
  for (uint32_t cls : {kEndpgm, kSleep, kSendmsg, kWaitcnt, kGetreg, kSetregImm, kMemtime, kDiscard}) {
    if (injecting(cls)) {
      return;
    }
  }
  const auto h = [](uint32_t cls) { return header(cls, ~0ull, kCompat); };
  // s_endpgm: end (normal), nothing written.
  verify(serve(kEndpgm, {0xBF810000u}, h(kEndpgm), {}) && r.writes.empty() && r.events.size() == 1 &&
            event(0, wire::kEvEnd, {1}),
        "s_endpgm: one end event (normal)");
  Mock m;
  verify(commit(m, rep, kEndpgm, why) && m.events.size() == 1 && m.events[0].first == wire::kEvEnd,
         "the end event commits");
  // s_sleep 3 (64 cycles per unit, then a functional yield), s_sendmsg
  // sendmsg(MSG_GS_ALLOC_REQ) with M0 0x5a5a.
  verify(serve(kSleep, {0xBF8E0003u}, h(kSleep), {}) && r.events.size() == 2 &&
             event(0, wire::kEvSleepCycles, {192}) && event(1, wire::kEvFunctionalYield, {}),
         "s_sleep 3: sleep cycles 192, then a yield");
  {
    auto hm = h(kSendmsg);
    hm.m0 = 0x5a5a;
    verify(serve(kSendmsg, {0xBF900009u}, hm, {}) && r.events.size() == 1 &&
              event(0, wire::kEvSendmsg, {9, 0x5a5a}),
          "s_sendmsg: message 9 with M0");
  }
  // s_waitcnt lgkmcnt(0): one wait with vmcnt 63, lgkmcnt 0, expcnt 7.
  verify(serve(kWaitcnt, {0xBF8CC07Fu}, h(kWaitcnt), {}) && r.events.size() == 1 &&
            r.events[0].kind == wire::kEvWaitFor && r.events[0].payload.size() == 10 &&
            r.events[0].payload[0] == 63 && r.events[0].payload[1] == 0 &&
            r.events[0].payload[2] == 7,
        "s_waitcnt lgkmcnt(0): a wait for vmcnt 63, lgkmcnt 0, expcnt 7");
  // s_getreg_b32 s10, hwreg(HW_REG_HW_ID, 8, 8): CU_ID 3, SE_ID 2 from the CU view.
  auto hw = h(kGetreg);
  hw.shader_engine_id = 2;
  hw.shader_array_cu_id = 3;
  hw.cus_per_shader_array = 8;
  hw.shader_engine_cu_count = 8;
  const auto s10 = sgpr_operand(1, 0, 10, {0});
  verify(serve(kGetreg, {0xB88A3A04u}, hw, {s10}) && r.events.empty() && r.writes.size() == 1 &&
            r.writes[0].kind == wire::kSgpr && r.writes[0].index == 10 &&
            r.writes[0].values == std::vector<uint32_t>{0x43},
        "s_getreg_b32 HW_ID[15:8]: CU_ID 3 | SE_ID 2 << 5");
  hw.shader_engine_cu_count = 16;
  verify(serve(kGetreg, {0xB88A3A04u}, hw, {s10}) && r.writes.size() == 1 &&
            r.writes[0].values == std::vector<uint32_t>{0},
        "s_getreg_b32 HW_ID[15:8] with a CU view CU_ID cannot express: 0");
  // s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 4), 3 on MODE 0xa5: MODE 0x35.
  auto hs = h(kSetregImm);
  hs.mode = 0xa5;
  bool mode_ok = serve(kSetregImm, {0xBA001901u, 3u}, hs, {});
  bool mode_written = false;
  for (const auto &w : r.writes) {
    mode_written |= w.kind == wire::kMode && w.values == std::vector<uint32_t>{0x35};
  }
  verify(mode_ok && mode_written && r.events.empty(),
        "s_setreg_imm32_b32 MODE[7:4] = 3: one MODE write 0x35");
  // s_memtime s[12:13]: the request's shader clock, and a clock read event.
  auto ht = h(kMemtime);
  ht.shader_cycles = 0x0000000123456789ull;
  verify(serve(kMemtime, {0xC0900300u, 0u}, ht, {sgpr_operand(1, 0, 12, {0, 0})}) &&
            r.writes.size() == 2 && r.writes[0].kind == wire::kSgpr && r.writes[0].index == 12 &&
            r.writes[0].values == std::vector<uint32_t>{0x23456789u} &&
            r.writes[1].kind == wire::kSgpr && r.writes[1].index == 13 &&
            r.writes[1].values == std::vector<uint32_t>{0x1u} && r.events.size() == 1 &&
            event(0, wire::kEvShaderCycles, {}),
        "s_memtime: s[12:13] = the request's shader clock, one clock event");
  // s_dcache_discard s[4:5], -0x40: undefined behavior (negative combined offset), then the
  // discard of one line at the wrapped address.
  verify(serve(kDiscard, {0xC0A20002u, 0x001FFFC0u}, h(kDiscard),
              {sgpr_operand(0, 0, 4, {0x300100u, 0})}) &&
            r.writes.empty() && r.events.size() == 2 &&
            r.events[0].kind == wire::kEvUndefinedBehavior &&
            wire::event_reason(r.events[0]) == "negative combined scalar-memory offset" &&
            r.events[1].kind == wire::kEvScalarDiscard && r.events[1].payload.size() == 4,
        "s_dcache_discard with a negative offset: a diagnostic, then a discard");
  if (r.events.size() == 2) {
    std::printf("level B: s_dcache_discard s[4:5], -0x40: \"%s\", discard [%#x, %#x, %u, %u]\n",
                wire::event_reason(r.events[0]).c_str(), r.events[1].payload[0],
                r.events[1].payload[1], r.events[1].payload[2], r.events[1].payload[3]);
  }
}

// Every element of the observed group must stay equal or change from a free NaN to a NaN.
void test_allowed() {
  auto A = [](uint8_t fmt, std::vector<uint32_t> reps, uint8_t pos, uint64_t free) {
    wire::Allowance a;
    a.kind = wire::kVgpr;
    a.format = fmt;
    a.reps = std::move(reps);
    a.pos = pos;
    a.free = free;
    return a;
  };
  struct Case {
    const char *what;
    wire::Allowance a;
    uint32_t observed;
    bool want;
  };
  const Case cases[] = {
      {"f32 free NaN, quiet", A(wire::kF32, {0x7fc00000u}, 0, 1), 0x7fc00001u, true},
      {"f32 free NaN, signalling, negative", A(wire::kF32, {0x7fc00000u}, 0, 1), 0xff800001u, true},
      {"f32 free NaN, infinity", A(wire::kF32, {0x7fc00000u}, 0, 1), 0x7f800000u, false},
      {"f32 free NaN, number", A(wire::kF32, {0x7fc00000u}, 0, 1), 0x3f800000u, false},
      {"f32 NaN not free", A(wire::kF32, {0x7fc00000u}, 0, 0), 0x7fc00001u, false},
      {"f16 high NaN free", A(wire::kF16, {0x7e003c00u}, 0, 2), 0xfc013c00u, true},
      {"f16 low element changed", A(wire::kF16, {0x7e003c00u}, 0, 2), 0x7e003c01u, false},
      {"f16 low NaN not free", A(wire::kF16, {0x3c007e00u}, 0, 2), 0x3c007e01u, false},
      {"f64 high word, NaN", A(wire::kF64, {0u, 0x7ff80000u}, 1, 1), 0xfff00000u, false},
      {"f64 high word, NaN with low payload", A(wire::kF64, {1u, 0x7ff80000u}, 1, 1), 0xfff00000u,
       true},
      {"f64 low word", A(wire::kF64, {0u, 0x7ff80000u}, 0, 1), 0x12345678u, true},
      {"f64 low word, not free", A(wire::kF64, {0u, 0x7ff80000u}, 0, 0), 0x12345678u, false},
      {"fp8 e4m3 element 2 NaN", A(wire::kFp8E4M3, {0x007f0000u}, 0, 4), 0x00ff0000u, true},
      {"fp8 e4m3 element 2 number", A(wire::kFp8E4M3, {0x007f0000u}, 0, 4), 0x007e0000u, false},
      {"fp8 e4m3 fnuz: one NaN", A(wire::kFp8E4M3Fnuz, {0x80u}, 0, 1), 0x00u, false},
      {"bf8 e5m2 NaN", A(wire::kBf8E5M2, {0x7du}, 0, 1), 0xffu, true},
      {"bf16 NaN", A(wire::kBf16, {0x7fc1u}, 0, 1), 0xff81u, true},
      {"int: no NaN", A(wire::kInt, {5u}, 0, 0), 6u, false},
  };
  wire::Reply r;
  wire::Write w;
  w.kind = wire::kVgpr;
  w.index = 1;
  w.width = 2;
  w.lane_mask = 2;
  r.writes.push_back(w);
  for (uint8_t pos : {0, 1}) {
    auto a = A(wire::kF64, {0x12345678u, 0x7ff80000u}, pos, 1);
    a.index = 1 + pos;
    a.lane = 1;
    std::vector<uint32_t> bank = {0, 0, 0, 0, 0, 0x7ff00000u};
    check(!wire::allowed_in_bank(r, a, bank, 2), "F64: both words changed to infinity");
    a.reps[0] = 0;
    bank[3] = 1;
    check(wire::allowed_in_bank(r, a, bank, 2), "F64: payload moved to low word");
    check(!wire::allowed(a, {1}), "F64: missing high word");
    bank.pop_back();
    check(!wire::allowed_in_bank(r, a, bank, 2), "F64: written high word outside bank");
  }
  int bad = 0;
  for (const Case &c : cases) {
    auto out = c.a.reps;
    out[c.a.pos] = c.observed;
    const bool got = wire::allowed(c.a, out);
    check(got == c.want, std::string("allowed: ") + c.what);
    bad += got != c.want;
  }
  std::printf("allowances: %zu allowed() cases, %d wrong\n", std::size(cases), bad);
}

// The injected nanflip reply: NaN lanes flipped, each carrying "any f32 NaN".
void test_nanflip() {
  if (!injecting(kVMovClass) || inject_mode != "nanflip") {
    return;
  }
  std::vector<uint8_t> rep;
  std::string why;
  Reply r;
  auto src = [](uint32_t l) { return l % 2 ? 0x1000u + l : 0x7fc00000u + l; };
  check(exec_call(kVMovClass, kVMovWord,
                  vmov_request(kVMovClass, ~0ull, RJISA_EXEC_WIRE_VERSION, kCompat, true, src), rep) &&
            wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kServed && r.writes.size() == 1,
        "nanflip served: " + why + r.detail);
  size_t ok = 0;
  for (const auto &a : r.allowances) {
    ok += a.kind == wire::kVgpr && a.index == 1 && a.lane % 2 == 0 && wire::allowed(a, {src(a.lane)}) &&
          r.writes[0].values[a.lane] == (src(a.lane) ^ 0x80000000u);
  }
  check(r.allowances.size() == 32 && ok == 32,
        "nanflip: an allowance per NaN lane admitting the native copy (" +
            std::to_string(r.allowances.size()) + ")");
}

// ---------------------------------------------------------------------------------------------
// Synthetic replies (docs/ffi.md, "Reply")

struct Synth {
  uint32_t magic = RJISA_REPLY_MAGIC;
  uint16_t version = RJISA_EXEC_WIRE_VERSION, header = wire::kReplyHeaderBytes;
  uint32_t cls = 7;
  uint8_t status = wire::kServed, exec_error = 0;
  uint8_t flags = 0, reserved = 0;
  uint32_t causes = 0;
  std::vector<std::vector<uint8_t>> writes, allowances, events, mem;
  std::string detail;
  int trim = 0;      // bytes dropped at the end
  bool trail = false; // one byte appended

  std::vector<uint8_t> bytes() const {
    wire::Writer w;
    w.u32(magic);
    w.u16(version);
    w.u16(header);
    w.u32(cls);
    w.u8(status);
    w.u8(exec_error);
    w.u8(flags);
    w.u8(reserved);
    w.u32(causes);
    w.u32(static_cast<uint32_t>(writes.size()));
    w.u32(static_cast<uint32_t>(allowances.size()));
    w.u32(static_cast<uint32_t>(events.size()));
    w.u32(static_cast<uint32_t>(mem.size()));
    w.u32(static_cast<uint32_t>(detail.size()));
    w.raw(detail.data(), detail.size());
    for (const auto *part : {&writes, &allowances, &events, &mem}) {
      for (const auto &rec : *part) {
        w.raw(rec.data(), rec.size());
      }
    }
    auto out = std::move(w.bytes);
    out.resize(out.size() - trim);
    if (trail) {
      out.push_back(0);
    }
    return out;
  }
};

std::vector<uint8_t> write_rec(uint8_t kind, uint16_t index, uint16_t width, uint64_t mask,
                               const std::vector<uint32_t> &values) {
  wire::Writer w;
  w.u8(kind);
  w.u8(0);
  w.u16(index);
  w.u16(width);
  w.u16(0);
  w.u64(mask);
  w.u32(static_cast<uint32_t>(values.size()));
  w.u32(0);
  w.words(values.data(), values.size());
  return std::move(w.bytes);
}

std::vector<uint8_t> allow_rec(uint8_t kind, uint16_t index, uint8_t lane, uint8_t format,
                               uint8_t pos, uint64_t free, const std::vector<uint32_t> &reps,
                               uint8_t desc = wire::kAllowNanElems) {
  wire::Writer w;
  w.u8(kind);
  w.u8(desc);
  w.u16(index);
  w.u8(lane);
  w.u8(format);
  w.u8(static_cast<uint8_t>(reps.size()));
  w.u8(pos);
  w.u64(free);
  w.words(reps.data(), reps.size());
  return std::move(w.bytes);
}

std::vector<uint8_t> event_rec(uint16_t kind, uint16_t pad, const std::vector<uint32_t> &words) {
  wire::Writer w;
  w.u16(kind);
  w.u16(pad);
  w.u32(static_cast<uint32_t>(words.size()));
  w.words(words.data(), words.size());
  return std::move(w.bytes);
}

struct MemFieldRec {
  uint16_t field;
  uint8_t enc;
  std::vector<uint8_t> value;
  uint8_t pad = 0; // padding byte value
};

std::vector<uint8_t> mem_rec(uint16_t kind, uint16_t schema, const std::vector<MemFieldRec> &fs,
                             int extra = 0) {
  wire::Writer p;
  p.u32(static_cast<uint32_t>(fs.size()));
  for (const auto &f : fs) {
    p.u16(f.field);
    p.u8(f.enc);
    p.u8(0);
    p.u32(static_cast<uint32_t>(f.value.size()));
    p.raw(f.value.data(), f.value.size());
    for (size_t z = (4 - f.value.size() % 4) % 4; z > 0; --z) {
      p.u8(f.pad);
    }
  }
  wire::Writer w;
  w.u16(kind);
  w.u16(schema);
  w.u32(static_cast<uint32_t>(p.bytes.size() + extra));
  w.raw(p.bytes.data(), p.bytes.size());
  return std::move(w.bytes);
}

std::vector<uint8_t> le(uint64_t v, size_t n) {
  std::vector<uint8_t> b(n);
  for (size_t i = 0; i < n; ++i) {
    b[i] = static_cast<uint8_t>(v >> (8 * i));
  }
  return b;
}

// A served reply: s3 = 0x55, v2 lanes 0..3 = NaN (lane 1 with an "any f32 NaN" allowance), the
// PC = 0x2000, causes INVALID | INEXACT.
Synth good_reply() {
  Synth s;
  s.causes = 0x21;
  s.writes.push_back(write_rec(wire::kSgpr, 3, 1, 0, {0x55}));
  std::vector<uint32_t> v(64, 0);
  for (int l = 0; l < 4; ++l) {
    v[l] = 0x7fc00000u + l;
  }
  s.writes.push_back(write_rec(wire::kVgpr, 2, 1, 0xf, v));
  s.writes.push_back(write_rec(wire::kPc, 0, 2, 0, {0x2000, 0}));
  s.allowances.push_back(allow_rec(wire::kVgpr, 2, 1, wire::kF32, 0, 1, {0x7fc00001u}));
  return s;
}

// The memory request record of a vector load: lane_mask, is_load, per_lane_addr.
std::vector<MemFieldRec> mem_fields() {
  std::vector<uint8_t> addrs;
  for (uint32_t l = 0; l < 64; ++l) {
    auto a = le(0x100000000ull + 4 * l, 8);
    addrs.insert(addrs.end(), a.begin(), a.end());
  }
  return {{0, wire::kEncU64, le(~0ull, 8)}, {8, wire::kEncBool, {1}}, {77, wire::kEncLanes64, addrs}};
}

void test_replies() {
  std::string why;
  Mock good;
  check(commit(good, good_reply().bytes(), 7, why), "well-formed synthetic reply commits: " + why);
  check(good.s[3] == 0x55 && good.v[2][0] == 0x7fc00000u && good.v[2][4] == 7 && good.pc == 0x2000 &&
            good.causes == 0x21,
        "synthetic reply effects: writes, PC, causes");
  {
    Reply r;
    const auto b = good_reply().bytes();
    check(wire::parse_reply(b.data(), b.size(), 7, 64, r, why) && r.allowances.size() == 1 &&
              wire::allowed(r.allowances[0], {0xffc00000u}) && !wire::allowed(r.allowances[0], {0u}),
          "the synthetic allowance parses and admits another NaN");
  }
  // Events parse and commit after the writes, in reply order; a memory request makes lean mode run
  // the native callback instead.
  {
    Synth s = good_reply();
    s.events.push_back(event_rec(wire::kEvShaderCycles, 0, {}));
    s.events.push_back(event_rec(wire::kEvUndefinedBehavior, 0, {5, 0x64636261u, 0x65u}));
    s.events.push_back(event_rec(wire::kEvEnd, 0, {1}));
    Mock m;
    Reply r;
    const auto b = s.bytes();
    check(wire::parse_reply(b.data(), b.size(), 7, 64, r, why) && r.events.size() == 3 &&
              wire::event_reason(r.events[1]) == "abcde" && r.events[2].payload.size() == 1,
          "event records parse: " + why);
    check(commit(m, b, 7, why) && m.s[3] == 0x55 && m.events.size() == 3 &&
              m.events[0].first == wire::kEvShaderCycles && m.events[2].first == wire::kEvEnd,
          "a reply with events commits its writes and its events in order: " + why);
  }
  {
    Synth s = good_reply();
    s.mem.push_back(mem_rec(wire::kMemGlobal, wire::kMemSchema, mem_fields()));
    Mock m, m0;
    Reply r;
    const auto b = s.bytes();
    check(wire::parse_reply(b.data(), b.size(), 7, 64, r, why) && r.mem.size() == 1 &&
              r.mem[0].fields.size() == 3 && r.mem[0].fields[2].value.size() == 512,
          "a memory request record parses: " + why);
    check(!commit(m, b, 7, why) && m == m0, "a reply with a memory request commits nothing (fallback)");
  }
  // Malformed replies: none commits anything.
  using Edit = std::function<void(Synth &)>;
  const std::vector<std::pair<const char *, Edit>> bad = {
      {"bad magic", [](Synth &s) { s.magic = 0x12345678u; }},
      {"wire version 5", [](Synth &s) { s.version = 5; }},
      {"wire version 3 in the v4 layout", [](Synth &s) { s.version = 3; }},
      {"wire version 2 in the v4 layout", [](Synth &s) { s.version = 2; }},
      {"wire version 1 in the v4 layout", [](Synth &s) { s.version = 1; }},
      {"v1 header size", [](Synth &s) { s.header = 32; }},
      {"not served with writes", [](Synth &s) { s.status = wire::kNotCovered; }},
      {"model gap with causes",
       [](Synth &s) {
         s = Synth();
         s.status = wire::kModelGap;
         s.causes = 1;
       }},
      {"reserved header field", [](Synth &s) { s.reserved = 1; }},
      {"batch-miss flag on a served reply", [](Synth &s) { s.flags = wire::kReplyBatchMiss; }},
      {"reply flag bit 1",
       [](Synth &s) {
         s = Synth();
         s.status = wire::kModelGap;
         s.flags = 2;
       }},
      {"execution error 10", [](Synth &s) { s.exec_error = 10; }},
      {"SGPR write past the wave",
       [](Synth &s) { s.writes[0] = write_rec(wire::kSgpr, 15, 2, 0, {1, 2}); }},
      {"write kind 0", [](Synth &s) { s.writes[0][0] = 0; }},
      {"VGPR write past the wave",
       [](Synth &s) { s.writes[1] = write_rec(wire::kVgpr, 8, 1, 1, std::vector<uint32_t>(64)); }},
      {"short value count",
       [](Synth &s) { s.writes[1] = write_rec(wire::kVgpr, 2, 1, 1, std::vector<uint32_t>(63)); }},
      {"PC write of 3 words",
       [](Synth &s) { s.writes[2] = write_rec(wire::kPc, 0, 3, 0, {1, 2, 3}); }},
      {"trailing byte", [](Synth &s) { s.trail = true; }},
      {"truncated", [](Synth &s) { s.trim = 1; }},
      {"allowance of an unwritten word",
       [](Synth &s) { s.allowances[0] = allow_rec(wire::kVgpr, 2, 5, wire::kF32, 0, 1, {0x7fc00000u}); }},
      {"allowance format 11",
       [](Synth &s) { s.allowances[0] = allow_rec(wire::kVgpr, 2, 1, 11, 0, 1, {0x7fc00000u}); }},
      {"allowance freeing past its elements",
       [](Synth &s) { s.allowances[0] = allow_rec(wire::kVgpr, 2, 1, wire::kF32, 0, 3, {0x7fc00000u}); }},
      {"allowance descriptor 2",
       [](Synth &s) {
         s.allowances[0] = allow_rec(wire::kVgpr, 2, 1, wire::kF32, 0, 1, {0x7fc00000u}, 2);
       }},
      {"allowance group of 9 words",
       [](Synth &s) {
         s.allowances[0] = allow_rec(wire::kVgpr, 2, 1, wire::kF32, 0, 1, std::vector<uint32_t>(9));
       }},
      {"allowance position past its group",
       [](Synth &s) { s.allowances[0] = allow_rec(wire::kVgpr, 2, 1, wire::kF32, 1, 1, {0x7fc00000u}); }},
      {"SGPR allowance with a lane",
       [](Synth &s) { s.allowances[0] = allow_rec(wire::kSgpr, 3, 1, wire::kF32, 0, 1, {0x55u}); }},
      {"event kind 0", [](Synth &s) { s.events.push_back(event_rec(0, 0, {})); }},
      {"event kind 24", [](Synth &s) { s.events.push_back(event_rec(24, 0, {})); }},
      {"event padding", [](Synth &s) { s.events.push_back(event_rec(1, 1, {1})); }},
      {"event of 65 words",
       [](Synth &s) { s.events.push_back(event_rec(21, 0, std::vector<uint32_t>(65))); }},
      {"end event of 2 words", [](Synth &s) { s.events.push_back(event_rec(1, 0, {1, 2})); }},
      {"end reason 4", [](Synth &s) { s.events.push_back(event_rec(1, 0, {4})); }},
      {"wait of 9 words",
       [](Synth &s) { s.events.push_back(event_rec(2, 0, std::vector<uint32_t>(9))); }},
      {"wait threshold 256",
       [](Synth &s) { s.events.push_back(event_rec(2, 0, {0, 0, 0, 0, 0, 0, 0, 0, 0, 256})); }},
      {"run state 10", [](Synth &s) { s.events.push_back(event_rec(5, 0, {10})); }},
      {"self-halt flag 2", [](Synth &s) { s.events.push_back(event_rec(9, 0, {2})); }},
      {"message of 1 word", [](Synth &s) { s.events.push_back(event_rec(7, 0, {9})); }},
      {"discard of 3 words", [](Synth &s) { s.events.push_back(event_rec(17, 0, {0, 0, 1})); }},
      {"L2 buffer scope 2", [](Synth &s) { s.events.push_back(event_rec(20, 0, {2})); }},
      {"clock read with a word", [](Synth &s) { s.events.push_back(event_rec(22, 0, {1})); }},
      {"diagnostic of 253 bytes",
       [](Synth &s) {
         std::vector<uint32_t> p(64, 0x41414141u); // 64 words fit; the length does not
         p[0] = 253;
         s.events.push_back(event_rec(21, 0, p));
       }},
      {"diagnostic word count", [](Synth &s) { s.events.push_back(event_rec(21, 0, {5, 0x64636261u})); }},
      {"diagnostic padding",
       [](Synth &s) { s.events.push_back(event_rec(21, 0, {5, 0x64636261u, 0x6665u})); }},
      {"diagnostic without a length", [](Synth &s) { s.events.push_back(event_rec(21, 0, {})); }},
      {"memory record kind 4",
       [](Synth &s) { s.mem.push_back(mem_rec(4, wire::kMemSchema, mem_fields())); }},
      {"memory record schema 2",
       [](Synth &s) { s.mem.push_back(mem_rec(wire::kMemGlobal, 2, mem_fields())); }},
      {"memory record pipeline field issue_pc",
       [](Synth &s) {
         s.mem.push_back(mem_rec(wire::kMemGlobal, wire::kMemSchema, {{64, wire::kEncU64, le(0, 8)}}));
       }},
      {"memory field encoding",
       [](Synth &s) {
         s.mem.push_back(mem_rec(wire::kMemGlobal, wire::kMemSchema, {{0, wire::kEncU32, le(0, 4)}}));
       }},
      {"memory fields out of order",
       [](Synth &s) {
         s.mem.push_back(mem_rec(wire::kMemGlobal, wire::kMemSchema,
                                 {{8, wire::kEncBool, {1}}, {0, wire::kEncU64, le(0, 8)}}));
       }},
      {"memory field padding",
       [](Synth &s) {
         s.mem.push_back(mem_rec(wire::kMemGlobal, wire::kMemSchema, {{8, wire::kEncBool, {1}, 1}}));
       }},
      {"memory bool 2",
       [](Synth &s) {
         s.mem.push_back(mem_rec(wire::kMemGlobal, wire::kMemSchema, {{8, wire::kEncBool, {2}}}));
       }},
      {"memory lanes of 511 bytes",
       [](Synth &s) {
         s.mem.push_back(mem_rec(wire::kMemGlobal, wire::kMemSchema,
                                 {{77, wire::kEncLanes64, std::vector<uint8_t>(511)}}));
       }},
      {"memory scalar field index 16",
       [](Synth &s) {
         s.mem.push_back(mem_rec(wire::kMemScalar, wire::kMemSchema, {{16, wire::kEncU64, le(0, 8)}}));
       }},
      {"memory record size",
       [](Synth &s) { s.mem.push_back(mem_rec(wire::kMemGlobal, wire::kMemSchema, mem_fields(), 4)); }},
  };
  int rejected = 0;
  for (const auto &[what, edit] : bad) {
    Synth s = good_reply();
    edit(s);
    Mock m, m0;
    const bool ok = commit(m, s.bytes(), 7, why);
    check(!ok && m == m0, std::string("rejected reply commits nothing: ") + what);
    rejected += !ok && m == m0;
  }
  // A reply that names another class is rejected too.
  {
    Mock m, m0;
    check(!commit(m, good_reply().bytes(), 8, why) && m == m0, "reply for another class commits nothing");
  }
  // A model gap with the batch-miss flag parses as a batch miss; without it, as a plain gap.
  for (const uint8_t flags : {uint8_t{0}, wire::kReplyBatchMiss}) {
    Synth s;
    s.status = wire::kModelGap;
    s.flags = flags;
    s.detail = "the request does not hold";
    const auto b = s.bytes();
    Reply r;
    check(wire::parse_reply(b.data(), b.size(), 7, 64, r, why) && r.status == wire::kModelGap &&
              r.batch_miss == (flags != 0),
          "a model gap with reply flags " + std::to_string(flags) + ": " + why);
  }
  // A wire version 1 reply (its own 32-byte header) is a version mismatch.
  {
    wire::Writer w;
    w.u32(RJISA_REPLY_MAGIC);
    w.u16(1);
    w.u16(32);
    w.u32(7);
    w.u8(wire::kServed);
    w.u8(0);
    w.u16(0);
    w.u32(1);
    w.u32(0);
    w.u32(0);
    w.u32(0);
    const auto s3 = write_rec(wire::kSgpr, 3, 1, 0, {0x55});
    w.raw(s3.data(), s3.size());
    Mock m, m0;
    const bool ok = commit(m, w.bytes, 7, why);
    check(!ok && m == m0 && why.find("reply wire version 1, expected 4") != std::string::npos,
          "a wire version 1 reply is rejected as a version mismatch and commits nothing: " + why);
    std::printf("rejected replies: v1 reply: %s\n", why.c_str());
  }
  // A wire version 3 library's reply is a version mismatch too (the adapter's start-up probe
  // reads the same field: wire::reply_version).
  {
    Synth s = good_reply();
    s.version = 3;
    const auto b = s.bytes();
    Mock m, m0;
    const bool ok = commit(m, b, 7, why);
    check(!ok && m == m0 && why.find("reply wire version 3, expected 4") != std::string::npos &&
              wire::reply_version(b.data(), b.size()) == 3,
          "a wire version 3 reply is rejected as a version mismatch and commits nothing: " + why);
  }
  std::printf("rejected replies: %d of %zu malformed v4 replies rejected, no committed write\n",
              rejected, bad.size());
}

void test_threads() {
  auto &tc = ffi::thread_counts();
  const uint64_t e0 = tc.entered.load(), x0 = tc.exited.load();
  std::vector<uint8_t> ref;
  exec_call(kVMovClass, kVMovWord, vmov_request(kVMovClass, 0x00ff00ff00ff00ffull), ref);
  for (int round = 0; round < 2; ++round) {
    std::atomic<int> bad{0};
    std::vector<std::thread> ts;
    for (int t = 0; t < 8; ++t) {
      ts.emplace_back([&] {
        if (!ffi::enter_thread(*api)) {
          ++bad;
          return;
        }
        auto req = vmov_request(kVMovClass, 0x00ff00ff00ff00ffull);
        for (int i = 0; i < 300; ++i) {
          ffi::enter_thread(*api); // reuse: entering again is a no-op
          std::vector<uint8_t> out;
          if (!exec_call(kVMovClass, kVMovWord, req, out) || out != ref) {
            ++bad;
          }
        }
      });
    }
    for (auto &t : ts) {
      t.join();
    }
    check(bad == 0, "threaded calls agree with the main thread");
  }
  const uint64_t e = tc.entered.load() - e0, x = tc.exited.load() - x0;
  check(e == 16 && x == 16, "16 worker threads entered and left once each (entered " +
                                std::to_string(e) + ", exited " + std::to_string(x) + ")");
  std::printf("threads: 2 rounds x 8 threads x 300 calls, %llu entered, %llu finalized\n",
              static_cast<unsigned long long>(e), static_cast<unsigned long long>(x));
}

std::string field(const std::string &line, const std::string &key) {
  auto k = "\"" + key + "\":";
  auto p = line.find(k);
  if (p == std::string::npos) {
    return {};
  }
  p += k.size();
  if (line[p] == '"') {
    auto q = line.find('"', p + 1);
    return line.substr(p + 1, q - p - 1);
  }
  auto q = line.find_first_of(",}", p);
  return line.substr(p, q - p);
}

std::vector<uint8_t> unhex(const std::string &h) {
  std::vector<uint8_t> b;
  for (size_t i = 0; i + 1 < h.size(); i += 2) {
    b.push_back(static_cast<uint8_t>(std::stoul(h.substr(i, 2), nullptr, 16)));
  }
  return b;
}

int replay(const std::string &path) {
  std::ifstream in(path);
  std::string line;
  int n = 0, same = 0;
  while (std::getline(in, line)) {
    if (line.empty()) {
      continue;
    }
    ++n;
    uint32_t cls = static_cast<uint32_t>(std::stoul(field(line, "class_id")));
    auto words8 = unhex(field(line, "words"));
    std::vector<uint32_t> words(words8.size() / 4);
    std::memcpy(words.data(), words8.data(), words.size() * 4);
    uint64_t literal = std::stoull(field(line, "literal"), nullptr, 16);
    auto req = unhex(field(line, "request"));
    auto want = unhex(field(line, "reply"));
    ffi::Buf b(*api);
    api->exec_cdna4(cls, words.data(), static_cast<uint32_t>(words.size()), literal, req.data(),
                    req.size(), &b.b);
    bool eq = std::vector<uint8_t>(b.b.data, b.b.data + b.b.size) == want;
    same += eq;
    std::printf("replay %d: class %u %s: reply %s\n", n, cls, field(line, "class").c_str(),
                eq ? "reproduced" : "DIFFERS");
  }
  std::printf("replay: %d of %d records reproduced\n", same, n);
  return n > 0 && same == n ? 0 : 1;
}

} // namespace

int main(int argc, char **argv) {
  std::vector<std::string> args(argv + 1, argv + argc);
  if (!args.empty() && args[0] == "--test-lib") {
    test_lib = true;
    args.erase(args.begin());
  }
  if (args.empty() || (args.size() != 1 && !(args.size() == 3 && args[1] == "--replay"))) {
    std::fprintf(stderr, "usage: %s [--test-lib] LIB [--replay FILE]\n", argv[0]);
    return 2;
  }
  if (const char *s = std::getenv("RJISA_STUB_INJECT"); s && *s) {
    if (!test_lib) {
      // The production library has no hook: the variable must change nothing.
      std::printf("RJISA_STUB_INJECT=%s set: the production library must ignore it\n", s);
    } else {
      // An unparsable value is left to the library, whose start-up must fail on it.
      std::string v(s);
      char *end = nullptr;
      unsigned long c = std::strtoul(v.c_str(), &end, 10);
      if (end != v.c_str() && *end == ':') {
        inject_class = static_cast<uint32_t>(c);
        inject_mode = end + 1;
      }
    }
  }
  if (args.size() == 3) {
    std::string err;
    api = ffi::load(args[0], err);
    if (!api) {
      std::fprintf(stderr, "%s\n", err.c_str());
      return 1;
    }
    return replay(args[2]);
  }
  test_startup(args[0]);
  if (!api) {
    return 1;
  }
  test_level_a();
  test_level_b();
  test_uncovered_classes();
  test_v2_effects();
  test_memory_requests();
  test_v3_events();
  test_allowed();
  test_nanflip();
  test_replies();
  test_threads();
  std::printf("%s: %d checks, %d failed\n", failures ? "FAIL" : "PASS", checks, failures);
  return failures ? 1 : 0;
}
