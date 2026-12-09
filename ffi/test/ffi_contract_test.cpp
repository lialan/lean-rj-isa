// SPDX-License-Identifier: MIT
// FFI contract tests (docs/ffi.md, "Contract tests"), standalone: no rocjitsu.
//
//   ffi_contract_test LIB              run every test against libRjIsaFfi.so at LIB
//   ffi_contract_test LIB --replay F   re-run the shadow mismatch records of F (JSON lines) and
//                                      require Lean to reproduce each logged reply byte for byte
//
// The stub test hook RJISA_STUB_INJECT=<class>:<mode> is read by the library at start-up; the
// expectations below follow it (scripts/ci_ffi.sh runs this binary with and without it).
#include "rjisa_arith_table.h"
#include "rjisa_runtime.h"
#include "rjisa_wire.hpp"

#define RJISA_CDNA4_CLASS(...)
#include "../rocjitsu/cdna4_adapter_table.inc"
#undef RJISA_CDNA4_CLASS

#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <string>
#include <thread>
#include <vector>

using namespace rjisa;
using wire::Reply;

namespace {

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
std::string inject_mode;
uint32_t inject_class = UINT32_MAX;

// The classes Lean covers (RjIsaFfi.Cdna4.handlers, the pilot forms of docs/pilot.md).
constexpr uint32_t kPilotClasses[] = {127, 265, 551, 805};

bool pilot_class(uint32_t c) {
  for (uint32_t p : kPilotClasses) {
    if (p == c) {
      return true;
    }
  }
  return false;
}

// v_mov_b32 v1, v0 (VOP1, class 265) and s_mov_b32 s0, s1 (SOP1, class 0, not covered).
constexpr uint32_t kVMovClass = 265;
constexpr uint32_t kSMovClass = 0;
// Set at startup from the library's coverage: the uncovered-class probe runs only while
// s_mov_b32 is not covered (Phase 2 families add classes).
static bool g_smov_covered = false;
constexpr uint32_t kVMovWord = 0x7E020300u;
constexpr uint32_t kSMovWord = 0xBE800001u;

// The request of v_mov_b32 v1, v0 in a wave of 16 SGPRs and 8 VGPRs (the Mock below), with
// v0[l] = 0x1000 + l and v1[l] = 0xdead0000 + l. `with_src = false` leaves v0 out of the request.
std::vector<uint8_t> vmov_request(uint32_t class_id, uint64_t exec,
                                  uint16_t version = RJISA_EXEC_WIRE_VERSION,
                                  uint64_t arithmetic_flags = 7ull << 16, bool with_src = true) {
  wire::RequestHeader h;
  h.class_id = class_id;
  h.nwords = 1;
  h.exec = exec;
  h.vgpr_write_mask = ~0ull;
  h.arithmetic_flags = arithmetic_flags;
  h.num_sgprs = 16;
  h.num_vgprs = 8;
  wire::OperandRecord dst, src;
  dst.dir = 1;
  dst.kind = wire::kVgpr;
  dst.width = 1;
  dst.size_bits = 32;
  dst.index = 1;
  dst.encoding_value = 257;
  dst.physical = 1;
  dst.flags = wire::kOperandWritable | wire::kOperandResolved;
  src.dir = 0;
  src.kind = wire::kVgpr;
  src.width = 1;
  src.size_bits = 32;
  src.index = 0;
  src.encoding_value = 256;
  src.physical = 0;
  src.flags = wire::kOperandReads | (with_src ? wire::kOperandResolved : 0u);
  for (uint32_t l = 0; l < 64; ++l) {
    dst.values.push_back(0xdead0000u + l);
    if (with_src) {
      src.values.push_back(0x1000u + l);
    }
  }
  return wire::encode_request(h, {src, dst}, version);
}

bool exec_call(uint32_t cls, uint32_t word, const std::vector<uint8_t> &req, std::vector<uint8_t> &out) {
  ffi::Buf b(*api);
  if (api->exec_cdna4(cls, &word, 1, 0, req.data(), req.size(), &b.b) != RJISA_FFI_OK) {
    return false;
  }
  out.assign(b.b.data, b.b.data + b.b.size);
  return true;
}

// A mock wave: VGPRs [reg][lane], SGPRs. The adapter pipeline: parse -> check -> apply.
struct Mock {
  std::vector<std::vector<uint32_t>> v = std::vector<std::vector<uint32_t>>(8, std::vector<uint32_t>(64, 7));
  std::vector<uint32_t> s = std::vector<uint32_t>(16, 9);
  bool operator==(const Mock &o) const { return v == o.v && s == o.s; }
};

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
  for (const auto &w : r.writes) {
    for (uint32_t k = 0; k < w.width; ++k) {
      if (wire::is_vector(w.kind)) {
        for (uint32_t l = 0; l < 64; ++l) {
          if (w.lane_mask >> l & 1) {
            m.v[w.index + k][l] = w.values[k * 64 + l];
          }
        }
      } else if (w.kind == wire::kSgpr) {
        m.s[w.index + k] = w.values[k];
      }
    }
  }
  return true;
}

// A served reply with an SGPR write followed by a VGPR write, built with the reply layout of
// docs/ffi.md; `corrupt` damages it after the first write.
std::vector<uint8_t> synth_reply(uint32_t cls, int corrupt) {
  wire::Writer w;
  w.u32(corrupt == 1 ? 0x12345678u : RJISA_REPLY_MAGIC);
  w.u16(corrupt == 2 ? RJISA_EXEC_WIRE_VERSION + 1 : RJISA_EXEC_WIRE_VERSION);
  w.u16(wire::kReplyHeaderBytes);
  w.u32(cls);
  w.u8(corrupt == 3 ? wire::kNotCovered : wire::kServed);
  w.u8(0);
  w.u16(0);
  w.u32(2);
  w.u32(0);
  w.u32(0);
  w.u32(0);
  // write 1: s3 = 0x55
  w.u8(wire::kSgpr);
  w.u8(0);
  w.u16(corrupt == 4 ? 15 : 3);
  w.u16(corrupt == 4 ? 2 : 1);
  w.u16(0);
  w.u64(0);
  w.u32(1);
  w.u32(0);
  w.u32(0x55);
  // write 2: v2 lanes 0..3 = 0xabc
  w.u8(corrupt == 5 ? 0 : wire::kVgpr);
  w.u8(0);
  w.u16(corrupt == 6 ? 8 : 2);
  w.u16(1);
  w.u16(0);
  w.u64(0xf);
  w.u32(corrupt == 7 ? 63 : 64);
  w.u32(0);
  for (int l = 0; l < (corrupt == 7 ? 63 : 64); ++l) {
    w.u32(0xabc);
  }
  if (corrupt == 8) {
    w.u8(0);
  }
  if (corrupt == 9) {
    w.bytes.pop_back();
  }
  return w.bytes;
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
  uint32_t count = 0, registered = 0;
  uint64_t digest = 0;
  check(api->arith_table(&count, &digest, &registered) == 0, "arith_table");
  check(count == RJISA_ARITH_ENTRY_COUNT, "arith entry count " + std::to_string(count));
  check(digest == RJISA_ARITH_TABLE_DIGEST, "arith table digest");
  check(digest == wire::fnv1a64(rjisa_arith_entry_names, RJISA_ARITH_ENTRY_COUNT),
        "arith digest recomputed from the C table");
  check(registered > 4000, "registered mirrors " + std::to_string(registered));
  std::printf("startup: %u arith entries (%u with a mirror), digest %016llx\n", count, registered,
              static_cast<unsigned long long>(digest));
  check(api->cdna4_table(&count, &digest) == 0, "cdna4_table");
  check(count == RJISA_CDNA4_CLASS_COUNT, "cdna4 class count");
  check(digest == RJISA_CDNA4_TABLE_DIGEST, "cdna4 table digest");
  ffi::Buf cov(*api);
  check(api->cdna4_coverage(&cov.b) == 0 && cov.b.size == RJISA_CDNA4_CLASS_COUNT, "coverage size");
  uint32_t covered = 0;
  for (size_t i = 0; i < cov.b.size; ++i) {
    covered += cov.b.data[i] != 0;
    if (pilot_class(uint32_t(i)) || i == inject_class)
      check(cov.b.data[i] != 0,
            "the pilot classes and the injected class are covered (class " + std::to_string(i) + ")");
  }
  g_smov_covered = cov.b.data[kSMovClass] != 0;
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
  w.u64(7ull << 16); // compatibility, CPU level 0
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
        "Level A frame of wire version 2 is rejected");
}

void test_level_b() {
  std::vector<uint8_t> rep;
  std::string why;
  Reply r;
  constexpr uint64_t kExec = 0x00000000ffffffffull; // lanes 0..31
  auto req = vmov_request(kVMovClass, kExec);
  check(exec_call(kVMovClass, kVMovWord, req, rep), "exec_cdna4 v_mov_b32");
  const bool parsed = wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why);
  if (inject_class == kVMovClass && inject_mode == "malformed") {
    check(!parsed, "the injected malformed reply is rejected by the parser");
    std::printf("level B: injected malformed reply rejected: %s\n", why.c_str());
    Mock m, m0;
    check(!commit(m, rep, kVMovClass, why) && m == m0, "a malformed Lean reply commits nothing");
  } else if (inject_class != kVMovClass ||
             (inject_mode == "copy" || inject_mode == "value" || inject_mode == "mask")) {
    // Without an injection for the class, the pilot handler serves v_mov_b32 as `copy` does.
    const std::string mode = inject_class == kVMovClass ? inject_mode : "copy";
    check(parsed && r.status == wire::kServed && r.writes.size() == 1,
          "served reply (" + mode + "): " + why + r.detail);
    if (parsed && r.writes.size() == 1) {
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
      check(ok, "injected reply carries the " + mode + " write");
      Mock m;
      check(commit(m, rep, kVMovClass, why) && m.v[1][0] == (mode == "mask" ? 7u : w.values[0]) &&
                m.v[1][63] == (mode == "mask" ? w.values[63] : 7u),
            "the injected reply commits only its lanes: " + why);
    }
    // A body that reads a location the request does not hold is a model gap, not a guess.
    check(exec_call(kVMovClass, kVMovWord, vmov_request(kVMovClass, kExec, RJISA_EXEC_WIRE_VERSION,
                                                        7ull << 16, false),
                    rep) &&
              wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
              r.status == wire::kModelGap && r.detail.find("does not hold") != std::string::npos,
          "a slice miss is a model gap: " + r.detail);
    std::printf("level B: slice miss: %s\n", r.detail.c_str());
    // So is a wave configuration WaveConfig cannot express (reserved semantics 5).
    check(exec_call(kVMovClass, kVMovWord, vmov_request(kVMovClass, kExec, RJISA_EXEC_WIRE_VERSION,
                                                        5ull << 16),
                    rep) &&
              wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
              r.status == wire::kModelGap && r.detail.find("wave configuration") != std::string::npos,
          "an unmodelled wave configuration is a model gap: " + r.detail);
    std::printf("level B: configuration gap: %s\n", r.detail.c_str());
  } else if (inject_class == kVMovClass && inject_mode == "gap") {
    check(parsed && r.status == wire::kModelGap, "injected model gap");
  } else {
    check(parsed && r.status == wire::kModelGap, "the wmask injection is a model gap for class 265");
  }
  // A class without a handler answers not covered.
  if (inject_class != kSMovClass && !g_smov_covered) {
    check(exec_call(kSMovClass, kSMovWord, vmov_request(kSMovClass, kExec), rep) &&
              wire::parse_reply(rep.data(), rep.size(), kSMovClass, 64, r, why) &&
              r.status == wire::kNotCovered,
          "an uncovered class answers not covered: " + why + r.detail);
  }
  // The C++ class id is checked against the Lean decode of the words.
  check(exec_call(kVMovClass, kSMovWord, req, rep), "exec_cdna4 with s_mov_b32 words");
  check(wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected && r.detail.find("class mismatch") != std::string::npos,
        "class id / decode mismatch is a rejected request: " + r.detail);
  std::printf("level B: decode cross-check: %s\n", r.detail.c_str());
  // A request of another wire version is rejected.
  auto v2 = vmov_request(kVMovClass, ~0ull, RJISA_EXEC_WIRE_VERSION + 1);
  check(exec_call(kVMovClass, kVMovWord, v2, rep), "exec_cdna4 v2");
  check(wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected && r.detail.find("wire version") != std::string::npos,
        "request of wire version 2 is rejected: " + r.detail);
  // A truncated request is rejected.
  auto cut = vmov_request(kVMovClass, ~0ull);
  cut.resize(cut.size() - 5);
  check(exec_call(kVMovClass, kVMovWord, cut, rep) &&
            wire::parse_reply(rep.data(), rep.size(), kVMovClass, 64, r, why) &&
            r.status == wire::kRejected,
        "truncated request is rejected");
}

void test_rejected_reply_commits_nothing() {
  std::string why;
  Mock good;
  check(commit(good, synth_reply(7, 0), 7, why), "well-formed synthetic reply commits: " + why);
  check(good.s[3] == 0x55 && good.v[2][0] == 0xabc && good.v[2][4] == 7, "synthetic reply effects");
  const char *names[] = {"",  "bad magic", "wire version 2", "not served with writes",
                         "SGPR write past the wave", "write kind 0", "VGPR write past the wave",
                         "short value count", "trailing byte", "truncated"};
  for (int c = 1; c <= 9; ++c) {
    Mock m, m0;
    bool ok = commit(m, synth_reply(7, c), 7, why);
    check(!ok && m == m0, std::string("rejected reply commits nothing: ") + names[c]);
  }
  // A reply that names another class is rejected too.
  Mock m, m0;
  check(!commit(m, synth_reply(7, 0), 8, why) && m == m0, "reply for another class commits nothing");
  std::printf("rejected replies: 10 malformed replies, no committed write\n");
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
  if (argc < 2) {
    std::fprintf(stderr, "usage: %s LIB [--replay FILE]\n", argv[0]);
    return 2;
  }
  if (const char *s = std::getenv("RJISA_STUB_INJECT"); s && *s) {
    // An unparsable value is left to the library, whose start-up must fail on it.
    std::string v(s);
    char *end = nullptr;
    unsigned long c = std::strtoul(v.c_str(), &end, 10);
    if (end != v.c_str() && *end == ':') {
      inject_class = static_cast<uint32_t>(c);
      inject_mode = end + 1;
    }
  }
  if (argc == 4 && std::string(argv[2]) == "--replay") {
    std::string err;
    api = ffi::load(argv[1], err);
    if (!api) {
      std::fprintf(stderr, "%s\n", err.c_str());
      return 1;
    }
    return replay(argv[3]);
  }
  test_startup(argv[1]);
  if (!api) {
    return 1;
  }
  test_level_a();
  test_level_b();
  test_rejected_reply_commits_nothing();
  test_threads();
  std::printf("%s: %d checks, %d failed\n", failures ? "FAIL" : "PASS", checks, failures);
  return failures ? 1 : 0;
}
