// SPDX-License-Identifier: MIT
#include "levela_runtime.h"

#include "rjisa_runtime.h"
#include "rjisa_wire.hpp"

#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <vector>

namespace rjisa::levela {
namespace {

// Outcome of one call. kLean and kLeanRjError are substitutions (Lean's result is the call's
// result); every other outcome ran the native entry.
enum Outcome : unsigned {
  kLean,
  kLeanRjError,
  kNotTranslated,
  kBadFrame,
  kNoMirror,
  kMarshal,
  kOutput,
  kOutcomes
};
const char *const kOutcomeNames[kOutcomes] = {"lean",      "lean_rj_error", "not_translated",
                                              "bad_frame", "no_mirror",     "marshal",
                                              "output"};

// The largest extent the shim marshals (VGPRs or elements); larger counts run natively.
constexpr uint64_t kMaxExtent = 4096;

struct Counter {
  std::atomic<uint64_t> n[kOutcomes] = {};
  std::atomic<uint64_t> lean_ns{0};
  std::atomic<uint64_t> total_ns{0};
  std::atomic<const char *> name{nullptr};
};

struct State {
  const ffi::Api *api = nullptr;
  std::string lib;
  std::string report;
  std::unique_ptr<Counter[]> counters;
  std::mutex mu;
  std::map<std::string, std::string> first_detail; // "entry/outcome" -> detail
};

State &state() {
  static State *s = new State;
  return *s;
}

[[noreturn]] void die(const std::string &what) {
  std::fprintf(stderr, "rjisa levela: FATAL: %s\n", what.c_str());
  std::fflush(stderr);
  std::abort();
}

uint64_t now_ns() {
  return static_cast<uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
                                   std::chrono::steady_clock::now().time_since_epoch())
                                   .count());
}

uint64_t low_bytes(uint64_t v, uint32_t size) {
  return size >= 8 ? v : v & ((1ull << (8 * size)) - 1);
}

uint64_t load(const void *p, uint32_t size) {
  uint64_t v = 0;
  std::memcpy(&v, p, size); // little-endian host
  return v;
}

void note(const Entry &e, Outcome o, const std::string &detail) {
  State &s = state();
  std::lock_guard<std::mutex> lock(s.mu);
  s.first_detail.emplace(std::string(e.name) + "/" + kOutcomeNames[o], detail);
}

std::string json_escape(const std::string &x) {
  std::string out;
  for (char c : x) {
    if (c == '"' || c == '\\') {
      out += '\\';
      out += c;
    } else if (static_cast<unsigned char>(c) < 0x20) {
      char b[8];
      std::snprintf(b, sizeof b, "\\u%04x", c);
      out += b;
    } else {
      out += c;
    }
  }
  return out;
}

void write_report() {
  State &s = state();
  if (!s.api) {
    return;
  }
  uint64_t tot[kOutcomes] = {}, lean_ns = 0, total_ns = 0, entries = 0;
  std::string body;
  for (uint32_t i = 0; i < kEntryCount; ++i) {
    Counter &c = s.counters[i];
    uint64_t calls = 0;
    for (unsigned o = 0; o < kOutcomes; ++o) {
      calls += c.n[o].load();
    }
    if (!calls) {
      continue;
    }
    ++entries;
    std::string row = "  {\"entry\": \"" + std::string(c.name.load()) + "\", \"calls\": " +
                      std::to_string(calls);
    for (unsigned o = 0; o < kOutcomes; ++o) {
      tot[o] += c.n[o].load();
      if (c.n[o].load()) {
        row += ", \"" + std::string(kOutcomeNames[o]) + "\": " + std::to_string(c.n[o].load());
        auto it = s.first_detail.find(std::string(c.name.load()) + "/" + kOutcomeNames[o]);
        if (it != s.first_detail.end()) {
          row += ", \"" + std::string(kOutcomeNames[o]) + "_detail\": \"" +
                 json_escape(it->second) + "\"";
        }
      }
    }
    lean_ns += c.lean_ns.load();
    total_ns += c.total_ns.load();
    row += ", \"lean_ns\": " + std::to_string(c.lean_ns.load()) +
           ", \"total_ns\": " + std::to_string(c.total_ns.load()) + "}";
    body += (body.empty() ? "" : ",\n") + row;
  }
  const uint64_t substituted = tot[kLean] + tot[kLeanRjError];
  uint64_t calls = 0;
  for (unsigned o = 0; o < kOutcomes; ++o) {
    calls += tot[o];
  }
  std::string totals = "{\"calls\": " + std::to_string(calls) + ", \"substituted\": " +
                       std::to_string(substituted) + ", \"fallback\": " +
                       std::to_string(calls - substituted);
  for (unsigned o = 0; o < kOutcomes; ++o) {
    totals += ", \"" + std::string(kOutcomeNames[o]) + "\": " + std::to_string(tot[o]);
  }
  totals += ", \"lean_ns\": " + std::to_string(lean_ns) + ", \"total_ns\": " +
            std::to_string(total_ns) + ", \"entries\": " + std::to_string(entries) + "}";
  std::fprintf(stderr, "rjisa levela: %s\n", totals.c_str());
  if (!s.report.empty()) {
    FILE *f = std::fopen(s.report.c_str(), "w");
    if (!f) {
      die("cannot write RJISA_LEVELA_REPORT " + s.report);
    }
    std::fprintf(f, "{\"schema\": \"lean-rj-isa/levela-report/v1\", \"library\": \"%s\",\n"
                    "\"totals\": %s,\n\"entries\": [\n%s\n]}\n",
                 json_escape(s.lib).c_str(), totals.c_str(), body.c_str());
    std::fclose(f);
  }
}

// Loads the library before main(), on the main thread, so that Lean is initialized before any
// worker thread exists; reports at exit.
struct Startup {
  Startup() {
    const char *lib = std::getenv("RJ_LEAN_BACKEND_LIB");
    if (!lib || !*lib) {
      return;
    }
    State &s = state();
    std::string err;
    const ffi::Api *api = ffi::load(lib, err);
    if (!api) {
      die(err);
    }
    uint32_t count = 0, registered = 0;
    uint64_t digest = 0;
    if (api->arith_table(&count, &digest, &registered) != RJISA_FFI_OK || count != kEntryCount ||
        digest != kEntryDigest) {
      char b[160];
      std::snprintf(b, sizeof b,
                    "entry table mismatch: library %u entries digest %016llx, shims %u entries "
                    "digest %016llx",
                    count, static_cast<unsigned long long>(digest), kEntryCount,
                    static_cast<unsigned long long>(kEntryDigest));
      die(b);
    }
    s.counters.reset(new Counter[count]);
    s.lib = lib;
    if (const char *r = std::getenv("RJISA_LEVELA_REPORT"); r && *r) {
      s.report = r;
    }
    s.api = api;
    std::fprintf(stderr, "rjisa levela: %s, %u entries (%u with a mirror)\n", lib, count,
                 registered);
  }
  ~Startup() { write_report(); }
} startup;

// A frame operand: the descriptor operand it came from and the extent sent.
struct Sent {
  unsigned op;
  uint64_t extent;
  bool null;
};

struct Marshal {
  std::vector<uint8_t> frame;
  std::vector<Sent> sent;
  std::string why; // non-empty: the call cannot be marshalled
};

void put_name(wire::Writer &w, const char *name) {
  const size_t n = std::strlen(name);
  w.u8(static_cast<uint8_t>(n));
  w.raw(name, n);
}

Marshal marshal(const Entry &e, const Args &a) {
  Marshal m;
  wire::Writer w;
  uint64_t exec = 0, iflags = 0;
  uint8_t has_exec = 0, has_iflags = 0;
  wire::Writer ops;
  for (unsigned k = 0; k < e.nop; ++k) {
    const Op &o = e.op[k];
    switch (o.kind) {
    case K_EXEC:
      exec = low_bytes(a.val[k], o.size);
      has_exec = 1;
      continue;
    case K_IFLAGS:
      iflags = a.val[k];
      has_iflags = 1;
      continue;
    default:
      break;
    }
    Sent s{k, 0, false};
    put_name(ops, o.name);
    if (o.kind == K_CTRL || o.kind == K_SIN) {
      ops.u8(wire::kTagWord);
      ops.u64(low_bytes(a.val[k], o.size));
      m.sent.push_back(s);
      continue;
    }
    const void *p = a.ptr[k];
    if (!p) {
      ops.u8(wire::kTagNull);
      s.null = true;
      m.sent.push_back(s);
      continue;
    }
    const uint64_t extent = o.bound >= 0 ? a.val[o.bound] : o.e0;
    if (extent > kMaxExtent) {
      m.why = std::string("operand ") + o.name + ": extent " + std::to_string(extent);
      return m;
    }
    s.extent = extent;
    switch (o.kind) {
    case K_VIN:
    case K_VOUT: {
      if (extent == 0) {
        ops.u8(wire::kTagEmpty);
        break;
      }
      const auto *regs = static_cast<const uint32_t *const *>(p);
      ops.u8(wire::kTagVgprs);
      ops.u16(static_cast<uint16_t>(extent));
      ops.u16(static_cast<uint16_t>(e.lanes));
      for (uint64_t r = 0; r < extent; ++r) {
        if (!regs[r]) {
          m.why = std::string("operand ") + o.name + ": VGPR " + std::to_string(r) + " is null";
          return m;
        }
        ops.words(regs[r], e.lanes);
      }
      break;
    }
    case K_SOUT:
      if (o.shape == S_SCALAR) {
        ops.u8(wire::kTagWord);
        ops.u64(load(p, o.size));
      } else {
        ops.u8(wire::kTagElems);
        ops.u32(static_cast<uint32_t>(extent));
        for (uint64_t i = 0; i < extent; ++i) {
          ops.u64(load(static_cast<const uint8_t *>(p) + i * o.size, o.size));
        }
      }
      break;
    case K_STATUS:
      ops.u8(wire::kTagWord);
      ops.u64(load(p, o.size));
      break;
    case K_PIN:
      if (o.shape != S_U32ARR) {
        m.why = std::string("operand ") + o.name + ": unsupported input shape";
        return m;
      }
      ops.u8(wire::kTagElems);
      ops.u32(static_cast<uint32_t>(extent));
      for (uint64_t i = 0; i < extent; ++i) {
        ops.u64(static_cast<const uint32_t *>(p)[i]);
      }
      break;
    default:
      m.why = std::string("operand ") + o.name + ": unexpected kind";
      return m;
    }
    m.sent.push_back(s);
  }
  w.u32(RJISA_ARITH_FRAME_MAGIC);
  w.u16(RJISA_ARITH_WIRE_VERSION);
  w.u16(static_cast<uint16_t>(m.sent.size()));
  w.u32(e.id);
  w.u32(e.lanes);
  w.u64(a.flags);
  w.u64(iflags);
  w.u64(exec);
  w.u8(has_iflags);
  w.u8(has_exec);
  w.u16(0);
  w.raw(ops.bytes.data(), ops.bytes.size());
  m.frame = std::move(w.bytes);
  return m;
}

// Check that every output of a served reply can be stored; an empty string means yes. A reply
// that cannot belong to this frame (operand index, lane count) is fatal.
std::string check_outputs(const Entry &e, const Marshal &m, const wire::ArithReply &r) {
  std::vector<bool> seen(m.sent.size());
  for (const auto &out : r.outputs) {
    if (out.operand >= m.sent.size()) {
      die(std::string(e.name) + ": output for frame operand " + std::to_string(out.operand) +
          " of " + std::to_string(m.sent.size()));
    }
    if (seen[out.operand]) {
      die(std::string(e.name) + ": two outputs for frame operand " + std::to_string(out.operand));
    }
    seen[out.operand] = true;
    const Sent &s = m.sent[out.operand];
    const Op &o = e.op[s.op];
    const std::string where = std::string("output ") + o.name;
    if (s.null) {
      return where + ": the storage pointer is null";
    }
    switch (out.tag) {
    case wire::kOutVgprs:
      if (o.kind != K_VOUT) {
        return where + ": VGPR result for a non-VGPR output";
      }
      if (out.lanes != e.lanes) {
        die(std::string(e.name) + ": " + where + " has " + std::to_string(out.lanes) +
            " lanes, the entry has " + std::to_string(e.lanes));
      }
      if (out.regs > s.extent) {
        return where + ": " + std::to_string(out.regs) + " VGPRs, storage of " +
               std::to_string(s.extent);
      }
      break;
    case wire::kOutWord:
      if (!((o.kind == K_SOUT && o.shape == S_SCALAR) || o.kind == K_STATUS) ||
          out.width > 8 * o.size) {
        return where + ": " + std::to_string(out.width) + "-bit word for storage of " +
               std::to_string(o.size) + " bytes";
      }
      break;
    case wire::kOutElems:
      if (!(o.kind == K_SOUT && o.shape == S_ARRAY && o.size == 4) ||
          out.values.size() > s.extent) {
        return where + ": " + std::to_string(out.values.size()) + " elements";
      }
      break;
    case wire::kOutStatus:
      if (!((o.kind == K_STATUS || o.kind == K_SOUT) && o.size == 4)) {
        return where + ": status word for this storage";
      }
      break;
    default:
      die(std::string(e.name) + ": output tag " + std::to_string(out.tag));
    }
  }
  return {};
}

void store_outputs(const Entry &e, const Args &a, const Marshal &m, const wire::ArithReply &r) {
  for (const auto &out : r.outputs) {
    const Sent &s = m.sent[out.operand];
    const Op &o = e.op[s.op];
    void *p = const_cast<void *>(a.ptr[s.op]);
    switch (out.tag) {
    case wire::kOutVgprs: {
      auto *const *regs = static_cast<uint32_t *const *>(p);
      for (uint32_t g = 0; g < out.regs; ++g) {
        std::memcpy(regs[g], out.values.data() + size_t{g} * out.lanes, size_t{out.lanes} * 4);
      }
      break;
    }
    case wire::kOutWord:
    case wire::kOutStatus:
      std::memcpy(p, &out.word, o.size); // little-endian host
      break;
    case wire::kOutElems:
      std::memcpy(p, out.values.data(), out.values.size() * 4);
      break;
    default:
      break;
    }
  }
}

} // namespace

int call(const Entry &e, const Args &a) {
  State &s = state();
  if (!s.api) {
    return e.real(a);
  }
  const uint64_t t0 = now_ns();
  Counter &c = s.counters[e.id];
  c.name.store(e.name, std::memory_order_relaxed);
  auto finish = [&](Outcome o, int rc) {
    c.n[o].fetch_add(1, std::memory_order_relaxed);
    c.total_ns.fetch_add(now_ns() - t0, std::memory_order_relaxed);
    return rc;
  };
  auto native = [&](Outcome o, const std::string &why) {
    if (c.n[o].load(std::memory_order_relaxed) == 0) {
      note(e, o, why);
    }
    return finish(o, e.real(a));
  };
  if (!ffi::enter_thread(*s.api)) {
    die("rjisa_ffi_thread_enter failed");
  }
  Marshal m = marshal(e, a);
  if (!m.why.empty()) {
    return native(kMarshal, m.why);
  }
  ffi::Buf buf(*s.api);
  const uint64_t l0 = now_ns();
  if (s.api->arith_call(e.id, m.frame.data(), m.frame.size(), &buf.b) != RJISA_FFI_OK) {
    die(std::string(e.name) + ": rjisa_ffi_arith_call failed");
  }
  c.lean_ns.fetch_add(now_ns() - l0, std::memory_order_relaxed);
  wire::ArithReply r;
  std::string why;
  if (!wire::parse_arith_reply(buf.b.data, buf.b.size, r, why)) {
    die(std::string(e.name) + ": malformed Level A reply: " + why);
  }
  switch (r.status) {
  case wire::kArithOk:
    why = check_outputs(e, m, r);
    if (!why.empty()) {
      return native(kOutput, why);
    }
    store_outputs(e, a, m, r);
    return finish(kLean, 0);
  case wire::kArithRjError:
    return finish(kLeanRjError, r.code);
  case wire::kArithNotTranslated:
    return native(kNotTranslated, r.detail);
  case wire::kArithBadFrame:
    return native(kBadFrame, r.detail);
  case wire::kArithNoMirror:
    return native(kNoMirror, r.detail);
  default:
    die(std::string(e.name) + ": Lean rejected the frame: " + r.detail);
  }
}

} // namespace rjisa::levela
