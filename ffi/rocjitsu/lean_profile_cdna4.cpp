// SPDX-License-Identifier: MIT
// Level B profiling hooks for gfx950 (cdna4): see lean_profile_cdna4.h.
#include "lean_profile_cdna4.h"

#include <sched.h>
#include <unistd.h>

#include <algorithm>
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <mutex>
#include <string>
#include <vector>

namespace rjisa::cdna4::prof {
namespace {

constexpr size_t kMaxClasses = 4096;

struct State {
  Flags f;
  std::string profile_path;
  std::string capture_path;
  uint64_t capture_max = 32;
  std::unique_ptr<std::atomic<uint64_t>[]> slots =
      std::make_unique<std::atomic<uint64_t>[]>(kMaxClasses * kSlots);
  std::unique_ptr<std::atomic<uint64_t>[]> captured =
      std::make_unique<std::atomic<uint64_t>[]>(kMaxClasses);
  std::mutex mu;
  std::FILE *cap = nullptr;
  uint64_t start_ns = now_ns();
};

State &st() {
  static State *s = [] {
    auto *p = new State;
    if (const char *v = std::getenv("RJISA_FFI_PROFILE"); v && *v) {
      p->f.profile = true;
      p->profile_path = v;
    }
    if (const char *v = std::getenv("RJISA_FFI_NATIVE_ONLY"); v && *v && std::strcmp(v, "0")) {
      p->f.native_only = true;
    }
    if (const char *v = std::getenv("RJISA_FFI_CAPTURE"); v && *v) {
      p->capture_path = v;
      p->cap = std::fopen(v, "ab");
      if (!p->cap) {
        std::fprintf(stderr, "rjisa lean backend: FATAL: cannot open RJISA_FFI_CAPTURE %s\n", v);
        std::abort();
      }
      p->f.capture = true;
    }
    if (const char *v = std::getenv("RJISA_FFI_CAPTURE_MAX"); v && *v) {
      p->capture_max = std::strtoull(v, nullptr, 10);
    }
    return p;
  }();
  return *s;
}

void put32(std::vector<uint8_t> &b, uint32_t v) {
  for (int i = 0; i < 4; ++i) {
    b.push_back(static_cast<uint8_t>(v >> (8 * i)));
  }
}

void put64(std::vector<uint8_t> &b, uint64_t v) {
  for (int i = 0; i < 8; ++i) {
    b.push_back(static_cast<uint8_t>(v >> (8 * i)));
  }
}

// Median cost of one now_ns() pair (subtracted from per-call native times by tools/perf).
uint64_t timer_overhead_ns() {
  std::vector<uint64_t> d;
  for (int i = 0; i < 2001; ++i) {
    const uint64_t a = now_ns();
    const uint64_t b = now_ns();
    d.push_back(b - a);
  }
  std::nth_element(d.begin(), d.begin() + d.size() / 2, d.end());
  return d[d.size() / 2];
}

} // namespace

const Flags &flags() { return st().f; }

void add(size_t id, Slot s, uint64_t v) {
  if (id < kMaxClasses) {
    st().slots[id * kSlots + s].fetch_add(v, std::memory_order_relaxed);
  }
}

bool want_capture(size_t id) {
  State &s = st();
  return s.f.capture && id < kMaxClasses &&
         s.captured[id].load(std::memory_order_relaxed) < s.capture_max;
}

// Record: "RJPC", u32 version 1, u32 class, u32 words, u64 literal, u32 request bytes, the
// words (u32 each), the request bytes; little-endian.
void capture(size_t id, const uint32_t *words, uint32_t nwords, uint64_t literal,
             const uint8_t *request, size_t size) {
  State &s = st();
  if (!want_capture(id) || s.captured[id].fetch_add(1) >= s.capture_max) {
    return;
  }
  std::vector<uint8_t> b;
  b.reserve(28 + 4 * nwords + size);
  put32(b, 0x43504a52u);
  put32(b, 1);
  put32(b, static_cast<uint32_t>(id));
  put32(b, nwords);
  put64(b, literal);
  put32(b, static_cast<uint32_t>(size));
  for (uint32_t k = 0; k < nwords; ++k) {
    put32(b, words[k]);
  }
  b.insert(b.end(), request, request + size);
  std::lock_guard<std::mutex> lock(s.mu);
  std::fwrite(b.data(), 1, b.size(), s.cap);
}

void write(const char *const *names, size_t count, const uint8_t *covered) {
  State &s = st();
  if (s.cap) {
    std::fflush(s.cap);
  }
  if (!s.f.profile) {
    return;
  }
  std::FILE *f = std::fopen(s.profile_path.c_str(), "w");
  if (!f) {
    std::fprintf(stderr, "rjisa lean backend: cannot write RJISA_FFI_PROFILE %s\n",
                 s.profile_path.c_str());
    return;
  }
  cpu_set_t set;
  CPU_ZERO(&set);
  const int cpus = sched_getaffinity(0, sizeof set, &set) == 0 ? CPU_COUNT(&set) : -1;
  static const char *const slot_names[kSlots] = {"native_calls", "native_ns", "lean_calls",
                                                  "gather_ns",    "call_ns",   "reply_ns",
                                                  "total_ns"};
  std::fprintf(f,
               "{\"schema\":\"lean-rj-isa/adapter-profile/v1\",\"native_only\":%s,"
               "\"timer_overhead_ns\":%llu,\"affinity_cpus\":%d,\"wall_ns\":%llu,\n"
               "\"per_class\":[",
               s.f.native_only ? "true" : "false",
               static_cast<unsigned long long>(timer_overhead_ns()), cpus,
               static_cast<unsigned long long>(now_ns() - s.start_ns));
  bool first = true;
  for (size_t id = 0; id < count && id < kMaxClasses; ++id) {
    uint64_t v[kSlots];
    bool any = false;
    for (unsigned k = 0; k < kSlots; ++k) {
      v[k] = s.slots[id * kSlots + k].load();
      any = any || v[k];
    }
    if (!any) {
      continue;
    }
    std::fprintf(f, "%s\n {\"class_id\":%zu,\"class\":\"%s\",\"covered\":%s", first ? "" : ",",
                 id, names[id], covered[id] ? "true" : "false");
    for (unsigned k = 0; k < kSlots; ++k) {
      std::fprintf(f, ",\"%s\":%llu", slot_names[k], static_cast<unsigned long long>(v[k]));
    }
    std::fprintf(f, ",\"captured\":%llu}",
                 static_cast<unsigned long long>(std::min(s.captured[id].load(), s.capture_max)));
    first = false;
  }
  std::fprintf(f, "\n]}\n");
  std::fclose(f);
}

} // namespace rjisa::cdna4::prof
