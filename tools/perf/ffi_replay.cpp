// SPDX-License-Identifier: MIT
// C ABI replay of captured Level B requests (tools/perf/README.md).
//
//   ffi_replay LIB CAPTURE OUT.json REPS MAX_RECORDS
//
// Loads libRjIsaFfi.so through ffi/runtime, then calls rjisa_ffi_exec_cdna4 REPS times on each of
// the first MAX_RECORDS captured requests of every class and writes, per class, the median over
// records of the median call time (the request and reply copies, the Lean function and the reply
// buffer release; the adapter's gather and apply are not part of it) and an empty-request call
// (a class answered "rejected" before any Lean decoding) as the bare crossing cost.
#include "rjisa_runtime.h"

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <map>
#include <string>
#include <vector>

namespace {

struct Rec {
  uint32_t cls;
  std::vector<uint32_t> words;
  uint64_t literal;
  std::vector<uint8_t> req;
};

uint32_t rd32(const std::vector<uint8_t> &b, size_t i) {
  return uint32_t{b[i]} | uint32_t{b[i + 1]} << 8 | uint32_t{b[i + 2]} << 16 |
         uint32_t{b[i + 3]} << 24;
}

uint64_t now_ns() {
  return static_cast<uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
                                   std::chrono::steady_clock::now().time_since_epoch())
                                   .count());
}

} // namespace

int main(int argc, char **argv) {
  if (argc != 6) {
    std::fprintf(stderr, "usage: ffi_replay LIB CAPTURE OUT.json REPS MAX_RECORDS\n");
    return 2;
  }
  std::string err;
  const rjisa::ffi::Api *api = rjisa::ffi::load(argv[1], err);
  if (!api) {
    std::fprintf(stderr, "ffi_replay: %s\n", err.c_str());
    return 1;
  }
  std::ifstream in(argv[2], std::ios::binary);
  const std::vector<uint8_t> b((std::istreambuf_iterator<char>(in)), {});
  const int reps = std::atoi(argv[4]);
  const size_t max_records = std::strtoul(argv[5], nullptr, 10);
  std::map<uint32_t, std::vector<Rec>> by;
  for (size_t i = 0; i + 28 <= b.size();) {
    if (rd32(b, i) != 0x43504a52u || rd32(b, i + 4) != 1) {
      std::fprintf(stderr, "ffi_replay: bad record at %zu\n", i);
      return 1;
    }
    Rec r;
    r.cls = rd32(b, i + 8);
    const uint32_t nw = rd32(b, i + 12);
    r.literal = uint64_t{rd32(b, i + 16)} | uint64_t{rd32(b, i + 20)} << 32;
    const uint32_t sz = rd32(b, i + 24);
    size_t p = i + 28;
    for (uint32_t k = 0; k < nw; ++k, p += 4) {
      r.words.push_back(rd32(b, p));
    }
    r.req.assign(b.begin() + static_cast<long>(p), b.begin() + static_cast<long>(p + sz));
    i = p + sz;
    auto &v = by[r.cls];
    if (v.size() < max_records) {
      v.push_back(std::move(r));
    }
  }
  auto call = [&](const Rec &r) {
    rjisa_ffi_buf out{nullptr, 0};
    if (api->exec_cdna4(r.cls, r.words.data(), static_cast<uint32_t>(r.words.size()), r.literal,
                        r.req.data(), r.req.size(), &out) != RJISA_FFI_OK) {
      std::fprintf(stderr, "ffi_replay: exec failed for class %u\n", r.cls);
      std::exit(1);
    }
    const size_t n = out.size;
    api->buf_free(&out);
    return n;
  };
  // Warm up.
  size_t sink = 0;
  for (auto &[c, v] : by) {
    for (auto &r : v) {
      sink += call(r);
    }
  }
  // The bare crossing: a one-byte request is rejected by the request parser at its first field.
  Rec bare{by.empty() ? 0u : by.begin()->first, {0}, 0, {0}};
  std::vector<uint64_t> bare_ns;
  for (int k = 0; k < 2001; ++k) {
    const uint64_t t0 = now_ns();
    sink += call(bare);
    bare_ns.push_back(now_ns() - t0);
  }
  std::nth_element(bare_ns.begin(), bare_ns.begin() + 1000, bare_ns.end());
  std::FILE *f = std::fopen(argv[3], "w");
  std::fprintf(f, "{\"schema\":\"lean-rj-isa/bench-ffi/v1\",\"reps\":%d,\"bare_call_ns\":%llu,"
                  "\"per_class\":[",
               reps, static_cast<unsigned long long>(bare_ns[1000]));
  bool first = true;
  for (auto &[c, v] : by) {
    std::vector<uint64_t> per;
    for (auto &r : v) {
      std::vector<uint64_t> ts;
      for (int k = 0; k < std::max(reps, 1); ++k) {
        const uint64_t t0 = now_ns();
        sink += call(r);
        ts.push_back(now_ns() - t0);
      }
      std::nth_element(ts.begin(), ts.begin() + ts.size() / 2, ts.end());
      per.push_back(ts[ts.size() / 2]);
    }
    std::sort(per.begin(), per.end());
    std::fprintf(f, "%s\n {\"class_id\":%u,\"records\":%zu,\"call_ns\":%llu,\"call_ns_min\":%llu,"
                    "\"call_ns_max\":%llu,\"request_bytes\":%zu}",
                 first ? "" : ",", c, v.size(), static_cast<unsigned long long>(per[per.size() / 2]),
                 static_cast<unsigned long long>(per.front()),
                 static_cast<unsigned long long>(per.back()), v[0].req.size());
    first = false;
  }
  std::fprintf(f, "\n],\"sink\":%zu}\n", sink);
  std::fclose(f);
  return 0;
}
