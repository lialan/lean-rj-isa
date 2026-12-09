// SPDX-License-Identifier: MIT
// Level B profiling hooks for gfx950 (cdna4): tools/perf/README.md, "Adapter profiling".
//
// Off unless an environment variable selects it; the adapter (lean_backend_cdna4.cpp) calls these
// hooks and pays one predictable branch per call when profiling is off.
//
//   RJISA_FFI_PROFILE=PATH        per-class timings written to PATH (JSON) at exit: native
//                                 callback calls and time, and for calls Lean served the gather,
//                                 the C ABI call (FFI crossing, request/reply copies and the Lean
//                                 function) and the reply parse/check/apply time
//   RJISA_FFI_NATIVE_ONLY=1       lean mode runs every call through the native callback (the
//                                 dynamic class profile of a native run, with the adapter's
//                                 dispatch in place); nothing is sent to Lean
//   RJISA_FFI_CAPTURE=PATH        append the requests of Lean-covered classes to PATH (binary,
//                                 tools/perf/README.md "Capture format"), at most
//   RJISA_FFI_CAPTURE_MAX=N       N per class (default 32)
#ifndef RJISA_LEAN_PROFILE_CDNA4_H_
#define RJISA_LEAN_PROFILE_CDNA4_H_

#include <chrono>
#include <cstddef>
#include <cstdint>

namespace rjisa::cdna4::prof {

enum Slot : unsigned {
  kNativeCalls,
  kNativeNs,   // native callback time (every native call: not covered, fallback, native-only)
  kLeanCalls,  // calls Lean served (lean mode, applied)
  kGatherNs,   // request gather and encoding
  kCallNs,     // rjisa_ffi_exec_cdna4: copies in, Lean, copy out
  kReplyNs,    // reply parse, write checks and apply
  kTotalNs,    // whole callback of served calls
  kSlots
};

struct Flags {
  bool profile = false;
  bool native_only = false;
  bool capture = false;
};

// The selection, read once (thread-safe static).
const Flags &flags();

inline uint64_t now_ns() {
  return static_cast<uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
                                   std::chrono::steady_clock::now().time_since_epoch())
                                   .count());
}

void add(size_t id, Slot s, uint64_t v);

// Record one request of class `id` (the first RJISA_FFI_CAPTURE_MAX per class).
bool want_capture(size_t id);
void capture(size_t id, const uint32_t *words, uint32_t nwords, uint64_t literal,
             const uint8_t *request, size_t size);

// Write the profile (called once at exit by the adapter's report). `names[id]` is the class name.
void write(const char *const *names, size_t count, const uint8_t *covered);

} // namespace rjisa::cdna4::prof

#endif // RJISA_LEAN_PROFILE_CDNA4_H_
