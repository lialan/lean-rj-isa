// SPDX-License-Identifier: MIT
// Loading libRjIsaFfi.so into a host process (docs/ffi.md, "Loading and threads").
//
// load() dlopens the library once per process (RTLD_NOW | RTLD_LOCAL, never closed), resolves
// every rjisa_ffi_* symbol, checks the glue ABI, initializes the Lean runtime and modules on the
// calling thread, then checks the Lean ABI. Call it before any worker thread can enter Lean.
// enter_thread() is the per-thread guard: the first call on a thread runs
// rjisa_ffi_thread_enter and a thread_local destructor runs rjisa_ffi_thread_exit at thread exit.
//
// RJ_LEAN_SHARED_LIB names libleanshared.so (`lean --print-libdir`); when set it is loaded first,
// so libRjIsaFfi.so's DT_NEEDED entry resolves without LD_LIBRARY_PATH.
#ifndef RJISA_RUNTIME_H_
#define RJISA_RUNTIME_H_

#include "rjisa_ffi.h"

#include <atomic>
#include <cstdint>
#include <string>

namespace rjisa::ffi {

struct Api {
  uint32_t (*abi_version)();
  int (*init)();
  int (*thread_enter)();
  void (*thread_exit)();
  uint32_t (*lean_abi_version)();
  int (*arith_table)(uint32_t *, uint64_t *, uint32_t *);
  int (*arith_call)(uint32_t, const uint8_t *, size_t, rjisa_ffi_buf *);
  int (*cdna4_table)(uint32_t *, uint64_t *);
  int (*cdna4_coverage)(rjisa_ffi_buf *);
  int (*exec_cdna4)(uint32_t, const uint32_t *, uint32_t, uint64_t, const uint8_t *, size_t,
                    rjisa_ffi_buf *);
  void (*buf_free)(rjisa_ffi_buf *);
  std::string path;
};

// Load and initialize the library at `path`. Returns null and sets `error` on any failure,
// including an ABI version other than `expected_abi` (a test seam; production passes the
// default). A failed version check leaves the library uninitialized.
const Api *load(const std::string &path, std::string &error,
                uint32_t expected_abi = RJISA_FFI_ABI_VERSION);

// The cdna5 (gfx1250) functions of a loaded library (wire version 5).
struct Api5 {
  const Api *base = nullptr;
  int (*cdna5_table)(uint32_t *, uint64_t *) = nullptr;
  int (*cdna5_coverage)(rjisa_ffi_buf *) = nullptr;
  int (*exec_cdna5)(uint32_t, const uint32_t *, uint32_t, uint64_t, const uint8_t *, size_t,
                    rjisa_ffi_buf *) = nullptr;
};

// Load the library at `path` (as `load`) and resolve its cdna5 functions. Returns null and sets
// `error` when the load fails or the library lacks them.
const Api5 *load_cdna5(const std::string &path, std::string &error);

// Enter the calling thread into the Lean runtime (once per thread). False on failure.
bool enter_thread(const Api &api);

// Threads that entered and left through enter_thread (contract tests).
struct ThreadCounts {
  std::atomic<uint64_t> entered{0};
  std::atomic<uint64_t> exited{0};
};
ThreadCounts &thread_counts();

// RAII owner of a reply buffer.
struct Buf {
  const Api *api = nullptr;
  rjisa_ffi_buf b{nullptr, 0};
  explicit Buf(const Api &a) : api(&a) {}
  ~Buf() { api->buf_free(&b); }
  Buf(const Buf &) = delete;
  Buf &operator=(const Buf &) = delete;
};

} // namespace rjisa::ffi

#endif // RJISA_RUNTIME_H_
