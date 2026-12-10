// SPDX-License-Identifier: MIT
#include "rjisa_runtime.h"

#include <cstdlib>
#include <dlfcn.h>
#include <map>
#include <memory>
#include <mutex>

namespace rjisa::ffi {
namespace {

struct Loaded {
  Api api{};
  bool initialized = false;
  void *handle = nullptr;
  Api5 api5{};
  bool has5 = false;
};

std::mutex &mu() {
  static std::mutex m;
  return m;
}

std::map<std::string, std::unique_ptr<Loaded>> &libs() {
  static auto *m = new std::map<std::string, std::unique_ptr<Loaded>>;
  return *m;
}

template <typename F> bool sym(void *h, const char *name, F &out, std::string &error) {
  void *p = dlsym(h, name);
  if (!p) {
    error = std::string("libRjIsaFfi: missing symbol ") + name;
    return false;
  }
  out = reinterpret_cast<F>(p);
  return true;
}

bool open_library(const std::string &path, Loaded &l, std::string &error) {
  if (const char *lean = std::getenv("RJ_LEAN_SHARED_LIB"); lean && *lean) {
    if (!dlopen(lean, RTLD_NOW | RTLD_LOCAL)) {
      error = std::string("cannot load RJ_LEAN_SHARED_LIB: ") + dlerror();
      return false;
    }
  }
  void *h = dlopen(path.c_str(), RTLD_NOW | RTLD_LOCAL);
  if (!h) {
    error = std::string("cannot load ") + path + ": " + dlerror();
    return false;
  }
  l.handle = h;
  Api &a = l.api;
  a.path = path;
  return sym(h, "rjisa_ffi_abi_version", a.abi_version, error) &&
         sym(h, "rjisa_ffi_init", a.init, error) &&
         sym(h, "rjisa_ffi_thread_enter", a.thread_enter, error) &&
         sym(h, "rjisa_ffi_thread_exit", a.thread_exit, error) &&
         sym(h, "rjisa_ffi_lean_abi_version", a.lean_abi_version, error) &&
         sym(h, "rjisa_ffi_arith_table", a.arith_table, error) &&
         sym(h, "rjisa_ffi_arith_call", a.arith_call, error) &&
         sym(h, "rjisa_ffi_cdna4_table", a.cdna4_table, error) &&
         sym(h, "rjisa_ffi_cdna4_coverage", a.cdna4_coverage, error) &&
         sym(h, "rjisa_ffi_exec_cdna4", a.exec_cdna4, error) &&
         sym(h, "rjisa_ffi_buf_free", a.buf_free, error);
}

struct ThreadGuard {
  const Api *api = nullptr;
  ~ThreadGuard() {
    if (api) {
      api->thread_exit();
      thread_counts().exited.fetch_add(1, std::memory_order_relaxed);
    }
  }
};

} // namespace

ThreadCounts &thread_counts() {
  static ThreadCounts c;
  return c;
}

const Api *load(const std::string &path, std::string &error, uint32_t expected_abi) {
  std::lock_guard<std::mutex> lock(mu());
  auto &slot = libs()[path];
  if (!slot) {
    auto l = std::make_unique<Loaded>();
    if (!open_library(path, *l, error)) {
      libs().erase(path);
      return nullptr;
    }
    slot = std::move(l);
  }
  Loaded &l = *slot;
  const uint32_t glue = l.api.abi_version();
  if (glue != expected_abi) {
    error = "libRjIsaFfi ABI mismatch: the library is version " + std::to_string(glue) +
            ", this host expects " + std::to_string(expected_abi);
    return nullptr;
  }
  if (!l.initialized) {
    if (int rc = l.api.init(); rc != RJISA_FFI_OK) {
      error = "libRjIsaFfi initialization failed (" + std::to_string(rc) + ")";
      return nullptr;
    }
    l.initialized = true;
  }
  const uint32_t lean = l.api.lean_abi_version();
  if (lean != expected_abi) {
    error = "RjIsaFfi Lean ABI mismatch: the Lean library is version " + std::to_string(lean) +
            ", this host expects " + std::to_string(expected_abi);
    return nullptr;
  }
  return &l.api;
}

const Api5 *load_cdna5(const std::string &path, std::string &error) {
  const Api *base = load(path, error);
  if (!base) {
    return nullptr;
  }
  std::lock_guard<std::mutex> lock(mu());
  Loaded &l = *libs()[path];
  if (!l.has5) {
    Api5 &a = l.api5;
    if (!sym(l.handle, "rjisa_ffi_cdna5_table", a.cdna5_table, error) ||
        !sym(l.handle, "rjisa_ffi_cdna5_coverage", a.cdna5_coverage, error) ||
        !sym(l.handle, "rjisa_ffi_exec_cdna5", a.exec_cdna5, error)) {
      error += " (a library without the cdna5 backend)";
      return nullptr;
    }
    a.base = base;
    l.has5 = true;
  }
  return &l.api5;
}

bool enter_thread(const Api &api) {
  thread_local ThreadGuard guard;
  if (guard.api) {
    return true;
  }
  if (api.thread_enter() != RJISA_FFI_OK) {
    return false;
  }
  guard.api = &api;
  thread_counts().entered.fetch_add(1, std::memory_order_relaxed);
  return true;
}

} // namespace rjisa::ffi
