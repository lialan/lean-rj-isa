// SPDX-License-Identifier: MIT
// Level A runtime: the generated `__wrap_rj_arith_*` shims (tools/ffi/gen_level_a.py) call
// rjisa::levela::call(), which runs the entry's lean-rj-arith mirror through libRjIsaFfi.so and
// stores its outputs, or calls the native entry (`__real_`) when Lean does not cover the call.
// docs/ffi.md, "Level A".
//
// Environment (read once, at program start-up, on the main thread):
//   RJ_LEAN_BACKEND_LIB   libRjIsaFfi.so; unset: every call goes to the native entry
//   RJ_LEAN_SHARED_LIB    libleanshared.so (optional, see rjisa_runtime.h)
//   RJISA_LEVELA_REPORT   write the per-entry counters as JSON here at exit
#ifndef RJISA_LEVELA_RUNTIME_H_
#define RJISA_LEVELA_RUNTIME_H_

#include <cstdint>

namespace rjisa::levela {

// gen_wrappers.describe() operand kinds and shapes.
enum Kind : uint8_t { K_EXEC, K_IFLAGS, K_CTRL, K_SIN, K_VIN, K_VOUT, K_SOUT, K_STATUS, K_PIN };
enum Shape : uint8_t { S_RAW, S_SCALAR, S_ARRAY, S_U32ARR, S_NODES, S_RAYS, S_BVHCTL, S_GRAD, S_LODCTL };

constexpr unsigned kMaxOps = 16;

// The arguments of one call: value operands in `val`, pointer operands in `ptr`, by operand index.
struct Args {
  uint64_t flags;
  uint64_t val[kMaxOps];
  const void *ptr[kMaxOps];
};

struct Op {
  const char *name;
  Kind kind;
  Shape shape;
  uint32_t size;  // bytes of a value or element (0: VGPR operands)
  int32_t bound;  // operand index of the count argument, -1: extent e0
  uint32_t e0;    // extent (VGPRs or elements) when bound < 0
};

struct Entry {
  const char *name;
  uint32_t id;  // index in the descriptor table (RjIsaFfi.Gen.ArithEntries)
  int (*real)(const Args &);
  uint32_t lanes;  // wave size, 0 for scalar entries
  uint32_t nop;
  Op op[kMaxOps];
};

// Defined by the generated shims: the descriptor table they were generated from.
extern const uint32_t kEntryCount;
extern const uint64_t kEntryDigest;

int call(const Entry &e, const Args &a);

} // namespace rjisa::levela

#endif // RJISA_LEVELA_RUNTIME_H_
