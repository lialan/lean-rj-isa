// SPDX-License-Identifier: MIT
// Level B: the gfx950 (cdna4) execution backend that runs Lean (docs/ffi.md, "Level B").
//
// Compiled into rocjitsu_isa_cdna4_exec when rocjitsu is configured with
// -DRJ_LEAN_BACKEND_DIR=<lean-rj-isa>/ffi (ffi/patches/0001-lean-execution-backend.patch).
#ifndef RJISA_LEAN_BACKEND_CDNA4_H_
#define RJISA_LEAN_BACKEND_CDNA4_H_

#include "rocjitsu/isa/execution_backend.h"

#include <string_view>

namespace rjisa::cdna4 {

/// The backend a cdna4 decoder uses. `RJ_EXECUTION_BACKEND` (native, lean or shadow) overrides
/// @p configured (the compute unit's `execution_backend` key; empty: native). `native` returns
/// rocjitsu's own backend. `lean` and `shadow` load `RJ_LEAN_BACKEND_LIB` on first use (once per
/// process), check its ABI and class table, and return the adapter backend. Any other value, or a
/// library that cannot be loaded or does not match, is fatal.
const ::rocjitsu::IsaExecutionBackend *select_execution_backend(std::string_view configured);

} // namespace rjisa::cdna4

#endif // RJISA_LEAN_BACKEND_CDNA4_H_
