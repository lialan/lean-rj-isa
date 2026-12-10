// SPDX-License-Identifier: MIT
// Level B: the gfx1250/gfx1251 (cdna5) execution backend that runs Lean (docs/ffi.md, "Wire
// version 5").
//
// Compiled into rocjitsu_isa_cdna5_exec when rocjitsu is configured with
// -DRJ_LEAN_BACKEND_DIR=<lean-rj-isa>/ffi (ffi/patches/0002-lean-execution-backend-cdna5.patch).
#ifndef RJISA_LEAN_BACKEND_CDNA5_H_
#define RJISA_LEAN_BACKEND_CDNA5_H_

#include "rocjitsu/isa/execution_backend.h"

#include <string_view>

namespace rjisa::cdna5 {

/// The backend a cdna5 decoder uses, as rjisa::cdna4::select_execution_backend:
/// `RJ_EXECUTION_BACKEND_CDNA5`, else `RJ_EXECUTION_BACKEND` (native, lean or shadow), overrides
/// @p configured (the compute unit's `execution_backend` key; empty: native); the first variable
/// leaves the cdna4 decoders of the process alone. `native` returns rocjitsu's own cdna5
/// backend. `lean` and `shadow` load `RJ_LEAN_BACKEND_LIB` on first use (once per process), check
/// its ABI, cdna5 functions, wire version and class table, and return the adapter backend. Any
/// other value, or a library that cannot be loaded or does not match, is fatal.
const ::rocjitsu::IsaExecutionBackend *select_execution_backend(std::string_view configured);

} // namespace rjisa::cdna5

#endif // RJISA_LEAN_BACKEND_CDNA5_H_
