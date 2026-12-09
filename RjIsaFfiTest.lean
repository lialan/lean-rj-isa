-- SPDX-License-Identifier: MIT
import RjIsaFfi
import RjIsaFfiTest.Inject
import RjIsaFfiTest.Export

/-!
# `RjIsaFfiTest`: the FFI test library

`lake build RjIsaFfiTest:shared` builds `libRjIsaFfiTest.so`: the production library `RjIsaFfi`
plus the fault-injection hook `RJISA_STUB_INJECT` (`RjIsaFfiTest.Inject`), for the contract tests,
the shadow-mode detection runs and the replay of preserved mismatch records (docs/ffi.md, "The test
library"). rocjitsu loads it like the production library; nothing in `RjIsaFfi` refers to it.
-/
