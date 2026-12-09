-- SPDX-License-Identifier: MIT
import RjIsaFfi.Bytes
import RjIsaFfi.Version
import RjIsaFfi.Arith
import RjIsaFfi.Slice
import RjIsaFfi.Exec
import RjIsaFfi.Mem
import RjIsaFfi.Cdna4
import RjIsaFfi.BatchSpec
import RjIsaFfi.Export

/-!
# `RjIsaFfi`: the C ABI of lean-rj-isa

Built as `lake build RjIsaFfi:shared` (`libRjIsaFfi.so`, against `libleanshared.so`) and loaded
by rocjitsu with `dlopen` (`docs/ffi.md`). It is outside the import closure of `RjIsa` (isalint
checks this) and is the only library with `@[export]` declarations.
-/
