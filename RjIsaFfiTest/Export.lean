-- SPDX-License-Identifier: MIT
import RjIsaFfiTest.Inject

/-!
# Exported C symbols of the test library

`libRjIsaFfiTest.so` links the production library's objects (its exports included) and adds
these two; its C glue (`ffi/glue/rjisa_ffi_glue.c` built with `RJISA_FFI_TEST_LIB`) routes
`rjisa_ffi_exec_cdna4` and `rjisa_ffi_cdna4_coverage` to them and initializes `RjIsaFfiTest`.
-/

namespace RjIsaFfiTest

@[export rjisa_lean_test_cdna4_coverage]
def exportCdna4Coverage (_ : UInt32) : ByteArray := coverage

@[export rjisa_lean_test_exec_cdna4]
def exportExecCdna4 (classId : UInt32) (words : ByteArray) (literal : UInt64) (slice : ByteArray) :
    ByteArray :=
  exec classId words literal slice

end RjIsaFfiTest
