-- SPDX-License-Identifier: MIT
import RjIsaFfi.Arith
import RjIsaFfi.Cdna4
import RjIsaFfi.Cdna5

/-!
# Exported C symbols

The only `@[export]` declarations of the project. The C glue (`ffi/glue/rjisa_ffi_glue.c`,
linked into `libRjIsaFfi.so`) is their only caller; everything outside the library uses the
glue's `rjisa_ffi_*` functions (`ffi/include/rjisa_ffi.h`). Byte-string arguments are owned
(`@[export]` rejects borrowed parameters); results are fresh owned byte strings.
-/

namespace RjIsaFfi

@[export rjisa_lean_abi_version]
def exportAbiVersion (_ : UInt32) : UInt32 := abiVersion

@[export rjisa_lean_arith_count]
def exportArithCount (_ : UInt32) : UInt32 := Gen.ArithEntries.names.size.toUInt32

@[export rjisa_lean_arith_digest]
def exportArithDigest (_ : UInt32) : UInt64 := fnv1a64 Gen.ArithEntries.names

@[export rjisa_lean_arith_registered]
def exportArithRegistered (_ : UInt32) : UInt32 :=
  (Arith.mirrorTable.filter (·.isSome)).size.toUInt32

@[export rjisa_lean_arith_call]
def exportArithCall (entry : UInt32) (frame : ByteArray) : ByteArray := Arith.call entry frame

@[export rjisa_lean_cdna4_count]
def exportCdna4Count (_ : UInt32) : UInt32 := Gen.Cdna4Classes.names.size.toUInt32

@[export rjisa_lean_cdna4_digest]
def exportCdna4Digest (_ : UInt32) : UInt64 := fnv1a64 Gen.Cdna4Classes.names

@[export rjisa_lean_cdna4_coverage]
def exportCdna4Coverage (_ : UInt32) : ByteArray := Cdna4.coverage

@[export rjisa_lean_exec_cdna4]
def exportExecCdna4 (classId : UInt32) (words : ByteArray) (literal : UInt64) (slice : ByteArray) :
    ByteArray :=
  Cdna4.exec classId words literal slice

@[export rjisa_lean_cdna5_count]
def exportCdna5Count (_ : UInt32) : UInt32 := Gen.Cdna5Classes.names.size.toUInt32

@[export rjisa_lean_cdna5_digest]
def exportCdna5Digest (_ : UInt32) : UInt64 := fnv1a64 Gen.Cdna5Classes.names

@[export rjisa_lean_cdna5_coverage]
def exportCdna5Coverage (_ : UInt32) : ByteArray := Cdna5.coverage

@[export rjisa_lean_exec_cdna5]
def exportExecCdna5 (classId : UInt32) (words : ByteArray) (literal : UInt64) (slice : ByteArray) :
    ByteArray :=
  Cdna5.exec classId words literal slice

end RjIsaFfi
