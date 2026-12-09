-- SPDX-License-Identifier: MIT

/-!
# Versions and magic numbers of the FFI contract

Kept in step with `ffi/include/rjisa_ffi.h` (`RJISA_*`); `docs/ffi.md` is the specification.
A change to any byte layout bumps the wire version of that format; a change to the exported
function set or their signatures bumps the ABI version.
-/

namespace RjIsaFfi

/-- ABI of the exported functions (`rjisa_lean_*`) and of the C glue (`rjisa_ffi_*`). -/
def abiVersion : UInt32 := 1

/-- Level A frame and reply format. -/
def arithWireVersion : UInt16 := 1

/-- Level B request (slice) and reply format. Version 2 added the aperture, LDS window and wave
identity fields to the request header, and pending ALU causes, NaN allowances, event records and
memory request records to the reply. Version 3 adds the wave's run state, wait counters, trap
fields, register block bases and CU view (the HWREG view and the clocks) to the request header,
and defines the event kinds (docs/control.md, "Wire encoding"). Version 4 replaces the operand
records by the register batch (one block of deduplicated register values: VGPRs as lane arrays,
SGPR and TTMP words), makes `sgprs_per_wf` a required header field, sends the writes in the
order the body first wrote each register and adds the reply's batch-miss flag (docs/ffi.md,
"Versions", "Wire v4"). -/
def execWireVersion : UInt16 := 4

/-- `"RJAF"`: Level A frame. -/
def arithFrameMagic : UInt32 := 0x46414A52
/-- `"RJAR"`: Level A reply. -/
def arithReplyMagic : UInt32 := 0x52414A52
/-- `"RJSL"`: Level B request (operand slice). -/
def sliceMagic : UInt32 := 0x4C534A52
/-- `"RJRP"`: Level B reply. -/
def replyMagic : UInt32 := 0x50524A52

/-- `rj_code_target_id_t` of gfx950 (`rocjitsu/code/rj_code.h:43`). -/
def targetGfx950 : UInt32 := 2

end RjIsaFfi
