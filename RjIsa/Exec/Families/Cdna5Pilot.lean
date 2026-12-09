-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Mirror
import RjIsa.Operand.Cdna5
import RjIsa.State.Hwreg
import RjArith.Api.ScalarInt
import RjArith.Api.Register
import RjArith.Api.IntegerArith
import RjArith.Api.Dual

/-!
# gfx1250 walking skeleton (cdna5)

The first cdna5 forms, ported from rocjitsu's generated cdna5 bodies over the cdna5 operand layer
(`RjIsa.Operand.Cdna5`):

| class | form | body |
|---|---|---|
| 189 | `s_add_co_u32` (SOP2) | `sAddCoU32Sop2` |
| 597 | `v_add_nc_u32` (VOP2, wave32) | `vAddNcU32Vop2` |
| 292 | `v_mov_b32` (VOP1, wave32) | `vMovB32Vop1` |
| 0 | VOPD (`v_dual_mov_b32`, `v_dual_add_nc_u32` slots) | `vopd` |
| 142 | `s_set_vgpr_msb` (SOPP) | `sSetVgprMsbSopp` |
| 186, 187 | `s_setreg_b32`, `s_setreg_imm32_b32` (SOPK) | `sSetreg` (full state) |
| 137 | `s_nop` (SOPP) | `sNopSopp` |

Any VALU form exercises VGPR-MSB banking through its operands' roles; the last three forms carry
the setreg / `S_SET_VGPR_MSB` adjacency hazard (`RjIsa.Exec.Families.Cdna5Step`).

The instruction carrier `Cdna5.Inst` (class id, words, rocjitsu-order operands) is independent of
the cdna5 decoder; hooking up the decoder means building it from a decoded instruction.
-/

namespace RjIsa.Exec.Cdna5

open RjIsa.Operand.Cdna5

/-- A cdna5 instruction as a body consumes it: the class id (`inventory/isa/cdna5/forms.jsonl`),
the words, and the operands in rocjitsu order (`src_operands_`, `dst_operands_`). -/
structure Inst where
  cls : Nat
  words : Array (BitVec 32)
  srcs : List Opnd := []
  dsts : List Opnd := []
  deriving Repr

/-- The operand past the end of a list: fieldless, neither read nor written. -/
def inertOpnd : Opnd :=
  { type := OprType.vgpr, size := 0, ev := 0, readsValue := false, writable := false,
    fieldless := true }

/-- Operand `i` of a list (`inertOpnd` past its end). -/
def opnd (os : List Opnd) (i : Nat) : Opnd := os.getD i inertOpnd

/-- How a form runs: a body over the operand layer, or a full-state function for the bodies that
change wave state outside the storage words (the HWREG write, which also arms the hazard latch). -/
inductive Kernel where
  | body (b : WaveConfig → Inst → Body)
  | full (f : (c : WaveConfig) → Inst → WaveState c → Except Gap (WaveState c × Result))

/-- A covered cdna5 class: its kernel and the flags `execute_instruction_locked` looks at
(`setVgprMsb`: `Operation::S_SET_VGPR_MSB`). There is no VSKIP flag: no cdna5 class sets
`VSKIP_AFFECTED` (only the cdna1-4 encodings do, e.g. `cdna4/encodings.cpp:417`), so MODE.VSKIP
never skips a gfx1250 instruction. -/
structure Form where
  name : String
  isValu : Bool
  isSalu : Bool
  setVgprMsb : Bool := false
  kernel : Kernel

/-- A complete one-VGPR Wave32 operand from its lane values. -/
def vgprOf32 (f : Nat → BitVec 32) : RjArith.Vgpr 32 := Vector.ofFn fun i => f i.val

end RjIsa.Exec.Cdna5

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand (failed execMaskP vgprWriteMaskP writeSccW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith

/-- `SAddCoU32Sop2::execute_impl`: read both sources; stop after a failed read; call
`rj_arith_s_add_co_u32` with the CU flags; an error code reports `UnsupportedOperandValue`;
otherwise write the sum to `sdst` and the carry to SCC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop2_exec.cpp:26-44 @ e74d2436 -/
def sAddCoU32Sop2 (c : WaveConfig) (ssrc0 ssrc1 sdst : Opnd) : Body := do
  let (a, wa) ← liftRd (readScalar32P c ssrc0)
  let (b, wb) ← liftRd (readScalar32P c ssrc1)
  if failed (wa ++ wb) then return { writes := wa ++ wb }
  let out? ← callMirror "rj_arith_s_add_co_u32" RjArith.Api.rj_arith_s_add_co_u32
    (.complete c.arithmeticFlags (some 0) none
      [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b),
       ("scc", .ofWord (0 : BitVec 32))])
  match out? with
  | none => return { writes := wa ++ wb ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeScalar32P c sdst (outWord out "d"))
    return { writes := wa ++ wb ++ ws ++ writeSccW (outWord out "scc" != 0) }

/-- `src0` selectors of the DPP16 and DPP8 modifier words (`SRC_DPP`, `is_src_dpp8`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:430-432 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:511 @ e74d2436 -/
def isDppSrc0 (src0 : Nat) : Bool := src0 == 250 || src0 == 233 || src0 == 234

/-- `execute_binary32` on a Wave32 wave (the only gfx1250 wave size; Wave64 is a gap): an empty
EXEC does nothing; both sources are read on the EXEC lanes (`VectorInput32`); after a failed read
nothing is written; the Wave32 entry runs with the EXEC mask; an error code reports
`UnsupportedOperandValue`; otherwise `d` is written with `write_lane` on the EXEC lanes, which
narrows by the VGPR write mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1005-1030 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:365-410 @ e74d2436 -/
def executeBinary32 (c : WaveConfig) (name : String) (w32 : Mirror) (flags modifiers : BitVec 64)
    (dst a b : Opnd) : Body := do
  if c.waveSize != .w32 then gap s!"{name}: Wave64 on cdna5 is not modeled"
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  let (vb, wb) ← liftRd (vectorInput32P c b exec)
  if failed (wa ++ wb) then return { writes := wa ++ wb }
  let out? ← callMirror name w32
    (.complete flags (some modifiers) (some exec.toNat)
      [("d", .ofVgpr (vgprOf32 fun _ => 0)), ("a", .ofVgpr (vgprOf32 va)),
       ("b", .ofVgpr (vgprOf32 vb))])
  match out? with
  | none => return { writes := wa ++ wb ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeLanes32P c dst exec (outLane out "d"))
    return { writes := wa ++ wb ++ ws, allow := allowOf out "d" ws }

/-- `execute_unary32` on a Wave32 wave.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1032-1050 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:365-410 @ e74d2436 -/
def executeUnary32 (c : WaveConfig) (name : String) (w32 : Mirror) (flags modifiers : BitVec 64)
    (dst a : Opnd) : Body := do
  if c.waveSize != .w32 then gap s!"{name}: Wave64 on cdna5 is not modeled"
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  if failed wa then return { writes := wa }
  let out? ← callMirror name w32
    (.complete flags (some modifiers) (some exec.toNat)
      [("d", .ofVgpr (vgprOf32 fun _ => 0)), ("a", .ofVgpr (vgprOf32 va))])
  match out? with
  | none => return { writes := wa ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeLanes32P c dst exec (outLane out "d"))
    return { writes := wa ++ ws, allow := allowOf out "d" ws }

/-- `VAddNcU32Vop2::execute_impl`: the DPP16/DPP8 modifier path is a model gap; otherwise
`execute_binary32` with `rj_arith_v_add_nc_u32_w32`, the CU flags and no modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1402-1409 @ e74d2436 -/
def vAddNcU32Vop2 (c : WaveConfig) (src0Field : Nat) (vdst src0 vsrc1 : Opnd) : Body :=
  if isDppSrc0 src0Field then gap "v_add_nc_u32 DPP/DPP8 modifier path is not modeled"
  else executeBinary32 c "rj_arith_v_add_nc_u32_w32" RjArith.Api.rj_arith_v_add_nc_u32_w32
    c.arithmeticFlags 0 vdst src0 vsrc1

/-- `VMovB32Vop1::execute_impl`: the DPP16/DPP8 modifier path is a model gap; otherwise
`execute_move32`, which without SDWA (cdna5 has none) is `execute_unary32` with
`rj_arith_v_mov_b32_w32`, the CU flags and no modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:31-37 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1087-1121 @ e74d2436 -/
def vMovB32Vop1 (c : WaveConfig) (src0Field : Nat) (vdst src0 : Opnd) : Body :=
  if isDppSrc0 src0Field then gap "v_mov_b32 DPP/DPP8 modifier path is not modeled"
  else executeUnary32 c "rj_arith_v_mov_b32_w32" RjArith.Api.rj_arith_v_mov_b32_w32
    c.arithmeticFlags 0 vdst src0

/-- `kVopdMovB32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:31 @ e74d2436 -/
def vopdMovB32 : Nat := 8

/-- `kVopdAddNcU32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:35 @ e74d2436 -/
def vopdAddNcU32 : Nat := 16

/-- One slot of the dual pair (`invoke` of `Vopd::execute_impl`): read the slot's sources on the
EXEC lanes and call its Wave32 dual entry. The reads and the entry's outputs (`none` for an error
code). Slot operations other than `V_DUAL_MOV_B32` and `V_DUAL_ADD_NC_U32` are a model gap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:147-151 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:183-188 @ e74d2436 -/
def vopdSlot (c : WaveConfig) (op : Nat) (src0 src1 : Opnd) (exec : BitVec 64) :
    BodyM (List Operand.Write × Option MirrorOut) := do
  if op == vopdMovB32 then
    let (a, wa) ← liftRd (vectorInput32P c src0 exec)
    let out? ← callMirror "rj_arith_v_dual_mov_b32_w32" RjArith.Api.rj_arith_v_dual_mov_b32_w32
      (.complete c.arithmeticFlags (some 0) (some exec.toNat)
        [("d", .ofVgpr (vgprOf32 fun _ => 0)), ("a", .ofVgpr (vgprOf32 a))])
    return (wa, out?)
  else if op == vopdAddNcU32 then
    let (a, wa) ← liftRd (vectorInput32P c src0 exec)
    let (b, wb) ← liftRd (vectorInput32P c src1 exec)
    let out? ← callMirror "rj_arith_v_dual_add_nc_u32_w32"
      RjArith.Api.rj_arith_v_dual_add_nc_u32_w32
      (.complete c.arithmeticFlags (some 0) (some exec.toNat)
        [("d", .ofVgpr (vgprOf32 fun _ => 0)), ("a", .ofVgpr (vgprOf32 a)),
         ("b", .ofVgpr (vgprOf32 b))])
    return (wa ++ wb, out?)
  else gap s!"v_dual opcode {op} is not modeled"

/-- `Vopd::execute_impl` for VOPDXY: a Wave64 wave reports `InvalidInstructionEncoding`; then
`execute_dual_pair`: an empty EXEC does nothing; slot X then slot Y read pre-instruction storage
and call their entries (Y is not run after an X error code); an error code reports
`UnsupportedOperandValue` (unless a read already failed); a failed read commits nothing;
otherwise X's then Y's result is committed on `EXEC & vgpr_write_mask`. The two-inline-zero-move
fast path (`execute_dual_zero_moves`) commits the same lanes with the same values. VOPD3 is a gap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:51-63 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:55-101 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vopd_exec.h:30-52 @ e74d2436 -/
def vopd (c : WaveConfig) (words : Array (BitVec 32)) : Body := do
  if c.waveSize != .w32 then return { writes := [.error .invalidInstructionEncoding] }
  let w0 := words.getD 0 0
  if w0 >>> 24 == 0xCF then gap "VOPD3 is not modeled"
  let v := VopdXy.ofWords w0 (words.getD 1 0) (words.getD 2 0)
  let ((dx, x0, x1), (dy, y0, y1)) := v.operands
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (wx, ox) ← vopdSlot c v.opx x0 x1 exec
  let some outX := ox
    | return { writes := wx ++ (if failed wx then [] else [.error .unsupportedOperandValue]) }
  let (wy, oy) ← vopdSlot c v.opy y0 y1 exec
  let reads := wx ++ wy
  let some outY := oy
    | return { writes := reads ++ (if failed reads then [] else [.error .unsupportedOperandValue]) }
  if failed reads then return { writes := reads }
  let cx ← liftRd (writeLanes32P c dx (exec &&& wm) (outLane outX "d"))
  if failed cx then return { writes := reads ++ cx }
  let cy ← liftRd (writeLanes32P c dy (exec &&& wm) (outLane outY "d"))
  return { writes := reads ++ cx ++ cy, allow := allowOf outX "d" cx ++ allowOf outY "d" cy }

/-- `SSetVgprMsbSopp::execute_impl`: `set_vgpr_msb_mode(simm16 & 0xff)`, MODE[19:12] in MODE
layout.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:41-43 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:233-238 @ e74d2436 -/
def sSetVgprMsbSopp (simm16 : Nat) : Body :=
  let v : BitVec 8 := BitVec.ofNat 8 simm16
  done [.bits .mode WaveState.vgprMsbModeMask
    ((WaveState.setVgprMsbToModeLayout v).setWidth 32 <<< WaveState.vgprMsbModeShift)]

/-- `SNopSopp::execute_impl`: nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:24 @ e74d2436 -/
def sNopSopp : Body := done []

/-- `SSetregB32Sopk::execute_impl` (`kind = setreg`, source `sdst` read as a scalar) and
`SSetregImm32B32Sopk::execute_impl` (`kind = setregImm32`, source the literal): read the source,
then `write_hwreg_field` with the write kind; a failed write only logs. A full-state kernel: the
write may change TRAP_CTRL and the other wave-owned GFX12 words and arm the
`S_SET_VGPR_MSB` hazard latch, which are not storage words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopk_exec.cpp:113-131 @ e74d2436 -/
def sSetreg (kind : HwregWriteKind) (c : WaveConfig) (simm16 : Nat) (src : Opnd)
    (s : WaveState c) : Except Gap (WaveState c × Result) :=
  let (value, s1) := readScalar32 s src
  match Hwreg.setregKind s.cu s1 (BitVec.ofNat 16 simm16) value kind with
  | none => .error { reason := "the HWREG table of this family is not ported" }
  | some (_, t) => .ok (t, { writes := [] })

/-- The skeleton's forms, by cdna5 class id. Operands follow the carrier's rocjitsu order:
SOP2 `srcs = [ssrc0, ssrc1]`, `dsts = [sdst]`; VOP1/VOP2 `srcs = [src0, (vsrc1)]`,
`dsts = [vdst]`; SOPP `srcs = [simm16]`; SOPK setreg `srcs = [sdst or literal]`,
`dsts = [simm16]`; VOPD builds its own operands from the words. The class ids are the
positions of the classes' callbacks in the cdna5 dispatch table.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:192 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:197 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:241-244 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:347 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:652 @ e74d2436 -/
def pilot : Nat → Option Form
  | 0 => some { name := "VOPD", isValu := true, isSalu := false,
                kernel := .body fun c i => vopd c i.words }
  | 137 => some { name := "s_nop", isValu := false, isSalu := true,
                  kernel := .body fun _ _ => sNopSopp }
  | 142 => some { name := "s_set_vgpr_msb", isValu := false, isSalu := true, setVgprMsb := true,
                  kernel := .body fun _ i => sSetVgprMsbSopp (opnd i.srcs 0).ev }
  | 186 => some { name := "s_setreg_b32", isValu := false, isSalu := true,
                  kernel := .full fun c i s =>
                    sSetreg .setreg c (opnd i.dsts 0).ev (opnd i.srcs 0) s }
  | 187 => some { name := "s_setreg_imm32_b32", isValu := false, isSalu := true,
                  kernel := .full fun c i s =>
                    sSetreg .setregImm32 c (opnd i.dsts 0).ev (opnd i.srcs 0) s }
  | 189 => some { name := "s_add_co_u32", isValu := false, isSalu := true,
                  kernel := .body fun c i =>
                    sAddCoU32Sop2 c (opnd i.srcs 0) (opnd i.srcs 1) (opnd i.dsts 0) }
  | 292 => some { name := "v_mov_b32", isValu := true, isSalu := false,
                  kernel := .body fun c i =>
                    vMovB32Vop1 c ((i.words.getD 0 0).toNat % 512) (opnd i.dsts 0)
                      (opnd i.srcs 0) }
  | 597 => some { name := "v_add_nc_u32", isValu := true, isSalu := false,
                  kernel := .body fun c i =>
                    vAddNcU32Vop2 c ((i.words.getD 0 0).toNat % 512) (opnd i.dsts 0)
                      (opnd i.srcs 0) (opnd i.srcs 1) }
  | _ => none

/-- The skeleton's class ids (the dispatch-table positions of `Vopd`, `SNopSopp`,
`SSetVgprMsbSopp`, `SSetregB32Sopk`, `SSetregImm32B32Sopk`, `SAddCoU32Sop2`, `VMovB32Vop1`,
`VAddNcU32Vop2`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:192 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:197 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:241-244 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:347 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:652 @ e74d2436 -/
def pilotClasses : List Nat := [0, 137, 142, 186, 187, 189, 292, 597]

end RjIsa.Exec.Hand.Cdna5
