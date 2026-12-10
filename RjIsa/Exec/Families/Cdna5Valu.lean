-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form

/-!
# Wave32 VALU helpers of the cdna5 walking skeleton

The rocjitsu VALU templates the skeleton's VALU forms run (`RjIsa.Exec.Families.Cdna5.Vint`), kept
out of any one family file so that other VALU families can use them: `execute_binary32` and
`execute_unary32` on a Wave32 wave, and the `src0` selectors of the DPP16/DPP8 modifier words.

Sources (`Src`): a source operand with the staged lanes a DPP16/DPP8 modifier body binds to it
(`ScopedOperandDelegate`; `RjIsa.Exec.Families.Cdna5.Dpp`), and its readers (`srcLane32P`,
`srcInput32P`, ...), which read the staged lanes when present and the operand otherwise; Wave32
entry frames (`frame32`, `lanes32`, `pair32`).
-/

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand (failed execMaskP vgprWriteMaskP writeSccW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith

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

end RjIsa.Exec.Hand.Cdna5

/-! ## Sources and their read delegates -/

namespace RjIsa.Exec.Cdna5

open RjIsa.Operand.Cdna5
open RjArith (Frame)

/-- A VALU source as the shared helpers read it: the decoded operand and, while a DPP16/DPP8
modifier body binds a staged copy to it (`ScopedOperandDelegate`), the staged lanes
(`StagedOperand`'s `lo_`/`hi_` words) its reads return instead. -/
structure Src where
  o : Opnd
  staged : Option (Array (BitVec 64)) := none

instance : Coe Opnd Src := ⟨fun o => { o }⟩

/-- Unstaged sources of a list of operands. -/
def Src.ofList (os : List Opnd) : List Src := os.map fun o => { o }

/-- Source `k` of a list (an inert operand past its end). -/
def srcAt (ss : List Src) (k : Nat) : Src := ss.getD k { o := inertOpnd }

/-- An all-zero lane function. -/
def zeroLanes : Nat → BitVec 32 := fun _ => 0

/-- The call frame of a Wave32 entry: `flags`, the modifier word as `instruction_flags` and as
the `mode` word (entries name their control word either way), EXEC, and the operands. -/
def frame32 (flags mods exec : BitVec 64) (ops : List (String × RjArith.Operand)) : Frame :=
  .complete flags (some mods) (some exec.toNat) (("mode", .ofWord mods) :: ops)

/-- An entry operand of Wave32 lane values. -/
abbrev lanes32 (f : Nat → BitVec 32) : RjArith.Operand := .ofVgpr (vgprOf32 f)

/-- An entry operand of Wave32 64-bit lane values (low and high words in two VGPRs). -/
def pair32 (f : Nat → BitVec 64) : RjArith.Operand :=
  .ofVgprs (#v[vgprOf32 fun l => lo32 (f l), vgprOf32 fun l => hi32 (f l)] :
    Vector (RjArith.Vgpr 32) 2)

/-- `k` all-zero Wave32 VGPRs (staged destination inputs). -/
def zeros32 (k : Nat) : RjArith.Operand :=
  .ofVgprs (Vector.replicate k (vgprOf32 fun _ => 0) : Vector (RjArith.Vgpr 32) k)

end RjIsa.Exec.Cdna5

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP canResolveSrcScalar noW byteBitMask)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5

/-- `Operand::simd_capable_exec` on cdna5: a delegated operand asks its `StagedOperand`, which is
SIMD-capable; an operand that reads no value and a packed 16-bit half are not; otherwise a VGPR
selector, an immediate, or a scalar selector `resolve_src_scalar` resolves without an error.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:115-134 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:57 @ e74d2436 -/
def srcSimdCapable (c : WaveConfig) (s : Src) : Bool :=
  s.staged.isSome || (s.o.readsValue && (packedSrc s.o).isNone && (packedDst s.o).isNone &&
    ((staticVgprOffset s.o.type s.o.ev).isSome || s.o.type.isImmediate ||
      canResolveSrcScalar c.family s.o.ev))

/-- `read_lane` of a source: a staged lane's low word (`StagedOperand::read_lane`), otherwise
`RegisterAccess::read_lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:78-80 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1267-1293 @ e74d2436 -/
def srcLane32P (c : WaveConfig) (s : Src) (lane : Nat) : Rd (BitVec 32 × List Write) :=
  match s.staged with
  | some d => pure (lo32 (d.getD lane 0), [])
  | none => readLane32P c s.o lane

/-- `read_lane64` of a source (`StagedOperand::read_lane64`: both staged words).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:82-87 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1329-1341 @ e74d2436 -/
def srcLane64P (c : WaveConfig) (s : Src) (lane : Nat) : Rd (BitVec 64 × List Write) :=
  match s.staged with
  | some d => pure (d.getD lane 0, [])
  | none => readLane64P c s.o lane

/-- `read_scalar` of a source (`StagedOperand::read_scalar`: lane 0's low word).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:89 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1235-1254 @ e74d2436 -/
def srcScalar32P (c : WaveConfig) (s : Src) : Rd (BitVec 32 × List Write) :=
  match s.staged with
  | some d => pure (lo32 (d.getD 0 0), [])
  | none => readScalar32P c s.o

/-- `read_scalar64` of a source (`StagedOperand::read_scalar64`: lane 0).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:90-92 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1255-1266 @ e74d2436 -/
def srcScalar64P (c : WaveConfig) (s : Src) : Rd (BitVec 64 × List Write) :=
  match s.staged with
  | some d => pure (d.getD 0 0, [])
  | none => readScalar64P c s.o

/-- `VectorInput32` of a source on a Wave32 wave: an empty mask reads nothing; a staged source
holds its staged low words (the view of the delegate); otherwise `vectorInput32P`. The entry
points consume only the lanes of the mask, so the lanes outside it read as 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:133-191 @ e74d2436 -/
def srcInput32P (c : WaveConfig) (s : Src) (exec : BitVec 64) :
    Rd ((Nat → BitVec 32) × List Write) :=
  match s.staged with
  | some d => pure (if exec == 0 then zeroLanes
      else fun l => if exec.getLsbD l then lo32 (d.getD l 0) else 0, [])
  | none => vectorInput32P c s.o exec

/-- `VectorInput32` with a source byte mask: for a SIMD-capable source and a mask other than
`0xF`, only the selected bytes of each lane (`read_operand` with `byte_mask`); other sources read
whole words (`read_active_lanes`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:133-191 @ e74d2436 -/
def srcInput32BytesP (c : WaveConfig) (s : Src) (exec : BitVec 64) (bm : BitVec 4) :
    Rd ((Nat → BitVec 32) × List Write) := do
  let r ← srcInput32P c s exec
  pure (if srcSimdCapable c s && bm != 0xF then (fun l => r.1 l &&& byteBitMask bm, r.2) else r)

/-- The lane loop of `VectorInput64`: `read_lane64` for each lane of `ls` in `lanes`; every other
lane holds 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:304-315 @ e74d2436 -/
def srcLanes64P (c : WaveConfig) (s : Src) (lanes : BitVec 64) :
    List Nat → Rd ((Nat → BitVec 64) × List Write)
  | [] => pure (fun _ => 0, [])
  | l :: ls => do
    let r ← if lanes.getLsbD l then srcLane64P c s l else pure (0, [])
    let rs ← srcLanes64P c s lanes ls
    pure (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)

/-- `VectorInput64` of a source on a Wave32 wave: an empty mask reads nothing; otherwise every
lane of the mask reads `read_lane64` (the region, constant and view paths read the same values
on those lanes).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:230-319 @ e74d2436 -/
def srcInput64P (c : WaveConfig) (s : Src) (exec : BitVec 64) :
    Rd ((Nat → BitVec 64) × List Write) :=
  if exec == 0 then pure (fun _ => 0, []) else srcLanes64P c s exec (List.range c.lanes)

end RjIsa.Exec.Hand.Cdna5
