-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VintVector

/-!
# Lane-transfer glue (unit U-VINT)

Ports of `rj_arith_lane_exec.h` (`execute_read_lane`, `execute_write_lane`, `execute_swap`,
`execute_permlane_swap`), `rj_arith_ds_exec.h` (`execute_ds_permute`, `execute_ds_swizzle`) and
`execute_v_clrexcp_*` with Wave64 entries.

Lane selection is the entries' (`v_readlane` wraps the index, `v_readfirstlane` takes the lowest
EXEC lane or lane 0, `ds_bpermute` reads source lanes by address); the glue reads exactly the
source lanes the C++ helpers observe:

* `v_readlane`/`v_readfirstlane`/`v_writelane` move one lane (`read_scalar_selected_lane`,
  `write_scalar_selected_lane`, which ignores EXEC and the VGPR write mask);
* the permlane swaps read the opposite row of every written lane, which need not be active.
-/

namespace RjIsa.Glue

open RjIsa.Operand RjIsa.Exec RjArith

/-- `execute_read_lane<First>`: the selected lane (`First`: the lowest EXEC lane, lane 0 for an
empty EXEC; otherwise `lane mod 64`) of the source (`read_scalar_selected_lane`, which is
`read_lane`); nothing more after a failed read (including the caller's `rs`); the entry's word
`d` goes to the scalar destination.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:23-54 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1311-1328 @ e74d2436 -/
def executeReadLane (c : WaveConfig) (first : Bool) (dst src : Opnd) (lane : Nat)
    (rs : List Write) : Body := do
  let exec ← liftRd (execMaskP c)
  let l := if first then (if exec == 0 then 0 else (List.range 64).find? (exec.getLsbD ·) |>.getD 0)
    else lane % 64
  let (v, wv) ← liftRd (readLane32P c src l)
  let rs := rs ++ wv
  if failed rs then return { writes := rs }
  let a : Operand := .ofVgpr (vgprOf fun k => if k = l then v else 0)
  let out? ← if first then
      callMirror "rj_arith_v_readfirstlane_b32_w64" Api.rj_arith_v_readfirstlane_b32_w64
        (kernelFrame c.arithmeticFlags 0 exec [("a", a)])
    else
      callMirror "rj_arith_v_readlane_b32_w64" Api.rj_arith_v_readlane_b32_w64
        (kernelFrame c.arithmeticFlags 0 exec [("a", a), ("lane", .ofWord (BitVec.ofNat 32 l))])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeScalar32P c dst (lo32 (outMask out "d")))
    return { writes := rs ++ ws }

/-- `write_scalar_selected_lane`: one lane of a VGPR destination, regardless of EXEC and the
VGPR write mask; nothing outside the wave's storage.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1449-1463 @ e74d2436 -/
def writeSelectedLaneP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    Rd (List Write) := do
  let base ← simdVgprBaseP c o true
  pure (match base with
    | some b => if validOperandVgprRange c b 1 then [.word (.vgpr b (lane % 64)) v] else []
    | none => [])

/-- `execute_write_lane`: the scalar source and the lane selector (`mod 64`); nothing more after
a failed read; the entry's lane goes to that lane of the destination.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:56-75 @ e74d2436 -/
def executeWriteLane (c : WaveConfig) (dst src sel : Opnd) : Body := do
  let (v, wv) ← liftRd (readScalar32P c src)
  let (s, wsel) ← liftRd (readScalar32P c sel)
  let rs := wv ++ wsel
  if failed rs then return { writes := rs }
  let l := s.toNat % 64
  let out? ← callMirror "rj_arith_v_writelane_b32_w64" Api.rj_arith_v_writelane_b32_w64
    (kernelFrame c.arithmeticFlags 0 0
      [("d", .ofVgprs (zeroVgprs 1)), ("a", .ofWord v), ("lane", .ofWord (BitVec.ofNat 32 l))])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeSelectedLaneP c dst l (outLane out "d" l))
    return { writes := rs ++ ws }

/-- `execute_swap<false>`: an empty `EXEC & vgpr_write_mask` does nothing; both operands on those
lanes; nothing more after a failed read; the entry's `d` then `a` written on those lanes (the
block-interleaved stores leave the same state: a lane's `a` store follows its `d` store).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:117-178 @ e74d2436 -/
def executeSwap (c : WaveConfig) (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := [] }
  let (vd, wd) ← liftRd (vectorInput32P c dst mask)
  let (va, wa) ← liftRd (vectorInput32P c src mask)
  let rs := wd ++ wa
  if failed rs then return { writes := rs }
  let out? ← callMirror "rj_arith_v_swap_b32_w64" Api.rj_arith_v_swap_b32_w64
    (kernelFrame c.arithmeticFlags 0 mask [("d", .ofVgpr (vgprOf vd)), ("a", .ofVgpr (vgprOf va))])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let w1 ← liftRd (writeLanes32P c dst mask (outLane out "d"))
    let w2 ← liftRd (writeLanes32P c src mask (outLane out "a"))
    return { writes := rs ++ w1 ++ w2 }

/-- The lanes of row 0 of each row pair for `V_PERMLANE{16,32}_SWAP` (`low_rows`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:212 @ e74d2436 -/
def permlaneLowRows (stride : Nat) : BitVec 64 :=
  if stride == 16 then 0x0000ffff0000ffff else 0x00000000ffffffff

/-- `execute_permlane_swap<stride>`: an empty raw EXEC does nothing; the written lanes are
`EXEC & vgpr_write_mask`, A on their row-0 lanes and D on their row-1 lanes; D is read on the
row-0 partners of A's lanes and A on the row-1 partners of D's lanes (inactive partners
included); nothing more after a failed read; the entry's `a` and `d` are written on those lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:205-304 @ e74d2436 -/
def executePermlaneSwap (c : WaveConfig) (stride : Nat) (dst src : Opnd) : Body := do
  let raw ← liftRd execRawP
  if raw == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := raw &&& wm
  if mask == 0 then return { writes := [] }
  let aW := mask &&& permlaneLowRows stride
  let dW := mask &&& ~~~(permlaneLowRows stride)
  let (va, wa) ← liftRd (vectorInput32P c src (dW >>> stride))
  let (vd, wd) ← liftRd (vectorInput32P c dst (aW <<< stride))
  let rs := wa ++ wd
  if failed rs then return { writes := rs }
  let m : Mirror := if stride == 16 then Api.rj_arith_v_permlane16_swap_b32_w64
    else Api.rj_arith_v_permlane32_swap_b32_w64
  let out? ← callMirror s!"rj_arith_v_permlane{stride}_swap_b32_w64" m
    (kernelFrame c.arithmeticFlags 0 mask [("d", .ofVgpr (vgprOf vd)), ("a", .ofVgpr (vgprOf va))])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let w1 ← liftRd (writeLanes32P c src aW (outLane out "a"))
    let w2 ← liftRd (writeLanes32P c dst dW (outLane out "d"))
    return { writes := rs ++ w1 ++ w2 }

/-- `execute_ds_permute<backward, false>` (unobserved): an empty EXEC does nothing; the address
and the data on EXEC; the entry runs with EXEC and the byte offset (directly only when EXEC lies
in the VGPR write mask) and `d` is published on `EXEC & vgpr_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_ds_exec.h:18-57 @ e74d2436 -/
def executeDsPermute (c : WaveConfig) (name : String) (m : Mirror) (dst addr data : Opnd)
    (offset : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (vectorInput32P c addr exec)
  let (vb, wb) ← liftRd (vectorInput32P c data exec)
  let (ws, _) ← vector32ResultP c name m c.arithmeticFlags 0 dst (exec &&& wm) (wa ++ wb)
    [("addr", .ofVgpr (vgprOf va)), ("data", .ofVgpr (vgprOf vb)),
     ("offset", .ofWord (BitVec.ofNat 16 offset))] (exec &&& wm == exec) 0xF (some exec)
  return { writes := ws }

/-- `execute_ds_swizzle` (unobserved): as `executeDsPermute` with one source.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_ds_exec.h:59-91 @ e74d2436 -/
def executeDsSwizzle (c : WaveConfig) (dst src : Opnd) (offset : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (vectorInput32P c src exec)
  let (ws, _) ← vector32ResultP c "rj_arith_ds_swizzle_b32_w64" Api.rj_arith_ds_swizzle_b32_w64
    c.arithmeticFlags 0 dst (exec &&& wm) wa
    [("a", .ofVgpr (vgprOf va)), ("offset", .ofWord (BitVec.ofNat 16 offset))]
    (exec &&& wm == exec) 0xF (some exec)
  return { writes := ws }

/-- `kAluExceptionTrapstsMask`: the ALU exception bits of TRAPSTS.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/alu_exceptions.h:15 @ e74d2436 -/
def aluExceptionTrapstsMask : BitVec 32 := 0x7f

/-- `execute_v_clrexcp_*`: clear the ALU exception bits of TRAPSTS.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/execute_shared.h:802-810 @ e74d2436 -/
def executeClrexcp : Body := done [.bits .trapsts aluExceptionTrapstsMask 0]

end RjIsa.Glue
