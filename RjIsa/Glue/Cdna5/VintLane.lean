-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.VintVector

/-!
# Lane-transfer glue on cdna5 (unit p8-vint)

Ports of `rj_arith_lane_exec.h` (`execute_read_lane`, `execute_write_lane`, `execute_swap`,
`execute_permlane_swap<16>`, `execute_permlane16`, `execute_permlane64`,
`execute_group_permutation`, `execute_permlane_index`), `rj_arith_ds_exec.h`
(`execute_ds_permute`, `execute_ds_swizzle`) and the M0-relative operands of the generated
`V_MOVREL*` / `V_SWAPREL` bodies, with Wave32 entries.

Source lanes: `VectorInput32` reads a VGPR through its storage, so an entry that consumes inactive
source lanes (`DS_BPERMUTE_FI_B32`) sees every lane; the other entries consume the lanes of their
read masks only (`valu_permutation_lanes`, EXEC), which the glue reads.
-/

namespace RjIsa.Exec.Cdna5.Vint

/-- The permutation kinds of `valu_permutation_source` the cdna5 bodies use.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:129-142 @ e74d2436 -/
inductive PermKind where
  | perm16 | x16 | bcast | down | up | xor
  deriving DecidableEq, Repr

end RjIsa.Exec.Cdna5.Vint

namespace RjIsa.Glue.Cdna5

open RjIsa.Operand (Rd Write failed execMaskP execRawP vgprWriteMaskP getCell validOperandVgprRange)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5 RjArith
open RjIsa.Exec.Cdna5.Vint (PermKind)

/-- `execute_read_lane<First>`: the selected lane (`First`: the lowest EXEC lane, lane 0 for an
empty EXEC; otherwise `lane mod 32`) of the source (`read_scalar_selected_lane`); nothing more
after a failed read (including the caller's `rs`); the entry's word `d` goes to the scalar
destination (`write_scalar`, VCC_LO included).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:23-54 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1311-1328 @ e74d2436 -/
def executeReadLane (c : WaveConfig) (first : Bool) (dst : Opnd) (src : Src) (lane : Nat)
    (rs : List Write) : Body := do
  let exec ← liftRd (execMaskP c)
  let l := if first then
      (if exec == 0 then 0 else ((List.range c.lanes).find? (exec.getLsbD ·)).getD 0)
    else lane % c.lanes
  let (v, wv) ← liftRd (srcLane32P c src l)
  let rs := rs ++ wv
  if failed rs then return { writes := rs }
  let a := lanes32 fun k => if k = l then v else 0
  let out? ← if first then
      callMirror "rj_arith_v_readfirstlane_b32_w32" Api.rj_arith_v_readfirstlane_b32_w32
        (frame32 c.arithmeticFlags 0 exec [("a", a)])
    else
      callMirror "rj_arith_v_readlane_b32_w32" Api.rj_arith_v_readlane_b32_w32
        (frame32 c.arithmeticFlags 0 exec [("a", a), ("lane", .ofWord (BitVec.ofNat 32 l))])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeScalar32P c dst (lo32 (outMask out "d")))
    return { writes := rs ++ ws }

/-- `write_scalar_selected_lane`: one lane of a VGPR destination, regardless of EXEC and the VGPR
write mask; nothing outside the wave's storage.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1449-1463 @ e74d2436 -/
def writeSelectedLaneP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    Rd (List Write) := do
  let base ← simdVgprBaseP c o true
  pure (match base with
    | some b => if validOperandVgprRange c b 1 then [.word (.vgpr b (lane % c.lanes)) v] else []
    | none => [])

/-- `execute_write_lane`: the scalar source and the lane selector (`mod 32`); nothing more after
a failed read; the entry's lane goes to that lane of the destination.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:56-75 @ e74d2436 -/
def executeWriteLane (c : WaveConfig) (dst : Opnd) (src sel : Src) : Body := do
  let (v, wv) ← liftRd (srcScalar32P c src)
  let (s, wsel) ← liftRd (srcScalar32P c sel)
  let rs := wv ++ wsel
  if failed rs then return { writes := rs }
  let l := s.toNat % c.lanes
  let out? ← callMirror "rj_arith_v_writelane_b32_w32" Api.rj_arith_v_writelane_b32_w32
    (frame32 c.arithmeticFlags 0 0
      [("d", zeros32 1), ("a", .ofWord v), ("lane", .ofWord (BitVec.ofNat 32 l))])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeSelectedLaneP c dst l (outLane out "d" l))
    return { writes := rs ++ ws }

/-- `execute_swap<half>`: an empty `EXEC & vgpr_write_mask` does nothing; both operands on those
lanes (the low half of a 16-bit operand); nothing more after a failed read; the entry's `d` then
`a` written on those lanes: lane by lane (`write_lane`) unless both operands are SIMD-capable,
else through the byte views (`0x3` for `half`). Interleaved or not, a lane's `a` store follows its
`d` store, so the state after both loops is the same.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:117-178 @ e74d2436 -/
def executeSwap (c : WaveConfig) (half : Bool) (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := [] }
  let bytes : BitVec 4 := if half then 0x3 else 0xF
  let (vd, wd) ← liftRd (srcInput32BytesP c ⟨dst, none⟩ mask bytes)
  let (va, wa) ← liftRd (srcInput32BytesP c ⟨src, none⟩ mask bytes)
  let rs := wd ++ wa
  if failed rs then return { writes := rs }
  let (name, m) := if half then ("rj_arith_v_swap_b16_w32", Api.rj_arith_v_swap_b16_w32)
    else ("rj_arith_v_swap_b32_w32", Api.rj_arith_v_swap_b32_w32)
  let out? ← callMirror name m
    (frame32 c.arithmeticFlags 0 mask [("d", lanes32 vd), ("a", lanes32 va)])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let views := srcSimdCapable c ⟨dst, none⟩ && srcSimdCapable c ⟨src, none⟩
    let w1 ← liftRd (if views then writeLanesBytesP c dst mask (outLane out "d") bytes
      else writeLanes32P c dst mask (outLane out "d"))
    let w2 ← liftRd (if views then writeLanesBytesP c src mask (outLane out "a") bytes
      else writeLanes32P c src mask (outLane out "a"))
    return { writes := rs ++ w1 ++ w2 }

/-- `execute_permlane_swap<16>` on Wave32: an empty raw EXEC does nothing; the written lanes are
`EXEC & vgpr_write_mask`, A on their row-0 lanes and D on their row-1 lanes; D is read on the
row-0 partners of A's lanes and A on the row-1 partners of D's lanes (inactive partners
included); nothing more after a failed read; the entry's `a` and `d` are written on those lanes
(the in-place path swaps the same rows of the same registers).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:205-304 @ e74d2436 -/
def executePermlaneSwap16 (c : WaveConfig) (dst src : Opnd) : Body := do
  let raw ← liftRd execRawP
  if raw == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := raw &&& wm
  if mask == 0 || c.lanes ≤ 16 then return { writes := [] }
  let low : BitVec 64 := 0x0000ffff0000ffff
  let aW := mask &&& low
  let dW := mask &&& ~~~low
  let (va, wa) ← liftRd (srcInput32P c ⟨src, none⟩ (dW >>> 16))
  let (vd, wd) ← liftRd (srcInput32P c ⟨dst, none⟩ (aW <<< 16))
  let rs := wa ++ wd
  if failed rs then return { writes := rs }
  let out? ← callMirror "rj_arith_v_permlane16_swap_b32_w32" Api.rj_arith_v_permlane16_swap_b32_w32
    (frame32 c.arithmeticFlags 0 mask [("d", lanes32 vd), ("a", lanes32 va)])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let w1 ← liftRd (writeLanes32P c src aW (outLane out "a"))
    let w2 ← liftRd (writeLanes32P c dst dW (outLane out "d"))
    return { writes := rs ++ w1 ++ w2 }

/-! ## VALU lane permutations -/

/-- `valu_permutation_source`: the source lane of `lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:144-172 @ e74d2436 -/
def permSource (k : PermKind) (lane sel gw wave : Nat) : Nat :=
  match k with
  | .perm16 => lane - lane % 16 + sel % 16
  | .x16 => ((lane - lane % 16) ^^^ 16) + sel % 16
  | _ =>
    let gw := if gw == 0 || gw &&& (gw - 1) != 0 then wave else gw
    let gw := min gw wave
    let base := (lane / gw) * gw
    let off := lane - base
    match k with
    | .bcast => base + sel % gw
    | .up => if sel ≤ off then lane - sel else lane
    | .down => if sel < gw - off then lane + sel else lane
    | _ =>
      let s := lane ^^^ sel
      if sel < wave && s < base + gw then s else lane

/-- `valu_permutation_lanes`: the source lanes read and the destination lanes written for the
active lanes of `exec` (row-16 permutations without FI skip an inactive source, writing the lane
only under BOUND_CTRL).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:174-200 @ e74d2436 -/
def permLanes (k : PermKind) (exec : BitVec 64) (wave gw : Nat) (row16 fi boundCtrl : Bool)
    (sel : Nat → Nat) : BitVec 64 × BitVec 64 :=
  (List.range wave).foldl (fun (rd, wr) lane =>
    if !exec.getLsbD lane then (rd, wr)
    else
      let s := permSource k lane (sel lane) gw wave
      if wave ≤ s then (rd, wr)
      else if row16 && !fi && !exec.getLsbD s then
        (rd, if boundCtrl then wr ||| BitVec.twoPow 64 lane else wr)
      else (rd ||| BitVec.twoPow 64 s, wr ||| BitVec.twoPow 64 lane)) (0, 0)

/-- `execute_permlane16<cross, isVar>`: an empty EXEC does nothing; the lane selectors (the
`lo` word when an active lane is in the low half of a 16-lane row, the `hi` word likewise; the
index VGPR on EXEC for `isVar`); nothing more after a failed read; the source on the lanes the
permutation reads; the entry runs on the destination storage when EXEC lies in the VGPR write
mask and the direct path admits the destination, otherwise staged with the destination written on
the permutation's write lanes (none: nothing); either way exactly those lanes change.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:349-411 @ e74d2436 -/
def executePermlane16 (c : WaveConfig) (name : String) (m : Mirror) (cross isVar : Bool)
    (mods : BitVec 64) (dst : Opnd) (src sel hiSel : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (idx, wi) ← liftRd (if isVar then srcInput32P c sel exec else pure (zeroLanes, []))
  let (lo, wl) ← liftRd (if !isVar && exec &&& 0x00ff00ff00ff00ff != 0 then srcScalar32P c sel
    else pure (0, []))
  let (hi, wh) ← liftRd (if !isVar && exec &&& 0xff00ff00ff00ff00 != 0 then srcScalar32P c hiSel
    else pure (0, []))
  let rs := wi ++ wl ++ wh
  if failed rs then return { writes := rs }
  let selOf (l : Nat) : Nat :=
    if isVar then (idx l).toNat else (((if l &&& 8 != 0 then hi else lo) >>> ((l % 8) * 4))).toNat
  let (rd, wr) := permLanes (if cross then .x16 else .perm16) exec c.lanes 16 true
    (mods.getLsbD 0) (mods.getLsbD 1) selOf
  let (va, wa) ← liftRd (srcInput32P c src rd)
  let rs := rs ++ wa
  if failed rs then return { writes := rs }
  let wm ← liftRd (vgprWriteMaskP c)
  let direct ← liftRd (if exec &&& wm == exec then bulkWritableP c dst 1 else pure false)
  let wmask := wr &&& wm
  if !direct && wmask == 0 then return { writes := rs }
  let ops : List (String × RjArith.Operand) := if isVar then
      [("d", zeros32 1), ("a", lanes32 va), ("b", lanes32 idx)]
    else [("d", zeros32 1), ("a", lanes32 va), ("lo", .ofWord lo), ("hi", .ofWord hi)]
  let out? ← callMirror name m (frame32 c.arithmeticFlags mods exec ops)
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeLanes32P c dst wmask (outLane out "d"))
    return { writes := rs ++ ws }

/-- `execute_permlane64` on Wave32: no operand access; the entry only validates its flags (an error
code reports `UnsupportedOperandValue`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:328-348 @ e74d2436 -/
def executePermlane64 (c : WaveConfig) : Body := do
  let out? ← callMirror "rj_arith_v_permlane64_b32_w32" Api.rj_arith_v_permlane64_b32_w32
    (frame32 c.arithmeticFlags 0 0 [("d", zeros32 1)])
  match out? with
  | none => return { writes := [.error .unsupportedOperandValue] }
  | some _ => return { writes := [] }

/-- The UB report of a scalar permlane group width that is not a power of two.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_data.cpp:910-912 @ e74d2436 -/
def groupWidthUb (gw : BitVec 32) : List Event :=
  if gw == 0 || gw &&& (gw - 1) != 0 then [.undefinedBehavior "permlane group width is not a power of two"]
  else []

/-- `V_PERMLANE_{BCAST,UP,DOWN,XOR}_B32` (VOP3): the selector and the group width (scalar reads);
UB when EXEC is not empty, the width is a scalar selector (`src2 < 256`) and not a power of two;
then `execute_group_permutation`: an empty EXEC does nothing; the source on the lanes the active
lanes select; the result published on `EXEC & vgpr_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_data.cpp:907-916 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:413-449 @ e74d2436 -/
def executeGroupPermutation (c : WaveConfig) (name : String) (m : Mirror) (k : PermKind)
    (dst : Opnd) (src sel width : Src) (widthSel : Nat) : Body := do
  let (s, ws) ← liftRd (srcScalar32P c sel)
  let (gw, wg) ← liftRd (srcScalar32P c width)
  let exec ← liftRd (execMaskP c)
  let ev := if exec != 0 && widthSel < 256 then groupWidthUb gw else []
  if exec == 0 then return { writes := ws ++ wg, events := ev }
  let rd := (List.range c.lanes).foldl (fun acc l =>
    if !exec.getLsbD l then acc
    else
      let src := permSource k l s.toNat gw.toNat c.lanes
      if src < c.lanes then acc ||| BitVec.twoPow 64 src else acc) 0
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (srcInput32P c src rd)
  let (out, _) ← vector32ResultP c name m c.arithmeticFlags 0 dst (exec &&& wm) (ws ++ wg ++ wa)
    [("a", lanes32 va), ("selector", .ofWord s), ("group_width", .ofWord gw)] true 0xF none
  return { writes := out, events := ev }

/-- `execute_permlane_index` (`V_PERMLANE_IDX_GEN_B32`): the group width (scalar read); an empty
EXEC or a failed read does nothing more; UB when the width operand is not a VGPR and the width is
not a power of two; the source on EXEC; the result published on EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_lane_exec.h:306-326 @ e74d2436 -/
def executePermlaneIndex (c : WaveConfig) (dst : Opnd) (src width : Src) : Body := do
  let (gw, wg) ← liftRd (srcScalar32P c width)
  let exec ← liftRd (execMaskP c)
  if exec == 0 || failed wg then return { writes := wg }
  let ev := if !width.o.isVgpr then groupWidthUb gw else []
  let (va, wa) ← liftRd (srcInput32P c src exec)
  let (out, _) ← vector32ResultP c "rj_arith_v_permlane_idx_gen_b32_w32"
    Api.rj_arith_v_permlane_idx_gen_b32_w32 c.arithmeticFlags 0 dst exec (wg ++ wa)
    [("a", lanes32 va), ("controls", .ofWord (0 : BitVec 64)), ("group_width", .ofWord gw)] true
    0xF none
  return { writes := out, events := ev }

/-! ## LDS lane ops -/

/-- `execute_ds_permute<backward, fetchInactive>` (unobserved): an empty EXEC does nothing; the
address on EXEC and the data on EXEC (every lane with `fetchInactive`: the VGPR storage the entry
reads); the entry runs with EXEC and the byte offset (directly only when EXEC lies in the VGPR
write mask) and `d` is published on `EXEC & vgpr_write_mask`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_ds_exec.h:18-57 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:131-191 @ e74d2436 -/
def executeDsPermute (c : WaveConfig) (name : String) (m : Mirror) (fetchInactive : Bool)
    (dst : Opnd) (addr data : Src) (offset : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (srcInput32P c addr exec)
  let (vb, wb) ← liftRd (srcInput32P c data
    (if fetchInactive then BitVec.ofNat 64 (2 ^ c.lanes - 1) else exec))
  let (ws, _) ← vector32ResultP c name m c.arithmeticFlags 0 dst (exec &&& wm) (wa ++ wb)
    [("addr", lanes32 va), ("data", lanes32 vb), ("offset", .ofWord (BitVec.ofNat 16 offset))]
    (exec &&& wm == exec) 0xF (some exec)
  return { writes := ws }

/-- `execute_ds_swizzle` (unobserved): as `executeDsPermute` with one source.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_ds_exec.h:59-91 @ e74d2436 -/
def executeDsSwizzle (c : WaveConfig) (dst : Opnd) (src : Src) (offset : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (va, wa) ← liftRd (srcInput32P c src exec)
  let (ws, _) ← vector32ResultP c "rj_arith_ds_swizzle_b32_w32" Api.rj_arith_ds_swizzle_b32_w32
    c.arithmeticFlags 0 dst (exec &&& wm) wa
    [("a", lanes32 va), ("offset", .ofWord (BitVec.ofNat 16 offset))]
    (exec &&& wm == exec) 0xF (some exec)
  return { writes := ws }

/-! ## M0-relative operands -/

/-- `relative_vgpr_index`: the M0-relative VGPR `base + offset` when the encoded register resolves
(`resolved_vgpr_offset`, with its bank), the offset is at most 1023 and the `width` registers lie
in the allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:27-35 @ e74d2436 -/
def relativeIndex (c : WaveConfig) (base : Option Nat) (offset width : Nat) : Option Nat :=
  match base with
  | some b => if offset ≤ 1023 && b + offset + width ≤ c.numVgprs then some (b + offset) else none
  | none => none

/-- `Operand(size, OPR_VGPR, index)`: the relative operand of the generated body (no VGPR-MSB
role, so its selector is the physical index).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:2444 @ e74d2436 -/
def relOpnd (size index : Nat) : Opnd := { type := .vgpr, size, ev := index }

/-- The relative register of operand `o` at offset `off`: the encoded register with its bank
(`Isa::resolved_vgpr_offset`) plus `off`, and whether `relative_vgpr_index` admits it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:2436-2442 @ e74d2436 -/
def relativeP (c : WaveConfig) (o : Opnd) (off : Nat) : Rd (Option Nat × Nat) := do
  let base ← resolvedVgprOffsetP o.type o.ev o.role
  pure (relativeIndex c base off (max 1 ((o.size + 31) / 32)), (base.map (· + off)).getD 0)

end RjIsa.Glue.Cdna5
