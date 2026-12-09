-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VintVector
import RjIsa.Glue.Vector
import RjIsa.Perf.Rd

/-!
# DPP and SDWA modifier glue (unit U-DPPSDWA)

Ports of `dpp_sdwa_ops.h` and of the SDWA branches of the shared helpers, for the cdna4
`execute_modifier_impl` bodies (VOP1, VOP2: `src0` = `SRC_DPP` or `SRC_SDWA`; VOPC:
`SRC_SDWA`):

* DPP: the routing plan (`dpp_permute`, `make_dpp_plan`), the staged permuted source
  (`stage_dpp_operand`), the DPP16 float source modifiers (`apply_source_modifiers`), the
  destination scope (`ScopedVgprWriteMask`, `withWm`) and the scalar side result
  (`dpp_source_suppressed_result`);
* SDWA: the staged selected source (`stage_source`), the destination placement (`sdwa_dst_merge`,
  `sdwa_dst_byte_mask`, `sdwa::write_lane`) and the SDWA branches of
  `try_execute_sdwa_integer32`, `execute_move32`, `execute_screen_partition`,
  `execute_saturating_pack_sdwa`, `execute_conditional`, `execute_sdwa_carry32` and
  `execute_sdwa_binary32`.

A staged source is a read delegate on the operand (`Opnd.delegate`, `ScopedOperandDelegate`):
the generated body binds it and then calls the same helper as the plain encoding, whose reads
then return the staged lanes (`RjIsa.Operand.readLaneExecP`).

`RjArith.Dpp` (lean-rj-arith) is rj-arith's own DPP routing, which differs from rocjitsu's gfx9
`dpp_permute`; this module ports rocjitsu's.
-/

namespace RjIsa.Exec.DppSdwa

/-- `DppPlan`: the routing of one DPP issue. `src` holds each lane's in-range source lane
(`INVALID_LANE` = `0xFF` otherwise).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:322-339 @ e74d2436 -/
structure DppPlan where
  src : Array Nat := Array.replicate 64 0xFF
  physRead : BitVec 64 := 0
  physSource : BitVec 64 := 0
  zero : BitVec 64 := 0
  sw : BitVec 64 := 0
  rowBank : BitVec 64 := 0
  fullRowShiftRight : Nat := 0

/-- The source lane of lane `l` in a plan (`source_lanes`; `0xFF` when out of range).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:327-330 @ e74d2436 -/
def DppPlan.srcOf (p : DppPlan) (l : Nat) : Nat := p.src.getD l 0xFF

/-- `amdgpu::sdwa::SourceModifierFormat`. -/
inductive Fmt where
  | none | f16 | bf16 | f32
  deriving DecidableEq, Repr

/-- The sign bit a format's ABS/NEG act on.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:789-811 @ e74d2436 -/
def Fmt.sign : Fmt → BitVec 32
  | .none => 0
  | .f16 | .bf16 => 0x8000
  | .f32 => 0x80000000

end RjIsa.Exec.DppSdwa

namespace RjIsa.Glue.DppSdwa

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.DppSdwa RjIsa.Glue RjArith

/-! ## Lane masks -/

/-- Lane bit `l` (`uint64_t{1} << lane`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:371 @ e74d2436 -/
def bit (l : Nat) : BitVec 64 := BitVec.twoPow 64 l

/-- `util::mask<uint64_t>(wf)`: the low `wf` lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:355 @ e74d2436 -/
def waveMask (wf : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ wf - 1)

/-! ## DPP routing -/

/-- `dpp_permute`: the source lane of `lane` and whether it is out of bounds (then the lane
itself). Controls: quad permute `0x00-0xFF`, `row_shl` `0x101-0x10F`, `row_shr` `0x111-0x11F`,
`row_ror` `0x121-0x12F`, `wave_shl` `0x130`, `wave_rol` `0x134`, `wave_shr` `0x138`, `wave_ror`
`0x13C`, `row_mirror` `0x140`, `row_half_mirror` `0x141`, `row_bcast15` `0x142`, `row_bcast31`
`0x143`, `row_share` `0x150-0x15F`, `row_xmask` `0x160-0x16F`; anything else is the identity.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:170-290 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:455-477 @ e74d2436 -/
def dppPermute (ctrl lane wf : Nat) : Nat × Bool :=
  let rowNum := lane / 16
  let rowOff := lane % 16
  if ctrl ≤ 0xFF then
    (lane - lane % 4 + (ctrl >>> (2 * (lane % 4))) % 4, false)
  else if 0x101 ≤ ctrl && ctrl ≤ 0x10F then
    let newOff := rowOff + (ctrl - 0x101 + 1)
    if 16 ≤ newOff then (lane, true) else (rowNum * 16 + newOff, false)
  else if 0x111 ≤ ctrl && ctrl ≤ 0x11F then
    let shift := ctrl - 0x111 + 1
    if rowOff < shift then (lane, true) else (rowNum * 16 + (rowOff - shift), false)
  else if 0x121 ≤ ctrl && ctrl ≤ 0x12F then
    (rowNum * 16 + (rowOff + 16 - (ctrl - 0x121 + 1)) % 16, false)
  else if ctrl == 0x130 then
    if wf ≤ lane + 1 then (lane, true) else (lane + 1, false)
  else if ctrl == 0x134 then ((lane + 1) % wf, false)
  else if ctrl == 0x138 then
    if lane == 0 then (lane, true) else (lane - 1, false)
  else if ctrl == 0x13C then ((lane + wf - 1) % wf, false)
  else if ctrl == 0x140 then (rowNum * 16 + (15 - rowOff), false)
  else if ctrl == 0x141 then (lane - lane % 8 + (7 - lane % 8), false)
  else if ctrl == 0x142 then ((if lane < 16 then lane else rowNum * 16 - 1), false)
  else if ctrl == 0x143 then ((if lane < 32 || wf ≤ 32 then lane else 31), false)
  else if 0x150 ≤ ctrl && ctrl ≤ 0x15F then (rowNum * 16 + (ctrl - 0x150), false)
  else if 0x160 ≤ ctrl && ctrl ≤ 0x16F then
    let newOff := rowOff ^^^ (ctrl - 0x160)
    if 16 ≤ newOff then (lane, true) else (rowNum * 16 + newOff, false)
  else (lane, false)

/-- `dpp_row_bank_mask`: the lanes of the enabled banks of the enabled rows.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:341-356 @ e74d2436 -/
def dppRowBankMask (wf rowMask bankMask : Nat) : BitVec 64 :=
  let rowLanes : BitVec 64 := (List.range 4).foldl
    (fun acc b => if bankMask.testBit b then acc ||| (0xF#64 <<< (b * 4)) else acc) 0
  let m : BitVec 64 := (List.range 4).foldl
    (fun acc r => if rowMask.testBit r then acc ||| (rowLanes <<< (r * 16)) else acc) 0
  m &&& waveMask wf

/-- One lane of `compute_dpp_plan`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:364-383 @ e74d2436 -/
def planLane (wf ctrl boundCtrl fi : Nat) (exec : BitVec 64) (iubc : Bool) (p : DppPlan)
    (lane : Nat) : DppPlan :=
  let (s, oob) := dppPermute ctrl lane wf
  let inactive := !oob && fi == 0 && !exec.getLsbD s
  let lb := bit lane
  let p := if !oob then { p with src := p.src.setIfInBounds lane s } else p
  let p := if !oob && !inactive then
      { p with physRead := p.physRead ||| lb, physSource := p.physSource ||| bit s }
    else if boundCtrl != 0 || (inactive && !iubc) then { p with zero := p.zero ||| lb }
    else p
  if boundCtrl != 0 || (!oob && !(inactive && iubc)) then { p with sw := p.sw ||| lb } else p

/-- `compute_dpp_plan`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:358-386 @ e74d2436 -/
def computeDppPlan (wf ctrl rowMask bankMask boundCtrl fi : Nat) (exec : BitVec 64)
    (iubc : Bool) : DppPlan :=
  (List.range wf).foldl (planLane wf ctrl boundCtrl fi exec iubc)
    { rowBank := dppRowBankMask wf rowMask bankMask }

/-- `make_dpp_plan`: the full-wave plan of the control (`FullWavePlans::fill`), with the row and
bank masks, narrowed for a partial EXEC without FI (in-range sources outside EXEC are not read:
zero-sourced with BOUND_CTRL or without the inactive rule, not written otherwise).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:428-484 @ e74d2436 -/
def makeDppPlan (wf ctrl rowMask bankMask boundCtrl fi : Nat) (exec : BitVec 64) (iubc : Bool) :
    DppPlan :=
  if !((wf == 32 || wf == 64) && ctrl < 512) then
    computeDppPlan wf ctrl rowMask bankMask boundCtrl fi exec iubc
  else
    let p := computeDppPlan wf ctrl 0xF 0xF boundCtrl 1 (BitVec.allOnes 64) false
    let p := if boundCtrl != 0 && 0x111 ≤ ctrl && ctrl ≤ 0x11F then
      { p with fullRowShiftRight := ctrl - 0x111 + 1 } else p
    let p := if rowMask != 0xF || bankMask != 0xF then
      { p with rowBank := dppRowBankMask wf rowMask bankMask } else p
    let full := waveMask wf
    let e := exec &&& full
    if e == full then p
    else
      let p := { p with fullRowShiftRight := 0 }
      if fi != 0 then p
      else
        let inactive : BitVec 64 := (List.range 64).foldl (fun acc l =>
          if p.physRead.getLsbD l && !e.getLsbD (p.srcOf l) then acc ||| bit l else acc) 0
        let p := { p with physRead := p.physRead &&& ~~~inactive, physSource := p.physSource &&& e }
        if boundCtrl != 0 || !iubc then { p with zero := p.zero ||| inactive }
        else { p with sw := p.sw &&& ~~~inactive }

/-- `dpp_source_suppressed_result`: an active lane whose DPP source write is suppressed keeps
its old scalar side result.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:525-532 @ e74d2436 -/
def dppSuppressed (new old oldExec sw : BitVec 64) : BitVec 64 :=
  let keep := oldExec &&& ~~~sw
  (new &&& ~~~keep) ||| (old &&& keep)

/-! ## Staging -/

/-- The staged lanes of `ls`, in order, with the writes of their reads (the staging loop).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:602-667 @ e74d2436 -/
def stageLanes (f : Nat → Rd (BitVec 64 × List Write)) :
    List Nat → Rd (List (BitVec 64) × List Write)
  | [] => pure ([], [])
  | l :: ls => do
    let r ← f l
    let rs ← stageLanes f ls
    pure (r.1 :: rs.1, r.2 ++ rs.2)

/-- `stageLanes` with right-nested reads (plan Phase 6, `RjIsa.Perf`); the compiled code runs it
(`stageLanes_csimp`). -/
def _root_.RjIsa.Perf.stageLanesFast (f : Nat → Rd (BitVec 64 × List Write)) (ls : List Nat) :
    Rd (List (BitVec 64) × List Write) :=
  Perf.listLoopWith (f) (Perf.combineAcc (fun _ r rs => (r.1 :: rs.1, r.2 ++ rs.2)) ([], [])) ls

theorem _root_.RjIsa.Perf.stageLanes_eq (f : Nat → Rd (BitVec 64 × List Write)) :
    ∀ ls, stageLanes f ls = Perf.listLoop (f) (fun _ r rs => (r.1 :: rs.1, r.2 ++ rs.2)) ([], []) ls
  | [] => rfl
  | l :: ls => by
    rw [stageLanes, Perf.stageLanes_eq f ls, Perf.listLoop_cons]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.stageLanes_csimp : @stageLanes = @Perf.stageLanesFast := by
  funext f ls
  rw [Perf.stageLanes_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (fun _ => rfl) ls

/-- One lane of an `OperandReadView` (`RegisterAccess::read_operand` with byte mask `bm`): a
VGPR or delegated operand reads its storage lane; any other operand its scalar fallback
`read_lane(wf, 0)`; the selected bytes only.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:188-192,213-218,1546-1572 @ e74d2436 -/
def viewLaneP (c : WaveConfig) (o : Opnd) (base : Option Nat) (bm : BitVec 4) (lane : Nat) :
    Rd (BitVec 64 × List Write) := do
  let (v, w) ← readLane32P c o (if base.isSome || o.delegate.isSome then lane else 0)
  pure ((v &&& byteBitMask bm).setWidth 64, w)

/-- `stage_dpp_operand` with the destinations `dest`: every wave lane holds its permuted source
(`physical_read_dest_mask`), else its own lane unless zero-sourced, else 0. A 64-bit source reads
lane pairs; a source that is not SIMD-capable reads only the permuted sources of `dest`;
a SIMD-capable one reads `0x3` (16-bit) or `0xF` bytes. The full-row-shift and full-wave fast
paths store the same lanes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:602-667 @ e74d2436 -/
def stageDppP (c : WaveConfig) (o : Opnd) (p : DppPlan) (dest : BitVec 64) :
    Rd (Array (BitVec 64) × List Write) := do
  if 32 < o.size then
    let (vs, ws) ← stageLanes (fun l =>
      if p.physRead.getLsbD l then readLane64P c o (p.srcOf l)
      else if !p.zero.getLsbD l then readLane64P c o l
      else pure (0, [])) (List.range c.lanes)
    pure (vs.toArray, ws)
  else if !Glue.simdCapable c o then
    let reads := dest &&& p.physRead
    let (vs, ws) ← stageLanes (fun l =>
      if reads.getLsbD l then (fun r => (r.1.setWidth 64, r.2)) <$> readLane32P c o (p.srcOf l)
      else pure (0, [])) (List.range c.lanes)
    pure (vs.toArray, ws)
  else
    let bm : BitVec 4 := if o.size == 16 then 0x3 else 0xF
    let base ← simdVgprBaseP c o false
    let (vs, ws) ← stageLanes (fun l =>
      if p.physRead.getLsbD l then viewLaneP c o base bm (p.srcOf l)
      else if !p.zero.getLsbD l then viewLaneP c o base bm l
      else pure (0, [])) (List.range c.lanes)
    pure (vs.toArray, ws)

/-- `StagedOperand::apply_float_sign_modifiers`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:67-74 @ e74d2436 -/
def signMods (sign : BitVec 64) (abs neg : Bool) (d : Array (BitVec 64)) : Array (BitVec 64) :=
  d.map fun v => (v &&& (if abs then ~~~sign else BitVec.allOnes 64)) ^^^ (if neg then sign else 0)

/-- DPP `apply_source_modifiers` for source `k` (`dpp_modifiers_` bits): without ABS/NEG
nothing; a source not staged yet is staged unpermuted (all wave lanes of its view; the reads of a
non-SIMD source on EXEC); then the sign modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:688-724 @ e74d2436 -/
def dppSourceModsP (c : WaveConfig) (o : Opnd) (staged : Option (Array (BitVec 64)))
    (sign : BitVec 64) (absM negM k : Nat) : Rd (Option (Array (BitVec 64)) × List Write) := do
  let abs := absM.testBit k
  let neg := negM.testBit k
  if !abs && !neg then return (staged, [])
  let (d, ws) ← match staged with
    | some d => pure (d, [])
    | none => do
      let exec ← execMaskP c
      if 32 < o.size then
        let (vs, ws) ← stageLanes (fun l => readLane64P c o l) (List.range c.lanes)
        pure (vs.toArray, ws)
      else if !Glue.simdCapable c o then
        let (vs, ws) ← stageLanes (fun l =>
          if exec.getLsbD l then (fun r => (r.1.setWidth 64, r.2)) <$> readLane32P c o l
          else pure (0, [])) (List.range c.lanes)
        pure (vs.toArray, ws)
      else
        let base ← simdVgprBaseP c o false
        let (vs, ws) ← stageLanes (viewLaneP c o base (if o.size == 16 then 0x3 else 0xF))
          (List.range c.lanes)
        pure (vs.toArray, ws)
  return (some (signMods sign abs neg d), ws)

/-- SDWA `apply_source_modifiers`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:789-811 @ e74d2436 -/
def srcMods (fmt : Fmt) (neg abs : Bool) (v : BitVec 32) : BitVec 32 :=
  if fmt == .none then v
  else
    let v := if abs then v &&& ~~~fmt.sign else v
    if neg then v ^^^ fmt.sign else v

/-- `sdwa_src_byte_mask`: BYTE_0-3 (0-3), WORD_0 (4), WORD_1 (5), otherwise all bytes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:746-758 @ e74d2436 -/
def srcByteMask (sel : Nat) : BitVec 4 :=
  if sel ≤ 3 then BitVec.ofNat 4 (2 ^ sel)
  else if sel == 4 then 0x3
  else if sel == 5 then 0xC
  else 0xF

/-- `sdwa_src_select`: DWORD (6) unchanged, a byte or (other selectors) the word `sel & 1`, zero-
or sign-extended.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:760-787 @ e74d2436 -/
def srcSelect (v : BitVec 32) (sel : Nat) (sext : Bool) : BitVec 32 :=
  if sel == 6 then v
  else if sel ≤ 3 then
    let b := (v >>> (sel * 8)) &&& 0xFF
    if sext && b.getLsbD 7 then b ||| 0xFFFFFF00 else b
  else
    let w := (v >>> ((sel % 2) * 16)) &&& 0xFFFF
    if sext && w.getLsbD 15 then w ||| 0xFFFF0000 else w

/-- SDWA `stage_source` on `lanes` (`source_lanes`): no staging for an unmodified DWORD source;
otherwise the view of the selected bytes (`read_operand`, its scalar fallback read once) and,
on `EXEC & lanes`, the selection and the source modifiers; 0 elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:813-845 @ e74d2436 -/
def stageSdwaP (c : WaveConfig) (o : Opnd) (sel : Nat) (sext neg abs : Bool) (fmt : Fmt)
    (lanes : BitVec 64) : Rd (Option (Array (BitVec 64)) × List Write) :=
  if sel == 6 && !(fmt != .none && (abs || neg)) then pure (none, [])
  else do
    let exec ← execMaskP c
    let e := exec &&& lanes
    let bm := srcByteMask sel
    let base ← simdVgprBaseP c o false
    let scalar := base.isNone && o.delegate.isNone
    let (fb, wfb) ← if scalar then readLane32P c o 0 else pure (0, [])
    let (vs, ws) ← stageLanes (fun l =>
      if !e.getLsbD l then pure (0, [])
      else do
        let (v, w) ← if scalar then pure (fb, []) else readLane32P c o l
        pure ((srcMods fmt neg abs (srcSelect (v &&& byteBitMask bm) sel sext)).setWidth 64, w))
      (List.range c.lanes)
    pure (some vs.toArray, wfb ++ ws)

/-- Bind staged lanes as the read delegate of source `k` (`ScopedOperandDelegate`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:822-832 @ e74d2436 -/
def delegateAt (srcs : List Opnd) (k : Nat) : Option (Array (BitVec 64)) → List Opnd
  | none => srcs
  | some d => srcs.set k { srcs.getD k (Opnd.inert .vgpr 32) with delegate := some d }

/-! ## SDWA destination -/

/-- `sdwa_dst_merge`: DWORD (6) unchanged; a byte or word placed at its selector, the other
bits from `old` (PRESERVE, 2), the sign of the placed field (SEXT, 1, above it) or 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:847-890 @ e74d2436 -/
def dstMerge (r old : BitVec 32) (sel unused : Nat) : BitVec 32 :=
  if sel == 6 then r
  else
    let (shift, width) := if sel ≤ 3 then (sel * 8, 8) else ((sel % 2) * 16, 16)
    let field : BitVec 32 := BitVec.ofNat 32 (2 ^ width - 1)
    let mask := field <<< shift
    let merged := (r &&& field) <<< shift
    let upper : BitVec 32 := (~~~(BitVec.twoPow 64 (shift + width) - 1)).setWidth 32
    let fill := if unused == 2 then old &&& ~~~mask
      else if unused == 1 && r.getLsbD (width - 1) then upper
      else 0
    fill ||| merged

/-- `sdwa_dst_byte_mask`: the selected bytes under PRESERVE, all bytes otherwise.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:892-897 @ e74d2436 -/
def dstByteMask (sel unused : Nat) : BitVec 4 :=
  if sel == 6 || unused != 2 then 0xF else srcByteMask sel

/-- `sdwa::write_lane` of the instruction's destination 0: a VGPR gets the placed result
(`sdwa_dst_merge` with old 0) through `write_lane_masked` with `sdwa_dst_byte_mask`; anything else
`write_lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:899-922 @ e74d2436 -/
def sdwaWriteLaneP (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    Rd (List Write) :=
  if o.isVgpr then
    writeLaneMaskedP c o lane (dstMerge v 0 w.dstSel w.dstUnused) (dstByteMask w.dstSel w.dstUnused)
  else writeLane32P c o lane v

/-- The per-lane SDWA store loop: `sdwa::write_lane` on each lane of `ls` in `lanes`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:249-253 @ e74d2436 -/
def sdwaWriteLanesAux (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) : List Nat → Rd (List Write)
  | [] => pure []
  | l :: ls => do
    let x ← if lanes.getLsbD l then sdwaWriteLaneP c w o l (vals l) else pure []
    let xs ← sdwaWriteLanesAux c w o lanes vals ls
    pure (x ++ xs)

/-- `sdwaWriteLanesAux` with right-nested reads (plan Phase 6, `RjIsa.Perf`); the compiled code runs
it (`sdwaWriteLanesAux_csimp`). -/
def _root_.RjIsa.Perf.sdwaWriteLanesAuxFast (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd)
    (lanes : BitVec 64) (vals : Nat → BitVec 32) (ls : List Nat) :
    Rd (List Write) :=
  Perf.listLoopWith
    (fun l => if lanes.getLsbD l then sdwaWriteLaneP c w o l (vals l) else pure [])
    (Perf.combineAcc (fun _ w ws => w ++ ws) []) ls

theorem _root_.RjIsa.Perf.sdwaWriteLanesAux_eq (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd)
    (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    ∀ ls, sdwaWriteLanesAux c w o lanes vals ls =
      Perf.listLoop
        (fun l => if lanes.getLsbD l then sdwaWriteLaneP c w o l (vals l) else pure [])
        (fun _ w ws => w ++ ws) [] ls
  | [] => rfl
  | l :: ls => by
    rw [sdwaWriteLanesAux, Perf.sdwaWriteLanesAux_eq c w o lanes vals ls, Perf.listLoop_cons,
      Perf.Rd.bind_ite]
    rfl

@[csimp] theorem _root_.RjIsa.Perf.sdwaWriteLanesAux_csimp :
    @sdwaWriteLanesAux = @Perf.sdwaWriteLanesAuxFast := by
  funext c w o lanes vals ls
  rw [Perf.sdwaWriteLanesAux_eq]
  exact Perf.listLoop_eq_with _ _ _ _ (fun _ => rfl) ls

/-- `sdwa::write_lane` on every lane of `lanes`, in lane order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:249-253 @ e74d2436 -/
def sdwaWriteLanesP (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) : Rd (List Write) :=
  sdwaWriteLanesAux c w o lanes vals (List.range 64)

/-- The SDWA integer publication of `try_execute_sdwa_integer32` and `execute_sdwa_carry32`: a
SIMD-capable VGPR destination gets the placed results through one write view with
`sdwa_dst_byte_mask` (`write_operand`, `store_native`), any other one `sdwa::write_lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:965-995 @ e74d2436 -/
def sdwaPublishP (c : WaveConfig) (w : Decode.Sdwa) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) : Rd (List Write × Bool) :=
  if o.isVgpr && Glue.simdCapable c o then do
    let ws ← writeLanesBytesP c o lanes (fun l => dstMerge (vals l) 0 w.dstSel w.dstUnused)
      (dstByteMask w.dstSel w.dstUnused)
    pure (ws, true)
  else do
    let ws ← sdwaWriteLanesP c w o lanes vals
    pure (ws, false)

/-! ## Scopes -/

/-- A read program with location `x` narrowed to `v &&& m` (the scoped write mask).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:540-576 @ e74d2436 -/
def narrowLoc {α : Type} (x : Loc) (m : BitVec 64) : Rd α → Rd α
  | .pure a => .pure a
  | .get y k => .get y fun v => narrowLoc x m (k (if y = x then v &&& m else v))

/-- `ScopedVgprWriteMask` bound to `m` around a body: its reads of the VGPR write mask see
`previous & m` (`bind`); the scope ends with the body (`restore`). Scalar results ignore the
mask, as upstream.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:540-576 @ e74d2436 -/
def withWm (m : BitVec 64) (b : Body) : Body :=
  ExceptT.mk (narrowLoc .vgprWriteMask m (ExceptT.run b))

/-- A helper run after staging writes `pre`. The staging writes are reads' error reports
(`InvalidInstructionEncoding`, `resolve_src_scalar`) only, and every helper this wraps reads its
sources and then returns on `instruction_execution_failed()` before any other effect, so after
a failed staging the helper's further reports repeat that code: the body is `pre`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:66-74 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:376-380 @ e74d2436 -/
def withPre (pre : List Write) (b : Body) : Body := do
  if failed pre then return { writes := pre }
  let r ← b
  return { r with writes := pre ++ r.writes }

/-- The value of cell `x` after the bit writes of `ws`, from `v` (the committed VCC the VOPC
SDWA path copies to SDST).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vopc_exec.cpp:1917-1922 @ e74d2436 -/
def cellAfter (x : Cell) (v : BitVec 32) : List Write → BitVec 32
  | [] => v
  | .bits y m u :: ws => cellAfter x (if y = x then (v &&& ~~~m) ||| (u &&& m) else v) ws
  | _ :: ws => cellAfter x v ws

/-! ## SDWA helpers -/

/-- Read each source on `lanes` (`VectorInput32`, all bytes), in order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:944 @ e74d2436 -/
def readInputsP (c : WaveConfig) (lanes : BitVec 64) :
    List Opnd → Rd (List (Nat → BitVec 32) × List Write)
  | [] => pure ([], [])
  | o :: os => do
    let (v, w) ← vectorInput32P c o lanes
    let (vs, ws) ← readInputsP c lanes os
    pure (v :: vs, w ++ ws)

/-- An entry frame operand of lane values (`inputs[k].data`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:950-957 @ e74d2436 -/
abbrev lanesOp (f : Nat → BitVec 32) : Operand := .ofVgpr (vgprOf f)

/-- The source operands of an entry frame: the names `ns` with the read values, zeros for the
names past them (`&inputs[k].data`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:950-957 @ e74d2436 -/
def frameOps : List String → List (Nat → BitVec 32) → List (String × Operand)
  | [], _ => []
  | n :: ns, [] => (n, lanesOp fun _ => 0) :: frameOps ns []
  | n :: ns, v :: vs => (n, lanesOp v) :: frameOps ns vs

/-- `try_execute_sdwa_integer32` on an SDWA encoding (after the staging writes `pre`): nothing
for an empty `EXEC & vgpr_write_mask`; the sources (`names`) on that mask; the entry with the CU
flags and no modifiers (SDWA clamp is not forwarded); an error code reports
`UnsupportedOperandValue`; without a failure, `sdwaPublishP` on the mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:933-1001 @ e74d2436 -/
def sdwaInteger32 (c : WaveConfig) (w : Decode.Sdwa) (name : String) (m : Mirror)
    (pre : List Write) (dst : Opnd) (srcs : List Opnd) (names : List String) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := pre }
  let (vs, rs) ← liftRd (readInputsP c mask srcs)
  let out? ← callMirror name m
    (kernelFrame c.arithmeticFlags 0 mask (("d", .ofVgprs (zeroVgprs 1)) :: frameOps names vs))
  let ws := pre ++ rs ++ (if out?.isNone then [.error .unsupportedOperandValue] else [])
  if failed ws then return { writes := ws }
  match out? with
  | none => return { writes := ws }
  | some out =>
    let (ww, _) ← liftRd (sdwaPublishP c w dst mask (outLane out "d"))
    return { writes := ws ++ ww }

/-- The SDWA branch of `execute_move32`: nothing for an empty `EXEC & vgpr_write_mask`; the
source on that mask; nothing more after a failure; `rj_arith_v_mov_b32_w64` (CU flags, no
modifiers); an error code reports `UnsupportedOperandValue`; otherwise `sdwa::write_lane` on the
mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1086-1117 @ e74d2436 -/
def sdwaMove32 (c : WaveConfig) (w : Decode.Sdwa) (pre : List Write) (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := pre }
  let (a, ra) ← liftRd (vectorInput32P c src mask)
  if failed (pre ++ ra) then return { writes := pre ++ ra }
  let out? ← callMirror "rj_arith_v_mov_b32_w64" Api.rj_arith_v_mov_b32_w64
    (kernelFrame c.arithmeticFlags 0 mask [("d", .ofVgprs (zeroVgprs 1)), ("a", lanesOp a)])
  match out? with
  | none => return { writes := pre ++ ra ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ww ← liftRd (sdwaWriteLanesP c w dst mask (outLane out "d"))
    return { writes := pre ++ ra ++ ww }

/-- The SDWA branch of `execute_screen_partition`: as `sdwaMove32` on EXEC (not narrowed by the
write mask) with the screen-partition entry.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1125-1152 @ e74d2436 -/
def sdwaScreen (c : WaveConfig) (w : Decode.Sdwa) (name : String) (m : Mirror) (pre : List Write)
    (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := pre }
  let (a, ra) ← liftRd (vectorInput32P c src exec)
  if failed (pre ++ ra) then return { writes := pre ++ ra }
  let out? ← callMirror name m
    (kernelFrame c.arithmeticFlags 0 exec [("d", .ofVgprs (zeroVgprs 1)), ("a", lanesOp a)])
  match out? with
  | none => return { writes := pre ++ ra ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ww ← liftRd (sdwaWriteLanesP c w dst exec (outLane out "d"))
    return { writes := pre ++ ra ++ ww }

/-- `execute_saturating_pack_sdwa`: nothing for an empty EXEC; the source on EXEC; nothing more
after a failure; the entry on `EXEC & vgpr_write_mask` (CU flags, no modifiers); an error code
reports `UnsupportedOperandValue`; otherwise `sdwa::write_lane` on that mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1052-1082 @ e74d2436 -/
def sdwaSatPack (c : WaveConfig) (w : Decode.Sdwa) (name : String) (m : Mirror) (pre : List Write)
    (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := pre }
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  let (a, ra) ← liftRd (vectorInput32P c src exec)
  if failed (pre ++ ra) then return { writes := pre ++ ra }
  let out? ← callMirror name m
    (kernelFrame c.arithmeticFlags 0 mask [("d", .ofVgprs (zeroVgprs 1)), ("a", lanesOp a)])
  match out? with
  | none => return { writes := pre ++ ra ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ww ← liftRd (sdwaWriteLanesP c w dst mask (outLane out "d"))
    return { writes := pre ++ ra ++ ww }

/-- The SDWA branch of `execute_conditional<false>` (the caller returned on an empty EXEC): A on
the EXEC lanes the condition clears, B on those it sets; the entry with EXEC; an error code
reports `UnsupportedOperandValue`; without a failure, `sdwa::write_lane` on EXEC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:415-451 @ e74d2436 -/
def sdwaConditional (c : WaveConfig) (w : Decode.Sdwa) (name : String) (m : Mirror)
    (mods : BitVec 64) (pre : List Write) (dst a b : Opnd) (cond : BitVec 64) : Body := do
  let exec ← liftRd (execMaskP c)
  let (va, wa) ← liftRd (vectorInput32P c a (exec &&& ~~~cond))
  let (vb, wb) ← liftRd (vectorInput32P c b (exec &&& cond))
  let out? ← callMirror name m
    (kernelFrame c.arithmeticFlags mods exec
      [("d", .ofVgprs (zeroVgprs 1)), ("a", lanesOp va), ("b", lanesOp vb),
       ("condition", .ofWord cond)])
  match out? with
  | none => return { writes := pre ++ wa ++ wb ++ [.error .unsupportedOperandValue] }
  | some out =>
    if failed (pre ++ wa ++ wb) then return { writes := pre ++ wa ++ wb }
    let ww ← liftRd (sdwaWriteLanesP c w dst exec (outLane out "d"))
    return { writes := pre ++ wa ++ wb ++ ww }

/-- `execute_sdwa_carry32`: A and B on EXEC; the entry with EXEC and the carry-in `cin` (reads
`rs`); an error code reports `UnsupportedOperandValue`; without a failure, `sdwaPublishP` on
`EXEC & vgpr_write_mask` (when not empty; a failed view store returns), then the carry-out
commit.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:761-823 @ e74d2436 -/
def sdwaCarry32 (c : WaveConfig) (w : Decode.Sdwa) (name : String) (m : Mirror) (mods : BitVec 64)
    (pre : List Write) (dst a b : Opnd) (cin : BitVec 64) (rs : List Write)
    (commit : BitVec 64 → Rd (List Write)) : Body := do
  let exec ← liftRd (execMaskP c)
  let (va, wa) ← liftRd (vectorInput32P c a exec)
  let (vb, wb) ← liftRd (vectorInput32P c b exec)
  let out? ← callMirror name m
    (kernelFrame c.arithmeticFlags mods exec
      [("d", .ofVgprs (zeroVgprs 1)), ("a", lanesOp va), ("b", lanesOp vb),
       ("input_carry", .ofWord cin)])
  let ws := pre ++ rs ++ wa ++ wb ++ (if out?.isNone then [.error .unsupportedOperandValue] else [])
  if failed ws then return { writes := ws }
  match out? with
  | none => return { writes := ws }
  | some out =>
    let wm ← liftRd (vgprWriteMaskP c)
    let mask := exec &&& wm
    let (ww, bulk) ← liftRd (if mask == 0 then pure ([], false)
      else sdwaPublishP c w dst mask (outLane out "d"))
    if bulk && failed (ws ++ ww) then return { writes := ws ++ ww }
    let cw ← liftRd (commit (outMask out "carry"))
    return { writes := ws ++ ww ++ cw }

/-- `sdwa_float_modifiers`: OMOD and CLAMP as rj-arith instruction flags.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:65-74 @ e74d2436 -/
def sdwaFloatMods (w : Decode.Sdwa) : BitVec 64 :=
  BitVec.ofNat 64 (w.omod * aluOmod2.toNat) ||| (if w.clamp then aluClamp else 0)

/-- Whether the recorded word `v` of a lane SDWA write (byte mask `m` over the old word `old`)
is the placement of a float result the mirror allows: the placed field of `v` (`dst_sel`) put in
place of the low bits of the replay's result `u` must give an allowed result (`laneOk`), whose
placement (`sdwa_dst_merge`, the masked write over `old`) is `v`. A byte or word selection shows
low bits of a NaN payload, which the comparator cannot judge on the placed word alone. A model
allowance (`RjIsa.Exec.Allow`), outside the glue's provenance scope. -/
def _root_.RjIsa.Exec.DppSdwa.sdwaPlacedOk (out : MirrorOut) (w : Decode.Sdwa)
    (u old m : BitVec 32) (l : Nat) (v : BitVec 32) : Bool :=
  let (shift, width) := if w.dstSel ≤ 3 then (w.dstSel * 8, 8) else ((w.dstSel % 2) * 16, 16)
  let field : BitVec 32 := BitVec.ofNat 32 (2 ^ width - 1)
  let u' := (u &&& ~~~field) ||| ((v >>> shift) &&& field)
  laneOk out "d" 0 l u' && v == ((old &&& ~~~m) ||| (dstMerge u' 0 w.dstSel w.dstUnused &&& m))

/-- The NaN allowances of the SDWA lane writes `ws` of the float result lanes `u` of output `d`:
a whole-word result (`dst_sel` DWORD) the entry's (`allowOf`), a byte or word selection one per
written VGPR word (`sdwaPlacedOk`, over the word before the write). A model allowance, outside
the glue's provenance scope. -/
def _root_.RjIsa.Exec.DppSdwa.sdwaAllowP (out : MirrorOut) (w : Decode.Sdwa)
    (u : Nat → BitVec 32) (ws : List Write) : Rd (List Allow) :=
  if w.dstSel == 6 then pure (allowOf out "d" ws) else go ws
where
  go : List Write → Rd (List Allow)
    | [] => pure []
    | .bits (.vgpr r l) m _ :: ws => do
      let old ← getCell (.vgpr r l)
      let rest ← go ws
      pure ({ cell := .vgpr r l, ok := Exec.DppSdwa.sdwaPlacedOk out w (u l) old m l } :: rest)
    | _ :: ws => go ws

/-- The SDWA branch of `execute_sdwa_binary32` (`execute_float_binary32_with_writer`, no
Compatibility MUL staging; the caller returned on an empty EXEC): the guest FP controls added to
the flags; both sources on EXEC; nothing more after a failure; the entry with `modifiers |
SDWA | OMOD/CLAMP` on `EXEC & vgpr_write_mask` (an empty mask only validates); an error code
reports `UnsupportedOperandValue`; otherwise `sdwa::write_lane` on the mask and, without a
failure, the reported causes into TRAPSTS and the pending ALU causes; the NaN allowances of
the placed results (`sdwaAllowP`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_sdwa_binary_exec.h:14-41 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:633-690 @ e74d2436 -/
def sdwaFloatBinary32 (c : WaveConfig) (w : Decode.Sdwa) (name : String) (m : Mirror)
    (mods : BitVec 64) (pre : List Write) (dst lhs rhs : Opnd) (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := pre }
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode c.arithmeticFlags rdna3
  let (a, wa) ← liftRd (vectorInput32P c lhs exec)
  let (b, wb) ← liftRd (vectorInput32P c rhs exec)
  let rs := pre ++ wa ++ wb
  if failed rs then return { writes := rs }
  let mods := mods ||| aluSdwa ||| sdwaFloatMods w
  let out? ← callMirror name m
    (.complete flags (some mods) (some mask.toNat)
      [("d", .ofVgpr (vgprOf fun _ => 0)), ("a", lanesOp a), ("b", lanesOp b),
       ("trapsts", .ofWord (0 : BitVec 32))])
  match out? with
  | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ww ← liftRd (sdwaWriteLanesP c w dst mask (outLane out "d"))
    if failed ww then return { writes := rs ++ ww }
    let causes := outStatus out "trapsts"
    let allow ← liftRd (Exec.DppSdwa.sdwaAllowP out w (outLane out "d") ww)
    return { writes := rs ++ ww ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
             causes, allow }

end RjIsa.Glue.DppSdwa
