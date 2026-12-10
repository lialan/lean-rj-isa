-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.FlatSpec
import RjIsa.Mem.Cdna5.TensorRun
import RjIsa.Mem.Cdna5.Cluster

/-!
# cdna5 VGLOBAL / VFLAT / VSCRATCH / VIMAGE checks (p8-mem2)

Small evaluated facts about the p8-mem2 models; the O1 replay (`isatest_o1_mem_cdna5`, the
family evidence) is the native check.

* **Descriptor tables** (`RjIsa.Mem.Cdna5.FlatSpec`): 84 VGLOBAL, 61 VFLAT and 24 VSCRATCH
  classes, each with its descriptor; the segment of each table; every form's memory body (`mem`,
  VFLAT's `memAt`).
* **Private FLAT addresses** (`Flat.encodedLaneTranslate`): a lane-encoded address within 4 GiB
  of the scratch base is swizzled into its lane's dword-interleaved backing; without a scratch
  lane size, or past 4 GiB, it is unchanged.
* **Tensor DMA** (`RjIsa.Mem.Cdna5.Tensor`): a 4x2 tile of dwords over a 3x1 tensor walks three
  in-bounds elements, then out-of-bounds ones; LDS bytes past the allocation end are dropped; the
  failure checks (count 2, too many gather indices, an atomic-barrier cell past the window, more
  than `kMaxMaterializedElements` elements).
* **Cluster multicast** (`RjIsa.Mem.Cdna5.Cluster`): a cluster of one completes directly; a
  multicast is deferred with the `lds_targets` call; delivery writes the issuing workgroup's LDS
  only when the mask selects its rank.
-/

namespace RjIsa.Verify.Cdna5Mem2

open RjIsa.Mem.Cdna5

/-! ## Descriptor tables -/

#guard Flat.vglobalClasses.length == 84 && Flat.vflatClasses.length == 61 &&
  Flat.vscratchClasses.length == 24
#guard Flat.vglobalClasses.all fun c => ((Flat.vglobal c).map (·.seg)) == some .global
#guard Flat.vflatClasses.all fun c => ((Flat.vflat c).map (·.seg)) == some .flat
#guard Flat.vscratchClasses.all fun c => ((Flat.vscratch c).map (·.seg)) == some .scratch
-- Every form has its memory body: VGLOBAL, VSCRATCH and the tensor DMA at register level
-- (`mem`), VFLAT on the state (`memAt`).
#guard (Flat.vglobalClasses ++ Flat.vscratchClasses).all fun c =>
  (((Flat.vglobal c).orElse fun _ => Flat.vscratch c).map fun s =>
    (Flat.Spec.form s).mem.isSome && (Flat.Spec.form s).memAt.isNone) == some true
#guard Flat.vflatClasses.all fun c =>
  ((Flat.vflat c).map fun s => (Flat.Spec.form s).memAt.isSome) == some true
#guard (Tensor.form false).mem.isSome && (Tensor.form true).mem.isSome
-- The cluster multicast loads (1614-1617) are the async loads that force the L1 bypass.
#guard [1614, 1615, 1616, 1617].all fun c =>
  ((Flat.vglobal c).map fun s => s.cluster && s.forceL1Bypass) == some true

/-! ## Private FLAT addresses -/

-- Lane 3, private byte 0x10 of a wave32: dword 4 of the lane-interleaved backing.
#guard Flat.encodedLaneTranslate 32 4 0x200000000 (0x200000010 + 3 * 2 ^ 52) ==
  some (0x200000000 + 4 * 128 + 3 * 4)
#guard Flat.encodedLaneTranslate 32 0 0x200000000 (0x200000010 + 3 * 2 ^ 52) == none
#guard Flat.encodedLaneTranslate 32 4 0x200000000 (0x300000000 + 3 * 2 ^ 52) == none

/-! ## Tensor DMA -/

/-- A dense dword tile: `tile0 x tile1` over a `tensor0 x tensor1` tensor, row stride 4, at
global 0x1000 and descriptor LDS offset 0x100 (`d0w0`: group 0 word 0, the count and gather bits;
`d1w0`: group 1 word 0, the element size and mode bits; `d1w1`: the barrier address). -/
def tdesc (tile0 tile1 tensor0 tensor1 : Nat) (d0w0 : BitVec 32 := 1)
    (d1w0 : BitVec 32 := 0x00020000) (d1w1 : BitVec 32 := 0) (valid : Nat := 0) :
    Tensor.Desc :=
  Tensor.Desc.parse
    { d0 := #v[d0w0, 0x100, 0x1000, 0],
      d1 := #v[d1w0, d1w1 + BitVec.ofNat 32 (tensor0 % 2 ^ 16 * 2 ^ 16),
        BitVec.ofNat 32 (tensor0 / 2 ^ 16 + tensor1 % 2 ^ 16 * 2 ^ 16),
        BitVec.ofNat 32 (tensor1 / 2 ^ 16 + tile0 * 2 ^ 16), BitVec.ofNat 32 (tile1 + valid), 4, 0,
        0] }

#guard (tdesc 4 2 3 1).rank == 2 && (tdesc 4 2 3 1).elemSize == 4 &&
  (tdesc 4 2 3 1).elementCount == some 8 && (tdesc 4 2 3 1).prepares false 0 0x10000
-- Row 0 holds three in-bounds elements, row 1 is past tensor_dims[1]; the allocation ends at
-- 0x10A, so the third element keeps two bytes and the rest none.
#guard ((tdesc 4 2 3 1).elements 0 0x10A).map (fun e => (e.inBounds, e.global, e.kept)) ==
  #[(true, 0x1000, 4), (true, 0x1004, 4), (true, 0x1008, 2), (false, 0, 0), (false, 0, 0),
    (false, 0, 0), (false, 0, 0), (false, 0, 0)]
-- Count 2 is unsupported.
#guard !(tdesc 4 2 3 1 (d0w0 := 2)).prepares false 0 0x10000
-- More than 2^20 elements.
#guard !(tdesc 1024 1025 1024 1025).prepares false 0 0x10000
-- An atomic-barrier cell at 0x100 needs 8 bytes of the window.
#guard !(tdesc 4 2 3 1 (d1w0 := 0x00060000) (d1w1 := 0x20)).prepares false 0 0x104
#guard (tdesc 4 2 3 1 (d1w0 := 0x00060000) (d1w1 := 0x20)).prepares false 0 0x108
-- Gather: at most 16 16-bit or 8 32-bit row indices.
#guard (tdesc 4 0 3 1 (d0w0 := 0x80000001) (valid := 16)).prepares false 0 0x10000
#guard !(tdesc 4 0 3 1 (d0w0 := 0x80000001) (valid := 17)).prepares false 0 0x10000
#guard !(tdesc 4 0 3 1 (d0w0 := 0xC0000001) (valid := 9)).prepares false 0 0x10000
-- The same tile as a request: a store snapshots the three in-bounds elements' LDS bytes (zeros
-- for the rest); a load's commit writes all eight elements at 0x100 from its payload (zeros
-- before any access).
def tq : TensorReq :=
  { d0 := #v[1, 0x100, 0x1000, 0], d1 := #v[0x00020000, 0x00030000, 0x00010000, 0x00040000, 2, 4, 0, 0] }
def tlds : Array (BitVec 8) := (Array.range 0x200).map (BitVec.ofNat 8 ·)

#guard (Tensor.start { tq with store := true } 0 0x200 tlds).payload ==
  tlds.extract 0x100 0x10C ++ Array.replicate 20 0
#guard
  let t := Tensor.start tq 0 0x200 tlds
  t.elems.size == 8 && Tensor.commitLds t tlds == RjIsa.Mem.writeAt tlds 0x100 (Array.replicate 32 0)

/-! ## Cluster multicast -/

/-- A two-lane dword cluster load with mask `mask`, LDS addresses 0x10 and 0x14. -/
def creq (mask : Nat) : VectorReq :=
  { VectorReq.init .global with
    clusterMulticast := true, clusterMcastMask := BitVec.ofNat 32 mask, numElems := 1,
    elemSize := 4, wfSize := 32, laneMask := 0b11, ldsPerLaneAddr := true,
    perLaneLdsAddr := Vector.ofFn fun l =>
      if l.val < 2 then BitVec.ofNat 32 (0x10 + 4 * l.val) else 0xFFFFFFFF }

/-- Every rank the mask selects below the size, rank `me` on this compute unit. -/
def ctargets (me size mask : Nat) : List Cluster.Target :=
  (List.range size).filterMap fun r =>
    if mask &&& Cluster.rankMask r == 0 then none
    else some { cu := if r == me then .self else .none, wgId := if r == me then 0 else 0x100 + r,
                ldsBase := 0, rank := r }

def cresp : Array (BitVec 8) := (Array.range (32 * 4)).map (BitVec.ofNat 8 ·)
def clds : Array (BitVec 8) := Array.replicate 0x40 0

#guard Cluster.rankMask 3 == 8 && Cluster.rankMask 16 == 0
-- A cluster of one completes directly: lanes 0 and 1 write their dwords.
#guard match Cluster.complete (creq 0b1011) ⟨0, 0, 0, 1⟩ (some (ctargets 0 1)) cresp clds with
  | (.direct l, []) => l == RjIsa.Mem.writeAt clds 0x10 ((Array.range 8).map (BitVec.ofNat 8 ·))
  | _ => false
-- Rank 1 of 4, mask 0b1011: deferred after one lds_targets call returning three targets; the
-- delivery writes eight bytes.
#guard match Cluster.complete (creq 0b1011) ⟨0, 0, 1, 4⟩ (some (ctargets 1 4)) cresp clds with
  | (.deferred t, [(0b1011, 3)]) => t.sourceRankSelected && (t.deliver clds).2.1 == 8
  | _ => false
-- Rank 2 of 4, mask 0b1011: deferred, and the delivery writes nothing.
#guard match Cluster.complete (creq 0b1011) ⟨0, 0, 2, 4⟩ (some (ctargets 2 4)) cresp clds with
  | (.deferred t, [(0b1011, 3)]) => !t.sourceRankSelected && t.deliver clds == (clds, 0, none)
  | _ => false

end RjIsa.Verify.Cdna5Mem2
