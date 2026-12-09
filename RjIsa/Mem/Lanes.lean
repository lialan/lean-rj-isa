-- SPDX-License-Identifier: MIT
import RjIsa.Basic

/-!
# Per-lane access splitting

How the vector memory pipeline cuts a wave's lane accesses into backing requests
(`docs/memory.md`, "Completion"):

* `coalescedRuns` is `for_each_coalesced_lane_run`: lanes whose addresses follow each other by
  the lane stride in lane order form one run; a wave whose lanes are a permutation of disjoint
  slots is gathered in address order within a memory transaction (128 bytes, the default
  `MemoryTransactionPolicy`); a full wave of interleaved rows becomes one run per row; any proven
  overlap falls back to the lane-ordered runs.
* `gather` and `scatter` move a reordered run's bytes between the lanes' payload (lane stride
  `stride`) and the run's contiguous buffer.
* `swizzledSpans` is `for_each_swizzled_span`: the physical spans of swizzled private lanes.

Lane masks are `Nat` bit masks here (bit `l` for lane `l`) and lane addresses an `Array Nat`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/coalesced_lane_runs.h:22-357 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/coalesced_lane_runs.cpp:10-43 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:533-558 @ e74d2436
-/

namespace RjIsa.Mem.Lanes

/-- `CoalescedLaneRun`. -/
structure Run where
  address : Nat
  laneMask : Nat
  firstLane : Nat
  size : Nat
  laneOrdered : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- The default memory transaction (`kMaxMemoryTransactionBytes`). -/
def transactionBytes : Nat := 128

def maxU64 : Nat := 2 ^ 64 - 1

/-- The lanes of `mask` below `wf`, ascending. -/
def lanesOf (mask wf : Nat) : List Nat := (List.range wf).filter (mask.testBit ·)

/-- The lowest set lane of a nonzero mask. -/
def ctz (mask : Nat) : Nat := ((List.range 64).find? (mask.testBit ·)).getD 64

def addr (addrs : Array Nat) (l : Nat) : Nat := addrs.getD l 0

/-- `for_each_lane_ordered_run`: runs of consecutive lanes whose addresses advance by `stride`. -/
def laneOrderedRuns (addrs : Array Nat) (mask wf stride : Nat) : List Run :=
  let step (acc : List Run × Option Run) (l : Nat) : List Run × Option Run :=
    match acc.2 with
    | some r =>
      let last := r.firstLane + r.size / stride - 1
      if last + 1 == l && addr addrs last ≤ maxU64 - stride &&
          addr addrs l == addr addrs last + stride then
        (acc.1, some { r with laneMask := r.laneMask ||| (1 <<< l), size := r.size + stride })
      else (acc.1 ++ [r], some ⟨addr addrs l, 1 <<< l, l, stride, true⟩)
    | none => (acc.1, some ⟨addr addrs l, 1 <<< l, l, stride, true⟩)
  let (rs, cur) := (lanesOf mask wf).foldl step ([], none)
  rs ++ cur.toList

/-- `proves_lane_overlap`: the lane's slot, or the previous lane's, would end past 2^64, or the
lane's slot overlaps that of a mask lane at or below `previous`. -/
def provesLaneOverlap (addrs : Array Nat) (mask previous lane stride : Nat) : Bool :=
  let lastStart := maxU64 - (stride - 1)
  let a := addr addrs lane
  a > lastStart || addr addrs previous > lastStart ||
    (lanesOf mask (previous + 1)).any fun p =>
      let o := addr addrs p
      (if a > o then a - o else o - a) < stride

/-- `interleaved_row_mask`: for a full wave whose first `rows` lanes start rows that each fit one
transaction in ascending transactions, and whose later lanes continue their row by `stride`, the
lane mask of row 0's columns (bit per column start); 0 otherwise. -/
def interleavedRowMask (addrs : Array Nat) (rows wf stride : Nat) : Nat :=
  if rows == 0 || wf % rows != 0 then 0
  else
    let width := (wf / rows) * stride
    let t := transactionBytes
    let rowsOk := (List.range rows).all fun r =>
      addr addrs r % t + width ≤ t &&
        (r == 0 || addr addrs (r - 1) / t < addr addrs r / t)
    if !rowsOk then 0
    else
      let cols := (List.range (wf / rows)).drop 1
      let colsOk := cols.all fun k => (List.range rows).all fun r =>
        addr addrs (k * rows + r) == addr addrs ((k - 1) * rows + r) + stride
      if !colsOk then 0 else cols.foldl (fun m k => m ||| (1 <<< (k * rows))) 1

/-- The OR of lane bits. -/
def maskOf (ls : List Nat) : Nat := ls.foldl (fun m l => m ||| (1 <<< l)) 0

/-- Sorted lanes `(address, lane)`: the transaction-split runs of `for_each_reordered_lane_run`
(an operand slot that straddles a transaction): contiguous address groups cut at transaction
boundaries, sorted by lowest lane then address. -/
def splitRuns (arr : Array (Nat × Nat)) (stride : Nat) : List Run := Id.run do
  let n := arr.size
  let a (i : Nat) := (arr.getD i (0, 0)).1
  let lane (i : Nat) := (arr.getD i (0, 0)).2
  let t := transactionBytes
  let mut runs : Array Run := #[]
  let mut first := 0
  for _ in [0:n] do
    if first ≥ n then break
    let mut last := first
    for _ in [0:n] do
      if last + 1 < n && a (last + 1) - a last == stride then last := last + 1 else break
    let mut address := a first
    let mut remaining := (last - first + 1) * stride
    let mut begin := first
    for _ in [0:remaining] do
      if remaining == 0 then break
      let chunk := min remaining (t - address % t)
      for _ in [0:n] do
        if address - a begin ≥ stride then begin := begin + 1 else break
      let mut stop := begin
      for _ in [0:n] do
        if stop < last && a (stop + 1) - address < chunk then stop := stop + 1 else break
      let idx := List.range' begin (stop + 1 - begin)
      let mask := maskOf (idx.map lane)
      let ordered := address == a begin && chunk == (stop - begin + 1) * stride &&
        idx.all fun i => lane i == lane begin + (i - begin)
      runs := runs.push ⟨address, mask, lane begin, chunk, ordered⟩
      address := address + chunk
      remaining := remaining - chunk
    first := last + 1
  return runs.toList.mergeSort fun x y =>
    ctz x.laneMask < ctz y.laneMask || (ctz x.laneMask == ctz y.laneMask && x.address ≤ y.address)

/-- The runs of address-sorted lanes that stay contiguous inside one transaction. -/
def groupRuns (arr : Array (Nat × Nat)) (stride : Nat) : List Run := Id.run do
  let n := arr.size
  let a (i : Nat) := (arr.getD i (0, 0)).1
  let lane (i : Nat) := (arr.getD i (0, 0)).2
  let t := transactionBytes
  let mut runs : Array Run := #[]
  let mut first := 0
  for _ in [0:n] do
    if first ≥ n then break
    let mut last := first
    let mut mask := 1 <<< lane first
    let mut ordered := true
    for _ in [0:n] do
      if last + 1 < n && a last ≤ maxU64 - stride && a (last + 1) == a last + stride &&
          a first / t == (a (last + 1) + stride - 1) / t then
        ordered := ordered && lane (last + 1) == lane last + 1
        last := last + 1
        mask := mask ||| (1 <<< lane last)
      else break
    runs := runs.push ⟨a first, mask, lane first, (last - first + 1) * stride, ordered⟩
    first := last + 1
  return runs.toList

/-- `for_each_reordered_lane_run`: sort the lanes by address; an overlap falls back to the
lane-ordered runs; an operand straddling a transaction gives `splitRuns`; otherwise
`groupRuns`, in address order when the lanes already were, else by lowest lane. -/
def reorderedRuns (addrs : Array Nat) (mask wf stride : Nat) : List Run :=
  let lanes := (lanesOf mask wf).map fun l => (addr addrs l, l)
  let ordered := (lanes.zip (lanes.drop 1)).all fun (x, y) => x.1 ≤ y.1
  let sorted := (if ordered then lanes else lanes.mergeSort fun x y => x.1 ≤ y.1).toArray
  let n := sorted.size
  let a (i : Nat) := (sorted.getD i (0, 0)).1
  let t := transactionBytes
  let overlap := (List.range n).any fun i =>
    a i > maxU64 - (stride - 1) || (i > 0 && a i - a (i - 1) < stride)
  let split := (List.range n).any fun i => a i / t != (a i + stride - 1) / t
  if overlap then laneOrderedRuns addrs mask wf stride
  else if split then splitRuns sorted stride
  else
    let rs := groupRuns sorted stride
    if ordered then rs else rs.mergeSort fun x y => ctz x.laneMask ≤ ctz y.laneMask

/-- `for_each_coalesced_lane_run` (with the default transaction): the runs of a lane mask in
visiting order (module docstring). The full-wave strided fast path yields the same single run as
the general path and is not separate here. -/
def coalescedRuns (addrs : Array Nat) (mask wf stride : Nat) : List Run :=
  if mask % 2 ^ wf == 0 || stride == 0 then []
  else
    let full := mask % 2 ^ wf == 2 ^ wf - 1
    let ls := lanesOf mask wf
    let first := ls.headD 0
    -- The lanes after `first`, checked pairwise against the previous mask lane.
    let rec go (previous : Nat) : List Nat → Option (List Run)
      | [] => none
      | lane :: rest =>
        if addr addrs previous > maxU64 - stride || addr addrs lane < addr addrs previous + stride ||
            (lane != previous + 1 && addr addrs lane == addr addrs previous + stride) then
          let rows := lane
          let m := if full && lane > 1 && addr addrs lane == addr addrs 0 + stride then
              interleavedRowMask addrs rows wf stride else 0
          if m != 0 then
            let size := (lanesOf m wf).length * stride
            some ((List.range rows).map fun r => ⟨addr addrs r, m <<< r, r, size, false⟩)
          else if !provesLaneOverlap addrs mask previous lane stride then
            some (reorderedRuns addrs mask wf stride)
          else none
        else go lane rest
    match go first (ls.drop 1) with
    | some rs => rs
    | none => laneOrderedRuns addrs mask wf stride

/-- `gather_lane_run`: the run's bytes from the lanes' payload `src` (lane `l` at `l * stride`). -/
def gather (run : Run) (addrs : Array Nat) (src : Array (BitVec 8)) (stride wf : Nat) :
    Array (BitVec 8) := Id.run do
  let mut out := Array.replicate run.size (0 : BitVec 8)
  let whole := (lanesOf run.laneMask wf).length * stride == run.size
  for l in lanesOf run.laneMask wf do
    let a := addr addrs l
    if whole then
      for i in [0:stride] do
        out := out.setIfInBounds (a - run.address + i) (src.getD (l * stride + i) 0)
    else
      let laneOff := if run.address > a then run.address - a else 0
      let runOff := if a > run.address then a - run.address else 0
      let count := min (stride - laneOff) (run.size - runOff)
      for i in [0:count] do
        out := out.setIfInBounds (runOff + i) (src.getD (l * stride + laneOff + i) 0)
  return out

/-- `scatter_lane_run`: the run's bytes `bytes` into the lanes' payload `dst`. -/
def scatter (run : Run) (addrs : Array Nat) (bytes dst : Array (BitVec 8)) (stride wf : Nat) :
    Array (BitVec 8) := Id.run do
  let mut out := dst
  let whole := (lanesOf run.laneMask wf).length * stride == run.size
  for l in lanesOf run.laneMask wf do
    let a := addr addrs l
    if whole then
      for i in [0:stride] do
        out := out.setIfInBounds (l * stride + i) (bytes.getD (a - run.address + i) 0)
    else
      let laneOff := if run.address > a then run.address - a else 0
      let runOff := if a > run.address then a - run.address else 0
      let count := min (stride - laneOff) (run.size - runOff)
      for i in [0:count] do
        out := out.setIfInBounds (l * stride + laneOff + i) (bytes.getD (runOff + i) 0)
  return out

/-- `for_each_swizzled_span`: element-major, then lanes of `lanes` (masked per element by
`elemMasks` when present), each element cut at the swizzle unit: `(address, payload offset,
bytes)`. -/
def swizzledSpans (addrs : Array Nat) (lanes : Nat) (elemMasks : Array Nat)
    (numElems elemSize unit stride baseOffset wf : Nat) : List (Nat × Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat × Nat) := #[]
  for e in [0:numElems] do
    let mask := if elemMasks.isEmpty then lanes else elemMasks.getD e 0 &&& lanes
    for l in lanesOf mask wf do
      let base := addr addrs l
      let first := (base - baseOffset) % unit
      let mut copied := e * elemSize
      let stop := copied + elemSize
      for _ in [0:elemSize] do
        if copied ≥ stop then break
        let logical := first + copied
        let inUnit := logical % unit
        let chunk := min (stop - copied) (unit - inUnit)
        out := out.push (base - first + logical / unit * stride + inUnit,
          l * numElems * elemSize + copied, chunk)
        copied := copied + chunk
  return out.toList

/-- The address of byte `k` of a lane's texel bytes at `base` (`any_texel_byte_range`, without
element masks): `base + k`, or, for a swizzled lane, in swizzle units of `unit` bytes that lie
`stride` bytes apart, the lane's first byte at its offset in its unit after `baseOffset`. 64-bit
address arithmetic.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/texel_byte_range.h:56-86 @ e74d2436 -/
def texelByteAddr (swizzled : Bool) (unit stride baseOffset base k : Nat) : Nat :=
  if swizzled && unit != 0 then
    let first := (base + 2 ^ 64 - baseOffset % 2 ^ 64) % 2 ^ 64 % unit
    let logical := first + k
    (base + 2 ^ 64 - first + logical / unit * stride + logical % unit) % 2 ^ 64
  else (base + k) % 2 ^ 64

-- A swizzled lane's bytes continue `stride` bytes on at its unit end.
#guard (List.range 6).map (texelByteAddr true 4 64 0 2) == [2, 3, 64, 65, 66, 67]
#guard texelByteAddr false 4 64 0 2 5 == 7

-- Contiguous lanes form one run; a gap starts a new one.
#guard (coalescedRuns #[0, 4, 8, 100] 0xF 4 4).map (fun r => (r.address, r.size)) ==
  [(0, 12), (100, 4)]
-- A permutation within one transaction is gathered in address order.
#guard (coalescedRuns #[4, 0] 3 2 4).map (fun r => (r.address, r.size, r.laneOrdered)) ==
  [(0, 8, false)]

end RjIsa.Mem.Lanes
