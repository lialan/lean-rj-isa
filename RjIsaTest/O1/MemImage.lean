-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.MemRecord
import RjIsaTest.O1.State

/-!
# O1 memory records: memory images

The pre- and post-images of a memory record (`docs/memory_oracle.md`, "Environment"):

* global memory: byte `a` is byte `a % 4` of `low32(splitmix64(seed + 2^62 + a / 4))` unless
  `mem.init` overrides it. The override of `a` is the entry with the greatest start `≤ a`, when
  `a` is inside it (`MemModel::initial_byte`, a `std::map::upper_bound` lookup). A `PageImage`
  holds one touched page;
* LDS: byte `o` of the CU's LDS is byte `o % 4` of `low32(splitmix64(seed + 2^63 + o / 4))`,
  then the `mem.lds_init` entries are written in ascending offset order (later entries win,
  clipped at the LDS end; the recorder's `lds_image`).

The post-image of a boundary is the pre-image with the record's final-byte runs written
(`applyRuns`); `diffRuns` renders an image pair back to the record's runs: maximal runs of
differing bytes, split at page ends. `roundTripImages` checks both and that every run lies in a
touched page (or the LDS).

`withMem` puts the case's LDS window, scratch lane size and FLAT apertures into a `WaveState`
(`Wavefront::set_lds_base/size`, `set_scratch_lane_size`, `set_apertures`), and `memSide`
renders them back.
-/

namespace RjIsaTest.O1.Mem

open Lean RjIsa RjIsaTest.O1

def memKey : UInt64 := 0x4000000000000000
def ldsKey : UInt64 := 0x8000000000000000

/-- The background dword `w` (byte address `4 w`) of a key space. -/
def bgWord (seed key : UInt64) (w : Nat) : UInt32 := (splitmix64 (seed + key + w.toUInt64)).toUInt32

def bgByte (seed key : UInt64) (a : Nat) : UInt8 :=
  ((bgWord seed key (a / 4)) >>> (8 * (a % 4)).toUInt32).toUInt8

/-- Background bytes `[base, base + n)` of a key space; `base` and `n` multiples of 4. -/
def bgBytes (seed key : UInt64) (base n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n / 4] do
    let w := bgWord seed key (base / 4 + i)
    b := ((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8 |>.push
      (w >>> 24).toUInt8
  b

/-- The overrides are in strictly ascending start order (`std::map`). -/
def ascending (rs : Array ByteRun) : Bool :=
  (List.range (rs.size - 1)).all fun i => rs[i]!.at_ < rs[i + 1]!.at_

/-- One touched page of global memory. -/
structure PageImage where
  base : Nat
  bytes : ByteArray

/-- The pre-image of the page at `base`: background, then each override `k` over
`[start k, min (start k + size k) (start (k + 1)))`, which is the greatest-start lookup. -/
def pageInitial (seed : UInt64) (init : Array ByteRun) (pageBytes base : Nat) : PageImage :=
  Id.run do
  let mut b := bgBytes seed memKey base pageBytes
  for k in [0:init.size] do
    let e := init[k]!
    let stop := if k + 1 < init.size then min (e.at_ + e.bytes.size) init[k + 1]!.at_
      else e.at_ + e.bytes.size
    for a in [max e.at_ base:min stop (base + pageBytes)] do
      b := b.set! (a - base) e.bytes[a - e.at_]!
  { base, bytes := b }

/-- The initial CU LDS. -/
def ldsInitial (seed : UInt64) (ldsBytes : Nat) (init : Array ByteRun) : ByteArray := Id.run do
  let mut b := bgBytes seed ldsKey 0 ldsBytes
  for e in init do
    for i in [0:e.bytes.size] do
      if e.at_ + i < ldsBytes then b := b.set! (e.at_ + i) e.bytes[i]!
  b

/-- Write runs into an image that covers `[base, base + bytes.size)`; a run must lie inside. -/
def applyRuns (base : Nat) (img : ByteArray) (rs : Array ByteRun) : Except String ByteArray := do
  let mut b := img
  for r in rs do
    unless base ≤ r.at_ && r.at_ + r.bytes.size ≤ base + img.size do
      throw s!"run at {hex64 (BitVec.ofNat 64 r.at_)} (+{r.bytes.size}) is outside the image"
    for i in [0:r.bytes.size] do b := b.set! (r.at_ - base + i) r.bytes[i]!
  pure b

/-- Maximal runs where `post` differs from `pre` (same size), at `base`. -/
def diffRuns (base : Nat) (pre post : ByteArray) : Array ByteRun := Id.run do
  let n := pre.size
  let mut out : Array ByteRun := #[]
  let mut start : Option Nat := none
  for k in [0:n] do
    if pre[k]! != post[k]! then
      if start.isNone then start := some k
    else if let some s0 := start then
      out := out.push { at_ := base + s0, bytes := post.extract s0 k }
      start := none
  if let some s0 := start then
    out := out.push { at_ := base + s0, bytes := post.extract s0 n }
  out

def runsEq (a b : Array ByteRun) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) => x.at_ == y.at_ && x.bytes == y.bytes

/-- Pre-images of the touched pages, the post-images with the boundary's runs, and the round trip
of the runs; then the same for the LDS against `ldsPre`. Returns the post LDS. -/
def roundTripImages (seed : UInt64) (m : MemSetup) (b : BoundaryMem) (ldsPre : ByteArray) :
    Except String ByteArray := do
  let pb := m.layout.pageBytes
  unless pb > 0 && pb % 4 == 0 do throw s!"page size {pb}"
  unless ascending m.init && ascending m.ldsInit do throw "overrides out of order"
  let touched := b.pagesTouched
  unless (List.range (touched.size - 1)).all (fun i => touched[i]! < touched[i + 1]!) &&
      touched.all (· % pb == 0) do
    throw "pages_touched not ascending page bases"
  let mut rendered : Array ByteRun := #[]
  for base in touched do
    let pre := pageInitial seed m.init pb base
    let mine := b.pages.filter fun r => base ≤ r.at_ && r.at_ < base + pb
    let post ← applyRuns base pre.bytes mine
    rendered := rendered ++ diffRuns base pre.bytes post
  unless b.pages.all (fun r => touched.any fun base => base ≤ r.at_ && r.at_ < base + pb) do
    throw "a page run outside the touched pages"
  unless runsEq rendered b.pages do throw "page runs do not round-trip"
  let ldsPost ← applyRuns 0 ldsPre b.lds
  unless runsEq (diffRuns 0 ldsPre ldsPost) b.lds do throw "LDS runs do not round-trip"
  pure ldsPost

variable {c : WaveConfig}

/-- The case's LDS window, scratch lane size and FLAT apertures in a wave state. -/
def withMem (s : WaveState c) (m : MemSetup) : WaveState c :=
  { s with
    lds := { base := m.ldsBase, size := m.ldsSize }
    scratch := { s.scratch with
      laneSize := BitVec.ofNat 32 m.scratchLaneSize
      sharedApertureBase := BitVec.ofNat 64 m.layout.shared.1
      sharedApertureLimit := BitVec.ofNat 64 m.layout.shared.2
      privateApertureBase := BitVec.ofNat 64 m.layout.priv.1
      privateApertureLimit := BitVec.ofNat 64 m.layout.priv.2
      apertureOverride := true } }

/-- The record fields `withMem` sets, rendered from a wave state. -/
def memSide (s : WaveState c) : List (String × Json) :=
  [("lds_window", Json.mkObj [("base", .str (hex32 s.lds.base)), ("size", .str (hex32 s.lds.size))]),
   ("scratch_lane_size", toJson s.scratch.laneSize.toNat),
   ("shared_aperture", .arr #[.str (hex64 s.scratch.sharedApertureBase),
     .str (hex64 s.scratch.sharedApertureLimit)]),
   ("private_aperture", .arr #[.str (hex64 s.scratch.privateApertureBase),
     .str (hex64 s.scratch.privateApertureLimit)])]

/-- The same fields from the record's `mem`. -/
def memSideOf (j : Json) : Except String (List (String × Json)) := do
  let layout ← j.getObjVal? "layout"
  pure [("lds_window", ← j.getObjVal? "lds_window"),
    ("scratch_lane_size", ← j.getObjVal? "scratch_lane_size"),
    ("shared_aperture", ← layout.getObjVal? "shared_aperture"),
    ("private_aperture", ← layout.getObjVal? "private_aperture")]

-- Diff runs are maximal and split nowhere else.
#guard (diffRuns 16 ⟨#[1, 2, 3, 4]⟩ ⟨#[1, 9, 9, 4]⟩).map (fun r => (r.at_, r.bytes.data)) ==
  #[(17, #[9, 9])]
#guard (diffRuns 0 ⟨#[1, 2, 3]⟩ ⟨#[0, 2, 0]⟩).map (·.at_) == #[0, 2]
#guard (diffRuns 0 ⟨#[1, 2]⟩ ⟨#[1, 2]⟩).isEmpty
-- The background of the recorder (`memrec::mem_background`): little-endian bytes of the word.
#guard bgByte 0 memKey 5 == ((splitmix64 (memKey + 1)).toUInt32 >>> 8).toUInt8

end RjIsaTest.O1.Mem
