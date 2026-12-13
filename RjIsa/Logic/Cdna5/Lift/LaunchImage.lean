-- SPDX-License-Identifier: MIT
import RjIsa.Launch
import RjIsa.Verify.MachineMem

/-!
# Launch image and launch: symbolic lemmas

Facts about `RjIsa.Launch` that hold for symbolic kernarg bytes and symbolic buffers. The kernel
cannot evaluate `LaunchImage.byte` at a symbolic address (it branches on `base ≤ a`), and it
cannot evaluate the buffer filter of `loadLaunch` on a buffer of symbolic size. These lemmas do
those steps by proof:

* `byte_push_of_not_mem`, `byte_append_*`: a segment written later that does not cover a byte
  does not change it;
* `codePages_push_noncode`: a segment that is not code adds no code page;
* `legacyLayout_runOf?`, `dataOk_legacy`: in the legacy layout every address below `2^64` is
  mapped read-write; a byte off the code pages is `DataOk` for reads and writes;
* `loadLaunch_raw_one`: `loadLaunch` on raw kernarg bytes and one buffer, from the facts about the
  code object (which a caller proves by evaluation, as they do not depend on the kernarg bytes
  or the buffer);
* `launch_of_loaded`: `launch` from `loadLaunch`, admission and dispatch.
-/

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Launch RjIsa.Mem
open RjIsa.Verify.MachineMem (DataOk)

/-! ## Extraction -/

/-- The value of an `Except`, `d` on an error. -/
def getOk {ε α : Type} (e : Except ε α) (d : α) : α :=
  match e with
  | .ok a => a
  | .error _ => d

theorem eq_ok_getOk {ε α : Type} {e : Except ε α} (d : α) (h : e.isOk = true) :
    e = .ok (getOk e d) := by
  cases e with
  | error => simp [Except.isOk, Except.toBool] at h
  | ok a => rfl

theorem eq_some_getD {α : Type} {o : Option α} (d : α) (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o with
  | none => simp at h
  | some a => rfl

/-! ## Slices -/

theorem byteAt_slice {b : ByteArray} {o n i : Nat} (hi : i < n) (hb : o + n ≤ b.size) :
    byteAt (RjIsa.Launch.slice b o n) i = byteAt b (o + i) := by
  have h1 : i < (b.extract o (o + n)).size := by simp; omega
  have h2 : o + i < b.size := by omega
  simp only [byteAt, RjIsa.Launch.slice]
  rw [getElem?_pos (b.extract o (o + n)) i h1, getElem?_pos b (o + i) h2, ByteArray.getElem_extract]

theorem slice_size {b : ByteArray} {o n : Nat} (h : o + n ≤ b.size) :
    (RjIsa.Launch.slice b o n).size = n := by
  simp only [RjIsa.Launch.slice, ByteArray.size_extract]
  omega

/-! ## Image bytes -/

/-- The segment's written bytes cover `a`. -/
def Covers (s : Segment) (a : Nat) : Prop := s.base ≤ a ∧ a < s.base + s.bytes.size

theorem byte_push_of_not_mem (segs : Array Segment) (s : Segment) (a : Nat) (h : ¬ Covers s a) :
    ({ segments := segs.push s } : LaunchImage).byte a = ({ segments := segs } : LaunchImage).byte a := by
  simp only [LaunchImage.byte]
  rw [Array.findRev?_push_of_neg]
  simpa [Covers] using h

theorem byte_push_of_mem (segs : Array Segment) (s : Segment) (a : Nat) (h : Covers s a) :
    ({ segments := segs.push s } : LaunchImage).byte a =
      BitVec.ofNat 8 (byteAt s.bytes (a - s.base)) := by
  simp only [LaunchImage.byte]
  rw [Array.findRev?_push_of_pos (by simp [h.1, h.2])]

/-- Two images agree on `n` bytes from `a`: their `read`s agree. -/
theorem read_congr {img img' : LaunchImage} {a n : Nat}
    (h : ∀ i, i < n → img.byte (a + i) = img'.byte (a + i)) : img.read a n = img'.read a n := by
  simp only [LaunchImage.read]
  congr 1
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Array.getElem_range]
  rw [h i (by simpa using h1)]

/-! ## Code pages -/

theorem codePages_push_noncode (segs : Array Segment) (s : Segment) (h : s.code = false) :
    ({ segments := segs.push s } : LaunchImage).codePages =
      ({ segments := segs } : LaunchImage).codePages := by
  simp [LaunchImage.codePages, Array.toList_push, List.foldl_append, h]

/-! ## The legacy layout -/

theorem legacyLayout_runOf? (img : LaunchImage) {x : Nat} (hx : x < 2 ^ 64) :
    img.legacyLayout.runOf? x =
      some { base := 0, pages := 2 ^ 64 / LaunchImage.pageBytes, perm := { executable := true } } := by
  simp [Layout.runOf?, LaunchImage.legacyLayout, LaunchImage.pageBytes]
  omega

theorem legacyLayout_isCode (img : LaunchImage) (x : Nat) :
    img.legacyLayout.isCode x = img.codePages.contains (x - x % 4096) := rfl

/-- A byte below `2^64` off the code pages is `DataOk` in the legacy layout, for any access
kind but `execute`. -/
theorem dataOk_legacy (img : LaunchImage) {k : AccessKind} (hk : k ≠ .execute) {x : Nat}
    (hx : x < 2 ^ 64) (hc : img.codePages.contains (x - x % 4096) = false) :
    DataOk img.legacyLayout k x := by
  refine ⟨⟨_, legacyLayout_runOf? img hx, ?_⟩, hc⟩
  cases k <;> simp_all [Perm.allows]

/-! ## `loadLaunch` with raw kernarg bytes and one buffer -/

/-- The kernel's metadata entry, as `loadLaunch` finds it. -/
def entryOf (co : CodeObject) (kernel : String) : Option MdValue :=
  match parseMetadata co.image with
  | .ok root => kernelMetadata? root kernel
  | .error _ => none

/-- The kernarg segment of raw bytes `kb` at `K`. -/
def kernargSeg (K : Nat) (kb : ByteArray) : Segment :=
  { name := "kernarg", base := K, bytes := kb, size := kb.size }

/-- The first buffer segment. -/
def bufferSeg (A : Nat) (buf : ByteArray) : Segment :=
  { name := s!"buffer[{0}]", base := A, bytes := buf, size := buf.size }

/-- The image of a launch with code segments `codeSegs`, kernarg bytes `kb` at `K` and one
buffer. -/
def imageOf (codeSegs : Array Segment) (K : Nat) (kb : ByteArray) (A : Nat) (buf : ByteArray) :
    LaunchImage :=
  { segments := (codeSegs.push (kernargSeg K kb)).push (bufferSeg A buf) }

/-- What `loadLaunch` returns for raw kernarg bytes `kb` and the one buffer `(A, buf)`. -/
def loadedOf (i : LaunchInputs) (cos : Array CodeObject) (co : CodeObject)
    (codeSegs : Array Segment) (kb : ByteArray) (A : Nat) (buf : ByteArray) : Loaded :=
  let kernelObject := (i.codeBase + co.kdOffset i.kernel) % 2 ^ 64
  let img := imageOf codeSegs i.kernargAddress kb A buf
  { targetObjects := (codeObjectsFor cos i.device.arch).size, codeObject := co,
    kdOffset := co.kdOffset i.kernel, kernelObject := kernelObject,
    kdBytes := ({ segments := codeSegs } : LaunchImage).read kernelObject 64,
    kd := KernelDescriptor.decode (img.read kernelObject 64),
    metadata := parseMetadata co.image, kernelEntry := entryOf co i.kernel, kernarg := kb,
    image := img,
    packet := { setup := i.setupDims, workgroupSize := i.workgroup, gridSize := i.grid,
                privateSegmentSize := i.privateSegmentSize,
                groupSegmentSize := i.groupSegmentSize, kernelObject := kernelObject,
                kernargAddress := i.kernargAddress } }

theorem loadLaunch_raw_one (i : LaunchInputs) {cos : Array CodeObject} {co : CodeObject}
    {codeSegs : Array Segment} {kb buf : ByteArray} {A : Nat}
    (hcheck : i.check = .ok ())
    (harch : i.device.arch = .gfx1250)
    (hparse : parseExecutable i.codeObject = .ok cos)
    (hco : (codeObjectsFor cos i.device.arch)[0]? = some co)
    (hkd : co.kdOffset i.kernel ≠ 0)
    (hload : loadToMemory co i.codeBase = some codeSegs)
    (hk : i.kernarg = .raw kb) (hkb : kb.size ≠ 0)
    (halign : i.kernargAddress % kernargAlign (entryOf co i.kernel) = 0)
    (hbuf : i.buffers = [(A, buf)]) (hbs : buf.size ≠ 0) (hcl : i.cluster = none) :
    loadLaunch i = .ok (loadedOf i cos co codeSegs kb A buf) := by
  have hg : (i.device.arch == .gfx950 || i.device.arch == .gfx1250) = true := by simp [harch]
  rcases hmd : parseMetadata co.image with _ | root <;> simp only [entryOf, hmd] at halign <;>
  simp [loadLaunch, hcheck, hg, hparse, hco, hkd, hload, hk, hkb, hbuf, hbs, hcl, halign, hmd, bind,
    Except.bind, pure, Except.pure, Except.mapError, buildKernarg, loadedOf, imageOf, kernargSeg,
    bufferSeg, entryOf]

/-! ## `launch` -/

theorem launch_of_loaded (i : LaunchInputs) {l : Loaded} {e : DispatchEntry}
    (hl : loadLaunch i = .ok l) (harch : i.device.arch = .gfx1250)
    (he : admitGfx1250 i.device l.packet l.kd = .ok e) (hpriv : e.privateSegmentFixedSize = 0)
    (hv : (e.config i.device).Valid) (hd : (dispatchWavesOn i.device e l.image).2.2 = none) :
    launch i = .ok
      { device := i.device, loaded := l, entry := e, config := e.config i.device,
        valid := hv, placements := (dispatchWavesOn i.device e l.image).1,
        waves := (dispatchWavesOn i.device e l.image).2.1, image := l.image } := by
  have hg : (i.device.arch == .gfx1250) = true := by simp [harch]
  rcases hdw : dispatchWavesOn i.device e l.image with ⟨p, w, err⟩
  obtain rfl : err = none := by rw [hdw] at hd; exact hd
  simp [launch, hl, Loaded.admit, hg, he, hpriv, hv, hdw, bind, Except.bind, pure, Except.pure,
    Except.mapError]

end RjIsa.Logic.Cdna5.Lift
