-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaunchImage

/-!
# Launch with raw kernarg bytes and a list of buffers

`RjIsa.Logic.Cdna5.Lift.loadLaunch_raw_one` is for one buffer. This file states `loadLaunch` for
raw kernarg bytes and any list of nonempty buffers (`loadLaunch_raw`):

* `bufferSegs bufs` is the array of buffer segments that `loadLaunch` writes, in list order
  (`buffer[k]` for the `k`-th buffer);
* `imageOfBufs` and `loadedOfBufs` are the image and the `Loaded` record of the launch;
* `bufferSegs_four`: for a list of four buffers, the image is the code segments, then the kernarg
  segment, then the four buffer segments, each added with `Array.push`. The byte lemmas of
  `RjIsa.Logic.Cdna5.Lift.LaunchImage` (`byte_push_of_mem`, `byte_push_of_not_mem`) then apply.
-/

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Launch RjIsa.Mem

/-- Buffer segment `k`: `buf` at `A`. -/
def bufferSegAt (k A : Nat) (buf : ByteArray) : Segment :=
  { name := s!"buffer[{k}]", base := A, bytes := buf, size := buf.size }

/-- The buffer segments of `bufs`, in list order. -/
def bufferSegs (bufs : List (Nat × ByteArray)) : Array Segment :=
  bufs.toArray.zipIdx.map fun ((a, b), k) => bufferSegAt k a b

/-- The image of a launch with code segments `codeSegs`, kernarg bytes `kb` at `K` and the
buffers `bufs`. -/
def imageOfBufs (codeSegs : Array Segment) (K : Nat) (kb : ByteArray)
    (bufs : List (Nat × ByteArray)) : LaunchImage :=
  { segments := codeSegs ++ #[kernargSeg K kb] ++ bufferSegs bufs }

/-- What `loadLaunch` returns for raw kernarg bytes `kb` and the buffers `bufs`. -/
def loadedOfBufs (i : LaunchInputs) (cos : Array CodeObject) (co : CodeObject)
    (codeSegs : Array Segment) (kb : ByteArray) (bufs : List (Nat × ByteArray)) : Loaded :=
  let kernelObject := (i.codeBase + co.kdOffset i.kernel) % 2 ^ 64
  let img := imageOfBufs codeSegs i.kernargAddress kb bufs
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

theorem loadLaunch_raw (i : LaunchInputs) {cos : Array CodeObject} {co : CodeObject}
    {codeSegs : Array Segment} {kb : ByteArray} {bufs : List (Nat × ByteArray)}
    (hcheck : i.check = .ok ())
    (harch : i.device.arch = .gfx1250)
    (hparse : parseExecutable i.codeObject = .ok cos)
    (hco : (codeObjectsFor cos i.device.arch)[0]? = some co)
    (hkd : co.kdOffset i.kernel ≠ 0)
    (hload : loadToMemory co i.codeBase = some codeSegs)
    (hk : i.kernarg = .raw kb) (hkb : kb.size ≠ 0)
    (halign : i.kernargAddress % kernargAlign (entryOf co i.kernel) = 0)
    (hbuf : i.buffers = bufs) (hbs : ∀ p ∈ bufs, p.2.size ≠ 0) (hcl : i.cluster = none) :
    loadLaunch i = .ok (loadedOfBufs i cos co codeSegs kb bufs) := by
  have hg : (i.device.arch == .gfx950 || i.device.arch == .gfx1250) = true := by simp [harch]
  have hf : bufs.filter (fun p => p.2.size != 0) = bufs :=
    List.filter_eq_self.mpr fun p hp => by simpa using hbs p hp
  rcases hmd : parseMetadata co.image with _ | root <;> simp only [entryOf, hmd] at halign <;>
  simp [loadLaunch, hcheck, hg, hparse, hco, hkd, hload, hk, hkb, hbuf, hf, hcl, halign, hmd, bind,
    Except.bind, pure, Except.pure, Except.mapError, buildKernarg, loadedOfBufs, imageOfBufs,
    kernargSeg, bufferSegs, bufferSegAt, entryOf]

/-- Four buffers: the image is the code segments, the kernarg segment and the four buffer
segments, each added with `Array.push`. -/
theorem imageOfBufs_four (codeSegs : Array Segment) (K : Nat) (kb : ByteArray)
    (a0 a1 a2 a3 : Nat) (b0 b1 b2 b3 : ByteArray) :
    imageOfBufs codeSegs K kb [(a0, b0), (a1, b1), (a2, b2), (a3, b3)] =
      { segments := ((((codeSegs.push (kernargSeg K kb)).push (bufferSegAt 0 a0 b0)).push
        (bufferSegAt 1 a1 b1)).push (bufferSegAt 2 a2 b2)).push (bufferSegAt 3 a3 b3) } := by
  have hb : bufferSegs [(a0, b0), (a1, b1), (a2, b2), (a3, b3)] =
      #[bufferSegAt 0 a0 b0, bufferSegAt 1 a1 b1, bufferSegAt 2 a2 b2, bufferSegAt 3 a3 b3] := by
    simp [bufferSegs]
  simp only [imageOfBufs, hb, LaunchImage.mk.injEq]
  apply Array.toList_inj.mp
  simp

end RjIsa.Logic.Cdna5.Lift
