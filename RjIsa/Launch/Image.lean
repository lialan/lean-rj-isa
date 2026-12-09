-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Vm
import RjIsa.Launch.Elf

/-!
# The initial memory image

What a launch writes to device memory before the first instruction, as segments in write order:

* the code object (`CodeObject::load_to_memory`): each PT_LOAD's `p_filesz` file bytes at
  `base + p_vaddr`, mapped for `p_memsz` bytes (the tail reads 0); without a PT_LOAD the whole
  image at `base`. No relocation is applied;
* the kernarg segment at its address;
* each buffer at its address;
* the scratch pool when the kernel has a private segment (all zero).

A byte belongs to the last segment whose written bytes cover it; any other byte is 0, as in
rocjitsu's sparse device memory. `LaunchImage.backing` is that function as an `RjIsa.Mem.Backing`;
`LaunchImage.layout` maps every segment's pages (read and write; code-object pages also execute)
and marks the pages of executable PT_LOADs as code; `LaunchImage.legacyLayout` maps the whole
64-bit space as rocjitsu's legacy address space does.
-/

namespace RjIsa.Launch

open RjIsa.Mem

/-- One written range: `bytes` at `base`, mapped for `size ≥ bytes.size` bytes. -/
structure Segment where
  name : String
  base : Nat
  bytes : ByteArray
  size : Nat
  perm : Perm := {}
  code : Bool := false

/-- `PF_X`. -/
def PF_X : Nat := 1

/-- `CodeObject::load_to_memory(memory, base)`: no write when `base + p_vaddr + p_memsz` overflows
64 bits for any PT_LOAD; the PT_LOAD file bytes in program-header order; the whole image when
there is no PT_LOAD.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/code_object.h:166-196 @ e74d2436 -/
def loadToMemory (co : CodeObject) (base : Nat) : Option (Array Segment) :=
  let loads := co.loads
  if loads.any (fun p => p.vaddr > 2 ^ 64 - 1 - base || p.memsz > 2 ^ 64 - 1 - base - p.vaddr) then
    none
  else if loads.isEmpty then
    if co.image.size > 2 ^ 64 - 1 - base then none
    else some #[{ name := "code_object", base, bytes := co.image, size := co.image.size,
                  perm := { executable := true }, code := true }]
  else
    some ((loads.zipIdx).map fun (p, k) =>
      { name := s!"PT_LOAD[{k}]", base := base + p.vaddr,
        bytes := if p.filesz == 0 then .empty else slice co.image p.offset p.filesz,
        size := p.memsz, perm := { executable := true }, code := p.flags &&& PF_X != 0 })

/-- `CodeObject::mem_size`: the highest `p_vaddr + p_memsz` of the PT_LOADs, the image size when
that is 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/code_object.h:144-156 @ e74d2436 -/
def CodeObject.memSize (co : CodeObject) : Nat :=
  let maxVa := co.loads.foldl (fun m p => max m ((p.vaddr + p.memsz) % 2 ^ 64)) 0
  if maxVa > 0 then maxVa else co.image.size

/-- The initial memory image of a launch: segments in write order. -/
structure LaunchImage where
  segments : Array Segment
  deriving Inhabited

namespace LaunchImage

variable (img : LaunchImage)

/-- The byte at `a`: from the last segment whose written bytes cover it, else 0. -/
def byte (a : Nat) : BitVec 8 :=
  match img.segments.findRev? (fun s => s.base ≤ a && a < s.base + s.bytes.size) with
  | some s => BitVec.ofNat 8 (byteAt s.bytes (a - s.base))
  | none => 0

/-- `n` bytes from `a`. -/
def read (a n : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i => (img.byte (a + i)).toNat.toUInt8⟩

/-- The little-endian `n`-byte value at `a`. -/
def readLE (a n : Nat) : Nat := (List.range n).foldr (fun i acc => acc * 256 + (img.byte (a + i)).toNat) 0

/-- The backing store: the image as the pre-image, nothing written yet. -/
def backing : Backing := { init := img.byte }

def pageBytes : Nat := 4096

/-- The page runs of the mapped segments. -/
def runs : List PageRun :=
  img.segments.toList.filterMap fun s =>
    if s.size == 0 then none
    else
      let first := s.base / pageBytes
      let last := (s.base + s.size - 1) / pageBytes
      some { base := first * pageBytes, pages := last - first + 1, perm := s.perm }

/-- The code pages: the pages of executable segments. -/
def codePages : List Nat :=
  img.segments.toList.foldl (fun acc s =>
    if !s.code || s.size == 0 then acc
    else
      let first := s.base / pageBytes
      let last := (s.base + s.size - 1) / pageBytes
      acc ++ ((List.range (last - first + 1)).map fun k => (first + k) * pageBytes).filter
        (!acc.contains ·)) []

/-- The declared-segment layout (module docstring). -/
def layout : Layout := { runs := img.runs, pageBytes, codePages := img.codePages }

/-- The legacy layout: every address mapped (read, write, execute), code pages as in `layout`. -/
def legacyLayout : Layout :=
  { runs := [{ base := 0, pages := 2 ^ 64 / pageBytes, perm := { executable := true } }],
    pageBytes, codePages := img.codePages }

/-- The address space a wave starts with. -/
def vm (legacy : Bool := false) : Vm :=
  { layout := if legacy then img.legacyLayout else img.layout, mem := img.backing }

end LaunchImage

end RjIsa.Launch
