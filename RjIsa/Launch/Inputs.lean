-- SPDX-License-Identifier: MIT
import RjIsa.State.Config
import RjIsa.Launch.Metadata
import RjIsa.Launch.Descriptor

/-!
# Launch inputs and the kernarg segment

`LaunchInputs` is everything one kernel launch depends on (`docs/launch.md`, "Launch inputs"): the
code object bytes, the kernel name, the grid and workgroup sizes and dimension count, where the
code object, the kernarg segment and the buffers go, the kernarg contents (raw bytes, or explicit
arguments plus the hidden-argument rule), the dynamic group and private segment sizes, and the
device (`DeviceConfig`, the mi350x defaults).

`buildKernarg` is the kernarg convention of the launch exporter (`oracle/launch`): a zeroed segment
of the metadata's `.kernarg_segment_size` (the descriptor's `kernarg_size` without metadata), the
explicit arguments at their metadata offsets by explicit-argument index, and, with
`HiddenArgs.clr`, the hidden arguments the HIP runtime fills that a launch can know (block counts,
group sizes, remainders, grid dimensions, dynamic LDS size); every other byte is 0.
-/

namespace RjIsa.Launch

/-- Three dimensions. -/
structure Dim3 where
  x : Nat := 1
  y : Nat := 1
  z : Nat := 1
  deriving Repr, DecidableEq, Inhabited

def Dim3.prod (d : Dim3) : Nat := d.x * d.y * d.z

def Dim3.get (d : Dim3) : Fin 3 → Nat
  | 0 => d.x | 1 => d.y | 2 => d.z

/-- The simulated device: one XCD of the mi350x topology (4 shader engines of 9 CUs, each CU
with 32 wave slots, 104-word SGPR and 512-register VGPR blocks per slot and 160 KiB of LDS), the
CU arithmetic policy (Compatibility semantics, baseline host), the scratch slots per CU, and the
harness queue identity the waves record (queue 1, process 0, first packet, dispatch id 1 on
XCD 0).

Upstream: emulation/rocjitsu/configs/gfx950_mi350x.json:63-78 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/kmd/linux/sysfs.h:60 @ e74d2436 -/
structure DeviceConfig where
  arch : Arch := .gfx950
  shaderEngines : Nat := 4
  cusPerShaderEngine : Nat := 9
  cusPerShaderArray : Nat := 9
  wfSlots : Nat := 32
  sgprsPerWf : Nat := 104
  vgprsPerWf : Nat := 512
  ldsSizeKb : Nat := 160
  scratchSlotsPerCu : Nat := 32
  xccId : Nat := 0
  semantics : RjArith.Semantics := .compatibility
  hostFlags : BitVec 16 := 0
  queueId : Nat := 1
  processId : Nat := 0
  queuePacketId : Nat := 0
  dispatchId : Nat := 1
  /-- `scratch_resolver_`'s backing address for the process; 0 selects the default pool. -/
  scratchBacking : Nat := 0
  deriving Repr

/-- Hidden kernel arguments: filled as the HIP runtime does where a launch determines them
(`clr`), or left 0 (`zero`). -/
inductive HiddenArgs where
  | clr | zero
  deriving Repr, DecidableEq, Inhabited

/-- The kernarg segment: given bytes, or built from explicit arguments (explicit-argument index
and value bytes, little-endian) and the hidden-argument rule. -/
inductive KernargSpec where
  | raw (bytes : ByteArray)
  | build (args : List (Nat × ByteArray)) (hidden : HiddenArgs)

instance : Inhabited KernargSpec := ⟨.build [] .clr⟩

/-- One launch (module docstring). `dims` is the AQL `setup` dimension count; 0 means 1. -/
structure LaunchInputs where
  codeObject : ByteArray
  kernel : String
  grid : Dim3 := {}
  workgroup : Dim3 := {}
  dims : Nat := 0
  codeBase : Nat := 0x10000
  kernargAddress : Nat := 0x400000
  kernarg : KernargSpec := .build [] .clr
  buffers : List (Nat × ByteArray) := []
  groupSegmentSize : Nat := 0
  privateSegmentSize : Nat := 0
  device : DeviceConfig := {}

instance : Inhabited LaunchInputs := ⟨{ codeObject := .empty, kernel := "" }⟩

/-- The dimension count the packet carries. -/
def LaunchInputs.setupDims (i : LaunchInputs) : Nat := if i.dims != 0 then i.dims else 1

/-- An input outside what the launch path represents: AQL packet field widths (16-bit workgroup
sizes, 32-bit grid sizes, segment sizes and 64-bit addresses), at most three dimensions, and
32-bit work-item and workgroup counts (rocjitsu computes them in `uint32_t`). -/
def LaunchInputs.check (i : LaunchInputs) : Except String Unit := do
  let w := i.workgroup
  let g := i.grid
  if w.x == 0 || w.y == 0 || w.z == 0 then throw "workgroup sizes must be nonzero"
  if w.x ≥ 2 ^ 16 || w.y ≥ 2 ^ 16 || w.z ≥ 2 ^ 16 then throw "workgroup sizes are 16-bit"
  if g.x == 0 || g.y == 0 || g.z == 0 then throw "grid sizes must be nonzero"
  if g.x ≥ 2 ^ 32 || g.y ≥ 2 ^ 32 || g.z ≥ 2 ^ 32 then throw "grid sizes are 32-bit"
  if w.prod ≥ 2 ^ 32 then throw "workgroup work-item count exceeds 32 bits"
  let wgs := ceilDivOrOne g.x w.x * ceilDivOrOne g.y w.y * ceilDivOrOne g.z w.z
  if wgs * ((w.prod + 63) / 64) ≥ 2 ^ 32 then throw "wave count exceeds 32 bits"
  if i.dims > 3 then throw "at most 3 dimensions"
  if i.groupSegmentSize ≥ 2 ^ 32 || i.privateSegmentSize ≥ 2 ^ 32 then
    throw "segment sizes are 32-bit"
  if i.codeBase ≥ 2 ^ 64 || i.kernargAddress ≥ 2 ^ 64 then throw "addresses are 64-bit"

/-- Write `n` little-endian bytes of `v` at `off`, clipped to the segment (`put_le`). -/
def putLE (seg : ByteArray) (off n v : Nat) : ByteArray :=
  (List.range n).foldl (fun s k =>
    if off + k < s.size then s.set! (off + k) (v >>> (8 * k)).toUInt8 else s) seg

/-- Copy `src` (at most `n` bytes) to `off`, clipped to the segment. -/
def putBytes (seg : ByteArray) (off n : Nat) (src : ByteArray) : ByteArray :=
  (List.range (min n src.size)).foldl (fun s k =>
    if off + k < s.size then s.set! (off + k) (src[k]?.getD 0) else s) seg

/-- The value of one hidden argument under `HiddenArgs.clr`, `none` for the hidden arguments a
launch does not determine (left 0). -/
def hiddenValue (i : LaunchInputs) (kind : String) : Option Nat :=
  let dims := i.setupDims
  let gsz : Dim3 := { x := i.grid.x, y := if dims ≥ 2 then i.grid.y else 1,
                      z := if dims ≥ 3 then i.grid.z else 1 }
  let wsz : Dim3 := { x := i.workgroup.x, y := if dims ≥ 2 then i.workgroup.y else 1,
                      z := if dims ≥ 3 then i.workgroup.z else 1 }
  let perDim (base : String) (f : Nat → Nat → Nat) : Option Nat :=
    [(0 : Fin 3), 1, 2].findSome? fun d =>
      if kind == base ++ toString (Char.ofNat ('x'.toNat + d.val)) then
        some (f (gsz.get d) (wsz.get d)) else none
  (perDim "hidden_block_count_" fun g w => if w == 0 then 0 else (g + w - 1) / w) <|>
  (perDim "hidden_group_size_" fun _ w => w) <|>
  (perDim "hidden_remainder_" fun g w => if w == 0 then 0 else g % w) <|>
  (if kind == "hidden_grid_dims" then some dims else none) <|>
  (if kind == "hidden_dynamic_lds_size" then some i.groupSegmentSize else none)

/-- The kernarg segment of a launch (module docstring): `kd` supplies the size when the kernel has
no metadata entry or no `.kernarg_segment_size`. -/
def buildKernarg (i : LaunchInputs) (kd : KernelDescriptor) (entry : Option MdValue) : ByteArray :=
  match i.kernarg with
  | .raw b => b
  | .build args hidden =>
    let size := (entry.bind (·.intField? ".kernarg_segment_size")).getD kd.kernargSize
    let seg : ByteArray := ⟨Array.replicate size 0⟩
    let argList := match entry.bind (·.field? ".args") with
      | some (.arr xs) => xs.toList
      | _ => []
    let (seg, _) := argList.foldl (fun (seg, idx) arg =>
      match arg.intField? ".offset", arg.intField? ".size", arg.field? ".value_kind" with
      | some off, some sz, some (.str vk) =>
        if !vk.startsWith "hidden_" then
          let seg := match args.find? (·.1 == idx) with
            | some (_, v) => putBytes seg off sz v
            | none => seg
          (seg, idx + 1)
        else if hidden == .clr then
          match hiddenValue i vk with
          | some v => (putLE seg off sz v, idx)
          | none => (seg, idx)
        else (seg, idx)
      | _, _, _ => (seg, idx)) (seg, 0)
    seg

/-- The kernarg alignment the code object asks for: the metadata's `.kernarg_segment_align`, at
least 16 (the HSA kernarg segment alignment). -/
def kernargAlign (entry : Option MdValue) : Nat :=
  max 16 ((entry.bind (·.intField? ".kernarg_segment_align")).getD 16)

end RjIsa.Launch
