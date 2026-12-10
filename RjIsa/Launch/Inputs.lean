-- SPDX-License-Identifier: MIT
import RjIsa.State.Config
import RjIsa.Launch.Metadata
import RjIsa.Launch.Descriptor

/-!
# Launch inputs and the kernarg segment

`LaunchInputs` is everything one kernel launch depends on (`docs/launch.md`, "Launch inputs"): the
code object bytes, the kernel name, the grid and workgroup sizes and dimension count, where the
code object, the kernarg segment and the buffers go, the kernarg contents (raw bytes, or explicit
arguments plus the hidden-argument rule), the dynamic group and private segment sizes, the
device (`DeviceConfig`: the mi350x defaults, or `DeviceConfig.mi455x` for gfx1250) and, on
gfx1250, an optional cluster shape.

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
  /-- The CUs' flat apertures (`SoC::set_apertures`), copied into every wave at dispatch; 0 when
  no driver set them. -/
  sharedApertureBase : Nat := 0
  sharedApertureLimit : Nat := 0
  privateApertureBase : Nat := 0
  privateApertureLimit : Nat := 0
  deriving Repr

/-- The gfx1250 device: one XCD of the mi455x topology (2 shader engines of 16 CUs in shader
arrays of 8, each CU with 64 wave slots, 128-word SGPR and 1,024-register VGPR blocks per slot and
320 KiB of LDS), 32 scratch slots per CU (the KFD device default), the flat apertures SimulatedKfd
gives GPU 0 (LDS at 2^48, scratch at 2^49, 4 GiB each), the same arithmetic policy and harness
queue identity as `DeviceConfig`'s defaults.

Upstream: emulation/rocjitsu/configs/gfx1250_mi455x.json:33-39 @ e74d2436
Upstream: emulation/rocjitsu/configs/gfx1250_mi455x.json:84-108 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/config/kfd_device_config.h:63 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/kmd/linux/simulated_kfd.cpp:3548 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/kmd/linux/simulated_kfd.cpp:6886-6898 @ e74d2436 -/
def DeviceConfig.mi455x : DeviceConfig :=
  { arch := .gfx1250, shaderEngines := 2, cusPerShaderEngine := 16, cusPerShaderArray := 8,
    wfSlots := 64, sgprsPerWf := 128, vgprsPerWf := 1024, ldsSizeKb := 320,
    scratchSlotsPerCu := 32,
    sharedApertureBase := 0x1000000000000, sharedApertureLimit := 0x1000000000000 + 0xFFFFFFFF,
    privateApertureBase := 0x2000000000000, privateApertureLimit := 0x2000000000000 + 0xFFFFFFFF }

/-- Lanes per wave of the device's kernels (`kernel_wavefront_size`: gfx1250 is wave32 only, the
CDNA1-4 kernels wave64). -/
def DeviceConfig.waveLanes (dev : DeviceConfig) : Nat :=
  if dev.arch.family = .cdna5 then 32 else 64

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
  /-- A clustered launch (gfx1250): the AMD extended kernel dispatch packet with this cluster
  size, as the HIP runtime submits it (`--cluster` of the exporter); `none` for the standard
  packet. -/
  cluster : Option Dim3 := none

instance : Inhabited LaunchInputs := ⟨{ codeObject := .empty, kernel := "" }⟩

/-- The dimension count the packet carries. -/
def LaunchInputs.setupDims (i : LaunchInputs) : Nat := if i.dims != 0 then i.dims else 1

/-- The extended packet's cluster counts: whole workgroups per dimension over the cluster size. -/
def LaunchInputs.clusterCounts (i : LaunchInputs) (c : Dim3) : Dim3 :=
  { x := i.grid.x / i.workgroup.x / c.x, y := i.grid.y / i.workgroup.y / c.y,
    z := i.grid.z / i.workgroup.z / c.z }

/-- An input outside what the launch path represents: AQL packet field widths (16-bit workgroup
sizes, 32-bit grid sizes, segment sizes and 64-bit addresses), at most three dimensions, and
32-bit work-item and workgroup counts (rocjitsu computes them in `uint32_t`). A cluster needs a
gfx1250 device, 8-bit nonzero sizes and nonzero cluster counts that fit the extended packet
(32-bit x, 16-bit y and z; a zero count is a malformed packet, `checked_grid_size`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/aql/aql_packet_processor.cpp:26-37 @ e74d2436 -/
def LaunchInputs.check (i : LaunchInputs) : Except String Unit := do
  let w := i.workgroup
  let g := i.grid
  if w.x == 0 || w.y == 0 || w.z == 0 then throw "workgroup sizes must be nonzero"
  if w.x ≥ 2 ^ 16 || w.y ≥ 2 ^ 16 || w.z ≥ 2 ^ 16 then throw "workgroup sizes are 16-bit"
  if g.x == 0 || g.y == 0 || g.z == 0 then throw "grid sizes must be nonzero"
  if g.x ≥ 2 ^ 32 || g.y ≥ 2 ^ 32 || g.z ≥ 2 ^ 32 then throw "grid sizes are 32-bit"
  if w.prod ≥ 2 ^ 32 then throw "workgroup work-item count exceeds 32 bits"
  let wgs := ceilDivOrOne g.x w.x * ceilDivOrOne g.y w.y * ceilDivOrOne g.z w.z
  let lanes := i.device.waveLanes
  if wgs * ((w.prod + lanes - 1) / lanes) ≥ 2 ^ 32 then throw "wave count exceeds 32 bits"
  if i.dims > 3 then throw "at most 3 dimensions"
  if i.groupSegmentSize ≥ 2 ^ 32 || i.privateSegmentSize ≥ 2 ^ 32 then
    throw "segment sizes are 32-bit"
  if i.codeBase ≥ 2 ^ 64 || i.kernargAddress ≥ 2 ^ 64 then throw "addresses are 64-bit"
  if let some c := i.cluster then
    if i.device.arch.family != .cdna5 then throw "clusters need a gfx1250 device"
    if c.x == 0 || c.y == 0 || c.z == 0 || c.x ≥ 2 ^ 8 || c.y ≥ 2 ^ 8 || c.z ≥ 2 ^ 8 then
      throw "cluster sizes are 8-bit and nonzero"
    let n := i.clusterCounts c
    if n.x == 0 || n.y == 0 || n.z == 0 then throw "a cluster count is zero"
    if n.x ≥ 2 ^ 32 || n.y ≥ 2 ^ 16 || n.z ≥ 2 ^ 16 then throw "cluster counts exceed the packet"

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
