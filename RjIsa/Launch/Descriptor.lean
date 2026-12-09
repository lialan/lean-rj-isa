-- SPDX-License-Identifier: MIT
import RjIsa.Launch.Bytes

/-!
# AMDHSA kernel descriptor

The 64-byte `kernel_descriptor_t` the command processor reads at the dispatch packet's
`kernel_object` (`read_kernel_descriptor`), its fields, and what admission derives from it on
gfx950: wave size, granulated register counts, AccVGPR base, user-SGPR count and enables, and the
initial MODE.
-/

namespace RjIsa.Launch

/-- `amdhsa::kernel_descriptor_t`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_abi.h:14-27 @ e74d2436 -/
structure KernelDescriptor where
  groupSegmentFixedSize : Nat
  privateSegmentFixedSize : Nat
  kernargSize : Nat
  /-- `kernel_code_entry_byte_offset` (signed, two's complement in 64 bits). -/
  entryOffset : BitVec 64
  rsrc3 : Nat
  rsrc1 : Nat
  rsrc2 : Nat
  codeProperties : Nat
  kernargPreload : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Decode the 64 descriptor bytes (`b` from `o`). -/
def KernelDescriptor.decode (b : ByteArray) (o : Nat := 0) : KernelDescriptor where
  groupSegmentFixedSize := u32 b o
  privateSegmentFixedSize := u32 b (o + 4)
  kernargSize := u32 b (o + 8)
  entryOffset := BitVec.ofNat 64 (u64 b (o + 16))
  rsrc3 := u32 b (o + 44)
  rsrc1 := u32 b (o + 48)
  rsrc2 := u32 b (o + 52)
  codeProperties := u16 b (o + 56)
  kernargPreload := u16 b (o + 58)

namespace KernelDescriptor

variable (kd : KernelDescriptor)

/-! Descriptor fields (`RJ_DESCRIPTOR_FIELD`: shift, width).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_abi.h:49-95 @ e74d2436 -/

def vgprGranule : Nat := bits kd.rsrc1 0 6
def sgprGranule : Nat := bits kd.rsrc1 6 4
def floatRound32 : Nat := bits kd.rsrc1 12 2
def floatRound16_64 : Nat := bits kd.rsrc1 14 2
def floatDenorm32 : Nat := bits kd.rsrc1 16 2
def floatDenorm16_64 : Nat := bits kd.rsrc1 18 2
def dx10Clamp : Nat := bits kd.rsrc1 21 1
def debugMode : Nat := bits kd.rsrc1 22 1
def ieeeMode : Nat := bits kd.rsrc1 23 1
def fp16Ovfl : Nat := bits kd.rsrc1 26 1
def wgpMode : Nat := bits kd.rsrc1 29 1
def enablePrivateSegment : Nat := bits kd.rsrc2 0 1
def userSgprCount : Nat := bits kd.rsrc2 1 5
def enableWgIdX : Nat := bits kd.rsrc2 7 1
def enableWgIdY : Nat := bits kd.rsrc2 8 1
def enableWgIdZ : Nat := bits kd.rsrc2 9 1
def enableWgInfo : Nat := bits kd.rsrc2 10 1
def enableVgprWorkitemId : Nat := bits kd.rsrc2 11 2
def accumOffsetField : Nat := bits kd.rsrc3 0 6
def kcpPrivateSegmentBuffer : Bool := bits kd.codeProperties 0 1 == 1
def kcpDispatchPtr : Bool := bits kd.codeProperties 1 1 == 1
def kcpQueuePtr : Bool := bits kd.codeProperties 2 1 == 1
def kcpKernargSegmentPtr : Bool := bits kd.codeProperties 3 1 == 1
def kcpDispatchId : Bool := bits kd.codeProperties 4 1 == 1
def kcpFlatScratchInit : Bool := bits kd.codeProperties 5 1 == 1
def kcpPrivateSegmentSize : Bool := bits kd.codeProperties 6 1 == 1
def kcpWave32 : Bool := bits kd.codeProperties 10 1 == 1
def preloadLength : Nat := bits kd.kernargPreload 0 7
def preloadOffset : Nat := bits kd.kernargPreload 7 9

/-- `gfx90a_accum_vgpr_base`: the first AccVGPR of the unified allocation, `(field + 1) * 4`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_abi.h:105-109 @ e74d2436 -/
def accumVgprBase : Nat := (kd.accumOffsetField + 1) * 4

/-- `kernel_wavefront_size` on CDNA1-4: always 64.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_scan.cpp:237-241 @ e74d2436 -/
def waveSize (_ : KernelDescriptor) : Nat := 64

/-- The VGPR request `(granule + 1) * 8` (CDNA4 descriptor granule 8 for wave64).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/isa_properties.h:113-132 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4531-4552 @ e74d2436 -/
def vgprs : Nat := (kd.vgprGranule + 1) * 8

/-- The SGPR request `(granule + 1) * 8`: CDNA4 encodes the SGPR count in the descriptor
(`sgpr_count_is_descriptor_encoded`), so the granule is always used.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:469-474 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4554 @ e74d2436 -/
def sgprs : Nat := (kd.sgprGranule + 1) * 8

/-- `initial_mode_from_compute_pgm_rsrc1` on CDNA4: round and denorm modes in MODE[7:0],
DX10_CLAMP in MODE[8], IEEE in MODE[9], DEBUG in MODE[11], FP16_OVFL in MODE[23].

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:476-551 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:663 @ e74d2436 -/
def initialMode : BitVec 32 :=
  BitVec.ofNat 32 (kd.floatRound32 ||| kd.floatRound16_64 <<< 2 ||| kd.floatDenorm32 <<< 4 |||
    kd.floatDenorm16_64 <<< 6 ||| kd.dx10Clamp <<< 8 ||| kd.ieeeMode <<< 9 |||
    kd.debugMode <<< 11 ||| kd.fp16Ovfl <<< 23)

end KernelDescriptor

end RjIsa.Launch
