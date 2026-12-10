-- SPDX-License-Identifier: MIT
import RjIsa.Arch
import RjIsa.Launch.Bytes

/-!
# AMDHSA kernel descriptor

The 64-byte `kernel_descriptor_t` the command processor reads at the dispatch packet's
`kernel_object` (`read_kernel_descriptor`), its fields, and what admission derives from it on
gfx950: wave size, granulated register counts, AccVGPR base, user-SGPR count and enables, and the
initial MODE; and the per-family forms of those rules gfx1250 admission uses (wave32, 16-VGPR
granules, SGPR count from the CU when the granule is 0, six-bit USER_SGPR_COUNT, named barriers,
no DX10_CLAMP/IEEE/DEBUG in MODE).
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

/-! ## Per-family forms

The definitions above are CDNA4's (gfx950). The forms below take the ISA family, as admission
does; on CDNA4 each equals the definition above (`*_cdna4`), and the gfx1250 (`cdna5`) launch
path uses them. -/

/-- `kernel_wavefront_size`: 64 on CDNA1-4, 32 on gfx1250 (wave32 only; the descriptor bit is not
read), the ENABLE_WAVEFRONT_SIZE32 bit on RDNA.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_scan.cpp:237-262 @ e74d2436 -/
def waveSizeOn (f : IsaFamily) : Nat :=
  if f.isCdna4OrLower then 64
  else if f = .cdna5 then 32
  else if f.isRdna then (if kd.kcpWave32 then 32 else 64)
  else 64

/-- `descriptor_vgpr_count_granule_for_wavefront`: VGPRs per descriptor granule for a wave size,
`none` when the family's descriptor does not encode that wave size (`UnsupportedKernelWaveSize`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/isa_properties.h:53-268 @ e74d2436 -/
def vgprGranuleSize (f : IsaFamily) (waveSize : Nat) : Option Nat :=
  let (g32, g64) : Nat × Nat := match f with
    | .cdna1 => (0, 4) | .cdna2 | .cdna3 | .cdna4 => (0, 8)
    | .rdna1 | .rdna2 | .rdna3 | .rdna3_5 | .rdna4 => (8, 4)
    | .cdna5 => (16, 0)
  if waveSize == 32 && g32 != 0 then some g32
  else if waveSize == 64 && g64 != 0 then some g64
  else none

/-- The VGPR request `(granule + 1) * granule size` (16 on gfx1250); `none` as
`vgprGranuleSize`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4536-4543 @ e74d2436 -/
def vgprsOn (f : IsaFamily) : Option Nat :=
  (vgprGranuleSize f (kd.waveSizeOn f)).map fun g => (kd.vgprGranule + 1) * g

/-- `sgpr_count_is_descriptor_encoded`: a nonzero granule always counts; a zero granule only on
families whose descriptor encodes the SGPR count (CDNA1-4). Not encoded: 0, and admission takes
the CU's `sgprs_per_wf`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:469-474 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4554 @ e74d2436 -/
def sgprsOn (f : IsaFamily) : Nat :=
  if f.isCdna4OrLower || kd.sgprGranule != 0 then (kd.sgprGranule + 1) * 8 else 0

/-- `kernel_descriptor_user_sgpr_count`: gfx1250 widens USER_SGPR_COUNT to bits [6:1].

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_scan.cpp:292-301 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_abi.h:64-66 @ e74d2436 -/
def userSgprCountOn (f : IsaFamily) : Nat :=
  if f = .cdna5 then bits kd.rsrc2 1 6 else kd.userSgprCount

/-- COMPUTE_PGM_RSRC3 NAMED_BAR_CNT (gfx1250): named barriers in blocks of four.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_abi.h:80 @ e74d2436 -/
def namedBarrierBlocks : Nat := bits kd.rsrc3 14 3

/-- `initial_mode_from_compute_pgm_rsrc1`: round and denorm modes in MODE[7:0], DX10_CLAMP in
MODE[8] and IEEE in MODE[9] where the MODE layout keeps them (CDNA1-4, RDNA1-3.5), DEBUG in MODE[11]
likewise, FP16_OVFL in MODE[23].

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:476-551 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:663 @ e74d2436 -/
def initialModeOn (f : IsaFamily) : BitVec 32 :=
  let legacy := f.isCdna4OrLower || (f.isRdna && f != .rdna4)
  BitVec.ofNat 32 (kd.floatRound32 ||| kd.floatRound16_64 <<< 2 ||| kd.floatDenorm32 <<< 4 |||
    kd.floatDenorm16_64 <<< 6 ||| (if legacy then kd.dx10Clamp else 0) <<< 8 |||
    (if legacy then kd.ieeeMode else 0) <<< 9 ||| (if legacy then kd.debugMode else 0) <<< 11 |||
    kd.fp16Ovfl <<< 23)

theorem waveSizeOn_cdna4 : kd.waveSizeOn .cdna4 = kd.waveSize := rfl
theorem vgprsOn_cdna4 : kd.vgprsOn .cdna4 = some kd.vgprs := rfl
theorem sgprsOn_cdna4 : kd.sgprsOn .cdna4 = kd.sgprs := rfl
theorem userSgprCountOn_cdna4 : kd.userSgprCountOn .cdna4 = kd.userSgprCount := rfl
theorem initialModeOn_cdna4 : kd.initialModeOn .cdna4 = kd.initialMode := rfl

end KernelDescriptor

end RjIsa.Launch
