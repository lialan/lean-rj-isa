-- SPDX-License-Identifier: MIT
import RjIsa.Basic

/-!
# Targets and per-target limits

`Arch` is a concrete GPU target (rocjitsu `rj_code_target_id_t`); `IsaFamily` is the shared ISA
implementation a target selects (rocjitsu `IsaFamily`). Every limit below is a function of the
family, ported from rocjitsu's ISA trait structs (`CdnaIsaBase`, `RdnaIsaBase` and the per-arch
`isa.h` overrides), the generated `IsaProperties` table, the CU configuration defaults and the
architecture policy helpers of `isa_traits.h`.

Both enumerations are closed Lean inductives. Adding a target is a new constructor plus one line
in each `match` below; the compiler then lists every function that has to decide its value.

Configurable CU parameters (`num_wf_slots`, `sgprs_per_wf`, `vgprs_per_wf`) take rocjitsu's
defaults for the family (`config_loader.cpp`); the Lean model does not take the configuration
file as an input (`docs/state.md`).
-/

namespace RjIsa

/-- Shared ISA implementation selected by a concrete target.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_family.h:14-29 @ e74d2436 -/
inductive IsaFamily where
  | cdna1 | cdna2 | cdna3 | cdna4
  | rdna1 | rdna2 | rdna3 | rdna3_5 | rdna4
  | cdna5
  deriving DecidableEq, Repr, Inhabited

/-- Concrete AMDGPU targets rocjitsu executes, with their stable public target ids
(`rj_code_target_id_t`).

Upstream: emulation/rocjitsu/lib/rocjitsu/include/rocjitsu/code/rj_code.h:39-61 @ e74d2436 -/
inductive Arch where
  | gfx908 | gfx90a | gfx942 | gfx950
  | gfx1010 | gfx1030 | gfx1100 | gfx1150 | gfx1200 | gfx1201
  | gfx1250 | gfx1251
  deriving DecidableEq, Repr, Inhabited

namespace Arch

/-- The family each target binds to in its `target_descriptor.h`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna1/target_descriptor.h:14,30 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna2/target_descriptor.h:16,32 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna3/target_descriptor.h:16,32 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/target_descriptor.h:16,32 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/rdna1/target_descriptor.h:14,30 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/rdna2/target_descriptor.h:14,30 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/rdna3/target_descriptor.h:16,35 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/rdna3_5/target_descriptor.h:14,30 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/rdna4/target_descriptor.h:16-17,38 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/target_descriptor.h:16,23,47 @ e74d2436 -/
def family : Arch → IsaFamily
  | gfx908 => .cdna1
  | gfx90a => .cdna2
  | gfx942 => .cdna3
  | gfx950 => .cdna4
  | gfx1010 => .rdna1
  | gfx1030 => .rdna2
  | gfx1100 => .rdna3
  | gfx1150 => .rdna3_5
  | gfx1200 | gfx1201 => .rdna4
  | gfx1250 | gfx1251 => .cdna5

/-- `rj_code_target_id_t` value of the target.

Upstream: emulation/rocjitsu/lib/rocjitsu/include/rocjitsu/code/rj_code.h:39-61 @ e74d2436 -/
def codeTargetId : Arch → Nat
  | gfx90a => 0 | gfx942 => 1 | gfx950 => 2 | gfx1200 => 3 | gfx1201 => 4 | gfx1250 => 5
  | gfx1251 => 6 | gfx1100 => 7 | gfx908 => 8 | gfx1010 => 9 | gfx1030 => 10 | gfx1150 => 11

/-- Target name as in code-object metadata. -/
def name : Arch → String
  | gfx908 => "gfx908" | gfx90a => "gfx90a" | gfx942 => "gfx942" | gfx950 => "gfx950"
  | gfx1010 => "gfx1010" | gfx1030 => "gfx1030" | gfx1100 => "gfx1100" | gfx1150 => "gfx1150"
  | gfx1200 => "gfx1200" | gfx1201 => "gfx1201" | gfx1250 => "gfx1250" | gfx1251 => "gfx1251"

end Arch

/-- Wavefront width. -/
inductive WaveSize where
  | w32 | w64
  deriving DecidableEq, Repr, Inhabited

namespace WaveSize

/-- Lanes per wave (`Wavefront::wf_size()`). -/
def lanes : WaveSize → Nat
  | w32 => 32
  | w64 => 64

/-- Bits of the 64-bit EXEC/VCC pair that select lanes (`Wavefront::lane_mask()`): all ones for
wave64, the low word for wave32.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1542 @ e74d2436 -/
def laneMask : WaveSize → BitVec 64
  | w32 => (BitVec.allOnes 32).setWidth 64
  | w64 => BitVec.allOnes 64

end WaveSize

/-- Which GPU state block layout the family uses (`IsaProperties::wave_state_layout`): GFX12 moved
SCC, trap enables and exception flags out of STATUS/MODE/TRAPSTS into STATE_PRIV, TRAP_CTRL and
EXCP_FLAG_*.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/isa_properties.h:23-27,37 @ e74d2436 -/
inductive WaveStateLayout where
  | legacy | gfx12 | gfx12_5
  deriving DecidableEq, Repr

/-- Meaning of MODE bit 27, which differs between CDNA1-4 and the rest. -/
inductive ModeBit27 where
  /-- CDNA1-4: `GPR_IDX_EN`, enabling M0-relative VGPR indexing (`S_SET_GPR_IDX_ON`). -/
  | gprIdxEn
  /-- RDNA and gfx1250: `DISABLE_PERF`; GPR indexing does not exist. -/
  | disablePerf
  deriving DecidableEq, Repr

/-- Meaning of MODE bits 19:12. -/
inductive ModeBits19_12 where
  /-- Legacy layout: bits 18:12 are the seven ALU exception trap enables (`EXCP_EN`). -/
  | excpEn
  /-- gfx1250: the four two-bit VGPR-MSB bank selectors; trap enables live in TRAP_CTRL. -/
  | vgprMsb
  deriving DecidableEq, Repr

namespace IsaFamily

/-- `arch_is_cdna_4_or_lower`: the CDNA1-4 descriptor and wavefront policy boundary (gfx1250 is
modelled with RDNA4-derived policy and is excluded).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_traits.h:100-103 @ e74d2436 -/
def isCdna4OrLower : IsaFamily → Bool
  | cdna1 | cdna2 | cdna3 | cdna4 => true
  | _ => false

/-- `arch_is_rdna`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_traits.h:106-110 @ e74d2436 -/
def isRdna : IsaFamily → Bool
  | rdna1 | rdna2 | rdna3 | rdna3_5 | rdna4 => true
  | _ => false

/-- Default wave width (`Isa::WF_SIZE`): 64 on CDNA1-4, 32 on RDNA and gfx1250.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/cdna_isa_base.h:92-95 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rdna_isa_base.h:50-53 @ e74d2436 -/
def defaultWaveSize (f : IsaFamily) : WaveSize :=
  if f.isCdna4OrLower then .w64 else .w32

/-- Largest wave width (`Isa::WF_SIZE_MAX`): 64, except 32 on gfx1250.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/cdna_isa_base.h:95 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rdna_isa_base.h:53 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/isa.h:74 @ e74d2436 -/
def maxWaveSize : IsaFamily → WaveSize
  | cdna5 => .w32
  | _ => .w64

/-- `supports_wave_size<Isa>`: 32 or 64, between `WF_SIZE` and `WF_SIZE_MAX`. CDNA1-4 accept only
wave64, RDNA both, gfx1250 only wave32.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_traits.h:88-90 @ e74d2436 -/
def supportsWaveSize (f : IsaFamily) (w : WaveSize) : Bool :=
  f.defaultWaveSize.lanes ≤ w.lanes && w.lanes ≤ f.maxWaveSize.lanes

/-- Lanes stored per physical VGPR (`VectorReg<Isa::WF_SIZE_MAX, uint32_t>`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2527 @ e74d2436 -/
def vgprLanes (f : IsaFamily) : Nat := f.maxWaveSize.lanes

/-- Maximum simulated wave slots per CU (`Isa::MAX_WF_SLOTS`): 32, 64 on gfx1250.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/cdna_isa_base.h:96 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rdna_isa_base.h:54 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/isa.h:75 @ e74d2436 -/
def maxWaveSlots : IsaFamily → Nat
  | cdna5 => 64
  | _ => 32

/-- Wave slots of a default-configured CU (`num_wf_slots`, config default 10).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/config/config_loader.cpp:752 @ e74d2436 -/
def defaultWaveSlots (_ : IsaFamily) : Nat := 10

/-- Architectural SGPRs per wave (`Isa::MAX_SGPRS_PER_WF`): 102 on CDNA1-4, 106 on RDNA and
gfx1250.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/cdna_isa_base.h:97 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rdna_isa_base.h:55 @ e74d2436 -/
def maxSgprs (f : IsaFamily) : Nat := if f.isCdna4OrLower then 102 else 106

/-- Architectural (ordinary) VGPRs per wave (`Isa::MAX_VGPRS_PER_WF`): 256 everywhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/cdna_isa_base.h:98 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rdna_isa_base.h:56 @ e74d2436 -/
def maxVgprs (_ : IsaFamily) : Nat := 256

/-- Ordinary VGPR address span (`IsaProperties::max_addressable_vgprs_per_wf`): 1,024 on gfx1250
(VGPR-MSB banks), 256 elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/isa_properties.h:129,249 @ e74d2436 -/
def maxAddressableVgprs : IsaFamily → Nat
  | cdna5 => 1024
  | _ => 256

/-- AccVGPRs per wave (`Isa::MAX_ACC_VGPRS_PER_WF`): 256 on CDNA1-4, none elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna4/isa.h:36-37 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rdna_isa_base.h:59 @ e74d2436 -/
def maxAccVgprs (f : IsaFamily) : Nat := if f.isCdna4OrLower then 256 else 0

/-- Whether the family has an AccVGPR file (`HasAccVgpr<Isa>`). -/
def hasAccVgprs (f : IsaFamily) : Bool := f.maxAccVgprs != 0

/-- AccVGPR `n` is unified VGPR `accVgprOffset + n` of the wave's block (`ACC_VGPR_OFFSET`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/accvgpr_layout.h:14 @ e74d2436 -/
def accVgprOffset : Nat := 256

/-- `MAX_ACCVGPR_PHYSICAL_LIMIT`: end of the AccVGPR range in the unified block, 0 without one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2528-2529 @ e74d2436 -/
def accPhysicalLimit (f : IsaFamily) : Nat :=
  if f.maxAccVgprs = 0 then 0 else accVgprOffset + f.maxAccVgprs

/-- Default `vgprs_per_wf` of the CU configuration: 1,024 on gfx1250, 256 elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/config/config_loader.cpp:260-265 @ e74d2436 -/
def defaultVgprsPerWf : IsaFamily → Nat
  | cdna5 => 1024
  | _ => 256

/-- Physical VGPR slots of one wave's register block (`effective_vgpr_allocation_block_size` at the
default configuration): 512 on CDNA1-4 (256 VGPRs then 256 AccVGPRs), 1,024 on gfx1250, 256 on
RDNA.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2534-2537 @ e74d2436 -/
def vgprBlock (f : IsaFamily) : Nat := max f.defaultVgprsPerWf f.accPhysicalLimit

/-- Physical SGPR words of one wave's register block (default `sgprs_per_wf`): 128 on RDNA4 and
gfx1250, 112 elsewhere. Wave-relative SGPR `i` is word `i` of this block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/config/config_loader.cpp:253-258 @ e74d2436 -/
def sgprBlock : IsaFamily → Nat
  | rdna4 | cdna5 => 128
  | _ => 112

/-- `Isa::MODE_HAS_GPR_IDX_EN`: MODE[27] is GPR_IDX_EN on CDNA1-4.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/cdna_isa_base.h:105 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rdna_isa_base.h:62 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/isa.h:79 @ e74d2436 -/
def modeHasGprIdxEn (f : IsaFamily) : Bool := f.isCdna4OrLower

/-- Meaning of MODE bit 27. -/
def modeBit27 (f : IsaFamily) : ModeBit27 := if f.modeHasGprIdxEn then .gprIdxEn else .disablePerf

/-- Meaning of MODE bits 19:12 (`alu_exception_trap_enables`, `Wavefront::set_mode_raw`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/alu_exceptions.h:13-27 @ e74d2436 -/
def modeBits19_12 : IsaFamily → ModeBits19_12
  | cdna5 => .vgprMsb
  | _ => .excpEn

/-- `IsaProperties::wave_state_layout`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/isa_properties.h:122,222,242 @ e74d2436 -/
def waveStateLayout : IsaFamily → WaveStateLayout
  | rdna4 => .gfx12
  | cdna5 => .gfx12_5
  | _ => .legacy

/-- `Isa::WAITCNT_LGKMCNT_MASK` of the monolithic `S_WAITCNT`; 0 when the family has none.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/cdna_isa_base.h:103 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rdna_isa_base.h:61 @ e74d2436 -/
def waitcntLgkmcntMask : IsaFamily → Nat
  | cdna1 | cdna2 | cdna3 | cdna4 => 0x0F
  | rdna1 | rdna2 | rdna3 | rdna3_5 => 0x3F
  | rdna4 | cdna5 => 0

/-- `IsaProperties::vmcnt_capacity` and `lgkmcnt_capacity` (zero when the counter is absent).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/isa_properties.h:127-128,147-148,227-228,247-248 @ e74d2436 -/
def waitCapacities : IsaFamily → Nat × Nat
  | cdna1 | cdna2 | cdna3 | cdna4 => (63, 15)
  | rdna1 | rdna2 | rdna3 | rdna3_5 => (63, 63)
  | rdna4 | cdna5 => (0, 0)

/-- `arch_uses_legacy_flat_scratch_sgprs`: scalar selectors 102-103 name FLAT_SCRATCH.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_traits.h:143-159 @ e74d2436 -/
def usesLegacyFlatScratchSgprs (f : IsaFamily) : Bool := f.isCdna4OrLower

/-- Whether VCC and FLAT_SCRATCH are aliased into the wave's SGPR block (gfx942 only); on every
other family they are wave-owned registers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:708-719 @ e74d2436 -/
def aliasesSpecialSgprs : IsaFamily → Bool
  | cdna3 => true
  | _ => false

/-- Families on which an unprivileged shader outside the trap handler cannot access TTMPs
(`Wavefront::shader_can_access_ttmp`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1041-1046 @ e74d2436 -/
def restrictsTtmpAccess : IsaFamily → Bool
  | cdna3 | cdna4 | rdna3 | rdna3_5 => true
  | _ => false

/-- `arch_lds_bytes`: LDS bytes one workgroup can allocate (160 KiB on gfx950, 320 KiB on gfx1250).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_traits.h:202-224 @ e74d2436 -/
def ldsBytes : IsaFamily → Nat
  | cdna1 | cdna2 | cdna3 => 64 * 1024
  | cdna4 => 160 * 1024
  | cdna5 => 320 * 1024
  | rdna1 | rdna2 | rdna3 | rdna3_5 | rdna4 => 64 * 1024

/-- Whether the descriptor's ACCUM_OFFSET (`COMPUTE_PGM_RSRC3`) splits the unified VGPR allocation
(gfx90a, gfx942, gfx950).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4827-4830 @ e74d2436 -/
def hasAccumOffset : IsaFamily → Bool
  | cdna2 | cdna3 | cdna4 => true
  | _ => false

end IsaFamily

namespace Arch

/-! Per-target limits, through the family. -/

def maxWaveSlots (a : Arch) : Nat := a.family.maxWaveSlots
def maxSgprs (a : Arch) : Nat := a.family.maxSgprs
def maxVgprs (a : Arch) : Nat := a.family.maxVgprs
def maxAccVgprs (a : Arch) : Nat := a.family.maxAccVgprs
def vgprBlock (a : Arch) : Nat := a.family.vgprBlock
def sgprBlock (a : Arch) : Nat := a.family.sgprBlock
def vgprLanes (a : Arch) : Nat := a.family.vgprLanes
def supportsWaveSize (a : Arch) (w : WaveSize) : Bool := a.family.supportsWaveSize w

end Arch

/-! The headline numbers, checked by the kernel. -/

example : Arch.gfx950.vgprBlock = 512 := rfl
example : Arch.gfx1250.vgprBlock = 1024 := rfl
example : Arch.gfx950.sgprBlock = 112 := rfl
example : Arch.gfx950.maxSgprs = 102 ∧ Arch.gfx1250.maxSgprs = 106 := ⟨rfl, rfl⟩
example : Arch.gfx950.maxAccVgprs = 256 ∧ Arch.gfx1250.maxAccVgprs = 0 := ⟨rfl, rfl⟩
example : Arch.gfx950.maxWaveSlots = 32 ∧ Arch.gfx1250.maxWaveSlots = 64 := ⟨rfl, rfl⟩
example : Arch.gfx950.supportsWaveSize .w64 = true ∧ Arch.gfx950.supportsWaveSize .w32 = false :=
  ⟨rfl, rfl⟩
example : Arch.gfx1250.supportsWaveSize .w32 = true ∧ Arch.gfx1250.supportsWaveSize .w64 = false :=
  ⟨rfl, rfl⟩
example : Arch.gfx950.vgprLanes = 64 ∧ Arch.gfx1250.vgprLanes = 32 := ⟨rfl, rfl⟩

end RjIsa
