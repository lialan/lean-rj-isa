-- SPDX-License-Identifier: MIT
import RjIsa.State.Access

/-!
# gfx1250 (`cdna5`) wave state

What a gfx1250 wave adds to the arch-generic state of `RjIsa.State.Wave` (`docs/state.md`,
"gfx1250"). The state shape is shared with gfx950; the target only changes the sizes and the
meaning of a few fields:

* the configuration (`WaveConfig.gfx1250Full`): wave32 only, 106 architectural SGPRs in a
  128-word block, 1,024 VGPR slots of 32 lanes each, no AccVGPRs and no ACCUM_OFFSET;
* EXEC and VCC stay 64-bit pairs; in wave32 the upper words are scalar scratch (the generic
  accessors of `RjIsa.State.Access` already follow `Wavefront::lane_mask()`);
* MODE[19:12] holds the four two-bit VGPR-MSB bank selectors (`vgprMsbForRole`);
* the `S_SETREG_IMM32_B32` / `S_SET_VGPR_MSB` adjacency latch (`ArchExtState.setregVgprMsbHazard`,
  armed by a MODE write on targets with `Arch.setregVgprMsbFixup`, consumed by the next
  `execute_instruction_locked`);
* cluster placement (`WaveIdent.clusterRank`, `clusterSize`, `WaveIdent.setClusterInfo`).
-/

namespace RjIsa

namespace Arch

/-- `IsaTargetCapabilities::setreg_vgpr_msb_fixup`: `S_SETREG*` writes to MODE take the VGPR-MSB
bits from the unshifted source and `S_SETREG_IMM32_B32` arms the drop of an immediately following
`S_SET_VGPR_MSB`. gfx1250 has it; gfx1251 (same `cdna5` family) does not.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/target_descriptor.h:16-28 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:287-296 @ e74d2436 -/
def setregVgprMsbFixup : Arch → Bool
  | gfx1250 => true
  | _ => false

end Arch

/-- The gfx1250 kernel configuration with a full allocation: wave32, 106 SGPRs (in the 128-word
`sgprs_per_wf` block of the default CU configuration), 1,024 VGPRs (four banks of 256), no
AccVGPR split, Compatibility semantics, baseline CPU.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/isa.h:74-79 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/config/config_loader.cpp:253-265 @ e74d2436 -/
def WaveConfig.gfx1250With (nS nV : Nat) : WaveConfig where
  arch := .gfx1250
  waveSize := .w32
  numSgprs := nS + 1
  numVgprs := nV + 1
  accumOffset := 0
  semantics := .compatibility
  hostFlags := 0
  sgprsPerWf := some 128

/-- The register counts of a gfx1250 wave the proofs of `RjIsa.Logic.Cdna5` are generic over:
`nS + 1` SGPRs and `nV + 1` VGPRs. A proof that names no counts uses the global instance
(`gfx1250Full`'s counts); a proof about a launched wave supplies the dispatch's counts as a local
instance. -/
class Gfx1250Regs where
  nS : Nat
  nV : Nat

/-- The counts of `gfx1250Full`. -/
instance Gfx1250Regs.full : Gfx1250Regs := ⟨105, 1023⟩

/-- The gfx1250 configuration of the instance's register counts. -/
abbrev WaveConfig.gfx1250R [Gfx1250Regs] : WaveConfig :=
  WaveConfig.gfx1250With Gfx1250Regs.nS Gfx1250Regs.nV

/-- The full gfx1250 configuration: 106 SGPRs, 1024 VGPRs. It is `gfx1250R` at the global
instance, so a lemma generic over `Gfx1250Regs` rewrites a goal about `gfx1250Full` syntactically. -/
abbrev WaveConfig.gfx1250Full : WaveConfig := @WaveConfig.gfx1250R Gfx1250Regs.full

theorem WaveConfig.gfx1250Full_valid : WaveConfig.gfx1250Full.Valid := by decide



/-- The field of a role in the padded selector byte `vgpr_msb_mode_ << 2`: `None` reads the two
zero padding bits, `Src0` .. `Dst` the fields of the `S_SET_VGPR_MSB` layout (src0 bits 1:0,
src1 3:2, src2 5:4, dst 7:6).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:293-301 @ e74d2436 -/
def VgprMsbRole.field : VgprMsbRole → Nat
  | .none => 0 | .src0 => 1 | .src1 => 2 | .src2 => 3 | .dst => 4

/-- `vgpr_msb_for_role` on an `S_SET_VGPR_MSB`-format byte: the two-bit bank of an operand role,
0 for `None`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:293-301 @ e74d2436 -/
def vgprMsbBank (msb : BitVec 8) (role : VgprMsbRole) : Nat :=
  ((msb.toNat <<< 2) >>> (2 * role.field)) % 4

/-- The bank selectors in MODE layout as the `S_SET_VGPR_MSB` byte (`vgpr_msb_mode()`), from a
raw MODE word.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:223-230 @ e74d2436 -/
def vgprMsbOfMode (mode : BitVec 32) : BitVec 8 :=
  WaveState.modeLayoutToSetVgprMsb ((mode >>> WaveState.vgprMsbModeShift).setWidth 8)

namespace WaveState

variable {c : WaveConfig} (s : WaveState c)

/-- `Wavefront::vgpr_msb_for_role`: the VGPR bank (0-3) MODE selects for an operand role. A
VGPR selector `v` of that role names physical VGPR `v + 256 * bank`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:293-301 @ e74d2436 -/
def vgprMsbForRole (role : VgprMsbRole) : Nat := vgprMsbBank s.vgprMsbMode role

/-- `arm_setreg_vgpr_msb_hazard`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:240-242 @ e74d2436 -/
def armSetregVgprMsbHazard : WaveState c :=
  { s with ext := { s.ext with setregVgprMsbHazard := true } }

/-- `clear_setreg_vgpr_msb_hazard`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:255-257 @ e74d2436 -/
def clearSetregVgprMsbHazard : WaveState c :=
  { s with ext := { s.ext with setregVgprMsbHazard := false } }

/-- `consume_setreg_vgpr_msb_hazard`: whether the latch was armed, and the state with it
cleared.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:247-253 @ e74d2436 -/
def consumeSetregVgprMsbHazard : Bool × WaveState c :=
  (s.ext.setregVgprMsbHazard, s.clearSetregVgprMsbHazard)

end WaveState

/-- `Wavefront::set_cluster_info`: the workgroup's rank in its cluster and the cluster size (a
size of 0 is stored as 1), as the command processor computes them at dispatch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:526-536 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2913 @ e74d2436 -/
def WaveIdent.setClusterInfo (i : WaveIdent) (rank size : BitVec 32) : WaveIdent :=
  { i with clusterRank := rank, clusterSize := if size = 0 then 1 else size }

/-! The headline numbers, checked by the kernel. -/

example : WaveConfig.gfx1250Full.lanes = 32 := rfl
example : WaveConfig.gfx1250Full.vgprBlock = 1024 := rfl
example : WaveConfig.gfx1250Full.vgprLanes = 32 := rfl
example : WaveConfig.gfx1250Full.sgprBlock = 128 := rfl
example : WaveConfig.gfx1250Full.laneMask = 0x00000000FFFFFFFF := rfl
example : Arch.gfx1250.setregVgprMsbFixup = true ∧ Arch.gfx1251.setregVgprMsbFixup = false ∧
    Arch.gfx950.setregVgprMsbFixup = false := ⟨rfl, rfl, rfl⟩
-- S_SET_VGPR_MSB 0x42: src0 bank 2, dst bank 1 (the native gate record's fixup case).
example : vgprMsbBank 0x42 .src0 = 2 ∧ vgprMsbBank 0x42 .dst = 1 ∧ vgprMsbBank 0x42 .src1 = 0 ∧
    vgprMsbBank 0x42 .none = 0 := by decide

/-- The lane mask of any `gfx1250With` configuration: the 32 lanes of a wave32. -/
theorem WaveConfig.gfx1250With_laneMask (nS nV : Nat) :
    (WaveConfig.gfx1250With nS nV).laneMask = 0x00000000FFFFFFFF#64 := rfl

end RjIsa

