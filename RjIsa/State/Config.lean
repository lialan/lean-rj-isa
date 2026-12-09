-- SPDX-License-Identifier: MIT
import RjIsa.Arch

/-!
# Wave configuration

`WaveConfig` holds what is fixed for one dispatched wave and determines the shape of its state:
target, wave width, the logical register allocation from the kernel descriptor, the per-CU
arithmetic policy (`ArithmeticExecution::flags()`) and the CU's SGPR block size. The physical
register blocks a wave owns have the CU configuration's `sgprs_per_wf` words (`sgprBlock`: the
family default `IsaFamily.sgprBlock` unless the configuration sets one, 104 on mi350x) and the
per-family size `IsaFamily.vgprBlock`; `numSgprs`, `numVgprs` and `accumOffset` only decide which
parts of them are addressable.

`WaveConfig.Valid` is the set of configurations `ComputeUnitCore::dispatch_wf_at` admits with the
default CU configuration, restricted to supported wave sizes and to the AccVGPR split rocjitsu's
command processor can produce. `ValidConfig` packages a configuration with that proof;
`WaveConfig.validate` is the smart constructor.
-/

namespace RjIsa

/-- A slice of a register file, `[base, base + count)` (`RegAllocation`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_allocation.h:12-23 @ e74d2436 -/
structure RegAllocation where
  base : Nat
  count : Nat
  deriving DecidableEq, Repr

/-- `RegAllocation::contains(first, width)`: a non-empty range inside the slice.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_allocation.h:16-22 @ e74d2436 -/
def RegAllocation.contains (a : RegAllocation) (first width : Nat) : Bool :=
  width != 0 && a.base ≤ first && first - a.base < a.count && width ≤ a.count - (first - a.base)

/-- Exclusive end of the slice. -/
def RegAllocation.stop (a : RegAllocation) : Nat := a.base + a.count

/-- Fixed configuration of one dispatched wave.

* `numSgprs`, `numVgprs`: `Wavefront::num_sgprs_`, `num_vgprs_` (the per-dispatch allocation from
  the descriptor; `numVgprs` counts ordinary plus accumulator VGPRs on CDNA2-4);
* `accumOffset`: `Wavefront::accum_vgpr_base_`, the descriptor's ACCUM_OFFSET in VGPRs, 0 for a
  descriptor-less wave. AccVGPR `n` is always unified VGPR `256 + n`; the offset only splits the
  allocation between the two banks (`vgprBank`);
* `semantics`, `hostFlags`: bits 16-18 and 0-15 of the CU's `arithmetic_flags()`;
* `sgprsPerWf`: the CU configuration's `sgprs_per_wf` when the configuration sets one (the
  mi350x config sets 104), `none` for the family default `default_sgprs_per_wf`
  (`IsaFamily.sgprBlock`). It is the wave's physical SGPR block (`sgprBlock`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1522-1529 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/arithmetic_policy.cpp:63-66 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:158,1251 @ e74d2436 -/
structure WaveConfig where
  arch : Arch
  waveSize : WaveSize
  numSgprs : Nat
  numVgprs : Nat
  accumOffset : Nat
  semantics : RjArith.Semantics
  hostFlags : BitVec 16
  sgprsPerWf : Option Nat := none
  deriving DecidableEq, Repr

namespace WaveConfig

variable (c : WaveConfig)

/-- The family of the configured target. -/
abbrev family : IsaFamily := c.arch.family

/-- Lane-selecting bits of EXEC/VCC for the configured width. -/
abbrev laneMask : BitVec 64 := c.waveSize.laneMask

/-- Lanes per wave. -/
abbrev lanes : Nat := c.waveSize.lanes

/-- Physical SGPR words owned by the wave: the CU's `sgprs_per_wf`
(`sgpr_allocation_block_size()`), which is both the stride of the slots' blocks in the CU's SGPR
file (`sgpr_file_.init(num_wf_slots * sgprs_per_wf, sgprs_per_wf)`) and the extent
`owns_sgpr_range` and `rounded_sgpr_count` allow. `sgpr_alloc_.count` and `num_sgprs_` are both
the dispatch's `numSgprs` (`dispatch_wf_at`), so the descriptor's count and the block are the
only two SGPR bounds.

On a family that aliases VCC and FLAT_SCRATCH into the SGPR block (gfx942) the family default is
kept: a smaller block leaves those pairs partly unbacked (`SgprPair::backed_words`), which the
state model does not represent.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:465-466 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:679-719 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1251-1262 @ e74d2436 -/
abbrev sgprBlock : Nat :=
  if c.arch.family.aliasesSpecialSgprs then c.arch.sgprBlock else c.sgprsPerWf.getD c.arch.sgprBlock

/-- Physical unified VGPRs owned by the wave. -/
abbrev vgprBlock : Nat := c.arch.vgprBlock

/-- Lanes stored per physical VGPR. -/
abbrev vgprLanes : Nat := c.arch.vgprLanes

/-- The `flags` word passed to rj-arith before guest MODE bits are ORed in
(`ArithmeticExecution::flags()`): host CPU bits 0-15, semantics in bits 16-18.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/arithmetic_policy.cpp:63-66 @ e74d2436 -/
def arithmeticFlags : BitVec 64 :=
  let sem : Nat := match c.semantics with
    | .loose => 0 | .bitExactBestEffort => 1 | .bitExactStrict => 2
    | .bitExactStrictWithFpStatus => 3 | .compatibility => 7
  c.hostFlags.setWidth 64 ||| BitVec.ofNat 64 (sem <<< 16)

/-- `Wavefront::rounded_sgpr_count`: CDNA1-4 allocate SGPRs in 16-register blocks, capped at the
physical block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:145-148 @ e74d2436 -/
def roundedSgprCount : Nat := min ((c.numSgprs + 15) / 16 * 16) c.sgprBlock

/-- Whether SGPRs `[i, i + width)` lie in the wave's addressable range: inside the physical block
(`owns_sgpr_range`) and, on CDNA1-4, inside the rounded allocation
(`exceeds_rounded_sgpr_allocation`). This is the check `resolve_scalar_storage_range` applies to an
SGPR operand.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:150-156 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1257-1262 @ e74d2436 -/
def sgprRangeAddressable (i width : Nat) : Bool :=
  (RegAllocation.mk 0 c.sgprBlock).contains i width &&
    (!c.family.isCdna4OrLower || (RegAllocation.mk 0 c.roundedSgprCount).contains i width)

/-- `Wavefront::vgpr_bank(acc)`: the ordinary (`acc = false`) or AccVGPR (`acc = true`) range of
the wave's unified register file. Descriptors split `numVgprs` at `accumOffset`; with no offset
both banks get the whole allocation. Each bank is capped at 256 registers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:181-187 @ e74d2436 -/
def vgprBank (acc : Bool) : RegAllocation :=
  let ordinary := if c.accumOffset != 0 then min c.numVgprs c.accumOffset else c.numVgprs
  let count := if acc && c.accumOffset != 0 then c.numVgprs - ordinary else ordinary
  ⟨if acc then IsaFamily.accVgprOffset else 0, min count IsaFamily.accVgprOffset⟩

/-- `Wavefront::unified_vgpr_range_is_allocated`: unified VGPRs `[index, index + words)` lie in
one allocated bank (the AccVGPR bank when `index ≥ 256`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:188-190 @ e74d2436 -/
def unifiedVgprRangeIsAllocated (index words : Nat) : Bool :=
  (c.vgprBank (decide (IsaFamily.accVgprOffset ≤ index))).contains index words

/-- Validity of a configuration (decidable):

* the target supports the wave width (`supports_wave_size`);
* `0 < numSgprs ≤ sgprBlock` and `0 < numVgprs ≤ vgprBlock` (`RegisterFile::allocate` refuses an
  empty or oversized request; the command processor caps the VGPR request at the block size);
* `accumOffset` is 0 or, on families with ACCUM_OFFSET, the descriptor value
  `(field + 1) * 4` for a 6-bit field (`gfx90a_accum_vgpr_base`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:673-689 @ e74d2436
Upstream: emulation/rocjitsu/lib/simdojo/include/simdojo/components/register_file.h:373-381 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/code/kernel_descriptor_abi.h:104-109 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4815-4830 @ e74d2436 -/
def Valid : Prop :=
  c.arch.supportsWaveSize c.waveSize = true ∧
  0 < c.numSgprs ∧ c.numSgprs ≤ c.sgprBlock ∧
  0 < c.numVgprs ∧ c.numVgprs ≤ c.vgprBlock ∧
  (c.accumOffset = 0 ∨
    (c.family.hasAccumOffset = true ∧ c.accumOffset % 4 = 0 ∧ 4 ≤ c.accumOffset ∧
      c.accumOffset ≤ 256))

instance : Decidable c.Valid := by unfold Valid; infer_instance

end WaveConfig

/-- A configuration together with its validity proof: the only way to build a wave state through
`WaveState.dispatch`. -/
abbrev ValidConfig := { c : WaveConfig // c.Valid }

/-- Smart constructor: check a configuration and explain the first violated rule. -/
def WaveConfig.validate (c : WaveConfig) : Except String ValidConfig :=
  if h : c.Valid then .ok ⟨c, h⟩
  else if c.arch.supportsWaveSize c.waveSize = false then
    .error s!"{c.arch.name} does not support wave{c.waveSize.lanes}"
  else if ¬(0 < c.numSgprs ∧ c.numSgprs ≤ c.sgprBlock) then
    .error s!"numSgprs {c.numSgprs} outside 1..{c.sgprBlock}"
  else if ¬(0 < c.numVgprs ∧ c.numVgprs ≤ c.vgprBlock) then
    .error s!"numVgprs {c.numVgprs} outside 1..{c.vgprBlock}"
  else .error s!"accumOffset {c.accumOffset} is not 0 or a multiple of 4 in 4..256 on {c.arch.name}"

/-- The gfx950 kernel configuration with a full allocation: wave64, 102 SGPRs, 512 unified VGPRs
split at 256, Compatibility semantics, baseline CPU. -/
def WaveConfig.gfx950Full : WaveConfig where
  arch := .gfx950
  waveSize := .w64
  numSgprs := 102
  numVgprs := 512
  accumOffset := 256
  semantics := .compatibility
  hostFlags := 0

theorem WaveConfig.gfx950Full_valid : WaveConfig.gfx950Full.Valid := by decide

end RjIsa
