-- SPDX-License-Identifier: MIT
import RjIsa.State.Types
import RjIsa.State.Word

/-!
# Wave state

`WaveState c` is the complete architectural and execution state of one dispatched wave of
configuration `c`, as rocjitsu keeps it in `amdgpu::Wavefront` plus the wave's blocks of the CU's
SGPR and VGPR files.

* The register blocks are physical: `sgpr` has `c.sgprBlock` words (wave-relative SGPR `i` is word
  `i`), `vgpr` has `c.vgprBlock` unified VGPRs of `c.vgprLanes` lanes each (AccVGPR `n` is
  `vgpr[256 + n]` on CDNA1-4). Which part is addressable is decided by `c` (`WaveConfig`).
* `exec` and `vcc` are the raw 64-bit pairs. In wave32 the upper words are scalar scratch, as in
  rocjitsu; the lane-masked views are `WaveState.execMask` and `WaveState.vccMask`.
* `vcc` and `scratch.flatScratch` are the wave-owned storage of VCC and FLAT_SCRATCH. On gfx942
  rocjitsu aliases both into the SGPR block instead; the accessors follow the alias through
  `WaveConfig.vccCell` and `WaveConfig.flatScratchCell`, and the wave-owned words are then unused.

Every 32-bit architectural word is a `Cell`; `readCell` and `writeCell` are the single read and
write primitive the accessors (`RjIsa.State.Access`) are built from, so that frame lemmas reduce to
two facts about cells (`RjIsa.Verify.State`).
-/

namespace RjIsa

open RjArith (Vgpr)

/-- State of one dispatched wave. See the module docstring and `docs/state.md` for the
correspondence with `amdgpu::Wavefront`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1360-1471 @ e74d2436 -/
structure WaveState (c : WaveConfig) where
  /-- Program counter (`ThreadContext::pc`). -/
  pc : BitVec 64
  /-- Raw EXEC pair (`exec_`). -/
  exec : BitVec 64
  /-- Wave-owned VCC pair (`vcc_.local`); unused on gfx942, where VCC aliases SGPRs. -/
  vcc : BitVec 64
  m0 : BitVec 32
  /-- STATUS (`status_raw_`); SCC is bit 0. -/
  status : BitVec 32
  /-- MODE (`mode_raw_`). -/
  mode : BitVec 32
  trapsts : BitVec 32
  ttmp : Vector (BitVec 32) 16
  /-- The wave's physical SGPR block. -/
  sgpr : Vector (BitVec 32) c.sgprBlock
  /-- The wave's physical unified VGPR block. -/
  vgpr : Vector (Vgpr c.vgprLanes) c.vgprBlock
  /-- Execution-local VGPR write mask (`vgpr_write_mask_`); all lanes outside DPP narrowing. -/
  vgprWriteMask : BitVec 64
  scratch : ScratchState
  lds : LdsWindow
  wait : WaitCounters
  waitTarget : WaitTarget
  run : RunState
  endReason : EndReason
  sleep : SleepState
  /-- Error recorded by `report_instruction_execution_error` (a wave flag, not a trap). -/
  execError : Option ExecError
  trap : TrapState
  barrier : BarrierState
  ext : ArchExtState
  ident : WaveIdent
  /-- What the CU supplies to this wave (topology, trap handler, clocks); constant across an
  instruction. -/
  cu : CuView := {}

/-- One 32-bit architectural storage word. `sgpr` and `vgpr` index the physical blocks;
`vccLo`/`vccHi` and `flatScratchLo`/`flatScratchHi` are the wave-owned words. -/
inductive Cell where
  | sgpr (i : Nat)
  | vgpr (r lane : Nat)
  | execLo | execHi
  | vccLo | vccHi
  | flatScratchLo | flatScratchHi
  | m0 | status | mode | trapsts
  | ttmp (i : Nat)
  | pcLo | pcHi
  deriving DecidableEq, Repr

/-- The cell exists in a wave of configuration `c`. Reads outside return 0 and writes outside
change nothing, like rocjitsu's bounded storage accessors (`read_vgpr_storage_bounded`,
`Wavefront::ttmp`, `ComputeUnitCore::write_sgpr`). -/
def Cell.InBounds (c : WaveConfig) : Cell → Prop
  | .sgpr i => i < c.sgprBlock
  | .vgpr r l => r < c.vgprBlock ∧ l < c.vgprLanes
  | .ttmp i => i < 16
  | _ => True

instance (c : WaveConfig) (x : Cell) : Decidable (x.InBounds c) := by
  cases x <;> unfold Cell.InBounds <;> infer_instance

namespace WaveConfig

variable (c : WaveConfig)

/-- `cdna3::sgpr_alias_end`: the end of the SGPR block VCC and FLAT_SCRATCH are aliased below on
gfx942 (`physical_sgpr_count` capped at s107).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna3/sgpr_layout.h:12-19 @ e74d2436 -/
def sgprAliasEnd : Nat := min 108 (max 16 ((c.numSgprs + 15) / 16 * 16))

/-- Storage of VCC's low (`hi = false`) or high word: SGPR `alias_end - 2 + hi` on gfx942
(`cdna3::vcc_base`), the wave-owned pair elsewhere. With the default 112-word SGPR block both words
are always backed (`SgprPair::backed_words = 2`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna3/sgpr_layout.h:22 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:708-719 @ e74d2436 -/
def vccCell (hi : Bool) : Cell :=
  if c.family.aliasesSpecialSgprs then .sgpr (c.sgprAliasEnd - 2 + hi.toNat)
  else if hi then .vccHi else .vccLo

/-- Storage of FLAT_SCRATCH's low or high word: SGPR `alias_end - 6 + hi` on gfx942
(`cdna3::flat_scratch_base`), the wave-owned pair elsewhere.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna3/sgpr_layout.h:23-25 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:708-719 @ e74d2436 -/
def flatScratchCell (hi : Bool) : Cell :=
  if c.family.aliasesSpecialSgprs then .sgpr (c.sgprAliasEnd - 6 + hi.toNat)
  else if hi then .flatScratchHi else .flatScratchLo

end WaveConfig

namespace WaveState

variable {c : WaveConfig}

/-- An all-zero VGPR. -/
def zeroVgpr (n : Nat) : Vgpr n := Vector.replicate n 0

/-- Read one storage word.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1330-1337 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2568-2573 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:952 @ e74d2436 -/
def readCell (s : WaveState c) : Cell → BitVec 32
  | .sgpr i => vget s.sgpr i 0
  | .vgpr r l => (vget s.vgpr r (zeroVgpr _)).lane l
  | .execLo => lo32 s.exec
  | .execHi => hi32 s.exec
  | .vccLo => lo32 s.vcc
  | .vccHi => hi32 s.vcc
  | .flatScratchLo => lo32 s.scratch.flatScratch
  | .flatScratchHi => hi32 s.scratch.flatScratch
  | .m0 => s.m0
  | .status => s.status
  | .mode => s.mode
  | .trapsts => s.trapsts
  | .ttmp i => vget s.ttmp i 0
  | .pcLo => lo32 s.pc
  | .pcHi => hi32 s.pc

/-- Write one storage word; a word outside the wave's blocks is left alone.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1339-1346 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:955-959 @ e74d2436 -/
def writeCell (s : WaveState c) : Cell → BitVec 32 → WaveState c
  | .sgpr i, v => { s with sgpr := s.sgpr.setIfInBounds i v }
  | .vgpr r l, v =>
    { s with vgpr := s.vgpr.setIfInBounds r ((vget s.vgpr r (zeroVgpr _)).setIfInBounds l v) }
  | .execLo, v => { s with exec := setLo s.exec v }
  | .execHi, v => { s with exec := setHi s.exec v }
  | .vccLo, v => { s with vcc := setLo s.vcc v }
  | .vccHi, v => { s with vcc := setHi s.vcc v }
  | .flatScratchLo, v =>
    { s with scratch := { s.scratch with flatScratch := setLo s.scratch.flatScratch v } }
  | .flatScratchHi, v =>
    { s with scratch := { s.scratch with flatScratch := setHi s.scratch.flatScratch v } }
  | .m0, v => { s with m0 := v }
  | .status, v => { s with status := v }
  | .mode, v => { s with mode := v }
  | .trapsts, v => { s with trapsts := v }
  | .ttmp i, v => { s with ttmp := s.ttmp.setIfInBounds i v }
  | .pcLo, v => { s with pc := setLo s.pc v }
  | .pcHi, v => { s with pc := setHi s.pc v }

/-- STATUS bits `dispatch_wf_at` sets: EXPORT_READY on families with typed export waits
(RDNA3/3.5/4) and PARAM_READY on GFX11.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:725-727 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/wait_counter_policy.h:25-28 @ e74d2436 -/
def dispatchStatus (f : IsaFamily) : BitVec 32 :=
  let typedExport := match f with | .rdna3 | .rdna3_5 | .rdna4 => true | _ => false
  let gfx11 := match f with | .rdna3 | .rdna3_5 => true | _ => false
  (if typedExport then 1#32 <<< 8 else 0) ||| (if gfx11 then 1#32 <<< 25 else 0)

/-- Generation of the next occupant of a slot (`++dispatch_generation_`, skipping 0).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:731-734 @ e74d2436 -/
def nextGeneration (g : BitVec 64) : BitVec 64 := if g + 1 = 0 then 1 else g + 1

/-- The state `ComputeUnitCore::dispatch_wf_at` leaves a slot in, after `Wavefront::reset()`:
zeroed register blocks (`RegisterFile::allocate` returns zeroed blocks), all lanes in EXEC and in
the VGPR write mask, VCC, FLAT_SCRATCH, M0, MODE, TRAPSTS and the TTMPs zero, STATUS from
`dispatchStatus`, run state RUNNING and everything else at its reset value. `ident` is the new
occupant's identity with the slot's previous generation; `scratch` carries the CU-supplied shader
engine, scratch scoreboard slot and launch apertures. The command processor's per-dispatch
initialisation (user SGPRs, work-item VGPRs, MODE from the descriptor, LDS window, IN_TG) runs
after this and is not part of it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1360-1471 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:696-735 @ e74d2436 -/
def dispatchRaw (c : WaveConfig) (ident : WaveIdent) (pc : BitVec 64) (scratch : ScratchState := {}) :
    WaveState c where
  pc := pc
  exec := c.laneMask
  vcc := 0
  m0 := 0
  status := dispatchStatus c.family
  mode := 0
  trapsts := 0
  ttmp := Vector.replicate 16 0
  sgpr := Vector.replicate _ 0
  vgpr := Vector.replicate _ (zeroVgpr _)
  vgprWriteMask := c.laneMask
  scratch := { scratch with flatScratch := 0, laneSize := 0, apertureOverride := false }
  lds := {}
  wait := {}
  waitTarget := {}
  run := .running
  endReason := .none
  sleep := {}
  execError := none
  trap := {}
  barrier := {}
  ext := {}
  ident := { ident with generation := nextGeneration ident.generation }

/-- Invariants rocjitsu maintains for a dispatched wave:

* the stored VGPR write mask has no bits outside the wave's lanes (`set_vgpr_write_mask` and
  dispatch mask it; this is the wave32 upper-bit rule with an invariant — EXEC and VCC upper words
  are unconstrained scalar scratch);
* every wait counter is within its storage maximum;
* the run state is one the family can enter;
* the identity names a slot of the target, and register blocks start at block boundaries. -/
structure Valid (s : WaveState c) : Prop where
  writeMask : s.vgprWriteMask &&& ~~~c.laneMask = 0
  wait : s.wait.Valid
  run : s.run.reachableOn c.family = true
  ident : s.ident.Valid c.arch

instance (s : WaveState c) : Decidable s.Valid :=
  if h : s.vgprWriteMask &&& ~~~c.laneMask = 0 ∧ s.wait.Valid ∧
      s.run.reachableOn c.family = true ∧ s.ident.Valid c.arch then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else isFalse fun hv => h ⟨hv.writeMask, hv.wait, hv.run, hv.ident⟩

end WaveState

end RjIsa
