-- SPDX-License-Identifier: MIT
import RjIsa.Launch

/-!
# Launch lemmas and smoke tests

Facts about the launch path (`RjIsa.Launch`) and executable checks evaluated when the module is
built. The launch-state oracle (`isatest_launch`, `docs/launch.md`) compares whole launches with
rocjitsu; these pin the pieces:

* EXEC: a complete wave of a workgroup inside the grid starts with all 64 lanes; no wave has an
  EXEC bit past its lanes;
* the packed work-item id: the x, y and z ids (mod 1024) are recovered from v0;
* STATUS.IN_TG is set exactly for multi-wave workgroups and no other STATUS bit changes;
* LDS: the CDNA4 allocation is a whole number of 1280-byte granules covering the request, and an
  admitted dispatch's workgroup LDS fits the CU;
* the memory image: a byte covered by the last segment reads from that segment;
* wave identities: slot 0 is placed, and every launched wave is placed in the launch's wave
  configuration, whose SGPR block is the CU's 104-word `sgprs_per_wf` (`waveIdent_placed`).
-/

namespace RjIsa.Launch

/-! ## EXEC -/

theorem initialExec_complete (e : DispatchEntry) (wg w : Nat) (h64 : e.waveSize = 64)
    (hc : e.waveComplete wg w = true) : e.initialExec wg w = BitVec.allOnes 64 := by
  simp only [DispatchEntry.initialExec, hc, h64, ite_true]
  decide

theorem laneMaskOf_lt (p : Nat → Bool) (n : Nat) :
    ∀ (l : List Nat) (m : Nat), (∀ x ∈ l, x < n) → m < 2 ^ n → laneMaskOf p l m < 2 ^ n
  | [], _, _, hm => hm
  | x :: xs, m, hl, hm => by
    show laneMaskOf p xs (if p x then m ||| 2 ^ x else m) < 2 ^ n
    apply laneMaskOf_lt p n xs
    · intro y hy
      exact hl y (List.mem_cons_of_mem x hy)
    · split
      · exact Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right (by decide) (hl x (by simp)))
      · exact hm

/-- No EXEC bit past the wave's lanes. -/
theorem initialExec_lt (e : DispatchEntry) (wg w : Nat) :
    (e.initialExec wg w).toNat < 2 ^ min e.waveSize 64 := by
  unfold DispatchEntry.initialExec
  split
  · rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  · rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (laneMaskOf_lt _ _ _ _ (fun x hx => List.mem_range.mp hx) (Nat.two_pow_pos _))

/-! ## Packed work-item id -/

theorem packWorkitemId_toNat (x y z : Nat) :
    (packWorkitemId (x, y, z) 2).toNat = x % 1024 + y % 1024 * 1024 + z % 1024 * 1048576 := by
  have hx : x % 1024 < 2 ^ 10 := Nat.mod_lt _ (by decide)
  have hxy : (y % 1024) <<< 10 + x % 1024 < 2 ^ 20 := by
    rw [Nat.shiftLeft_eq]
    simp only [Nat.reducePow]
    omega
  have h1 : (2 : Nat) ≥ 1 := by decide
  have h2 : (2 : Nat) ≥ 2 := by decide
  simp only [packWorkitemId, h1, h2, ite_true]
  rw [BitVec.toNat_ofNat, Nat.or_comm (x % 1024), ← Nat.shiftLeft_add_eq_or_of_lt hx,
    Nat.or_comm _ ((z % 1024) <<< 20), ← Nat.shiftLeft_add_eq_or_of_lt hxy]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  omega

theorem packWorkitemId_x (x y z : Nat) : (packWorkitemId (x, y, z) 2).toNat % 1024 = x % 1024 := by
  rw [packWorkitemId_toNat]; omega

theorem packWorkitemId_y (x y z : Nat) :
    (packWorkitemId (x, y, z) 2).toNat / 1024 % 1024 = y % 1024 := by
  rw [packWorkitemId_toNat]; omega

theorem packWorkitemId_z (x y z : Nat) :
    (packWorkitemId (x, y, z) 2).toNat / 1048576 = z % 1024 := by
  rw [packWorkitemId_toNat]; omega

/-! ## STATUS.IN_TG -/

theorem workgroupStatus_inTg (s : BitVec 32) (n : Nat) :
    (workgroupStatus s n).getLsbD 11 = decide (1 < n) := by
  unfold workgroupStatus statusInTg
  split <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] <;> simp_all

theorem workgroupStatus_other (s : BitVec 32) (n i : Nat) (hi : i ≠ 11) :
    (workgroupStatus s n).getLsbD i = s.getLsbD i := by
  unfold workgroupStatus statusInTg
  by_cases h32 : i < 32
  · by_cases h11 : i < 11
    · split <;>
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] <;> simp [h32, h11]
    · have hne : i - 11 ≠ 0 := by omega
      split <;>
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] <;> simp [h32, h11, hne]
  · rw [BitVec.getLsbD_of_ge s i (by omega), BitVec.getLsbD_of_ge _ i (by omega)]

/-! ## LDS -/

theorem ldsAllocationBytes_ge (r : Nat) : r ≤ ldsAllocationBytes .cdna4 r := by
  simp only [ldsAllocationBytes, ldsAllocationGranule, alignUp]
  omega

theorem ldsAllocationBytes_granule (r : Nat) : ldsAllocationBytes .cdna4 r % 1280 = 0 := by
  simp only [ldsAllocationBytes, ldsAllocationGranule, alignUp]
  omega

/-- An admitted dispatch's workgroup LDS allocation fits the CU. -/
theorem admit_lds (dev : DeviceConfig) (pkt : AqlPacket) (kd : KernelDescriptor) (e : DispatchEntry)
    (h : admit dev pkt kd = .ok e) :
    ldsAllocationBytes .cdna4 e.groupSegmentFixedSize ≤ dev.ldsSizeKb * 1024 := by
  unfold admit at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    simp only
    omega

/-! ## Memory image -/

/-- A byte covered by the last segment's written bytes reads from that segment. -/
theorem byte_push_of_mem (segs : Array Segment) (s : Segment) (a : Nat)
    (h : s.base ≤ a ∧ a < s.base + s.bytes.size) :
    ({ segments := segs.push s } : LaunchImage).byte a =
      BitVec.ofNat 8 (byteAt s.bytes (a - s.base)) := by
  simp only [LaunchImage.byte]
  rw [Array.findRev?_push_of_pos (by simp [h.1, h.2])]

/-! ## Wave identities -/

/-- Slot 0 of a CU is placed whatever the block sizes. -/
theorem slot0_placed (c : WaveConfig) (h : 0 < c.arch.maxWaveSlots) :
    WaveIdent.Placed c { slot := 0, sgprBase := 0, vgprBase := 0 } := by
  simp [WaveIdent.Placed, h]

/-- rocjitsu's mi350x CU gives each slot a 104-word SGPR block (`sgprs_per_wf`), so slot 1
starts at SGPR 104; the launch's wave configuration carries that block, so the wave is placed. -/
theorem slot1_mi350x_placed (e : DispatchEntry) :
    WaveIdent.Placed (e.waveConfig {}) { slot := 1, sgprBase := 104, vgprBase := 512 } := by
  show 1 < 32 ∧ 104 % 104 = 0 ∧ 512 % 512 = 0
  decide

/-- Every launched wave in one of the 32 slots is placed in the launch's wave configuration:
slot `k`'s blocks start at SGPR `k · sgprs_per_wf` (the configuration's `sgprBlock`) and VGPR
`k · vgprs_per_wf`. -/
theorem waveIdent_placed (dev : DeviceConfig) (e : DispatchEntry) (pl : WgPlacement) (wg w : Nat)
    (hs : pl.firstSlot + w < 32) (hv : dev.vgprsPerWf % 512 = 0) :
    (waveIdent dev e pl wg w).Placed (e.waveConfig dev) := by
  refine ⟨hs, ?_, ?_⟩
  · show (pl.firstSlot + w) * dev.sgprsPerWf % dev.sgprsPerWf = 0
    exact Nat.mul_mod_left _ _
  · show (pl.firstSlot + w) * dev.vgprsPerWf % 512 = 0
    rw [Nat.mul_mod, hv, Nat.mul_zero, Nat.zero_mod]

/-! ## Smoke tests

The `enables_all` descriptor of `oracle/launch/src/enables.s` (fixture `enables_all_3d`): 4096
bytes of LDS, a 48-byte private segment, user SGPRs dispatch ptr, queue ptr, kernarg ptr,
dispatch id, private segment size and 2 preloaded kernarg words from word 1, workgroup ids x/y/z
and info, three work-item id components, 48 SGPRs, 24 VGPRs, AccVGPRs from 12. Expected values
are the native record's. -/

def kdSmoke : KernelDescriptor :=
  { groupSegmentFixedSize := 4096, privateSegmentFixedSize := 48, kernargSize := 32,
    entryOffset := 0x12c0, rsrc3 := 0x2, rsrc1 := 0x04049142, rsrc2 := 0x1797,
    codeProperties := 0x5e, kernargPreload := 0x82 }

def pktSmoke : AqlPacket :=
  { setup := 3, workgroupSize := { x := 8, y := 4, z := 2 }, gridSize := { x := 20, y := 6, z := 3 },
    privateSegmentSize := 0, groupSegmentSize := 0, kernelObject := 0x10540,
    kernargAddress := 0x400000 }

def kernargSmoke : ByteArray := ⟨(Array.range 32).map fun k => (k / 4 + 1).toUInt8⟩

def imgSmoke : LaunchImage :=
  { segments := #[{ name := "kernarg", base := 0x400000, bytes := kernargSmoke, size := 32 }] }

#guard kdSmoke.initialMode == 0x00800049
#guard kdSmoke.userSgprCount == 11
#guard kdSmoke.accumVgprBase == 12
#guard packWorkitemId (3, 2, 1) 2 == 0x00100803
#guard packWorkitemId (3, 2, 1) 1 == 0x00000803
#guard workgroupInfo 1 0 == 0x80000001
#guard workgroupInfo 4 3 == 0x00300004
#guard ldsAllocationBytes .cdna4 4096 == 5120
#guard ldsAllocationBytes .cdna4 163840 == 163840
#guard workgroupStatus 0 4 == 0x800
#guard workgroupStatus 0x800 1 == 0

#guard match admit {} pktSmoke kdSmoke with
  | .ok e => e.totalWgs == 12 && e.wfsPerWg == 1 && e.sgprsPerWf == 48 && e.vgprsPerWf == 24 &&
      e.entryPc == 0x11800 && e.initialExec 5 0 == 0x00000f0f00000f0f &&
      e.initialExec 0 0 == BitVec.allOnes 64 && e.scratchPerWave == 3072
  | .error _ => false

-- Wave 0 of workgroup 5 in slot 0 of CU 5: the native record's SGPRs, v0 and scratch.
#guard match admit {} pktSmoke kdSmoke with
  | .ok e =>
    match initWave {} e imgSmoke { se := 0, cu := 5, ldsBase := 0, firstSlot := 0 } 5 0 with
    | .ok s =>
      s.readCell (.sgpr 4) == 0x400000 && s.readCell (.sgpr 8) == 0x30 &&
        s.readCell (.sgpr 9) == 0x02020202 && s.readCell (.sgpr 10) == 0x03030303 &&
        s.readCell (.sgpr 11) == 2 && s.readCell (.sgpr 12) == 1 && s.readCell (.sgpr 13) == 0 &&
        s.readCell (.sgpr 14) == 0x80000001 && s.readCell (.sgpr 32) == 32 &&
        s.readCell (.vgpr 0 63) == 0x00100c07 && s.scratch.flatScratch == 0x100003c00 &&
        s.lds.size == 5120 && s.status == 0 && decide s.Valid
    | .error _ => false
  | .error _ => false

-- The same wave in slot 1: the native identity (SGPR base 104, the CU's 104-word block) is
-- `Valid`, and its SGPR block has the native 104 words.
#guard match admit {} pktSmoke kdSmoke with
  | .ok e =>
    match initWave {} e imgSmoke { se := 0, cu := 5, ldsBase := 0, firstSlot := 1 } 5 0 with
    | .ok s => s.ident.sgprBase == 104 && (e.waveConfig {}).sgprBlock == 104 && decide s.Valid
    | .error _ => false
  | .error _ => false

-- Placement: whole-LDS workgroups take CU 0, 1, ... of shader engine 0, then engine 1; the 37th
-- does not fit.
#guard
  let dev : DeviceConfig := {}
  let step := fun (acc : Option PlacementState × List (Nat × Nat)) (_ : Nat) =>
    match acc.1 with
    | none => acc
    | some st => match st.allocate dev 1 163840 with
      | some (pl, st') => (some st', acc.2 ++ [(pl.se, pl.cu)])
      | none => (none, acc.2)
  let (st, pls) := (List.range 37).foldl step (some (PlacementState.init dev), [])
  st.isNone && pls.length == 36 && pls.take 2 == [(0, 0), (0, 1)] && pls[9]? == some (1, 0)

end RjIsa.Launch
