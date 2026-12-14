-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneRuns

/-!
# The log entries of a per-lane access

`Verify.AccessLog.laneKeys pb k E a S` are the log keys of a per-lane access of `S` bytes on the
EXEC lanes `E` at the lane addresses `a`: the lane-ordered runs of the lanes, each run's page
chunks. A run joins lanes at consecutive slots, so one entry may span several lanes.

`mem_laneKeys`: every such entry is a complete, not injected access of kind `k`, and each of its
bytes is a byte of the access of one lane of `E` (`[a l, a l + S)`). An entry therefore uses only
bytes that the lanes' accesses use.

## The log lemmas of the lifting

`Verify.AccessLog.LogExt v v' ks` is the log invariant: the log of `v'` is the log of `v`
followed by entries whose keys (`Verify.AccessLog.key`: operation, access kind, address, size,
outcome, injected) are `ks`, and the faults and the translation-fault count are kept. It
composes by `LogExt.trans`.

* Steps. `MemLift.machine_step_alu` (ALU instructions and satisfied waits) and
  `machine_step_end_log` (`s_endpgm`) append nothing. `MemLift.machine_step_sload` appends the
  page chunks of the scalar load (`transferKeys .read`). `MemLift.machine_step_gstore` appends
  the page chunks of the uniform store once per EXEC lane. `machine_step_lload` and
  `machine_step_lstore` append `laneKeys` of the lane addresses. Each instruction fetch appends
  nothing (`Verify.AccessLog.fetch_lines_log`).
* Run-invariant steps. `minv_alu_log`, `minv_sload_log`, `minv_lload_log`, `minv_lstore_log`.
* Regions. `MemLift.mrun_reach_log` (`MemLift.mkeys`), `lrun_reach_log` (`lkeys`) and
  `lift_run_mem_log` (no entry). A sequence of regions (`reach_noexit_seq`) appends the
  concatenation of the regions' keys (`LogExt.trans`).

Each `_log` lemma is the lemma without the suffix with the log as one more conclusion; the
lemma without the suffix is kept with its statement.
-/

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Mem
open RjIsa.Verify.AccessLog (LogKey laneKeys laneArr addr_laneArr mem_transferKeys)

/-- **Every byte of a per-lane access's log entry** is a byte of one EXEC lane's access. -/
theorem mem_laneKeys {pb : Nat} {k : AccessKind} {E : BitVec 64} {a : Nat → Nat} {S : Nat}
    (hS : 0 < S) {key : LogKey} (h : key ∈ laneKeys pb k E a S) :
    key.outcome = .complete ∧ key.injected = false ∧
      (key.op = .write ∧ key.kind = none ∧ k = .write ∨
        key.op = .read ∧ key.kind = some k ∧ k ≠ .write) ∧
      ∀ j < key.size, ∃ l ∈ Lanes.lanesOf E.toNat 32,
        a l ≤ key.addr + j ∧ key.addr + j < a l + S := by
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 h
  obtain ⟨m1, m2, m3, m4, m5⟩ := mem_transferKeys hk
  obtain ⟨hg, hl⟩ := laneOrderedRuns_runs (laneArr a) E.toNat 32 hS
  obtain ⟨-, n, -, hsz, hadr⟩ := hg r hr
  refine ⟨m3, m4, m5, fun j hj => ?_⟩
  have hx1 : r.address ≤ key.addr + j := by omega
  have hx2 : key.addr + j < r.address + n * S := by rw [← hsz]; omega
  have e := Nat.div_add_mod (key.addr + j - r.address) S
  have m := Nat.mod_lt (key.addr + j - r.address) hS
  generalize (key.addr + j - r.address) / S = i at e
  generalize (key.addr + j - r.address) % S = q at e m
  rw [Nat.mul_comm] at e
  have hi : i < n := by
    by_cases hc : i < n
    · exact hc
    · exfalso
      have : n * S ≤ i * S := Nat.mul_le_mul_right S (by omega)
      omega
  have hlane : r.firstLane + i ∈ Lanes.lanesOf E.toNat 32 := by
    rw [← hl]
    refine List.mem_flatMap.2 ⟨r, hr, ?_⟩
    simp only [runLanes, hsz, Nat.mul_div_cancel _ hS, List.mem_range'_1]
    omega
  have hl32 : r.firstLane + i < 32 := (Verify.MachineMem.mem_lanesOf.1 hlane).1
  have ha := hadr i hi
  rw [addr_laneArr a hl32] at ha
  exact ⟨_, hlane, by rw [ha]; omega, by rw [ha]; omega⟩

end RjIsa.Logic.Cdna5.Lift
