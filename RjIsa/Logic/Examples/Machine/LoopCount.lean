-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.LoopCount
import RjIsa.Logic.MachineLift

/-!
# `loop_count` on the wave machine, with the memory system

`RjIsa.Logic.Examples.V5.LoopCount.loop_spec` lifted to the wave machine of `RjIsa.Machine`
(`MachineWave.machine`): the loop's six words in the memory image at `b`, fetched through the
instruction cache and the address space.

`loop_machine`: from every machine state in `LPre b` (the wave `Ready`, no retained memory request
and no sleep, the code loaded at `b`; any instruction-cache state), for inputs that complete no
wait counter, the machine region `mloop b` (entered at `b`, left at `b + 24`) reaches its exit for
every trip count, and

* the wave is in `Post` of the entry wave (`s3 = s2 * s4`, `s4 = 0`, SCC clear,
  `v1 = v1 + s4 * v2` on the lanes of `EXEC & vgpr_write_mask`, every other cell but STATUS and
  the PC kept, the wave `Ready`);
* the memory system: the memory image (the backing bytes), the page layout and the LDS are the
  entry state's. The loop has no memory instruction; its fetches change only the instruction
  cache and the address space's fetch count.

The proof is `MachineLift.lift_run_mem` (each plain ALU issue of the issue-level run is one
machine step that keeps the memory system but the fetch's address space) on the issue-level run
of `loop_spec`. `lpre_sat`: `LPre b` holds of a dispatched wave with the code in a flat executable
image when the code and a 16-byte margin fit below `2^64`.
-/

namespace RjIsa.Logic.Examples.Machine.LoopCount

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Logic RjIsa.Logic.MachineLift
open RjIsa.Logic.Examples.V5 RjIsa.Logic.Examples.V5.LoopCount
open RjIsa.Verify.V5 (cfg)

variable {inp : Inputs}

/-- The machine precondition: the wave `Ready`, nothing pending, the loop's code at `b`. -/
def LPre (b : BitVec 64) (st : State cfg) : Prop :=
  Ready st.slot.wave ∧ Idle st ∧ Loaded b code st

/-- The machine region of the loop at `b`: entered at `b`, left at `b + 24`. -/
abbrev mloop (b : BitVec 64) : Region Unit (State cfg) (BitVec 64) := mregion b code.size (LPre b)

theorem readCell_withClocks (k : EnvCursor) (w : WaveState cfg) (x : Cell) :
    (withClocks inp k w).readCell x = w.readCell x := by
  cases x <;> rfl

theorem act_withClocks (k : EnvCursor) (w : WaveState cfg) : act (withClocks inp k w) = act w :=
  rfl

/-- `Post` does not read the CU clock view the inputs set. -/
theorem post_withClocks {k k' : EnvCursor} {w₀ w : WaveState cfg}
    (h : Post (withClocks inp k w₀) (withClocks inp k' w)) : Post w₀ w := by
  obtain ⟨hr, ha, h3, h4, hc, hv, hk⟩ := h
  refine ⟨⟨hr.1, hr.2, hr.3⟩, ha, ?_, ?_, hc, fun l hl => ?_, fun x hx => ?_⟩
  · simpa only [readCell_withClocks] using h3
  · simpa only [readCell_withClocks] using h4
  · simpa only [readCell_withClocks, v1At, act_withClocks] using hv l hl
  · simpa only [readCell_withClocks] using hk x hx

/-- **`loop_count` on the wave machine.** From every machine state in `LPre b`, for inputs that
complete no wait counter, the machine region reaches `b + 24` with the wave in `Post` of the
entry wave, and the memory image, the page layout and the LDS unchanged. -/
theorem loop_machine (hrel : ∀ k, inp.releases k = []) (b : BitVec 64) (st : State cfg)
    (hst : LPre b st) :
    ∃ u, (mloop b).Reach (MachineWave.machine cfg Table.forms inp) st (.exit u) ∧
      Post st.slot.wave u.slot.wave ∧ u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ u.cu.mem.lds = st.cu.mem.lds := by
  obtain ⟨hr, hidle, hl⟩ := hst
  have hw : Ready (withClocks inp st.cu.cursor st.slot.wave) := ⟨hr.1, hr.2, hr.3⟩
  obtain ⟨t, ⟨n, hn⟩, hpost⟩ := loop_spec b _ hw
  obtain ⟨u, hu, e, hm, hly, hlds⟩ := lift_run_mem (table := Table.forms) hrel (P := LPre b) n hn
    (init_withClocks b code.size _ st) hw.3 ⟨hidle.1, hidle.2⟩ (hl.of_vm rfl rfl)
  refine ⟨u, hu, post_withClocks (inp := inp) (k := st.cu.cursor) (k' := u.cu.cursor) ?_, hm,
    hly, hlds⟩
  rw [e]
  exact hpost

/-- `LPre b` is satisfiable: a dispatched wave with the code in a flat executable image. -/
theorem lpre_sat (b : BitVec 64) (hb : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64) :
    ∃ st, LPre b st := by
  have hw : Ready (WaveState.dispatchRaw cfg default 0) :=
    ⟨by simp [WaveState.dispatchRaw], by simp [WaveState.dispatchRaw, WaveState.gprIdxEn], rfl⟩
  obtain ⟨st, hp, hi, hl, -⟩ := mpre_sat (pre := Ready) (c₂ := #[]) (b₂ := b) hw rfl hb
    (by simp only [List.size_toArray, List.length_nil, Nat.mul_zero, Nat.add_zero]; omega)
    (.inr (by simp))
  exact ⟨st, hp, hi, hl⟩

end RjIsa.Logic.Examples.Machine.LoopCount
