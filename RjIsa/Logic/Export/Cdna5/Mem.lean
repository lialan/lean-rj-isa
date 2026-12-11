-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Inflight
import RjIsa.Logic.Cdna5.MemLift.Prog

/-!
# gfx1250 exported goals of regions with memory instructions

A region with scalar loads (`s_load_b32/b64/b96/b128`) or global stores
(`global_store_b32/b64`) reads or writes data memory. Its exported goal
(`tools/isadiff/export_lean.py --arch cdna5`, `docs/auto.md`, "Memory in the region") is stated
on the gfx1250 wave machine with memory (`Logic.Cdna5.mmachine`, the `forms5` table), for every
input that completes no wait counter (`MemGoal`):

* `MemPre k acc b₁ c₁ b₂ c₂ st`, the precondition: the issue-level precondition `Pre k` of the
  wave, nothing pending (`Logic.Cdna5.Idle`), both codes in memory on code lines
  (`Logic.Cdna5.Loaded`), the address space's script completing every access (`Scripted`), and
  every data access of either side, listed by the goal as terms of the entry wave and the entry
  bytes (`acc`), completing: in bounds below `2^64`, on a data page (not a code page) of a run
  that allows it (`MemLift.AccessOk`). The list holds the accesses of both sides, so the goal
  assumes neither side faults: a strengthening of rj_isa_diff's input domain, which excludes the
  inputs on which the old side faults.
* `MemObs k st (ω, M)`, the observation: the live-out cells as `Obs k`, and the backing's bytes
  everywhere (`M`). The access log, the access index, the touched pages and the counters are not
  observed.

The terms of `acc` use the wave's cells and the bytes: `smemAddr lo hi off` (the dword-aligned
scalar address of the SGPR pair `lo`, `hi` plus `off`), `MemLift.wordOf M a` (a little-endian
dword) and `gAddr lo hi voff ioff` (a global address: SADDR plus the sign-extended VGPR offset
plus the offset field). The two codes are in one memory: the exporter places the new code
0x10000 bytes higher when the case has it where the old code is (the regions read no PC).

`memPre_sat_of`: the precondition holds of a wave satisfying `Pre k` on the image of the two
codes (`MachineLift.image`, zero elsewhere) in `codeLayout`, whose code pages are the lines of
the codes and whose one run allows every access, when the listed accesses of that state avoid
the code lines (`accessOkB`, checked by evaluation). The wave is `satState k` with the SGPRs the
contract's constraints need set (`withSgprs`, `pre_withSgprs`).
-/

namespace RjIsa.Logic.Export.Cdna5

open RjIsa RjIsa.Logic RjIsa.Mem
open RjIsa.Logic.Export (Key Contract)
open RjIsa.Logic.Cdna5.MemLift (DataAccess AccessOk Bytes smemAddr gAddr)
open RjIsa.Verify.MachineMem (Scripted DataOk)

/-! ## Precondition, observation, goal -/

/-- The machine precondition of a memory goal (module docstring). -/
def MemPre (k : Contract) (acc : WaveState cfg → Bytes → List DataAccess) (b₁ : BitVec 64)
    (c₁ : Array (BitVec 32)) (b₂ : BitVec 64) (c₂ : Array (BitVec 32))
    (st : Machine.Isa.cdna5.State cfg) : Prop :=
  Pre k st.slot.wave ∧ Logic.Cdna5.Idle st ∧ Logic.Cdna5.Loaded b₁ c₁ st ∧
    Logic.Cdna5.Loaded b₂ c₂ st ∧ Scripted st.cu.mem.vm ∧
    ∀ a ∈ acc st.slot.wave st.cu.mem.vm.mem.get, AccessOk st.cu.mem.vm.layout a

/-- The observation of a memory goal: the live-out cells and the backing's bytes. -/
def MemObs (k : Contract) (st : Machine.Isa.cdna5.State cfg) (ω : (Key → BitVec 32) × Bytes) : Prop :=
  Obs k st.slot.wave ω.1 ∧ ∀ a, st.cu.mem.vm.mem.get a = ω.2 a

/-- **A memory goal**: for every input that completes no wait counter, the two machine regions
are equivalent under `MemPre` with the observation `MemObs`. -/
def MemGoal (k : Contract) (acc : WaveState cfg → Bytes → List DataAccess) (b₁ : BitVec 64)
    (c₁ : Array (BitVec 32)) (b₂ : BitVec 64) (c₂ : Array (BitVec 32)) : Prop :=
  ∀ inp : Machine.Inputs, (∀ n, inp.releases n = []) →
    Equiv (Logic.Cdna5.mmachine cfg Exec.Table.forms5 inp) (MemPre k acc b₁ c₁ b₂ c₂) (MemObs k)
      (Logic.Cdna5.mregion b₁ c₁.size (MemPre k acc b₁ c₁ b₂ c₂))
      (Logic.Cdna5.mregion b₂ c₂.size (MemPre k acc b₁ c₁ b₂ c₂))

/-! ## Satisfiability -/

/-- The 64-byte lines the fetch windows of `code` at `b` meet. -/
def codeLines (b : BitVec 64) (code : Array (BitVec 32)) : List Nat :=
  (List.range ((MachineLift.lineOf (b.toNat + 4 * code.size + 11) + 64 -
    MachineLift.lineOf b.toNat) / 64)).map fun i => MachineLift.lineOf b.toNat + 64 * i

/-- One run of 64-byte pages over the address space, allowing every access. -/
def fullRun : PageRun :=
  { base := 0, pages := 2 ^ 58, perm := { readable := true, writable := true, executable := true } }

/-- `fullRun`, the code lines of both codes as code pages. -/
def codeLayout (b₁ : BitVec 64) (c₁ : Array (BitVec 32)) (b₂ : BitVec 64)
    (c₂ : Array (BitVec 32)) : Layout :=
  { runs := [fullRun], pageBytes := 64, codePages := codeLines b₁ c₁ ++ codeLines b₂ c₂ }

/-- `AccessOk` on `codeLayout`, as a Boolean. -/
def accessOkB (L : Layout) (a : DataAccess) : Bool :=
  decide (a.addr.toNat + a.size ≤ 2 ^ 64) &&
    (List.range a.size).all fun i => !L.isCode (a.addr.toNat + i)

theorem lineOf_le (a : Nat) : MachineLift.lineOf a ≤ a := Nat.sub_le _ _

theorem lineOf_mod (a : Nat) : MachineLift.lineOf a % 64 = 0 := by
  unfold MachineLift.lineOf
  omega

theorem runOf_codeLayout {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {x : Nat}
    (hx : x < 2 ^ 64) :
    (codeLayout b₁ c₁ b₂ c₂).runOf? x = some fullRun := by
  simp [Layout.runOf?, codeLayout, fullRun, hx]

theorem mem_codeLines {b : BitVec 64} {code : Array (BitVec 32)} {x : Nat}
    (h1 : MachineLift.lineOf b.toNat ≤ x)
    (h2 : x < MachineLift.lineOf (b.toNat + 4 * code.size + 11) + 64) :
    x - x % 64 ∈ codeLines b code := by
  have m1 := lineOf_mod b.toNat
  have m2 := lineOf_mod (b.toNat + 4 * code.size + 11)
  simp only [codeLines, List.mem_map, List.mem_range]
  refine ⟨(x - x % 64 - MachineLift.lineOf b.toNat) / 64, ?_, ?_⟩
  · omega
  · omega

theorem codeLines_layout {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    (hf₁ : b₁.toNat + 4 * c₁.size + 16 ≤ 2 ^ 64) (hf₂ : b₂.toNat + 4 * c₂.size + 16 ≤ 2 ^ 64) :
    MachineLift.CodeLines (codeLayout b₁ c₁ b₂ c₂) b₁.toNat c₁.size ∧
      MachineLift.CodeLines (codeLayout b₁ c₁ b₂ c₂) b₂.toNat c₂.size := by
  have hl : ∀ a, MachineLift.lineOf a ≤ a := lineOf_le
  have hm := lineOf_mod
  refine ⟨⟨Nat.zero_lt_succ _, fun x h1 h2 => ⟨⟨_, runOf_codeLayout ?_, rfl⟩, ?_⟩⟩,
    ⟨Nat.zero_lt_succ _, fun x h1 h2 => ⟨⟨_, runOf_codeLayout ?_, rfl⟩, ?_⟩⟩⟩
  · have := hl (b₁.toNat + 4 * c₁.size + 11); have := hm (b₁.toNat + 4 * c₁.size + 11); omega
  · simp only [Layout.isCode, Layout.pageOf, codeLayout, List.contains_iff_mem, List.mem_append]
    exact .inl (mem_codeLines h1 h2)
  · have := hl (b₂.toNat + 4 * c₂.size + 11); have := hm (b₂.toNat + 4 * c₂.size + 11); omega
  · simp only [Layout.isCode, Layout.pageOf, codeLayout, List.contains_iff_mem, List.mem_append]
    exact .inr (mem_codeLines h1 h2)

theorem accessOk_of_B {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {a : DataAccess}
    (h : accessOkB (codeLayout b₁ c₁ b₂ c₂) a = true) : AccessOk (codeLayout b₁ c₁ b₂ c₂) a := by
  simp only [accessOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨h.1, fun i hi => ⟨⟨_, runOf_codeLayout (by omega), ?_⟩, h.2 i hi⟩⟩
  cases a.kind <;> rfl

/-- The machine state of `memPre_sat_of`: the wave `w`, idle, the two codes in memory on
`codeLayout`. -/
def memState (w : WaveState cfg) (b₁ : BitVec 64) (c₁ : Array (BitVec 32)) (b₂ : BitVec 64)
    (c₂ : Array (BitVec 32)) : Machine.Isa.cdna5.State cfg :=
  { slot := { wave := w },
    cu := { mem := { vm := { layout := codeLayout b₁ c₁ b₂ c₂,
                             mem := { init := MachineLift.image b₁.toNat c₁ b₂.toNat c₂ } },
                     lds := #[] } } }

theorem image_words {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    (hd : b₁.toNat + 4 * c₁.size ≤ b₂.toNat ∨ b₂.toNat + 4 * c₂.size ≤ b₁.toNat) :
    (∀ k (hk : k < c₁.size), MachineLift.wordAt
        ({ init := MachineLift.image b₁.toNat c₁ b₂.toNat c₂ } : Backing) (b₁.toNat + 4 * k) =
        c₁[k]) ∧
      ∀ k (hk : k < c₂.size), MachineLift.wordAt
        ({ init := MachineLift.image b₁.toNat c₁ b₂.toNat c₂ } : Backing) (b₂.toNat + 4 * k) =
        c₂[k] := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · refine MachineLift.wordAt_of_bytes fun i hi => ?_
    show ({ init := MachineLift.image b₁.toNat c₁ b₂.toNat c₂ } : Backing).get _ = _
    have hc : b₁.toNat ≤ b₁.toNat + 4 * k + i ∧ b₁.toNat + 4 * k + i < b₁.toNat + 4 * c₁.size := by
      omega
    rw [MachineLift.image_get, MachineLift.image, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have : b₁.toNat + 4 * k + i - b₁.toNat = 4 * k + i := by omega
    rw [this, MachineLift.codeByte_at c₁ hk hi]
  · refine MachineLift.wordAt_of_bytes fun i hi => ?_
    show ({ init := MachineLift.image b₁.toNat c₁ b₂.toNat c₂ } : Backing).get _ = _
    have hn : ¬ (b₁.toNat ≤ b₂.toNat + 4 * k + i ∧
        b₂.toNat + 4 * k + i < b₁.toNat + 4 * c₁.size) := by omega
    have hc : b₂.toNat ≤ b₂.toNat + 4 * k + i ∧ b₂.toNat + 4 * k + i < b₂.toNat + 4 * c₂.size := by
      omega
    rw [MachineLift.image_get, MachineLift.image, ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have : b₂.toNat + 4 * k + i - b₂.toNat = 4 * k + i := by omega
    rw [this, MachineLift.codeByte_at c₂ hk hi]

theorem get_init (f : Nat → BitVec 8) : ({ init := f } : Backing).get = f := by
  funext a
  simp [Backing.get]

/-- `s` with the SGPRs `xs` set (the witness of a precondition with constraints on SGPRs). -/
def withSgprs (s : WaveState cfg) : List (Nat × BitVec 32) → WaveState cfg
  | [] => s
  | (r, v) :: xs => withSgprs { s with sgpr := s.sgpr.setIfInBounds r v } xs

theorem withSgprs_eq (s : WaveState cfg) :
    ∀ xs, ∃ v, withSgprs s xs = { s with sgpr := v }
  | [] => ⟨s.sgpr, rfl⟩
  | (r, x) :: xs => by
    obtain ⟨v, hv⟩ := withSgprs_eq { s with sgpr := s.sgpr.setIfInBounds r x } xs
    exact ⟨v, hv⟩

/-- **The witness wave**: `satState k` with the SGPRs `xs` set satisfies `Pre k` when the
contract's constraints hold of it (checked by evaluation) and it has no input masks. -/
theorem pre_withSgprs (k : Contract) (xs : List (Nat × BitVec 32))
    (hc : k.constraints.all (holdsB (withSgprs (satState k) xs)) = true)
    (hm : k.inputMasks = []) : Pre k (withSgprs (satState k) xs) := by
  obtain ⟨v, hv⟩ := withSgprs_eq (satState k) xs
  have hi : Step.issuable (WaveState.dispatchRaw cfg default 0) = true := rfl
  have he : (WaveState.dispatchRaw cfg default 0).execMask ≠ 0 := by decide
  have hw : (WaveState.dispatchRaw cfg default 0).vgprWriteMaskView = cfg.laneMask := by
    simp [WaveState.vgprWriteMaskView, WaveState.dispatchRaw]
  rw [List.all_eq_true] at hc
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun c h => holds_of_holdsB (hc c h), by simp [hm]⟩
  · rw [hv]; rfl
  · rw [hv]
    exact (WavePilot.issuable_congr (s := WaveState.dispatchRaw cfg default 0) rfl rfl rfl rfl
      rfl rfl rfl rfl).trans hi
  · rw [hv]; rfl
  · rw [hv]; rfl
  · rw [hv]; exact hw
  · rw [hv]; exact he

theorem sleep_withSgprs (k : Contract) (xs : List (Nat × BitVec 32)) :
    (withSgprs (satState k) xs).sleep.cycles = 0 := by
  obtain ⟨v, hv⟩ := withSgprs_eq (satState k) xs
  rw [hv]; rfl

/-- **`MemPre` is satisfiable** when a wave `w` satisfies `Pre k`, is not sleeping, the codes fit
and do not overlap, and the listed accesses of `w` on the image of the codes avoid their code
lines (checked by evaluation). -/
theorem memPre_sat_of {k : Contract} {acc : WaveState cfg → Bytes → List DataAccess}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {w : WaveState cfg} (hw : Pre k w)
    (hsl : w.sleep.cycles = 0)
    (hf₁ : b₁.toNat + 4 * c₁.size + 16 ≤ 2 ^ 64) (hf₂ : b₂.toNat + 4 * c₂.size + 16 ≤ 2 ^ 64)
    (hd : b₁.toNat + 4 * c₁.size ≤ b₂.toNat ∨ b₂.toNat + 4 * c₂.size ≤ b₁.toNat)
    (hacc : (acc w (MachineLift.image b₁.toNat c₁ b₂.toNat c₂)).all
      (accessOkB (codeLayout b₁ c₁ b₂ c₂)) = true) :
    ∃ st, MemPre k acc b₁ c₁ b₂ c₂ st := by
  obtain ⟨hl₁, hl₂⟩ := codeLines_layout (b₁ := b₁) (c₁ := c₁) (b₂ := b₂) (c₂ := c₂) hf₁ hf₂
  obtain ⟨hw₁, hw₂⟩ := image_words (b₁ := b₁) (c₁ := c₁) (b₂ := b₂) (c₂ := c₂) hd
  rw [List.all_eq_true] at hacc
  exact ⟨memState w b₁ c₁ b₂ c₂, hw, ⟨rfl, hsl, hw.noMemTrap⟩, ⟨hf₁, hw₁, hl₁⟩, ⟨hf₂, hw₂, hl₂⟩,
    fun _ => rfl, fun a ha => accessOk_of_B (hacc a (by
      have e : (memState w b₁ c₁ b₂ c₂).cu.mem.vm.mem.get =
          MachineLift.image b₁.toNat c₁ b₂.toNat c₂ := get_init _
      rw [← e]; exact ha))⟩

end RjIsa.Logic.Export.Cdna5
