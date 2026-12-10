-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5V1Mem1
import RjIsa.Verify.Scalar
import RjIsa.Verify.Cdna5Wmma

/-!
# cdna5 V1: MEM_VGLOBAL, MEM_VFLAT, MEM_VSCRATCH, VIMAGE (Phase 8)

The four families' forms change no cell at the callback, as for VDS, SMEM and VBUFFER
(`RjIsa.Verify.Cdna5V1Mem1`):

* **Flat bodies** (`RjIsa.Mem.Cdna5.Flat`): every VGLOBAL, VFLAT and VSCRATCH class is a
  descriptor's form (`Flat.Spec.form`): `memForm` of its body, VFLAT `memFormAt` (the body reads
  the scratch lane size from the state; `memFormAt_kframe`). A body's only register-level writes
  are its SADDR read's reports (`readSregM0OperandP`, `readSreg64OperandP`, `readScalar64P`), error
  writes and no location (`globalAddressesP_quiet`, `scratchAddressesP_quiet`,
  `addtidAddressesP_quiet`, `run_quiet`, `body_quiet`); the loads, the returning atomics, the
  async LDS transfers (1607-1610 carry each lane's LDS source in the request) and the cluster
  multicast loads write through the handed-over request. `spec_kframe` frames every descriptor's
  form, on every state.
* **Tensor bodies** (`RjIsa.Mem.Cdna5.Tensor`): `tensor_load_to_lds` and `tensor_store_from_lds`
  hand over the tensor request or fail with a report (`tensor_quiet`).
* Every form changes no cell (`memvglobal_kframe`, `memvflat_kframe`, `memvscratch_kframe`,
  `vimage_kframe`), so at the callback boundary of `Table.forms5` a class of the family changes
  no cell (`memvglobal_unchanged`, `memvflat_unchanged`, `memvscratch_unchanged`,
  `vimage_unchanged`); every listed class has a form (`*_covers`).
-/

namespace RjIsa.Verify.Cdna5V1Mem2

open RjIsa.Operand RjIsa.Exec RjIsa.Verify.Cdna5Scalar RjIsa.Verify.Cdna5V1Mem1
open RjIsa.Mem.Cdna5 (Res)

variable {c : WaveConfig}

/-! ## Read programs -/

/-- `bind` with what the first read program guarantees of its value. -/
theorem RdAll.bind_of {α β : Type} {Q : α → Prop} {P : β → Prop} {p : Rd α} {f : α → Rd β}
    (hp : RdAll p Q) (h : ∀ a, Q a → RdAll (f a) P) : RdAll (p >>= f) P := fun g => by
  rw [Rd.run_bind]
  exact h _ (hp g) g

theorem RdAll.map {α β : Type} {Q : α → Prop} {P : β → Prop} {p : Rd α} {f : α → β}
    (hp : RdAll p Q) (h : ∀ a, Q a → P (f a)) : RdAll (f <$> p) P := fun g => by
  rw [Rd.run_map]
  exact h _ (hp g)

/-- A read program's value whose report list writes no location. -/
abbrev NoLoc {α : Type} (x : α × List Write) : Prop := writeSet x.2 = []

theorem writeSet_append (a b : List Write) : writeSet (a ++ b) = writeSet a ++ writeSet b := by
  simp [writeSet, List.flatMap_append]

theorem error_locs (e : RjIsa.ExecError) : writeSet [.error e] = [] := rfl

/-- `if` over read programs. -/
theorem RdAll.ite' {α : Type} {Q : α → Prop} {p : Prop} [Decidable p] {a b : Rd α}
    (ha : p → RdAll a Q) (hb : ¬p → RdAll b Q) : RdAll (if p then a else b) Q := by
  by_cases h : p
  · simp only [h, ite_true]; exact ha h
  · simp only [h, ite_false]; exact hb h

/-- A join point proved once: the body may assume it for every input. -/
theorem RdAll.jp {α β : Type} {Q : α → Prop} {F : β → Rd α} {B : Rd α}
    (hF : ∀ x, RdAll (F x) Q) (hB : (∀ x, RdAll (F x) Q) → RdAll B Q) : RdAll B Q :=
  hB hF

/-- A join point taking a report list, proved once for inputs whose reports write nothing. -/
theorem RdAll.jp_of {α β : Type} {Q : α → Prop} {F : β × List Write → Rd α} {B : Rd α}
    (hF : ∀ x, NoLoc x → RdAll (F x) Q) (hB : (∀ x, NoLoc x → RdAll (F x) Q) → RdAll B Q) :
    RdAll B Q :=
  hB hF

theorem RdAll.of {α : Type} {Q : α → Prop} {p : Rd α} (h : ∀ g, Q (p.run g)) : RdAll p Q := h

theorem AllRes.liftRd' {α : Type} {P : α → Prop} {p : Rd α} (hp : RdAll p P) :
    AllRes (liftRd p) P := by
  intro g r hr
  simp only [run_liftRd, Except.ok.injEq] at hr
  exact hr ▸ hp g

attribute [local irreducible] RdAll

/-! ## Flat bodies -/

open RjIsa.Mem.Cdna5.Flat (Spec Fields readSregM0OperandP readSreg64OperandP globalAddressesP
  scratchAddressesP addtidAddressesP)

/-- Walk a read program down to its results: `pure` leaves close by `rfl` or a hypothesis, `if`
and `match` split, a step returning a report list (`α × List Write`) keeps its `NoLoc` fact from
`rd_reports`, other steps are bound with no fact. -/
syntax "rd_crawl" : tactic

/-- The report facts the crawler knows. -/
syntax "rd_reports" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rd_reports) => `(tactic| first
      | exact readSregM0OperandP_quiet _ _
      | exact readSreg64OperandP_quiet _ _
      | (refine RdAll.map (readSregM0OperandP_quiet _ _) fun ⟨_, _⟩ h => ?_; exact h)
      | (refine RdAll.map (Q := NoLoc) ?_ fun ⟨_, _⟩ h => ?_; rd_reports; exact h)
      | exact addtidAddressesP_quiet _ _ _
      | exact scratchAddressesP_quiet _ _ _
      | exact globalAddressesP_quiet _ _ _ _ _
      | exact RdAll.of fun g => readScalar64P_locs _ _ g
      | exact RdAll.of fun g => RjIsa.Verify.Cdna5Wmma.readScalar64P_locs5 _ _ g
      | exact RdAll.pure' rfl
      | (refine RdAll.ite' (fun _ => ?_) (fun _ => ?_) <;> rd_reports)
      | (split <;> rd_reports))

set_option hygiene false in
macro_rules
  | `(tactic| rd_crawl) => `(tactic| repeat' (first
      | rfl
      | assumption
      | (apply hj <;> assumption)
      | (refine RdAll.pure' ?_ <;> first | rfl | assumption)
      | (intro jp
         first
         | (refine RdAll.jp_of (F := jp) ?_ fun hj => ?_
            next =>
              intro ⟨_, _⟩ _
              dsimp (config := { zeta := false, proj := false }) only [jp]
              rd_crawl
            next =>
              clear_value jp
              rd_crawl)
         | (refine RdAll.jp (F := jp) ?_ fun hj => ?_
            next =>
              intro _
              dsimp (config := { zeta := false, proj := false }) only [jp]
              rd_crawl
            next =>
              clear_value jp
              rd_crawl)
         | skip)
      | lift_lets
      | (refine RdAll.ite' (fun _ => ?_) (fun _ => ?_))
      | (refine RdAll.bind_of (Q := NoLoc) ?_ fun ⟨_, _⟩ _ => ?_; rd_reports)
      | (refine RdAll.bind fun _ => ?_)
      | (refine RdAll.map (Q := fun _ => True) (fun _ => trivial) fun _ _ => ?_)
      | dsimp (config := { zeta := false, proj := false }) only
      | split))

theorem readSregM0OperandP_quiet (c : WaveConfig) (sel : Nat) :
    RdAll (readSregM0OperandP c sel) NoLoc := by
  unfold readSregM0OperandP
  rd_crawl

theorem readSreg64OperandP_quiet (c : WaveConfig) (sel : Nat) :
    RdAll (readSreg64OperandP c sel) NoLoc := by
  unfold readSreg64OperandP
  refine RdAll.ite' (fun _ => ?_) (fun _ => ?_)
  · rd_crawl
  · refine RdAll.bind_of (readSregM0OperandP_quiet c sel) fun ⟨_, e1⟩ h1 => ?_
    refine RdAll.bind_of (readSregM0OperandP_quiet c (sel + 1)) fun ⟨_, e2⟩ h2 => ?_
    refine RdAll.pure' ?_
    show writeSet (e1 ++ e2) = []
    rw [writeSet_append]
    simp only [NoLoc] at h1 h2
    rw [h1, h2]
    rfl

theorem globalAddressesP_quiet (c : WaveConfig) (env : RjIsa.Mem.Cdna5.Flat.Env) (f : Fields)
    (flat : Bool) (d : RjIsa.Mem.Cdna5.VectorReq) :
    RdAll (globalAddressesP c env f flat d) NoLoc := by
  unfold globalAddressesP
  rd_crawl

theorem scratchAddressesP_quiet (c : WaveConfig) (f : Fields) (d : RjIsa.Mem.Cdna5.VectorReq) :
    RdAll (scratchAddressesP c f d) NoLoc := by
  unfold scratchAddressesP
  rd_crawl

theorem addtidAddressesP_quiet (c : WaveConfig) (f : Fields) (d : RjIsa.Mem.Cdna5.VectorReq) :
    RdAll (addtidAddressesP c f d) NoLoc := by
  unfold addtidAddressesP
  rd_crawl

set_option maxHeartbeats 2000000 in
/-- A Flat body's result writes only its address reads' reports: no location. -/
theorem run_quiet (s : Spec) (env : RjIsa.Mem.Cdna5.Flat.Env) (c : WaveConfig) (f : Fields) :
    RdAll (s.run env c f) Quiet := by
  unfold Spec.run
  rd_crawl

theorem body_quiet (s : Spec) (env : RjIsa.Mem.Cdna5.Flat.Env) (c : WaveConfig) (i : Cdna5.Inst) :
    AllRes (s.body env c i) Quiet :=
  AllRes.liftRd' (run_quiet s env c _)

/-- Every descriptor's form changes no cell: `memForm` of its body, or for VFLAT `memFormAt` on
every state. -/
theorem spec_kframe (s : Spec) : KFrame s.form (fun _ => False) := by
  unfold Spec.form
  split
  · exact memFormAt_kframe
      (b := fun c i st => s.body { scratchLaneSize := st.scratch.laneSize } c i)
      fun c i st => body_quiet s _ c i
  · exact memForm_kframe (b := s.body {}) fun c i => body_quiet s _ c i

/-! ## Tensor bodies -/

/-- A tensor body hands its request over or fails with a report. -/
theorem tensor_quiet (store : Bool) (c : WaveConfig) (i : Cdna5.Inst) :
    AllRes (RjIsa.Mem.Cdna5.Tensor.body store c i) Quiet := by
  unfold RjIsa.Mem.Cdna5.Tensor.body
  refine AllRes.bind_liftRd fun o => ?_
  rcases o with _ | q
  · exact AllRes.pure' (fail_quiet _)
  · dsimp only
    split
    · exact AllRes.pure' (handOver_quiet _)
    · refine AllRes.bind_liftRd fun _ => AllRes.bind_liftRd fun _ => AllRes.pure' ?_
      split
      · exact handOver_quiet _
      · exact fail_quiet _

/-! ## Every form -/

open Families.Cdna5 in
/-- Every MEM_VGLOBAL form changes no cell. -/
theorem memvglobal_kframe {k : Nat} {f : Cdna5.Form} (hf : MemVglobal.table k = some f) :
    KFrame f (fun _ => False) := by
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact spec_kframe s

open Families.Cdna5 in
/-- Every MEM_VFLAT form changes no cell, on every state. -/
theorem memvflat_kframe {k : Nat} {f : Cdna5.Form} (hf : MemVflat.table k = some f) :
    KFrame f (fun _ => False) := by
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact spec_kframe s

open Families.Cdna5 in
/-- Every MEM_VSCRATCH form changes no cell. -/
theorem memvscratch_kframe {k : Nat} {f : Cdna5.Form} (hf : MemVscratch.table k = some f) :
    KFrame f (fun _ => False) := by
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact spec_kframe s

open Families.Cdna5 in
/-- Both VIMAGE forms change no cell. -/
theorem vimage_kframe {k : Nat} {f : Cdna5.Form} (hf : Vimage.table k = some f) :
    KFrame f (fun _ => False) := by
  unfold Vimage.table at hf
  split at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    exact memForm_kframe fun c i => tensor_quiet _ c i

/-! ## The callback boundary -/

theorem memvglobal_mem :
    (Families.Cdna5.MemVglobal.table, Families.Cdna5.MemVglobal.classes) ∈ Table.families5 := by
  simp [Table.families5]

theorem memvflat_mem :
    (Families.Cdna5.MemVflat.table, Families.Cdna5.MemVflat.classes) ∈ Table.families5 := by
  simp [Table.families5]

theorem memvscratch_mem :
    (Families.Cdna5.MemVscratch.table, Families.Cdna5.MemVscratch.classes) ∈ Table.families5 := by
  simp [Table.families5]

theorem vimage_mem :
    (Families.Cdna5.Vimage.table, Families.Cdna5.Vimage.classes) ∈ Table.families5 := by
  simp [Table.families5]

/-- At the callback boundary, a MEM_VGLOBAL class changes no cell (SCC/STATUS, VCC, EXEC, M0,
MODE, the PC, each SGPR and VGPR lane). -/
theorem memvglobal_unchanged {i : Cdna5.Inst} (hc : i.cls ∈ Families.Cdna5.MemVglobal.classes)
    {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x :=
  quiet_unchanged memvglobal_mem memvglobal_kframe hc h x

/-- At the callback boundary, a MEM_VFLAT class changes no cell. -/
theorem memvflat_unchanged {i : Cdna5.Inst} (hc : i.cls ∈ Families.Cdna5.MemVflat.classes)
    {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x :=
  quiet_unchanged memvflat_mem memvflat_kframe hc h x

/-- At the callback boundary, a MEM_VSCRATCH class changes no cell. -/
theorem memvscratch_unchanged {i : Cdna5.Inst} (hc : i.cls ∈ Families.Cdna5.MemVscratch.classes)
    {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x :=
  quiet_unchanged memvscratch_mem memvscratch_kframe hc h x

/-- At the callback boundary, a VIMAGE class changes no cell. -/
theorem vimage_unchanged {i : Cdna5.Inst} (hc : i.cls ∈ Families.Cdna5.Vimage.classes)
    {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x :=
  quiet_unchanged vimage_mem vimage_kframe hc h x

theorem memvglobal_covers :
    ∀ k ∈ Families.Cdna5.MemVglobal.classes, (Families.Cdna5.MemVglobal.table k).isSome = true :=
  fun _ hk => Table.family_covers5 memvglobal_mem hk

theorem memvflat_covers :
    ∀ k ∈ Families.Cdna5.MemVflat.classes, (Families.Cdna5.MemVflat.table k).isSome = true :=
  fun _ hk => Table.family_covers5 memvflat_mem hk

theorem memvscratch_covers :
    ∀ k ∈ Families.Cdna5.MemVscratch.classes,
      (Families.Cdna5.MemVscratch.table k).isSome = true :=
  fun _ hk => Table.family_covers5 memvscratch_mem hk

theorem vimage_covers :
    ∀ k ∈ Families.Cdna5.Vimage.classes, (Families.Cdna5.Vimage.table k).isSome = true :=
  fun _ hk => Table.family_covers5 vimage_mem hk

end RjIsa.Verify.Cdna5V1Mem2
