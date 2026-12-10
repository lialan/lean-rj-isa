-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5V1Mem

/-!
# cdna5 V1: MEM_VDS, MEM_SMEM, MEM_VBUFFER (Phase 8)

The register-level kernel of a memory form (`RjIsa.Mem.Cdna5.memForm`, `Body.toBody`) writes only
its body's `Res.result`. The three families' bodies write no cell there: a VDS body hands over its
request with no writes (`Cdna5V1Mem.vdsBody_frame`); an SMEM or VBUFFER body writes at most the
`UnimplementedInstruction` report of an SOFFSET it cannot read (`unimplementedIf_locs`), which is
an error write and no location. Loads and returning atomics write their destinations from the
handed-over request, in the memory pipeline after the callback.

* Bodies: `AllRes` (every result a body ends in satisfies a property), `Quiet` (a result whose
  register part writes no location), `toBody_frame`, `memForm_kframe`,
  `memFormAt_kframe` (state-aware bodies), `handOver_quiet`, `fail_quiet`; `smemLoad_quiet` (with
  `addressP_quiet` over the read program, `RdAll`), `vbufferLoad_quiet`, `vbufferStore_quiet`,
  `vbufferStoreBytes_quiet`, `vbufferAtomic_quiet`.
* Every form changes no cell: `memvds_kframe`, `memsmem_kframe`, `memvbuffer_kframe`.
* At the callback boundary of `Table.forms5` a class of the family changes no cell, each VGPR lane
  and SGPR included (`memvds_unchanged`, `memsmem_unchanged`, `memvbuffer_unchanged`, from
  `quiet_unchanged`); every listed class has a form (`memvds_covers`, `memsmem_covers`,
  `memvbuffer_covers`), the form of `RjIsa.Exec.Table.forms5` (`Table.forms5_of_family`).
-/

namespace RjIsa.Verify.Cdna5V1Mem1

open RjIsa.Operand RjIsa.Exec RjIsa.Verify.Cdna5Scalar RjIsa.Verify.Cdna5V1Mem
open RjIsa.Exec.Sctrl (Frames)
open RjIsa.Mem.Cdna5 (memForm MemFn Res unimplementedIf)

variable {c : WaveConfig}

/-! ## Read programs and bodies -/

/-- Every value a read program returns satisfies `Q`, on every valuation. -/
def RdAll {α : Type} (p : Rd α) (Q : α → Prop) : Prop := ∀ g, Q (p.run g)

theorem RdAll.pure' {α : Type} {Q : α → Prop} {a : α} (h : Q a) : RdAll (pure a : Rd α) Q :=
  fun _ => h

theorem RdAll.bind {α β : Type} {Q : β → Prop} {p : Rd α} {f : α → Rd β}
    (h : ∀ a, RdAll (f a) Q) : RdAll (p >>= f) Q := fun g => by
  rw [Rd.run_bind]
  exact h _ g

/-- Every result a body ends in satisfies `P`, on every valuation. -/
def AllRes {α : Type} (b : BodyM α) (P : α → Prop) : Prop :=
  ∀ g r, (ExceptT.run b).run g = .ok r → P r

theorem AllRes.pure' {α : Type} {P : α → Prop} {a : α} (h : P a) :
    AllRes (pure a : BodyM α) P := by
  intro g r hr
  simp only [run_pureX, Except.ok.injEq] at hr
  exact hr ▸ h

theorem AllRes.bind_liftRd {α β : Type} {P : β → Prop} {p : Rd α} {f : α → BodyM β}
    (h : ∀ a, AllRes (f a) P) : AllRes (liftRd p >>= f) P := by
  intro g r hr
  simp only [run_bindX, run_liftRd] at hr
  exact h _ g r hr

/-- `bind_liftRd` with what the read program guarantees of its value. -/
theorem AllRes.bind_liftRd_of {α β : Type} {P : β → Prop} {p : Rd α} {f : α → BodyM β}
    {Q : α → Prop} (hp : RdAll p Q) (h : ∀ a, Q a → AllRes (f a) P) :
    AllRes (liftRd p >>= f) P := by
  intro g r hr
  simp only [run_bindX, run_liftRd] at hr
  exact h _ (hp g) g r hr

/-- A memory result whose register part writes no location. -/
def Quiet (r : Res) : Prop := writeSet r.result.writes = []

/-- The register-level kernel of a body whose results are quiet writes no cell. -/
theorem toBody_frame {b : RjIsa.Mem.Cdna5.Body} (h : AllRes b Quiet) (D : Loc → Prop) :
    Frames b.toBody D := by
  intro g r hr x hx
  have he : (ExceptT.run b.toBody).run g = Except.map Res.toResult ((ExceptT.run b).run g) := by
    show (ExceptT.run b >>= _).run g = _
    rw [Rd.run_bind]
    cases (ExceptT.run b).run g <;> rfl
  rw [he] at hr
  cases hb : (ExceptT.run b).run g with
  | error e => rw [hb] at hr; cases hr
  | ok v =>
    rw [hb] at hr
    cases hr
    change x ∈ writeSet v.result.writes at hx
    rw [show writeSet v.result.writes = [] from h g v hb] at hx
    cases hx

/-- The form of a memory body whose results are quiet changes no cell. -/
theorem memForm_kframe {name : String} {b : MemFn} (h : ∀ c i, AllRes (b c i) Quiet) :
    KFrame (memForm name b) (fun _ => False) :=
  bodyKFrame rfl fun c i => toBody_frame (h c i) _

/-- The form of a state-aware memory body (`RjIsa.Mem.Cdna5.memFormAt`: `Kernel.full`, `memAt`)
whose results are quiet on every state changes no cell. -/
theorem memFormAt_kframe {name : String} {b : RjIsa.Mem.Cdna5.MemFnAt}
    (h : ∀ c i (st : WaveState c), AllRes (b c i st) Quiet) :
    KFrame (RjIsa.Mem.Cdna5.memFormAt name b) (fun _ => False) :=
  fullKFrame rfl fun c i st _ _ hr _ hx =>
    Cdna5ScalarCtrl.runBody_unchanged (toBody_frame (h c i st) (fun _ => False)) hr hx

/-- A handed-over request writes no location. -/
theorem handOver_quiet (q : RjIsa.Mem.Cdna5.MemRequest) : Quiet (RjIsa.Mem.Cdna5.handOver q) :=
  rfl

/-- A failed instruction's report is an error write, no location. -/
theorem fail_quiet (e : RjIsa.ExecError) : Quiet (RjIsa.Mem.Cdna5.fail e) := rfl

/-- The `UnimplementedInstruction` report writes no location. -/
theorem unimplementedIf_locs (b : Bool) : writeSet (unimplementedIf b) = [] := by
  cases b <;> rfl

/-! ## SMEM -/

open RjIsa.Mem.Cdna5.Smem in
/-- `smem_calculate_address` writes at most the SOFFSET report. -/
theorem addressP_quiet (c : WaveConfig) (f : Fields) (size : Nat) (d : RjIsa.Mem.ScalarReq) :
    RdAll (addressP c f size d) (fun x => writeSet x.2.1 = []) := by
  unfold addressP
  refine RdAll.bind fun o => ?_
  rcases o with _ | base
  · exact RdAll.pure' rfl
  · dsimp only
    split <;>
    · refine RdAll.bind fun x => ?_
      obtain ⟨so, err⟩ := x
      rcases so with _ | so
      · exact RdAll.pure' (unimplementedIf_locs err)
      · dsimp only
        split
        · refine RdAll.bind fun w2 => RdAll.bind fun w3 => ?_
          split <;> exact RdAll.pure' rfl
        · exact RdAll.pure' rfl

open RjIsa.Mem.Cdna5.Smem in
/-- An SMEM load hands its request over (or nothing) with at most the SOFFSET report. -/
theorem smemLoad_quiet (n esz : Nat) (sext : Bool) (c : WaveConfig) (i : Cdna5.Inst) :
    AllRes (load n esz sext c i) Quiet := by
  unfold load
  refine AllRes.bind_liftRd fun o => ?_
  rcases o with _ | r
  · exact AllRes.pure' rfl
  · exact AllRes.bind_liftRd_of (addressP_quiet _ _ _ _) fun ⟨_, _, _⟩ hq => AllRes.pure' hq

/-! ## VBUFFER -/

open RjIsa.Mem.Cdna5.Vbuffer in
theorem vbufferLoad_quiet (esz ne : Nat)
    (flags : RjIsa.Mem.Cdna5.VectorReq → RjIsa.Mem.Cdna5.VectorReq) (c : WaveConfig)
    (i : Cdna5.Inst) : AllRes (load esz ne flags c i) Quiet := by
  unfold load
  exact AllRes.bind_liftRd fun _ => AllRes.bind_liftRd fun ⟨_, err⟩ =>
    AllRes.pure' (unimplementedIf_locs err)

open RjIsa.Mem.Cdna5.Vbuffer in
theorem vbufferStore_quiet (esz ne : Nat) (c : WaveConfig) (i : Cdna5.Inst) :
    AllRes (store esz ne c i) Quiet := by
  unfold store
  exact AllRes.bind_liftRd fun ⟨_, err⟩ => AllRes.bind_liftRd fun _ => AllRes.bind_liftRd fun _ =>
    AllRes.pure' (unimplementedIf_locs err)

open RjIsa.Mem.Cdna5.Vbuffer in
theorem vbufferStoreBytes_quiet (esz shift : Nat) (c : WaveConfig) (i : Cdna5.Inst) :
    AllRes (storeBytes esz shift c i) Quiet := by
  unfold storeBytes
  exact AllRes.bind_liftRd fun ⟨_, err⟩ => AllRes.bind_liftRd fun _ => AllRes.bind_liftRd fun _ =>
    AllRes.pure' (unimplementedIf_locs err)

open RjIsa.Mem.Cdna5.Vbuffer in
theorem vbufferAtomic_quiet (op : RjIsa.Mem.AtomicOp) (esz n : Nat) (fp : RjIsa.Mem.Cdna5.Vds.Fp)
    (c : WaveConfig) (i : Cdna5.Inst) : AllRes (atomic op esz n fp c i) Quiet := by
  unfold atomic
  exact AllRes.bind_liftRd fun _ => AllRes.bind_liftRd fun _ => AllRes.bind_liftRd fun ⟨_, err⟩ =>
    AllRes.bind_liftRd fun _ => AllRes.pure' (unimplementedIf_locs err)

/-! ## Every form -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
open Families.Cdna5 in
/-- Every MEM_VDS form changes no cell: its kernel only hands over the request. -/
theorem memvds_kframe {k : Nat} {f : Cdna5.Form} (hf : MemVds.table k = some f) :
    KFrame f (fun _ => False) := by
  unfold MemVds.table at hf
  split at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    exact bodyKFrame rfl fun c i => vdsBody_frame _ c i _

set_option maxRecDepth 100000 in
open Families.Cdna5 in
/-- Every MEM_SMEM form changes no cell. -/
theorem memsmem_kframe {k : Nat} {f : Cdna5.Form} (hf : MemSmem.table k = some f) :
    KFrame f (fun _ => False) := by
  unfold MemSmem.table at hf
  split at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    exact memForm_kframe fun c i => smemLoad_quiet _ _ _ c i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
open Families.Cdna5 in
/-- Every MEM_VBUFFER form changes no cell. -/
theorem memvbuffer_kframe {k : Nat} {f : Cdna5.Form} (hf : MemVbuffer.table k = some f) :
    KFrame f (fun _ => False) := by
  unfold MemVbuffer.table at hf
  split at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    first
    | with_reducible exact memForm_kframe fun c i => vbufferAtomic_quiet _ _ _ _ c i
    | with_reducible exact memForm_kframe fun c i => vbufferLoad_quiet _ _ _ c i
    | with_reducible exact memForm_kframe fun c i => vbufferStore_quiet _ _ c i
    | with_reducible exact memForm_kframe fun c i => vbufferStoreBytes_quiet _ _ c i

/-! ## The callback boundary -/

/-- At the callback boundary of `Table.forms5`, a class of a family whose forms change no cell
changes no cell. -/
theorem quiet_unchanged {tb : Nat → Option Cdna5.Form} {cs : List Nat}
    (hm : (tb, cs) ∈ Table.families5)
    (hk : ∀ {k : Nat} {f : Cdna5.Form}, tb k = some f → KFrame f (fun _ => False))
    {i : Cdna5.Inst} (hc : i.cls ∈ cs) {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (Table.family_covers5 hm hc)
  exact executeInstruction5_unchanged ((Table.forms5_of_family hm hc).trans hf) (hk hf) h id

theorem memvds_mem :
    (Families.Cdna5.MemVds.table, Families.Cdna5.MemVds.classes) ∈ Table.families5 := by
  simp [Table.families5]

theorem memsmem_mem :
    (Families.Cdna5.MemSmem.table, Families.Cdna5.MemSmem.classes) ∈ Table.families5 := by
  simp [Table.families5]

theorem memvbuffer_mem :
    (Families.Cdna5.MemVbuffer.table, Families.Cdna5.MemVbuffer.classes) ∈ Table.families5 := by
  simp [Table.families5]

/-- At the callback boundary, a MEM_VDS class changes no cell (SCC/STATUS, VCC, EXEC, M0, MODE,
the PC, each SGPR and VGPR lane). -/
theorem memvds_unchanged {i : Cdna5.Inst} (hc : i.cls ∈ Families.Cdna5.MemVds.classes)
    {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x :=
  quiet_unchanged memvds_mem memvds_kframe hc h x

/-- At the callback boundary, a MEM_SMEM class changes no cell. -/
theorem memsmem_unchanged {i : Cdna5.Inst} (hc : i.cls ∈ Families.Cdna5.MemSmem.classes)
    {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x :=
  quiet_unchanged memsmem_mem memsmem_kframe hc h x

/-- At the callback boundary, a MEM_VBUFFER class changes no cell. -/
theorem memvbuffer_unchanged {i : Cdna5.Inst} (hc : i.cls ∈ Families.Cdna5.MemVbuffer.classes)
    {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x :=
  quiet_unchanged memvbuffer_mem memvbuffer_kframe hc h x

/-- Every listed MEM_VDS class has a form. -/
theorem memvds_covers :
    ∀ k ∈ Families.Cdna5.MemVds.classes, (Families.Cdna5.MemVds.table k).isSome = true :=
  fun _ hk => Table.family_covers5 memvds_mem hk

/-- Every listed MEM_SMEM class has a form. -/
theorem memsmem_covers :
    ∀ k ∈ Families.Cdna5.MemSmem.classes, (Families.Cdna5.MemSmem.table k).isSome = true :=
  fun _ hk => Table.family_covers5 memsmem_mem hk

/-- Every listed MEM_VBUFFER class has a form. -/
theorem memvbuffer_covers :
    ∀ k ∈ Families.Cdna5.MemVbuffer.classes, (Families.Cdna5.MemVbuffer.table k).isSome = true :=
  fun _ hk => Table.family_covers5 memvbuffer_mem hk

end RjIsa.Verify.Cdna5V1Mem1
