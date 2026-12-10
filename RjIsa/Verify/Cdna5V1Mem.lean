-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5ScalarCtrl
import RjIsa.Verify.ExecPilot

/-!
# cdna5 V1: memory request bodies (Phase 8)

A cdna5 memory class's register-level kernel (`RjIsa.Mem.Cdna5.memForm`) is `Body.toBody` of its
`MemFn`: it writes only the body's `Res.result`. A body that ends in a handed-over request
(`RjIsa.Mem.Cdna5.handOver`, `RjIsa.Mem.Cdna5.vector`) writes no cell; its returns (VDST for a
returning atomic) are the request's, written by the memory pipeline after the callback.

* Bodies: `toBody_writes` (the kernel writes what the body's result writes), `vdsBody_writes` and
  `vdsBody_frame` (a `Vds.body` request program writes nothing, on every valuation).
* BARRIER DS: the two barrier-arrive atomics, 1333 `ds_atomic_async_barrier_arrive_b64`
  (`Vds.asyncArrive`) and 1354 `ds_atomic_barrier_arrive_rtn_b64` (`Vds.data`), change no cell
  (`barrier_ds_kframe`), so at the callback boundary of `Table.forms5` every cell, each VGPR lane
  included, keeps its value (`barrier_ds_unchanged`).
* Coverage: every listed DS class has a form (`barrier_ds_covers`), the form of
  `RjIsa.Exec.Table.forms5` (`forms5_of_barrier_ds`).
-/

namespace RjIsa.Verify.Cdna5V1Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Verify.Cdna5Scalar RjIsa.Verify.Cdna5ScalarCtrl
open RjIsa.Exec.Sctrl (Frames frames_nil)

variable {c : WaveConfig}

/-! ## Bodies -/

/-- A memory body's register-level program writes what the body's result writes. -/
theorem toBody_writes {b : RjIsa.Mem.Cdna5.Body}
    (h : ∀ g r, (ExceptT.run b).run g = .ok r → r.result.writes = []) :
    ∀ g r, (ExceptT.run b.toBody).run g = .ok r → r.writes = [] := by
  intro g r hr
  have he : (ExceptT.run b.toBody).run g =
      Except.map RjIsa.Mem.Cdna5.Res.toResult ((ExceptT.run b).run g) := by
    show (ExceptT.run b >>= _).run g = _
    rw [Rd.run_bind]
    cases (ExceptT.run b).run g <;> rfl
  rw [he] at hr
  cases hb : (ExceptT.run b).run g with
  | error e => rw [hb] at hr; cases hr
  | ok v =>
    rw [hb] at hr
    cases hr
    exact h g v hb

/-- A `Vds.body` request program hands its request over and writes nothing. -/
theorem vdsBody_writes (p : WaveConfig → RjIsa.Mem.Cdna5.Vds.Fields → Rd RjIsa.Mem.Cdna5.VectorReq)
    (c : WaveConfig) (i : Cdna5.Inst) :
    ∀ g r, (ExceptT.run (RjIsa.Mem.Cdna5.Vds.body p c i)).run g = .ok r →
      r.result.writes = [] := by
  intro g r hr
  simp only [RjIsa.Mem.Cdna5.Vds.body, run_bindX, run_liftRd, run_pureX,
    Except.ok.injEq] at hr
  subst hr
  rfl

/-- The register-level kernel of a `Vds.body` writes no cell. -/
theorem vdsBody_frame (p : WaveConfig → RjIsa.Mem.Cdna5.Vds.Fields → Rd RjIsa.Mem.Cdna5.VectorReq)
    (c : WaveConfig) (i : Cdna5.Inst) (D : Loc → Prop) :
    Frames (RjIsa.Mem.Cdna5.Vds.body p c i).toBody D :=
  frames_nil (toBody_writes (vdsBody_writes p c i)) D

/-! ## BARRIER DS barrier-arrive atomics -/

open Families.Cdna5.Barrier in
/-- Each DS form of the BARRIER table changes no cell: its kernel only hands over the
barrier-arrive request. -/
theorem barrier_ds_kframe {k : Nat} {f : Cdna5.Form} (hf : dsTable k = some f) :
    KFrame f (fun _ => False) := by
  unfold dsTable at hf
  split at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
  · exact bodyKFrame rfl fun c i => vdsBody_frame _ c i _
  · exact bodyKFrame rfl fun c i => vdsBody_frame _ c i _

open Families.Cdna5.Barrier in
/-- A DS form belongs to a listed DS class. -/
theorem barrier_ds_mem {k : Nat} {f : Cdna5.Form} (h : dsTable k = some f) : k ∈ dsClasses := by
  unfold dsTable at h
  split at h <;> first | (simp only [reduceCtorEq] at h; done) | decide

open Families.Cdna5.Barrier in
/-- A DS form is the family table's form of its class. -/
theorem barrier_table_of_ds {k : Nat} {f : Cdna5.Form} (h : dsTable k = some f) :
    table k = some f := by
  have hk := barrier_ds_mem h
  simp only [dsClasses, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> exact h

/-- A DS class of the BARRIER table has the same form in `RjIsa.Exec.Table.forms5`. -/
theorem forms5_of_barrier_ds {k : Nat} {f : Cdna5.Form}
    (h : Families.Cdna5.Barrier.dsTable k = some f) : Table.forms5 k = some f := by
  rw [Table.forms5_of_family barrier_mem_families5
    (List.mem_append_right _ (barrier_ds_mem h)), barrier_table_of_ds h]

/-- Every listed DS class has a form. -/
theorem barrier_ds_covers :
    ∀ k ∈ Families.Cdna5.Barrier.dsClasses,
      (Families.Cdna5.Barrier.dsTable k).isSome = true := by
  decide

/-! ## The callback boundary -/

/-- At the callback boundary of `Table.forms5`, a DS class of the BARRIER table changes no cell:
SCC/STATUS, VCC, EXEC, M0, MODE, the PC and each VGPR lane keep their values (the returning
arrive's VDST is written by the memory pipeline, from the handed-over request). -/
theorem barrier_ds_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna5.Form} (hf : Families.Cdna5.Barrier.dsTable i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x :=
  executeInstruction5_unchanged (forms5_of_barrier_ds hf) (barrier_ds_kframe hf) h id

end RjIsa.Verify.Cdna5V1Mem
