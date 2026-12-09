-- SPDX-License-Identifier: MIT
import RjIsa.Glue.MemFlat
import RjIsa.Perf.Lane

/-!
# Fast paths for the FLAT address calculation (plan Phase 6, P81)

`flatCalculateAddressesP` reads EXEC, FLAT_SCRATCH, SADDR, the address VGPRs (one region read of
up to 64 lanes per register) and the private aperture, then computes the request on the values
read (`flatAddresses`). Here:

* the read phase in continuation-passing form (`flatInputsC`, `RjIsa.Perf.Cps`), so each address
  VGPR read is built once instead of once per enclosing bind, with `lift_flatInputsP`;
* the address phase with the immediate offset computed once per request instead of once per
  lane and per use (`flatAddressesF`; `flatOffset` sign-extends through a GMP remainder);
* `@[csimp]` theorems switching `flatAddresses` and `flatCalculateAddressesP` to them for the
  modules that import this one (the FLAT bodies, `RjIsa.Exec.Hand.Cdna4.Mem.Flat`).
-/

namespace RjIsa.Perf

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

/-! ## Region reads -/

/-- `readVgprLanesP` in continuation-passing form (the table built in the continuation's
argument; see `readRegLanesC`). -/
def readVgprLanesC (reg : Nat) (ls : List Nat) : RdC (Nat → BitVec 32) :=
  ⟨fun _ K => (collectC (fun l => getCellC (.vgpr reg l)) ls []).run _ fun acc =>
    K (laneTableP 0 acc).1⟩

theorem lift_readVgprLanesP (reg : Nat) (ls : List Nat) :
    RdC.lift (readVgprLanesP reg ls) = readVgprLanesC reg ls := by
  rw [readVgprLanesP_csimp]
  exact lift_listLoopWith (fun l => getCell (.vgpr reg l)) _ (fun l => lift_getCell _)
    (fun acc => (laneTableP 0 acc).1) ls

/-- `regionLanesP` in continuation-passing form. -/
def regionLanesC (c : WaveConfig) (reg count : Nat) (mask : BitVec 64) (rel : Nat) :
    RdC (Nat → BitVec 32) :=
  if regionLive c reg count mask then readVgprLanesC (reg + rel) (List.range c.lanes)
  else pure fun _ => 0

theorem lift_regionLanesP (c : WaveConfig) (reg count : Nat) (mask : BitVec 64) (rel : Nat) :
    RdC.lift (regionLanesP c reg count mask rel) = regionLanesC c reg count mask rel := by
  unfold regionLanesP regionLanesC
  rw [RdC.lift_ite, lift_readVgprLanesP]
  rfl

/-! ## The read phase -/

/-- `flatInputsP` in continuation-passing form. -/
def flatInputsC (c : WaveConfig) (i : FlatFields) : RdC FlatInputs := do
  let exec ← execMaskC c
  let base : FlatInputs := { exec, lanes := c.lanes }
  if i.seg == 1 then
    let sb ← RdC.lift (flatScratchP c)
    let s? ← if i.saddr != 0x7F then
        (·.map (·.setWidth 64)) <$> RdC.lift (Glue.Mem.tryReadScalarSelectorP c i.saddr)
      else pure (some 0)
    match s? with
    | none => pure { base with scratchBase := sb, saddr := none }
    | some s =>
      let v0 ← if i.lds == 1 then regionLanesC c i.addr 1 exec 0 else pure fun _ => 0
      pure { base with scratchBase := sb, saddr := some s, v0 }
  else if i.seg == 2 then
    let s? ← if i.saddr != 0x7F then RdC.lift (Glue.Mem.tryReadScalarSelector64P c i.saddr)
      else pure (some 0)
    match s? with
    | none => pure { base with saddr := none }
    | some s =>
      let n := if i.saddr != 0x7F then 1 else 2
      let v0 ← regionLanesC c i.addr n exec 0
      let v1 ← if n == 2 then regionLanesC c i.addr 2 exec 1 else pure fun _ => 0
      pure { base with saddr := some s, v0, v1 }
  else
    let sb ← RdC.lift (flatScratchP c)
    let v0 ← regionLanesC c i.addr 2 exec 0
    let v1 ← regionLanesC c i.addr 2 exec 1
    let pb ← RdC.get .privateApertureBase
    pure { base with scratchBase := sb, v0, v1, privateBase := pb }

theorem lift_flatInputsP (c : WaveConfig) (i : FlatFields) :
    RdC.lift (flatInputsP c i) = flatInputsC c i := by
  unfold flatInputsP flatInputsC
  rw [RdC.lift_bind, lift_execMaskP]
  apply RdC.bind_congr
  intro exec
  dsimp only
  rw [RdC.lift_ite]
  congr 1
  · rw [RdC.lift_bind]
    apply RdC.bind_congr
    intro sb
    rw [RdC.lift_ite]
    congr 1
    all_goals
      first
        | rw [RdC.lift_bind, RdC.lift_map]
        | rw [RdC.lift_bind]
      apply RdC.bind_congr
      intro s?
      cases s? with
      | none => rfl
      | some s =>
        dsimp only
        rw [RdC.lift_ite]
        congr 1
        all_goals
          first
            | rw [RdC.lift_bind, lift_regionLanesP]
            | rw [RdC.lift_bind]
          rfl
  · rw [RdC.lift_ite]
    congr 1
    · rw [RdC.lift_ite]
      congr 1
      all_goals
        rw [RdC.lift_bind]
        apply RdC.bind_congr
        intro s?
        cases s? with
        | none => rfl
        | some s =>
          dsimp only
          rw [RdC.lift_bind, lift_regionLanesP]
          apply RdC.bind_congr
          intro v0
          rw [RdC.lift_ite]
          congr 1
          all_goals
            first
              | rw [RdC.lift_bind, lift_regionLanesP]
              | rw [RdC.lift_bind]
            rfl
    · rw [RdC.lift_bind]
      apply RdC.bind_congr
      intro sb
      rw [RdC.lift_bind, lift_regionLanesP]
      apply RdC.bind_congr
      intro v0
      rw [RdC.lift_bind, lift_regionLanesP]
      rfl

/-! ## The address phase -/

/-- `flatLaneAddress` with the immediate offset passed in. -/
def flatLaneAddressO (off : BitVec 64) (i : FlatFields) (inp : FlatInputs) (s : BitVec 64)
    (l : Nat) : BitVec 64 × Bool :=
  if i.seg == 1 then
    let priv := (inp.v0 l).setWidth 64 + (s.setWidth 32).signExtend 64 + off
    (scratchLaneAddress inp.scratchBase priv l inp.lanes, true)
  else if i.seg == 2 then
    let vaddr := if i.saddr != 0x7F then (inp.v0 l).setWidth 64 else pack (inp.v1 l) (inp.v0 l)
    (s + vaddr + off, false)
  else
    let a := pack (inp.v1 l) (inp.v0 l) + off
    match flatPrivateOffset inp.privateBase a with
    | some p => (scratchLaneAddress inp.scratchBase p l inp.lanes, true)
    | none => (a, false)

theorem flatLaneAddress_eq (i : FlatFields) (inp : FlatInputs) (s : BitVec 64) (l : Nat) :
    flatLaneAddress i inp s l = flatLaneAddressO (flatOffset i) i inp s l := rfl

/-- `flatAddresses` with the immediate offset computed once. -/
def flatAddressesF (i : FlatFields) (inp : FlatInputs) (d : VectorReq) : VectorReq :=
  let off := flatOffset i
  let d := { d with laneMask := inp.exec, execMask := inp.exec, wfSize := inp.lanes }
  match inp.saddr with
  | none => rejectVectorMemoryAccess d
  | some s =>
    let scratch := if i.seg == 1 then inp.exec else
      (List.range inp.lanes).foldl (fun m l =>
        if inp.exec.getLsbD l && (flatLaneAddressO off i inp s l).2 then m ||| BitVec.twoPow 64 l
        else m) 0
    let d := if i.seg == 1 || scratch != 0 then addPrivateScratchLanes d inp.lanes scratch else d
    { d with perLaneAddr := Vector.ofFn fun l =>
        if l.val < inp.lanes && inp.exec.getLsbD l then (flatLaneAddressO off i inp s l).1
        else d.perLaneAddr[l] }

@[csimp] theorem flatAddresses_csimp : @flatAddresses = @flatAddressesF := by
  funext i inp d
  rfl

/-! ## `flat_calculate_addresses` -/

/-- `flatCalculateAddressesP` in continuation-passing form. -/
def flatCalculateAddressesC (c : WaveConfig) (i : FlatFields) (d : VectorReq) : RdC VectorReq :=
  (flatAddresses i · d) <$> flatInputsC c i

theorem lift_flatCalculateAddressesP (c : WaveConfig) (i : FlatFields) (d : VectorReq) :
    RdC.lift (flatCalculateAddressesP c i d) = flatCalculateAddressesC c i d := by
  unfold flatCalculateAddressesP flatCalculateAddressesC
  rw [RdC.lift_map, lift_flatInputsP]

/-- The read tree of `flatCalculateAddressesC`. -/
def flatCalculateAddressesL (c : WaveConfig) (i : FlatFields) (d : VectorReq) : Rd VectorReq :=
  (flatCalculateAddressesC c i d).lower

@[csimp] theorem flatCalculateAddressesP_cps :
    @flatCalculateAddressesP = @flatCalculateAddressesL := by
  funext c i d
  rw [flatCalculateAddressesL, ← lift_flatCalculateAddressesP, RdC.lower_lift]

end RjIsa.Perf
