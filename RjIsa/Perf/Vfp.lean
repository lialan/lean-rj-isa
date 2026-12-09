-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VfpCore
import RjIsa.Perf.Vector

/-!
# Fast paths for the floating-point VALU glue (plan Phase 6, P81)

Continuation-passing forms (`RjIsa.Perf.Cps`) of the VFP sources (`vin32`, `vin64`), of the
publication (`publish`) and of the entry call (`runCall`), each with the theorem that it is the
lift of the reference, and `@[csimp]` theorems that switch the compiled code of `vin32`, `vin64`
and `runCall` to them. `RjIsa.Glue.VfpFloat` imports this module, so every VFP helper reads its
sources and publishes its result through the fast paths: the read nodes of a source loop are
built once and wrapped only by the helper's own binds, and the publication's reads (the
destination storage, the write view) are built once.
-/

namespace RjIsa.Perf

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vfp RjIsa.Glue.Vfp RjArith

/-! ## Sources -/

/-- `readLanes64With` in continuation-passing form. -/
def readLanes64WithC (rd : Nat → RdC (BitVec 64 × List Write)) (lanes : BitVec 64)
    (ls : List Nat) : RdC ((Nat → BitVec 64) × List Write) :=
  listLoopWithC (fun l => if lanes.getLsbD l then rd l else pure (0, [])) (readFinish 0) ls

theorem lift_readLanes64With (rd : Nat → Rd (BitVec 64 × List Write))
    (rdC : Nat → RdC (BitVec 64 × List Write)) (h : ∀ l, RdC.lift (rd l) = rdC l)
    (lanes : BitVec 64) (ls : List Nat) :
    RdC.lift (readLanes64With rd lanes ls) = readLanes64WithC rdC lanes ls := by
  rw [readLanes64With_csimp]
  exact lift_listLoopWith _ _ (fun l => by rw [RdC.lift_ite, h]; rfl) _ _

/-- `vin32` in continuation-passing form. -/
def vin32C (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (bm : BitVec 4) :
    RdC ((Nat → BitVec 32) × List Write) :=
  if bm == 0xF then vectorInput32C c o mask
  else if mask == 0 then pure (fun _ => 0, [])
  else if Glue.Vfp.simdCapable c o then
    (fun r => (fun l => r.1 l &&& byteBitMask bm, r.2)) <$> readLanesC c o mask (List.range 64)
  else readLanesC c o mask (List.range 64)

theorem lift_vin32 (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (bm : BitVec 4) :
    RdC.lift (vin32 c o mask bm) = vin32C c o mask bm := by
  unfold vin32 vin32C
  rw [RdC.lift_ite, lift_vectorInput32P, RdC.lift_ite, RdC.lift_ite, RdC.lift_map,
    lift_readLanesP]
  rfl

/-- `vin64` in continuation-passing form. -/
def vin64C (c : WaveConfig) (o : Opnd) (mask : BitVec 64) :
    RdC ((Nat → BitVec 64) × List Write) :=
  if mask == 0 then pure (fun _ => 0, [])
  else readLanes64WithC (readLane64C c o) mask (List.range 64)

theorem lift_vin64 (c : WaveConfig) (o : Opnd) (mask : BitVec 64) :
    RdC.lift (vin64 c o mask) = vin64C c o mask := by
  unfold vin64 vin64C
  rw [RdC.lift_ite, lift_readLanes64With _ _ (lift_readLane64P c o)]
  rfl

/-- The read tree of `vin32C`. -/
def vin32L (c : WaveConfig) (o : Opnd) (mask : BitVec 64) (bm : BitVec 4 := 0xF) :
    Rd ((Nat → BitVec 32) × List Write) :=
  (vin32C c o mask bm).lower

@[csimp] theorem vin32_cps : @vin32 = @vin32L := by
  funext c o mask bm
  rw [vin32L, ← lift_vin32, RdC.lower_lift]

/-- The read tree of `vin64C`. -/
def vin64L (c : WaveConfig) (o : Opnd) (mask : BitVec 64) :
    Rd ((Nat → BitVec 64) × List Write) :=
  (vin64C c o mask).lower

@[csimp] theorem vin64_cps : @vin64 = @vin64L := by
  funext c o mask
  rw [vin64L, ← lift_vin64, RdC.lower_lift]

/-! ## Destinations -/

/-- `readRegLanesP` in continuation-passing form. The table is built in the continuation's
argument: a `finish` lambda returning the lane function would be eta-expanded by the compiler and
rebuild the table on every lookup. -/
def readRegLanesC (reg : Nat) (ls : List Nat) : RdC (Nat → BitVec 32) :=
  ⟨fun _ K => (collectC (fun l => getCellC (.vgpr reg l)) ls []).run _ fun acc =>
    K (laneTableP 0 acc).1⟩

theorem lift_readRegLanesP (reg : Nat) (ls : List Nat) :
    RdC.lift (readRegLanesP reg ls) = readRegLanesC reg ls := by
  rw [readRegLanesP_csimp]
  exact lift_listLoopWith (fun l => getCell (.vgpr reg l)) _ (fun l => lift_getCell _)
    (fun acc => (laneTableP 0 acc).1) ls

/-- `readRegsP` in continuation-passing form. -/
def readRegsC (base : Nat) : Nat → RdC (List (Nat → BitVec 32))
  | 0 => pure []
  | n + 1 => do
    let r ← readRegLanesC base (List.range 64)
    let rs ← readRegsC (base + 1) n
    pure (r :: rs)

theorem lift_readRegsP : ∀ (base n : Nat), RdC.lift (readRegsP base n) = readRegsC base n
  | _, 0 => rfl
  | base, n + 1 => by
    rw [readRegsP, readRegsC, RdC.lift_bind, lift_readRegLanesP]
    apply RdC.bind_congr
    intro r
    rw [RdC.lift_bind, lift_readRegsP (base + 1) n]
    rfl

/-- `directBaseP` in continuation-passing form. -/
def directBaseC (c : WaveConfig) (o : Opnd) (regs : Nat) : RdC (Option Nat) :=
  if o.size != 32 * regs || !Glue.Vfp.simdCapable c o then pure none
  else do
    let base ← simdVgprBaseC c o true
    match base with
    | some b => pure (if ownsVgpr c b regs then some b else none)
    | none => pure none

theorem lift_directBaseP (c : WaveConfig) (o : Opnd) (regs : Nat) :
    RdC.lift (directBaseP c o regs) = directBaseC c o regs := by
  unfold directBaseP directBaseC
  rw [RdC.lift_ite, RdC.lift_bind, lift_simdVgprBaseP]
  congr 1
  apply RdC.bind_congr
  intro base
  cases base <;> rfl

/-- `stageLane32P` in continuation-passing form. -/
def stageLane32C (c : WaveConfig) (o : Opnd) (bm : BitVec 4) (l : Nat) (v : BitVec 32) :
    RdC (List Write) := do
  let bm := bm &&& o.writeByteMask
  let base ← simdVgprBaseC c o true
  match base with
  | some b =>
    if !validOperandVgprRange c b 1 then pure []
    else do
      let w ← RdC.get .vgprWriteMask
      pure (if wmBit c w l then [.bits (.vgpr b l) (byteBitMask bm) v] else [])
  | none => if bm != 0xF then pure [.error .unsupportedOperandValue] else writeLaneExecC c o l v

theorem lift_stageLane32P (c : WaveConfig) (o : Opnd) (bm : BitVec 4) (l : Nat) (v : BitVec 32) :
    RdC.lift (stageLane32P c o bm l v) = stageLane32C c o bm l v := by
  unfold stageLane32P stageLane32C
  dsimp only
  rw [RdC.lift_bind, lift_simdVgprBaseP]
  apply RdC.bind_congr
  intro base
  cases base with
  | none =>
    dsimp only
    cases (bm &&& o.writeByteMask != 0xF)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact lift_writeLaneExecP c o l v
    · rfl
  | some b =>
    dsimp only
    cases (!validOperandVgprRange c b 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, RdC.lift_bind, lift_vgprWriteMaskP]
      rw [vgprWriteMaskC_bind]
      apply RdC.bind_congr
      intro w
      rw [getLsbD_wm]
      rfl
    · rfl

/-- `stageLane64P` in continuation-passing form. -/
def stageLane64C (c : WaveConfig) (o : Opnd) (l : Nat) (v : BitVec 64) : RdC (List Write) := do
  let base ← simdVgprBaseC c o true
  match base with
  | some b =>
    if !validOperandVgprRange c b 2 then pure []
    else do
      let w ← RdC.get .vgprWriteMask
      pure (if wmBit c w l then
        [.word (.vgpr b l) (v.setWidth 32), .word (.vgpr (b + 1) l) (v.extractLsb' 32 32)] else [])
  | none => writeLane64ExecC c o l v

theorem lift_stageLane64P (c : WaveConfig) (o : Opnd) (l : Nat) (v : BitVec 64) :
    RdC.lift (stageLane64P c o l v) = stageLane64C c o l v := by
  unfold stageLane64P stageLane64C
  rw [RdC.lift_bind, lift_simdVgprBaseP]
  apply RdC.bind_congr
  intro base
  cases base with
  | none => exact lift_writeLane64ExecP c o l v
  | some b =>
    dsimp only
    cases (!validOperandVgprRange c b 2)
    · simp only [Bool.false_eq_true, ↓reduceIte, RdC.lift_bind, lift_vgprWriteMaskP]
      rw [vgprWriteMaskC_bind]
      apply RdC.bind_congr
      intro w
      rw [getLsbD_wm]
      rfl
    · rfl

/-- `lanesW` in continuation-passing form. -/
def lanesWC (lanes : BitVec 64) (w : Nat → RdC (List Write)) (ls : List Nat) : RdC (List Write) :=
  listLoopWithC (fun l => if lanes.getLsbD l then w l else pure [])
    (combineAcc (fun _ w ws => w ++ ws) []) ls

theorem lift_lanesW (lanes : BitVec 64) (w : Nat → Rd (List Write))
    (wC : Nat → RdC (List Write)) (h : ∀ l, RdC.lift (w l) = wC l) (ls : List Nat) :
    RdC.lift (lanesW lanes w ls) = lanesWC lanes wC ls := by
  rw [lanesW_csimp]
  exact lift_listLoopWith _ _ (fun l => by rw [RdC.lift_ite, h]; rfl) _ _

/-! ## Publication and call -/

/-- `publish` in continuation-passing form. -/
def publishC (c : WaveConfig) (k : Call) : BodyC Pub := do
  let err : Pub := { out := none, writes := [.error .unsupportedOperandValue] }
  match k.dst with
  | .none =>
    let out? ← liftB (invoke k [fun _ => 0] 0)
    match out? with
    | none => return err
    | some out => return { out := some out, writes := [] }
  | .w32 o allowDirect bm preserve =>
    let direct ← if allowDirect && (bm == 0xF || preserve) then liftC (directBaseC c o 1)
      else pure none
    match direct with
    | some b =>
      let wm ← liftC (vgprWriteMaskC c)
      let m := k.mask &&& wm
      let old ← liftC (readRegsC b 1)
      let out? ← liftB (invoke k (k.initD m old) m)
      match out? with
      | none => return err
      | some out =>
        let ws := regWords b m (outLaneReg out "d") 1
        return { out := some out, writes := ws, allow := allowOf out "d" ws b }
    | none =>
      let (d0, wr) ← if preserve then liftC (vin32C c o k.mask bm) else pure (fun _ => 0, [])
      let out? ← liftB (invoke k (k.initD k.mask [d0]) k.mask)
      match out? with
      | none => return { err with writes := wr ++ err.writes }
      | some out =>
        if failed wr then return { out := none, writes := wr }
        let ws ← liftC (lanesWC k.mask (fun l => stageLane32C c o bm l (outLaneReg out "d" 0 l))
          (List.range 64))
        let base ← liftC (simdVgprBaseC c o true)
        let old ← liftC (readRegLanesC (base.getD 0) (List.range 64))
        return { out := some out, writes := wr ++ ws, allow := allowStaged out "d" old ws }
  | .w64 o allowDirect =>
    let direct ← if allowDirect then liftC (directBaseC c o 2) else pure none
    match direct with
    | some b =>
      let wm ← liftC (vgprWriteMaskC c)
      let m := k.mask &&& wm
      let old ← liftC (readRegsC b 2)
      let out? ← liftB (invoke k (k.initD m old) m)
      match out? with
      | none => return err
      | some out =>
        let ws := regWords b m (outLaneReg out "d") 2
        return { out := some out, writes := ws, allow := allowOf out "d" ws b }
    | none =>
      let out? ← liftB (invoke k (k.initD k.mask [fun _ => 0, fun _ => 0]) k.mask)
      match out? with
      | none => return err
      | some out =>
        let ws ← liftC (lanesWC k.mask (fun l => stageLane64C c o l
          (outLaneReg out "d" 1 l ++ outLaneReg out "d" 0 l)) (List.range 64))
        let base ← liftC (simdVgprBaseC c o true)
        return { out := some out, writes := ws, allow := allowOf out "d" ws (base.getD 0) }
  | .wide base regs =>
    let out? ← liftB (invoke k ((List.range regs).map fun _ => fun _ => 0) k.mask)
    match out? with
    | none => return err
    | some out =>
      let ws := regWords base k.mask (outLaneReg out "d") regs
      return { out := some out, writes := ws, allow := allowOf out "d" ws base }

theorem publish_lift (c : WaveConfig) (k : Call) : liftB (publish c k) = publishC c k := by
  unfold publish publishC
  dsimp only
  cases k.dst with
  | none =>
    dsimp only
    rw [liftB_bind]
    apply bindB_congr
    intro out?
    cases out? <;> rfl
  | w32 o allowDirect bm preserve =>
    dsimp only
    rw [liftB_ite]
    congr 1
    all_goals
      first
        | rw [liftB_bind, liftB_liftRd, lift_directBaseP]
        | rw [liftB_bind]
      apply bindB_congr
      intro direct
      cases direct with
      | some b =>
        dsimp only
        rw [liftB_bind, liftB_liftRd, lift_vgprWriteMaskP]
        apply bindB_congr
        intro wm
        rw [liftB_bind, liftB_liftRd, lift_readRegsP]
        apply bindB_congr
        intro old
        rw [liftB_bind]
        apply bindB_congr
        intro out?
        cases out? <;> rfl
      | none =>
        dsimp only
        rw [liftB_ite]
        congr 1
        all_goals
          first
            | rw [liftB_bind, liftB_liftRd, lift_vin32]
            | rw [liftB_bind]
          apply bindB_congr
          intro x
          rw [liftB_bind]
          apply bindB_congr
          intro out?
          cases out? with
          | none => rfl
          | some out =>
            dsimp only
            rw [liftB_ite]
            congr 1
            rw [liftB_bind, liftB_liftRd,
              lift_lanesW _ _ _ (fun l => lift_stageLane32P c o bm l _)]
            apply bindB_congr
            intro ws
            rw [liftB_bind, liftB_liftRd, lift_simdVgprBaseP]
            apply bindB_congr
            intro base
            rw [liftB_bind, liftB_liftRd, lift_readRegLanesP]
            rfl
  | w64 o allowDirect =>
    dsimp only
    rw [liftB_ite]
    congr 1
    all_goals
      first
        | rw [liftB_bind, liftB_liftRd, lift_directBaseP]
        | rw [liftB_bind]
      apply bindB_congr
      intro direct
      cases direct with
      | some b =>
        dsimp only
        rw [liftB_bind, liftB_liftRd, lift_vgprWriteMaskP]
        apply bindB_congr
        intro wm
        rw [liftB_bind, liftB_liftRd, lift_readRegsP]
        apply bindB_congr
        intro old
        rw [liftB_bind]
        apply bindB_congr
        intro out?
        cases out? <;> rfl
      | none =>
        dsimp only
        rw [liftB_bind]
        apply bindB_congr
        intro out?
        cases out? with
        | none => rfl
        | some out =>
          dsimp only
          rw [liftB_bind, liftB_liftRd, lift_lanesW _ _ _ (fun l => lift_stageLane64P c o l _)]
          apply bindB_congr
          intro ws
          rw [liftB_bind, liftB_liftRd, lift_simdVgprBaseP]
          rfl
  | wide base regs =>
    dsimp only
    rw [liftB_bind]
    apply bindB_congr
    intro out?
    cases out? <;> rfl

/-- `runCall` in continuation-passing form. -/
def runCallC (c : WaveConfig) (reads : List Write) (k : Call) : BodyC Result := do
  if failed reads then return { writes := reads }
  let p ← publishC c k
  let ws := reads ++ p.writes
  match p.out with
  | none => return { writes := ws, allow := p.allow }
  | some out =>
    let causes := if k.causes && !failed p.writes then outCauses out else 0
    return { writes := ws ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
             causes, allow := p.allow }

theorem runCall_lift (c : WaveConfig) (reads : List Write) (k : Call) :
    liftB (runCall c reads k) = runCallC c reads k := by
  unfold runCall runCallC
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, publish_lift]
  apply bindB_congr
  intro p
  dsimp only
  cases p.out <;> rfl

/-- `runCall` with its tree built in continuation-passing form. -/
def runCallF (c : WaveConfig) (reads : List Write) (k : Call) : Body :=
  lowerB (runCallC c reads k)

@[csimp] theorem runCall_csimp : @runCall = @runCallF := by
  funext c reads k
  rw [runCallF, ← runCall_lift, lowerB_liftB]

end RjIsa.Perf
