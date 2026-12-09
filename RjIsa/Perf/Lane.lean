-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Access
import RjIsa.Perf.Cps

/-!
# Continuation-passing operand accessors (plan Phase 6, P81)

The per-lane operand accessors of `RjIsa.Operand` (`readLane32P`, `writeLane32P`, ...) as
continuation-passing programs (`RjIsa.Perf.RdC`), each with the theorem that it is the lift of
the reference (`lift_readLane32P`, ...). A lane loop built from them builds every read node once
(`RjIsa.Perf.Cps`); bodies call them through their own fast paths.

The accessors keep the reference's reads: every lane still reads MODE and M0 for GPR indexing and
`vgpr_write_mask` for its write. The per-wave work on those values is done in pure helpers
(`gprIdxOf`) on the values read.
-/

namespace RjIsa.Perf

open RjIsa.Operand WaveState

variable {α β : Type}

/-! ## Wave-level reads -/

@[inline] def getCellC (x : Cell) : RdC (BitVec 32) :=
  ⟨fun _ K => .get (.cell x) fun v => K (v.setWidth 32)⟩

theorem lift_getCell (x : Cell) : RdC.lift (getCell x) = getCellC x := rfl

theorem lift_get64 (x : Loc) : RdC.lift (get64 x) = RdC.get x := rfl

@[inline] def execRawC : RdC (BitVec 64) :=
  ⟨fun _ K => .get (.cell .execLo) fun lo => .get (.cell .execHi) fun hi =>
    K (pack (hi.setWidth 32) (lo.setWidth 32))⟩

theorem lift_execRawP : RdC.lift execRawP = execRawC := rfl

@[inline] def execMaskC (c : WaveConfig) : RdC (BitVec 64) :=
  ⟨fun _ K => .get (.cell .execLo) fun lo => .get (.cell .execHi) fun hi =>
    K (pack (hi.setWidth 32) (lo.setWidth 32) &&& c.laneMask)⟩

theorem lift_execMaskP (c : WaveConfig) : RdC.lift (execMaskP c) = execMaskC c := rfl

@[inline] def vgprWriteMaskC (c : WaveConfig) : RdC (BitVec 64) :=
  ⟨fun _ K => .get .vgprWriteMask fun v => K (v &&& c.laneMask)⟩

theorem lift_vgprWriteMaskP (c : WaveConfig) : RdC.lift (vgprWriteMaskP c) = vgprWriteMaskC c :=
  rfl

/-- Bit `l` of `c.laneMask`. -/
@[inline] def laneOn (c : WaveConfig) (l : Nat) : Bool :=
  match c.waveSize with
  | .w32 => decide (l < 32)
  | .w64 => decide (l < 64)

theorem getLsbD_laneMask (c : WaveConfig) (l : Nat) : c.laneMask.getLsbD l = laneOn c l := by
  unfold laneOn WaveConfig.laneMask WaveSize.laneMask
  cases c.waveSize
  · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    by_cases h : l < 32
    · simp [h, show l < 64 by omega]
    · simp [h]
  · exact BitVec.getLsbD_allOnes

/-- Bit `l` of the effective VGPR write mask `w &&& c.laneMask`, without forming the mask. -/
@[inline] def wmBit (c : WaveConfig) (w : BitVec 64) (l : Nat) : Bool := w.getLsbD l && laneOn c l

theorem getLsbD_wm (c : WaveConfig) (w : BitVec 64) (l : Nat) :
    (w &&& c.laneMask).getLsbD l = wmBit c w l := by
  rw [BitVec.getLsbD_and, getLsbD_laneMask]
  rfl

theorem vgprWriteMaskC_bind (c : WaveConfig) (f : BitVec 64 → RdC α) :
    vgprWriteMaskC c >>= f = RdC.get .vgprWriteMask >>= fun w => f (w &&& c.laneMask) := rfl

/-! ## GPR indexing -/

/-- The index `applyGprIdxP` returns once MODE and M0 are read. -/
def gprIdxOf (c : WaveConfig) (vgprOff : Nat) (role : VgprMsbRole) (mode m0 : BitVec 32) : Nat :=
  let cdna2 := c.family == .cdna2
  let en := c.family.modeHasGprIdxEn && mode.getLsbD modeGprIdxEnBit
  let idxMode := (m0 >>> 12) &&& 0xF#32
  let offset :=
    if en && gprIdxRoleEnabled idxMode role then vgprOff + (m0 &&& 0xFF#32).toNat else vgprOff
  if cdna2 && role != .dst && role != .none &&
      (decide (IsaFamily.accVgprOffset ≤ offset) || !c.unifiedVgprRangeIsAllocated offset 1)
    then 0 else offset

@[inline] def applyGprIdxC (c : WaveConfig) (vgprOff : Nat) (role : VgprMsbRole) : RdC Nat :=
  ⟨fun _ K =>
    if (c.family == .cdna2) && decide (IsaFamily.accVgprOffset ≤ vgprOff) then K vgprOff
    else .get (.cell .mode) fun mode => .get (.cell .m0) fun m0 =>
      K (gprIdxOf c vgprOff role (mode.setWidth 32) (m0.setWidth 32))⟩

theorem lift_applyGprIdxP (c : WaveConfig) (vgprOff : Nat) (role : VgprMsbRole) :
    RdC.lift (applyGprIdxP c vgprOff role) = applyGprIdxC c vgprOff role := by
  apply RdC.ext
  intro β K
  simp only [applyGprIdxP, applyGprIdxC, RdC.lift]
  split <;> rfl

@[inline] def simdVgprBaseC (c : WaveConfig) (o : Opnd) (write : Bool) : RdC (Option Nat) :=
  if !write && o.delegate.isSome then pure none
  else if !o.readsValue then pure none
  else match resolvedVgprOffset o.type o.ev with
    | none => pure none
    | some off => some <$> applyGprIdxC c off (if write then o.writeRole else o.role)

theorem lift_simdVgprBaseP (c : WaveConfig) (o : Opnd) (write : Bool) :
    RdC.lift (simdVgprBaseP c o write) = simdVgprBaseC c o write := by
  unfold simdVgprBaseP simdVgprBaseC
  cases (!write && o.delegate.isSome) <;> cases (!o.readsValue) <;>
    cases resolvedVgprOffset o.type o.ev <;> try rfl
  simp only [Bool.false_eq_true, ↓reduceIte, RdC.lift_map, lift_applyGprIdxP]

/-! ## Lane reads -/

@[inline] def readVgprC (c : WaveConfig) (reg lane : Nat) : RdC (BitVec 32) :=
  if ownsVgpr c reg 1 then getCellC (.vgpr reg lane) else pure 0

theorem lift_readVgprP (c : WaveConfig) (reg lane : Nat) :
    RdC.lift (readVgprP c reg lane) = readVgprC c reg lane := by
  unfold readVgprP readVgprC
  split <;> rfl

@[inline] def readVgpr64C (c : WaveConfig) (reg lane : Nat) : RdC (BitVec 64) :=
  if ownsVgpr c reg 2 then
    ⟨fun _ K => .get (.cell (.vgpr reg lane)) fun lo => .get (.cell (.vgpr (reg + 1) lane)) fun hi =>
      K (pack (hi.setWidth 32) (lo.setWidth 32))⟩
  else pure 0

theorem lift_readVgpr64P (c : WaveConfig) (reg lane : Nat) :
    RdC.lift (readVgpr64P c reg lane) = readVgpr64C c reg lane := by
  unfold readVgpr64P readVgpr64C
  split <;> rfl

/-- `readLaneExecP` with its VGPR path in continuation-passing form. -/
def readLaneExecC (c : WaveConfig) (o : Opnd) (lane : Nat) : RdC (BitVec 32 × List Write) :=
  if let some d := o.delegate then pure (lo32 (stagedLane d lane), [])
  else if !o.readsValue then pure (0, [])
  else match resolvedVgprOffset o.type o.ev with
    | some off => ⟨fun _ K => (applyGprIdxC c off o.role).run _ fun voff =>
        (readVgprC c voff lane).run _ fun v => K (v, [])⟩
    | none =>
      if o.type.isImmediate then pure (BitVec.ofNat 32 o.ev, [])
      else if o.size == 16 then RdC.lift (resolveSrcScalar16P c o.ev o.laneFloat)
      else RdC.lift (resolveSrcScalarP c o.ev)

theorem lift_readLaneExecP (c : WaveConfig) (o : Opnd) (lane : Nat) :
    RdC.lift (readLaneExecP c o lane) = readLaneExecC c o lane := by
  unfold readLaneExecP readLaneExecC
  cases o.delegate <;> cases (!o.readsValue) <;> cases resolvedVgprOffset o.type o.ev <;>
    try rfl
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | (cases o.type.isImmediate <;> cases (o.size == 16) <;> rfl)
    | (simp only [noW, RdC.lift_map, RdC.lift_bind, lift_applyGprIdxP, lift_readVgprP]; rfl)

/-- `readLane64ExecP` with its VGPR path in continuation-passing form. -/
def readLane64ExecC (c : WaveConfig) (o : Opnd) (lane : Nat) : RdC (BitVec 64 × List Write) :=
  if let some d := o.delegate then pure (stagedLane d lane, [])
  else if !o.readsValue then pure (0, [])
  else match resolvedVgprOffset o.type o.ev with
    | some off => ⟨fun _ K => (applyGprIdxC c off o.role).run _ fun voff =>
        (readVgpr64C c voff lane).run _ fun v => K (v, [])⟩
    | none =>
      match o.widening with
      | some w => pure (w.widen (BitVec.ofNat 32 o.ev), [])
      | none =>
        if o.type.isImmediate then pure (readImmediate64 o.type o.ev, [])
        else RdC.lift (resolveSrcScalar64P c o.ev)

theorem lift_readLane64ExecP (c : WaveConfig) (o : Opnd) (lane : Nat) :
    RdC.lift (readLane64ExecP c o lane) = readLane64ExecC c o lane := by
  unfold readLane64ExecP readLane64ExecC
  cases o.delegate <;> cases (!o.readsValue) <;> cases resolvedVgprOffset o.type o.ev <;>
    try rfl
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | (cases o.widening <;> try rfl
       cases o.type.isImmediate <;> rfl)
    | (simp only [noW, RdC.lift_map, RdC.lift_bind, lift_applyGprIdxP, lift_readVgpr64P]; rfl)

def readLane32C (c : WaveConfig) (o : Opnd) (lane : Nat) : RdC (BitVec 32 × List Write) := do
  let base ← simdVgprBaseC c o false
  match base with
  | some b =>
    match remappedValuSource c o b 1 with
    | some (lo, _) => (fun v => (v, [])) <$> readVgprC c lo lane
    | none =>
      if !validOperandVgprRange c b 1 then (fun v => (v, [])) <$> RdC.lift (readUnownedWordP c b lane)
      else readLaneExecC c o lane
  | none => readLaneExecC c o lane

theorem lift_readLane32P (c : WaveConfig) (o : Opnd) (lane : Nat) :
    RdC.lift (readLane32P c o lane) = readLane32C c o lane := by
  unfold readLane32P readLane32C
  rw [RdC.lift_bind, lift_simdVgprBaseP]
  apply RdC.bind_congr
  intro base
  cases base with
  | none => exact lift_readLaneExecP c o lane
  | some b =>
    dsimp only
    cases remappedValuSource c o b 1 with
    | some p => simp only [noW, RdC.lift_map, lift_readVgprP]
    | none =>
      dsimp only
      cases (!validOperandVgprRange c b 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact lift_readLaneExecP c o lane
      · simp only [↓reduceIte, noW, RdC.lift_map]

def readLane64C (c : WaveConfig) (o : Opnd) (lane : Nat) : RdC (BitVec 64 × List Write) := do
  let base ← simdVgprBaseC c o false
  match base with
  | some b =>
    match remappedValuSource c o b 2 with
    | some (lo, hi) => (fun v => (v, [])) <$> (do
        let l ← readVgprC c lo lane
        let h ← readVgprC c hi lane
        pure (pack h l))
    | none =>
      if !validOperandVgprRange c b 2 then (fun v => (v, [])) <$> RdC.lift (do
        let l ← readUnownedWordP c b lane
        let h ← readUnownedWordP c (b + 1) lane
        pure (pack h l))
      else readLane64ExecC c o lane
  | none => readLane64ExecC c o lane

theorem lift_readLane64P (c : WaveConfig) (o : Opnd) (lane : Nat) :
    RdC.lift (readLane64P c o lane) = readLane64C c o lane := by
  unfold readLane64P readLane64C
  rw [RdC.lift_bind, lift_simdVgprBaseP]
  apply RdC.bind_congr
  intro base
  cases base with
  | none => exact lift_readLane64ExecP c o lane
  | some b =>
    dsimp only
    cases remappedValuSource c o b 2 with
    | some p =>
      simp only [noW, RdC.lift_map, RdC.lift_bind, lift_readVgprP, RdC.lift_pure]
    | none =>
      dsimp only
      cases (!validOperandVgprRange c b 2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact lift_readLane64ExecP c o lane
      · simp only [↓reduceIte, noW, RdC.lift_map]

/-! ## Lane writes -/

@[inline] def writeVgprC (c : WaveConfig) (reg lane : Nat) (v : BitVec 32) : RdC (List Write) :=
  ⟨fun _ K => .get .vgprWriteMask fun w =>
    K (if wmBit c w lane && ownsVgpr c reg 1 then [.word (.vgpr reg lane) v] else [])⟩

theorem lift_writeVgprP (c : WaveConfig) (reg lane : Nat) (v : BitVec 32) :
    RdC.lift (writeVgprP c reg lane v) = writeVgprC c reg lane v := by
  have h : RdC.lift (writeVgprP c reg lane v) = ⟨fun _ K => .get .vgprWriteMask fun w =>
      K (if (w &&& c.laneMask).getLsbD lane && ownsVgpr c reg 1 then [.word (.vgpr reg lane) v]
        else [])⟩ := rfl
  rw [h]
  simp only [getLsbD_wm]
  rfl

@[inline] def writeVgpr64C (c : WaveConfig) (reg lane : Nat) (v : BitVec 64) :
    RdC (List Write) :=
  ⟨fun _ K => .get .vgprWriteMask fun w =>
    K (if wmBit c w lane && ownsVgpr c reg 2
      then [.word (.vgpr reg lane) (lo32 v), .word (.vgpr (reg + 1) lane) (hi32 v)] else [])⟩

theorem lift_writeVgpr64P (c : WaveConfig) (reg lane : Nat) (v : BitVec 64) :
    RdC.lift (writeVgpr64P c reg lane v) = writeVgpr64C c reg lane v := by
  have h : RdC.lift (writeVgpr64P c reg lane v) = ⟨fun _ K => .get .vgprWriteMask fun w =>
      K (if (w &&& c.laneMask).getLsbD lane && ownsVgpr c reg 2
        then [.word (.vgpr reg lane) (lo32 v), .word (.vgpr (reg + 1) lane) (hi32 v)]
        else [])⟩ := rfl
  rw [h]
  simp only [getLsbD_wm]
  rfl

def writeLaneExecC (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) : RdC (List Write) :=
  if !o.writable then pure []
  else match resolvedVgprOffset o.type o.ev with
    | some off => ⟨fun _ K => (applyGprIdxC c off o.writeRole).run _ fun voff =>
        (writeVgprC c voff lane v).run _ K⟩
    | none => pure [.error .unsupportedOperandValue]

theorem lift_writeLaneExecP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    RdC.lift (writeLaneExecP c o lane v) = writeLaneExecC c o lane v := by
  unfold writeLaneExecP writeLaneExecC
  cases (!o.writable) <;> cases resolvedVgprOffset o.type o.ev <;> try rfl
  simp only [Bool.false_eq_true, ↓reduceIte, RdC.lift_bind, lift_applyGprIdxP, lift_writeVgprP]
  rfl

def writeLane64ExecC (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 64) :
    RdC (List Write) :=
  if !o.writable then pure []
  else match resolvedVgprOffset o.type o.ev with
    | some off => ⟨fun _ K => (applyGprIdxC c off o.writeRole).run _ fun voff =>
        (writeVgpr64C c voff lane v).run _ K⟩
    | none => pure [.error .unsupportedOperandValue]

theorem lift_writeLane64ExecP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 64) :
    RdC.lift (writeLane64ExecP c o lane v) = writeLane64ExecC c o lane v := by
  unfold writeLane64ExecP writeLane64ExecC
  cases (!o.writable) <;> cases resolvedVgprOffset o.type o.ev <;> try rfl
  simp only [Bool.false_eq_true, ↓reduceIte, RdC.lift_bind, lift_applyGprIdxP, lift_writeVgpr64P]
  rfl

def writeLaneMaskedC (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) (bm : BitVec 4) :
    RdC (List Write) := do
  let base ← simdVgprBaseC c o true
  match base with
  | none => pure []
  | some b =>
    if !validOperandVgprRange c b 1 then pure []
    else do
      let w ← RdC.get .vgprWriteMask
      pure (if wmBit c w lane then [.bits (.vgpr b lane) (byteBitMask bm) v] else [])

theorem lift_writeLaneMaskedP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32)
    (bm : BitVec 4) :
    RdC.lift (writeLaneMaskedP c o lane v bm) = writeLaneMaskedC c o lane v bm := by
  unfold writeLaneMaskedP writeLaneMaskedC
  rw [RdC.lift_bind, lift_simdVgprBaseP]
  apply RdC.bind_congr
  intro base
  cases base with
  | none => rfl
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

def writeLane32C (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) : RdC (List Write) :=
  let bm := o.writeByteMask
  if bm != 0xF then writeLaneMaskedC c o lane v bm
  else do
    let base ← simdVgprBaseC c o true
    match base with
    | some b =>
      if !validOperandVgprRange c b 1 then pure []
      else do
        let w ← RdC.get .vgprWriteMask
        if !wmBit c w lane then pure [] else writeLaneExecC c o lane v
    | none => writeLaneExecC c o lane v

theorem lift_writeLane32P (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    RdC.lift (writeLane32P c o lane v) = writeLane32C c o lane v := by
  unfold writeLane32P writeLane32C
  dsimp only
  cases (o.writeByteMask != 0xF)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [RdC.lift_bind, lift_simdVgprBaseP]
    apply RdC.bind_congr
    intro base
    cases base with
    | none => exact lift_writeLaneExecP c o lane v
    | some b =>
      dsimp only
      cases (!validOperandVgprRange c b 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [RdC.lift_bind, lift_vgprWriteMaskP]
        rw [vgprWriteMaskC_bind]
        apply RdC.bind_congr
        intro w
        rw [getLsbD_wm]
        cases (!wmBit c w lane)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact lift_writeLaneExecP c o lane v
        · rfl
      · rfl
  · exact lift_writeLaneMaskedP c o lane v _

def writeLane64C (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 64) : RdC (List Write) := do
  let base ← simdVgprBaseC c o true
  match base with
  | some b =>
    if !validOperandVgprRange c b 2 then pure []
    else do
      let w ← RdC.get .vgprWriteMask
      if !wmBit c w lane then pure [] else writeLane64ExecC c o lane v
  | none => writeLane64ExecC c o lane v

theorem lift_writeLane64P (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 64) :
    RdC.lift (writeLane64P c o lane v) = writeLane64C c o lane v := by
  unfold writeLane64P writeLane64C
  rw [RdC.lift_bind, lift_simdVgprBaseP]
  apply RdC.bind_congr
  intro base
  cases base with
  | none => exact lift_writeLane64ExecP c o lane v
  | some b =>
    dsimp only
    cases (!validOperandVgprRange c b 2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [RdC.lift_bind, lift_vgprWriteMaskP]
      rw [vgprWriteMaskC_bind]
      apply RdC.bind_congr
      intro w
      rw [getLsbD_wm]
      cases (!wmBit c w lane)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact lift_writeLane64ExecP c o lane v
      · rfl
    · rfl

/-! ## Lane loops -/

/-- `collect` in continuation-passing form. -/
def collectC {γ : Type} (step : Nat → RdC γ) : List Nat → List (Nat × γ) → RdC (List (Nat × γ))
  | [], acc => pure acc
  | l :: ls, acc => step l >>= fun r => collectC step ls ((l, r) :: acc)

theorem lift_collect {γ : Type} (step : Nat → Rd γ) (stepC : Nat → RdC γ)
    (h : ∀ l, RdC.lift (step l) = stepC l) :
    ∀ ls acc, RdC.lift (collect step ls acc) = collectC stepC ls acc
  | [], _ => rfl
  | l :: ls, acc => by
    rw [collect, RdC.lift_bind', h, collectC]
    apply RdC.bind_congr
    intro r
    exact lift_collect step stepC h ls _

/-- `listLoopWith` in continuation-passing form. -/
def listLoopWithC {γ δ : Type} (step : Nat → RdC γ) (finish : List (Nat × γ) → δ)
    (ls : List Nat) : RdC δ :=
  collectC step ls [] >>= fun acc => pure (finish acc)

theorem lift_listLoopWith {γ δ : Type} (step : Nat → Rd γ) (stepC : Nat → RdC γ)
    (h : ∀ l, RdC.lift (step l) = stepC l) (finish : List (Nat × γ) → δ) (ls : List Nat) :
    RdC.lift (listLoopWith step finish ls) = listLoopWithC stepC finish ls := by
  rw [listLoopWith, RdC.lift_bind', lift_collect step stepC h]
  rfl

end RjIsa.Perf
