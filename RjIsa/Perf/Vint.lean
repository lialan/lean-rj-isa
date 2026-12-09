-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VintVector
import RjIsa.Perf.Vector

/-!
# Fast paths for the integer VALU glue (plan Phase 6, P81)

Continuation-passing forms (`RjIsa.Perf.Cps`) of the lane loops and publications of
`RjIsa.Glue.VintCore` / `RjIsa.Glue.VintVector` and of the `execute_*` helpers the VINT shapes
call, each with the theorem that it is the lift of the reference, and `@[csimp]` theorems that
switch the compiled code of `executeUnary32B`, `executeBinary32`, `executeTernary32`,
`executeInteger16`, `executeCarry32`, `executeConditional`, `executeShift64` and
`executeShiftAdd64` to them. `RjIsa.Exec.Hand.Cdna4.Vint.Spec` imports this module, so the VINT
interpreter (`runShape`) runs the fast paths.
-/

namespace RjIsa.Perf

open RjIsa.Operand RjIsa.Exec RjIsa.Glue RjArith

/-! ## Lane loops -/

/-- `vectorInput32BytesP` in continuation-passing form. -/
def vectorInput32BytesC (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (bm : BitVec 4) :
    RdC ((Nat → BitVec 32) × List Write) := do
  let r ← vectorInput32C c o exec
  pure (if simdCapable c o && bm != 0xF then (fun l => r.1 l &&& byteBitMask bm, r.2) else r)

theorem lift_vectorInput32BytesP (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (bm : BitVec 4) :
    RdC.lift (vectorInput32BytesP c o exec bm) = vectorInput32BytesC c o exec bm := by
  unfold vectorInput32BytesP vectorInput32BytesC
  rw [RdC.lift_bind, lift_vectorInput32P]
  rfl

/-- `readLanes64P` in continuation-passing form. -/
def readLanes64C (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (ls : List Nat) :
    RdC ((Nat → BitVec 64) × List Write) :=
  listLoopWithC (fun l => if lanes.getLsbD l then readLane64C c o l else pure (0, []))
    (readFinish 0) ls

theorem lift_readLanes64P (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (ls : List Nat) :
    RdC.lift (readLanes64P c o lanes ls) = readLanes64C c o lanes ls := by
  rw [readLanes64P_csimp]
  exact lift_listLoopWith _ _ (fun l => by rw [RdC.lift_ite, lift_readLane64P]; rfl) _ _

/-- `vectorInput64P` in continuation-passing form. -/
def vectorInput64C (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    RdC ((Nat → BitVec 64) × List Write) :=
  if exec == 0 then pure (fun _ => 0, []) else readLanes64C c o exec (List.range 64)

theorem lift_vectorInput64P (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    RdC.lift (vectorInput64P c o exec) = vectorInput64C c o exec := by
  unfold vectorInput64P vectorInput64C
  rw [RdC.lift_ite, lift_readLanes64P]
  rfl

/-- `bulkWritableP` in continuation-passing form. -/
def bulkWritableC (c : WaveConfig) (o : Opnd) (regs : Nat) : RdC Bool :=
  if !(simdCapable c o && o.size == 32 * regs) then pure false
  else do
    let base ← simdVgprBaseC c o true
    pure (match base with
      | some b => ownsVgpr c b regs
      | none => false)

theorem lift_bulkWritableP (c : WaveConfig) (o : Opnd) (regs : Nat) :
    RdC.lift (bulkWritableP c o regs) = bulkWritableC c o regs := by
  unfold bulkWritableP bulkWritableC
  rw [RdC.lift_ite, RdC.lift_bind, lift_simdVgprBaseP]
  rfl

/-- `writeLanesMaskedAux` in continuation-passing form. -/
def writeLanesMaskedC (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32)
    (bm : BitVec 4) (ls : List Nat) : RdC (List Write) :=
  listLoopWithC (fun l => if lanes.getLsbD l then writeLaneMaskedC c o l (vals l) bm else pure [])
    (combineAcc (fun _ w ws => w ++ ws) []) ls

theorem lift_writeLanesMaskedAux (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (bm : BitVec 4) (ls : List Nat) :
    RdC.lift (writeLanesMaskedAux c o lanes vals bm ls) = writeLanesMaskedC c o lanes vals bm ls := by
  rw [writeLanesMaskedAux_csimp]
  exact lift_listLoopWith _ _ (fun l => by rw [RdC.lift_ite, lift_writeLaneMaskedP]; rfl) _ _

/-- `writeLanesBytesP` in continuation-passing form. -/
def writeLanesBytesC (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32)
    (bm : BitVec 4) : RdC (List Write) :=
  if bm == 0xF then writeLanes32C c o lanes vals
  else writeLanesMaskedC c o lanes vals (bm &&& o.writeByteMask) (List.range 64)

theorem lift_writeLanesBytesP (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (bm : BitVec 4) :
    RdC.lift (writeLanesBytesP c o lanes vals bm) = writeLanesBytesC c o lanes vals bm := by
  unfold writeLanesBytesP writeLanesBytesC
  rw [RdC.lift_ite, lift_writeLanes32P, lift_writeLanesMaskedAux]

/-- `writeLanes64P` in continuation-passing form. -/
def writeLanes64C (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 64) :
    RdC (List Write) :=
  listLoopWithC (fun l => if lanes.getLsbD l then writeLane64C c o l (vals l) else pure [])
    (combineAcc (fun _ w ws => w ++ ws) []) (List.range 64)

theorem lift_writeLanes64P (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 64) :
    RdC.lift (writeLanes64P c o lanes vals) = writeLanes64C c o lanes vals := by
  unfold writeLanes64P
  rw [writeLanes64Aux_csimp]
  exact lift_listLoopWith _ _ (fun l => by rw [RdC.lift_ite, lift_writeLane64P]; rfl) _ _

/-! ## Lane loops as read trees

As in `RjIsa.Perf.Vector`: the read trees of the loops above, switched in for every caller
compiled after this module (`readLanes64P` and `writeLanesMaskedAux` replace their earlier `Rd`
fast paths there). -/

/-- The read tree of `vectorInput32BytesC`. -/
def vectorInput32BytesL (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (bm : BitVec 4) :
    Rd ((Nat → BitVec 32) × List Write) :=
  (vectorInput32BytesC c o exec bm).lower

@[csimp] theorem vectorInput32BytesP_cps : @vectorInput32BytesP = @vectorInput32BytesL := by
  funext c o exec bm
  rw [vectorInput32BytesL, ← lift_vectorInput32BytesP, RdC.lower_lift]

/-- The read tree of `readLanes64C`. -/
def readLanes64L (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (ls : List Nat) :
    Rd ((Nat → BitVec 64) × List Write) :=
  (readLanes64C c o lanes ls).lower

@[csimp] theorem readLanes64P_cps : @readLanes64P = @readLanes64L := by
  funext c o lanes ls
  rw [readLanes64L, ← lift_readLanes64P, RdC.lower_lift]

/-- The read tree of `vectorInput64C`. -/
def vectorInput64L (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    Rd ((Nat → BitVec 64) × List Write) :=
  (vectorInput64C c o exec).lower

@[csimp] theorem vectorInput64P_cps : @vectorInput64P = @vectorInput64L := by
  funext c o exec
  rw [vectorInput64L, ← lift_vectorInput64P, RdC.lower_lift]

/-- The read tree of `writeLanesMaskedC`. -/
def writeLanesMaskedL (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32)
    (bm : BitVec 4) (ls : List Nat) : Rd (List Write) :=
  (writeLanesMaskedC c o lanes vals bm ls).lower

@[csimp] theorem writeLanesMaskedAux_cps : @writeLanesMaskedAux = @writeLanesMaskedL := by
  funext c o lanes vals bm ls
  rw [writeLanesMaskedL, ← lift_writeLanesMaskedAux, RdC.lower_lift]

/-- The read tree of `writeLanesBytesC`. -/
def writeLanesBytesL (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32)
    (bm : BitVec 4) : Rd (List Write) :=
  (writeLanesBytesC c o lanes vals bm).lower

@[csimp] theorem writeLanesBytesP_cps : @writeLanesBytesP = @writeLanesBytesL := by
  funext c o lanes vals bm
  rw [writeLanesBytesL, ← lift_writeLanesBytesP, RdC.lower_lift]

/-- The read tree of `writeLanes64C`. -/
def writeLanes64L (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 64) :
    Rd (List Write) :=
  (writeLanes64C c o lanes vals).lower

@[csimp] theorem writeLanes64P_cps : @writeLanes64P = @writeLanes64L := by
  funext c o lanes vals
  rw [writeLanes64L, ← lift_writeLanes64P, RdC.lower_lift]

/-! ## Publications -/

/-- `outLaneR m name r` with the output looked up once (`outLaneP`). -/
def outLaneRP (m : MirrorOut) (name : String) (r : Nat) : (Nat → BitVec 32) × Unit :=
  match outVgpr? m name with
  | some v => if h : r < v.layout.regs then (let x := v.rep[r]'h; fun l => x.lane l, ())
    else (fun _ => 0, ())
  | none => (fun _ => 0, ())

theorem outLaneRP_fst (m : MirrorOut) (name : String) (r : Nat) :
    (outLaneRP m name r).1 = outLaneR m name r := by
  funext l
  unfold outLaneRP outLaneR
  cases outVgpr? m name with
  | none => rfl
  | some v =>
    dsimp only
    split <;> rfl

/-- The 64-bit lanes of the low/high register pair of output `name`, looked up once. -/
def outLanePairP (m : MirrorOut) (name : String) : (Nat → BitVec 64) × Unit :=
  let hi := (outLaneRP m name 1).1
  let lo := (outLaneRP m name 0).1
  (fun l => pack (hi l) (lo l), ())

theorem outLanePairP_fst (m : MirrorOut) (name : String) :
    (outLanePairP m name).1 = fun l => pack (outLaneR m name 1 l) (outLaneR m name 0 l) := by
  unfold outLanePairP
  rw [outLaneRP_fst, outLaneRP_fst]

/-- `vector32ResultP` in continuation-passing form. -/
def vector32ResultC (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (lanes : BitVec 64) (rs : List Write) (ops : List (String × Operand))
    (allowDirect : Bool) (bm : BitVec 4) (fixed : Option (BitVec 64)) :
    BodyC (List Write × Option MirrorOut) := do
  if failed rs then return (rs, none)
  let direct ← liftC (if allowDirect && bm == 0xF then bulkWritableC c dst 1 else pure false)
  let wm ← liftC (vgprWriteMaskC c)
  let exec := fixed.getD (if direct then lanes &&& wm else lanes)
  let out? ← liftB (callMirror name m (kernelFrame flags mods exec
    (("d", .ofVgprs (zeroVgprs 1)) :: ops)))
  match out? with
  | none => return (rs ++ [.error .unsupportedOperandValue], none)
  | some out =>
    let ws ← liftC (writeLanesBytesC c dst lanes (outLaneP out "d").1 bm)
    return (rs ++ ws, if failed ws then none else some out)

theorem vector32Result_lift (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (lanes : BitVec 64) (rs : List Write) (ops : List (String × Operand))
    (allowDirect : Bool) (bm : BitVec 4) (fixed : Option (BitVec 64)) :
    liftB (vector32ResultP c name m flags mods dst lanes rs ops allowDirect bm fixed) =
      vector32ResultC c name m flags mods dst lanes rs ops allowDirect bm fixed := by
  unfold vector32ResultP vector32ResultC
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, RdC.lift_ite, lift_bulkWritableP]
  apply bindB_congr
  intro direct
  rw [liftB_bind, liftB_liftRd, lift_vgprWriteMaskP]
  apply bindB_congr
  intro wm
  rw [liftB_bind]
  apply bindB_congr
  intro out?
  cases out? with
  | none => rfl
  | some out =>
    dsimp only
    rw [liftB_bind, liftB_liftRd, lift_writeLanesBytesP, outLaneP_fst]
    rfl

/-- `vector64ResultP` in continuation-passing form. -/
def vector64ResultC (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (lanes : BitVec 64) (rs : List Write) (ops : List (String × Operand))
    (allowDirect : Bool) (fixed : Option (BitVec 64)) :
    BodyC (List Write × Option MirrorOut) := do
  if failed rs then return (rs, none)
  let direct ← liftC (if allowDirect then bulkWritableC c dst 2 else pure false)
  let wm ← liftC (vgprWriteMaskC c)
  let exec := fixed.getD (if direct then lanes &&& wm else lanes)
  let out? ← liftB (callMirror name m (kernelFrame flags mods exec
    (("d", .ofVgprs (zeroVgprs 2)) :: ops)))
  match out? with
  | none => return (rs ++ [.error .unsupportedOperandValue], none)
  | some out =>
    let ws ← liftC (writeLanes64C c dst lanes (outLanePairP out "d").1)
    return (rs ++ ws, if failed ws then none else some out)

theorem vector64Result_lift (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst : Opnd) (lanes : BitVec 64) (rs : List Write) (ops : List (String × Operand))
    (allowDirect : Bool) (fixed : Option (BitVec 64)) :
    liftB (vector64ResultP c name m flags mods dst lanes rs ops allowDirect fixed) =
      vector64ResultC c name m flags mods dst lanes rs ops allowDirect fixed := by
  unfold vector64ResultP vector64ResultC
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, RdC.lift_ite, lift_bulkWritableP]
  apply bindB_congr
  intro direct
  rw [liftB_bind, liftB_liftRd, lift_vgprWriteMaskP]
  apply bindB_congr
  intro wm
  rw [liftB_bind]
  apply bindB_congr
  intro out?
  cases out? with
  | none => rfl
  | some out =>
    dsimp only
    rw [liftB_bind, liftB_liftRd, lift_writeLanes64P, outLanePairP_fst]
    rfl

/-! ## `execute_*` helpers -/

/-- `executeUnary32B` in continuation-passing form. -/
def executeUnary32BC (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a : Opnd) (dBytes : BitVec 4) : BodyC Result := do
  let exec ← liftC (execMaskC c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftC (vectorInput32C c a exec)
  let (ws, _) ← vector32ResultC c name m flags mods dst exec wa [("a", .ofVgpr (vgprOf va))]
    (dBytes == 0xF) dBytes none
  return { writes := ws }

theorem executeUnary32B_lift (c : WaveConfig) (name : String) (m : Mirror)
    (flags mods : BitVec 64) (dst a : Opnd) (dBytes : BitVec 4) :
    liftB (executeUnary32B c name m flags mods dst a dBytes) =
      executeUnary32BC c name m flags mods dst a dBytes := by
  unfold executeUnary32B executeUnary32BC
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨va, wa⟩
  dsimp only
  rw [liftB_bind, vector32Result_lift]
  rfl

def executeUnary32BF (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a : Opnd) (dBytes : BitVec 4) : Body :=
  lowerB (executeUnary32BC c name m flags mods dst a dBytes)

@[csimp] theorem executeUnary32B_csimp : @executeUnary32B = @executeUnary32BF := by
  funext c name m flags mods dst a dBytes
  rw [executeUnary32BF, ← executeUnary32B_lift, lowerB_liftB]

/-- `executeBinary32` in continuation-passing form. -/
def executeBinary32C (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) : BodyC Result := do
  let exec ← liftC (execMaskC c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftC (vectorInput32C c a exec)
  let (vb, wb) ← liftC (vectorInput32C c b exec)
  let (ws, _) ← vector32ResultC c name m flags mods dst exec (wa ++ wb)
    [("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb))] true 0xF none
  return { writes := ws }

theorem executeBinary32_lift (c : WaveConfig) (name : String) (m : Mirror)
    (flags mods : BitVec 64) (dst a b : Opnd) :
    liftB (executeBinary32 c name m flags mods dst a b) =
      executeBinary32C c name m flags mods dst a b := by
  unfold executeBinary32 executeBinary32C
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨va, wa⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨vb, wb⟩
  dsimp only
  rw [liftB_bind, vector32Result_lift]
  rfl

def executeBinary32F (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) : Body :=
  lowerB (executeBinary32C c name m flags mods dst a b)

@[csimp] theorem executeBinary32_csimp : @executeBinary32 = @executeBinary32F := by
  funext c name m flags mods dst a b
  rw [executeBinary32F, ← executeBinary32_lift, lowerB_liftB]

/-- `executeTernary32` in continuation-passing form. -/
def executeTernary32C (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (aB bB : BitVec 4) (countByte : Nat) : BodyC Result := do
  let exec ← liftC (execMaskC c)
  let wm ← liftC (vgprWriteMaskC c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftC (vectorInput32BytesC c a exec aB)
  let (vb, wb) ← liftC (vectorInput32BytesC c b exec bB)
  let (vc, wc) ← liftC (vectorInput32C c cc exec)
  let vc := if countByte == 0 then vc else fun l => vc l >>> (8 * countByte)
  let (ws, _) ← vector32ResultC c name m flags mods dst (exec &&& wm) (wa ++ wb ++ wc)
    [("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb)), ("c", .ofVgpr (vgprOf vc))] true 0xF
    none
  return { writes := ws }

theorem executeTernary32_lift (c : WaveConfig) (name : String) (m : Mirror)
    (flags mods : BitVec 64) (dst a b cc : Opnd) (aB bB : BitVec 4) (countByte : Nat) :
    liftB (executeTernary32 c name m flags mods dst a b cc aB bB countByte) =
      executeTernary32C c name m flags mods dst a b cc aB bB countByte := by
  unfold executeTernary32 executeTernary32C
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_bind, liftB_liftRd, lift_vgprWriteMaskP]
  apply bindB_congr
  intro wm
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32BytesP]
  apply bindB_congr
  intro ⟨va, wa⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32BytesP]
  apply bindB_congr
  intro ⟨vb, wb⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨vc, wc⟩
  dsimp only
  rw [liftB_bind, vector32Result_lift]
  rfl

def executeTernary32F (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (aB bB : BitVec 4) (countByte : Nat) : Body :=
  lowerB (executeTernary32C c name m flags mods dst a b cc aB bB countByte)

@[csimp] theorem executeTernary32_csimp : @executeTernary32 = @executeTernary32F := by
  funext c name m flags mods dst a b cc aB bB countByte
  rw [executeTernary32F, ← executeTernary32_lift, lowerB_liftB]

/-- `executeInteger16` in continuation-passing form. -/
def executeInteger16C (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (n : Nat) (zeroHigh full : Bool) (dst a b cc : Opnd) : BodyC Result := do
  let exec ← liftC (execMaskC c)
  if exec == 0 then return { writes := [] }
  let sel (hi : BitVec 64) : BitVec 4 :=
    if full then 0xF else if mods &&& hi != 0 then 0xC else 0x3
  let (va, wa) ← liftC (vectorInput32BytesC c a exec (sel aluHighA))
  let (vb, wb) ← liftC (if 2 ≤ n then vectorInput32BytesC c b exec (sel aluHighB)
    else pure (fun _ => 0, []))
  let (vc, wc) ← liftC (if n == 3 then vectorInput32BytesC c cc exec (sel aluHighC)
    else pure (fun _ => 0, []))
  let dB : BitVec 4 := if mods &&& aluHighD != 0 then 0xC else if zeroHigh then 0xF else 0x3
  let (ws, _) ← vector32ResultC c name m flags mods dst exec (wa ++ wb ++ wc)
    [("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb)), ("c", .ofVgpr (vgprOf vc))] false dB
    none
  return { writes := ws }

theorem executeInteger16_lift (c : WaveConfig) (name : String) (m : Mirror)
    (flags mods : BitVec 64) (n : Nat) (zeroHigh full : Bool) (dst a b cc : Opnd) :
    liftB (executeInteger16 c name m flags mods n zeroHigh full dst a b cc) =
      executeInteger16C c name m flags mods n zeroHigh full dst a b cc := by
  unfold executeInteger16 executeInteger16C
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32BytesP]
  apply bindB_congr
  intro ⟨va, wa⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, RdC.lift_ite, lift_vectorInput32BytesP]
  apply bindB_congr
  intro ⟨vb, wb⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, RdC.lift_ite, lift_vectorInput32BytesP]
  apply bindB_congr
  intro ⟨vc, wc⟩
  dsimp only
  rw [liftB_bind, vector32Result_lift]
  rfl

def executeInteger16F (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (n : Nat) (zeroHigh full : Bool) (dst a b cc : Opnd) : Body :=
  lowerB (executeInteger16C c name m flags mods n zeroHigh full dst a b cc)

@[csimp] theorem executeInteger16_csimp : @executeInteger16 = @executeInteger16F := by
  funext c name m flags mods n zeroHigh full dst a b cc
  rw [executeInteger16F, ← executeInteger16_lift, lowerB_liftB]

/-- `executeCarry32` in continuation-passing form. -/
def executeCarry32C (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) (cin : BitVec 64) (rs : List Write) (commit : BitVec 64 → Rd (List Write)) :
    BodyC Result := do
  let exec ← liftC (execMaskC c)
  let wm ← liftC (vgprWriteMaskC c)
  let (va, wa) ← liftC (vectorInput32C c a exec)
  let (vb, wb) ← liftC (vectorInput32C c b exec)
  let (ws, out?) ← vector32ResultC c name m flags mods dst (exec &&& wm) (rs ++ wa ++ wb)
    [("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb)), ("input_carry", .ofWord cin)]
    (exec &&& ~~~wm == 0) 0xF (some exec)
  match out? with
  | none => return { writes := ws }
  | some out =>
    let cw ← liftC (RdC.lift (commit (outMask out "carry")))
    return { writes := ws ++ cw }

theorem executeCarry32_lift (c : WaveConfig) (name : String) (m : Mirror)
    (flags mods : BitVec 64) (dst a b : Opnd) (cin : BitVec 64) (rs : List Write)
    (commit : BitVec 64 → Rd (List Write)) :
    liftB (executeCarry32 c name m flags mods dst a b cin rs commit) =
      executeCarry32C c name m flags mods dst a b cin rs commit := by
  unfold executeCarry32 executeCarry32C
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_bind, liftB_liftRd, lift_vgprWriteMaskP]
  apply bindB_congr
  intro wm
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨va, wa⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨vb, wb⟩
  dsimp only
  rw [liftB_bind, vector32Result_lift]
  apply bindB_congr
  intro ⟨ws, out?⟩
  dsimp only
  cases out? with
  | none => rfl
  | some out =>
    dsimp only
    rw [liftB_bind, liftB_liftRd]
    rfl

def executeCarry32F (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) (cin : BitVec 64) (rs : List Write) (commit : BitVec 64 → Rd (List Write)) :
    Body :=
  lowerB (executeCarry32C c name m flags mods dst a b cin rs commit)

@[csimp] theorem executeCarry32_csimp : @executeCarry32 = @executeCarry32F := by
  funext c name m flags mods dst a b cin rs commit
  rw [executeCarry32F, ← executeCarry32_lift, lowerB_liftB]

/-- `executeConditional` in continuation-passing form. -/
def executeConditionalC (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) (cond : BitVec 64) (rs : List Write) : BodyC Result := do
  let exec ← liftC (execMaskC c)
  if exec == 0 then return { writes := [] }
  let wm ← liftC (vgprWriteMaskC c)
  let (va, wa) ← liftC (vectorInput32C c a (exec &&& ~~~cond))
  let (vb, wb) ← liftC (vectorInput32C c b (exec &&& cond))
  let (ws, _) ← vector32ResultC c name m flags mods dst (exec &&& wm) (rs ++ wa ++ wb)
    [("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb)), ("condition", .ofWord cond)] true
    0xF none
  return { writes := ws }

theorem executeConditional_lift (c : WaveConfig) (name : String) (m : Mirror)
    (flags mods : BitVec 64) (dst a b : Opnd) (cond : BitVec 64) (rs : List Write) :
    liftB (executeConditional c name m flags mods dst a b cond rs) =
      executeConditionalC c name m flags mods dst a b cond rs := by
  unfold executeConditional executeConditionalC
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, lift_vgprWriteMaskP]
  apply bindB_congr
  intro wm
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨va, wa⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨vb, wb⟩
  dsimp only
  rw [liftB_bind, vector32Result_lift]
  rfl

def executeConditionalF (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) (cond : BitVec 64) (rs : List Write) : Body :=
  lowerB (executeConditionalC c name m flags mods dst a b cond rs)

@[csimp] theorem executeConditional_csimp : @executeConditional = @executeConditionalF := by
  funext c name m flags mods dst a b cond rs
  rw [executeConditionalF, ← executeConditional_lift, lowerB_liftB]

/-- `executeShift64` in continuation-passing form. -/
def executeShift64C (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) : BodyC Result := do
  let exec ← liftC (execMaskC c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftC (vectorInput32C c a exec)
  let (vb, wb) ← liftC (vectorInput64C c b exec)
  let (ws, _) ← vector64ResultC c name m flags mods dst exec (wa ++ wb)
    [("a", .ofVgpr (vgprOf va)), ("b", .ofVgprs (vgprPairOf vb))] true none
  return { writes := ws }

theorem executeShift64_lift (c : WaveConfig) (name : String) (m : Mirror)
    (flags mods : BitVec 64) (dst a b : Opnd) :
    liftB (executeShift64 c name m flags mods dst a b) =
      executeShift64C c name m flags mods dst a b := by
  unfold executeShift64 executeShift64C
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨va, wa⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, lift_vectorInput64P]
  apply bindB_congr
  intro ⟨vb, wb⟩
  dsimp only
  rw [liftB_bind, vector64Result_lift]
  rfl

def executeShift64F (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b : Opnd) : Body :=
  lowerB (executeShift64C c name m flags mods dst a b)

@[csimp] theorem executeShift64_csimp : @executeShift64 = @executeShift64F := by
  funext c name m flags mods dst a b
  rw [executeShift64F, ← executeShift64_lift, lowerB_liftB]

/-- `executeShiftAdd64` in continuation-passing form. -/
def executeShiftAdd64C (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b cc : Opnd) : BodyC Result := do
  let exec ← liftC (execMaskC c)
  if exec == 0 then return { writes := [] }
  let (va, wa) ← liftC (vectorInput64C c a exec)
  let (vb, wb) ← liftC (vectorInput32C c b exec)
  let (vc, wc) ← liftC (vectorInput64C c cc exec)
  let (ws, _) ← vector64ResultC c name m flags mods dst exec (wa ++ wb ++ wc)
    [("a", .ofVgprs (vgprPairOf va)), ("b", .ofVgpr (vgprOf vb)), ("c", .ofVgprs (vgprPairOf vc))]
    true none
  return { writes := ws }

theorem executeShiftAdd64_lift (c : WaveConfig) (name : String) (m : Mirror)
    (flags mods : BitVec 64) (dst a b cc : Opnd) :
    liftB (executeShiftAdd64 c name m flags mods dst a b cc) =
      executeShiftAdd64C c name m flags mods dst a b cc := by
  unfold executeShiftAdd64 executeShiftAdd64C
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, lift_vectorInput64P]
  apply bindB_congr
  intro ⟨va, wa⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨vb, wb⟩
  dsimp only
  rw [liftB_bind, liftB_liftRd, lift_vectorInput64P]
  apply bindB_congr
  intro ⟨vc, wc⟩
  dsimp only
  rw [liftB_bind, vector64Result_lift]
  rfl

def executeShiftAdd64F (c : WaveConfig) (name : String) (m : Mirror) (flags mods : BitVec 64)
    (dst a b cc : Opnd) : Body :=
  lowerB (executeShiftAdd64C c name m flags mods dst a b cc)

@[csimp] theorem executeShiftAdd64_csimp : @executeShiftAdd64 = @executeShiftAdd64F := by
  funext c name m flags mods dst a b cc
  rw [executeShiftAdd64F, ← executeShiftAdd64_lift, lowerB_liftB]

end RjIsa.Perf
