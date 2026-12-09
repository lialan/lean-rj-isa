-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Vector
import RjIsa.Perf.Lane

/-!
# Fast paths for the pilot VALU glue (plan Phase 6, P81)

Continuation-passing forms of the lane loops of `RjIsa.Glue.Vector` (`vectorInput32P`,
`writeLanes32P`) and of `executeUnary32` / `executeMove32`, with `@[csimp]` theorems that switch
the compiled code of `executeUnary32` and `executeMove32` (and so `v_mov_b32`) to them.
-/

namespace RjIsa.Perf

open RjIsa.Operand RjIsa.Exec RjIsa.Glue RjArith

/-! ## Lane loops -/

/-- `readLanesP` in continuation-passing form. -/
def readLanesC (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (ls : List Nat) :
    RdC ((Nat → BitVec 32) × List Write) :=
  listLoopWithC (fun l => if lanes.getLsbD l then readLane32C c o l else pure (0, []))
    (readFinish 0) ls

theorem lift_readLanesP (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (ls : List Nat) :
    RdC.lift (readLanesP c o lanes ls) = readLanesC c o lanes ls := by
  rw [readLanesP_csimp]
  exact lift_listLoopWith _ _ (fun l => by rw [RdC.lift_ite, lift_readLane32P]; rfl) _ _

/-- `vectorInput32P` in continuation-passing form. -/
def vectorInput32C (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    RdC ((Nat → BitVec 32) × List Write) :=
  if exec == 0 then pure (fun _ => 0, []) else readLanesC c o exec (List.range 64)

theorem lift_vectorInput32P (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    RdC.lift (vectorInput32P c o exec) = vectorInput32C c o exec := by
  unfold vectorInput32P vectorInput32C
  rw [RdC.lift_ite, lift_readLanesP]
  rfl

/-- `writeLanes32P` in continuation-passing form. -/
def writeLanes32C (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    RdC (List Write) :=
  listLoopWithC (fun l => if lanes.getLsbD l then writeLane32C c o l (vals l) else pure [])
    (combineAcc (fun _ w ws => w ++ ws) []) (List.range 64)

theorem lift_writeLanes32P (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) :
    RdC.lift (writeLanes32P c o lanes vals) = writeLanes32C c o lanes vals := by
  unfold writeLanes32P
  rw [writeLanesAux_csimp]
  exact lift_listLoopWith _ _ (fun l => by rw [RdC.lift_ite, lift_writeLane32P]; rfl) _ _

/-! ## Lane loops as read trees

The read trees of the continuation-passing loops, with `@[csimp]` theorems that switch the
compiled code of every caller compiled after this module (the VFP glue and the other families
that read or write lanes through these loops) to them. `readLanesP` already has a fast path
(`readLanesP_csimp`, an `Rd` loop); the later `@[csimp]` theorem here replaces it for the modules
that import this one. -/

/-- The read tree of `readLanesC`. -/
def readLanesL (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (ls : List Nat) :
    Rd ((Nat → BitVec 32) × List Write) :=
  (readLanesC c o lanes ls).lower

@[csimp] theorem readLanesP_cps : @readLanesP = @readLanesL := by
  funext c o lanes ls
  rw [readLanesL, ← lift_readLanesP, RdC.lower_lift]

/-- The read tree of `vectorInput32C`. -/
def vectorInput32L (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    Rd ((Nat → BitVec 32) × List Write) :=
  (vectorInput32C c o exec).lower

@[csimp] theorem vectorInput32P_cps : @vectorInput32P = @vectorInput32L := by
  funext c o exec
  rw [vectorInput32L, ← lift_vectorInput32P, RdC.lower_lift]

/-- The read tree of `writeLanes32C`. -/
def writeLanes32L (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    Rd (List Write) :=
  (writeLanes32C c o lanes vals).lower

@[csimp] theorem writeLanes32P_cps : @writeLanes32P = @writeLanes32L := by
  funext c o lanes vals
  rw [writeLanes32L, ← lift_writeLanes32P, RdC.lower_lift]

/-! ## Output lanes

`outLane out name` looks the output up by name for every lane it is applied to; `outLaneP` looks
it up once and returns the lane function of the register it found (in a pair, so that the
compiled code does not eta-expand it back into a lookup per lane). -/

/-- `outLane m name` with the output looked up once. -/
def outLaneP (m : MirrorOut) (name : String) : (Nat → BitVec 32) × Unit :=
  match outVgpr? m name with
  | some v => if h : 0 < v.layout.regs then (let r := v.rep[0]'h; fun l => r.lane l, ())
    else (fun _ => 0, ())
  | none => (fun _ => 0, ())

theorem outLaneP_fst (m : MirrorOut) (name : String) : (outLaneP m name).1 = outLane m name := by
  funext l
  unfold outLaneP outLane
  cases outVgpr? m name with
  | none => rfl
  | some v =>
    dsimp only
    split <;> rfl

/-! ## `execute_unary32` -/

/-- `executeUnary32` in continuation-passing form. -/
def executeUnary32C (c : WaveConfig) (name : String) (mirror : Mirror)
    (flags modifiers : BitVec 64) (dst src : Opnd) : BodyC Result := do
  let exec ← liftC (execMaskC c)
  if exec == 0 then return { writes := [] }
  let (a, wa) ← liftC (vectorInput32C c src exec)
  if failed wa then return { writes := wa }
  let out? ← liftB (callMirror name mirror
    (.complete flags (some modifiers) (some exec.toNat)
      [("d", .ofVgpr (vgprOf fun _ => 0)), ("a", .ofVgpr (vgprOf a))]))
  match out? with
  | none => return { writes := wa ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftC (writeLanes32C c dst exec (outLaneP out "d").1)
    return { writes := wa ++ ws, allow := allowOf out "d" ws }

theorem executeUnary32_lift (c : WaveConfig) (name : String) (mirror : Mirror)
    (flags modifiers : BitVec 64) (dst src : Opnd) :
    liftB (executeUnary32 c name mirror flags modifiers dst src) =
      executeUnary32C c name mirror flags modifiers dst src := by
  unfold executeUnary32 executeUnary32C
  rw [liftB_bind, liftB_liftRd, lift_execMaskP]
  apply bindB_congr
  intro exec
  rw [liftB_ite]
  congr 1
  rw [liftB_bind, liftB_liftRd, lift_vectorInput32P]
  apply bindB_congr
  intro ⟨a, wa⟩
  dsimp only
  rw [liftB_ite]
  congr 1
  rw [liftB_bind]
  apply bindB_congr
  intro out?
  cases out? with
  | none => rfl
  | some out =>
    dsimp only
    rw [liftB_bind, liftB_liftRd, lift_writeLanes32P, outLaneP_fst]
    rfl

/-- `executeUnary32` with its tree built in continuation-passing form. -/
def executeUnary32F (c : WaveConfig) (name : String) (mirror : Mirror)
    (flags modifiers : BitVec 64) (dst src : Opnd) : Body :=
  lowerB (executeUnary32C c name mirror flags modifiers dst src)

@[csimp] theorem executeUnary32_csimp : @executeUnary32 = @executeUnary32F := by
  funext c name mirror flags modifiers dst src
  rw [executeUnary32F, ← executeUnary32_lift, lowerB_liftB]

/-- `executeMove32` on the fast `executeUnary32`. -/
def executeMove32F (c : WaveConfig) (sdwa : Bool) (dst src : Opnd) : Body :=
  if sdwa then gap "execute_move32: SDWA destination placement is not modeled"
  else executeUnary32F c "rj_arith_v_mov_b32_w64" RjArith.Api.rj_arith_v_mov_b32_w64
    c.arithmeticFlags 0 dst src

@[csimp] theorem executeMove32_csimp : @executeMove32 = @executeMove32F := by
  funext c sdwa dst src
  rw [executeMove32F, ← executeUnary32_csimp]
  rfl

end RjIsa.Perf
