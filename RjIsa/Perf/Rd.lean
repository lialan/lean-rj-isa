-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Slice
import RjIsa.Perf.BitVec

/-!
# Fast lane loops over read programs (plan Phase 6)

The glue builds its per-lane loops by structural recursion,

    f (l :: ls) = do let r ← step l; let rs ← f ls; pure (comb l r rs)

(`listLoop`). As compiled code this is quadratic: `Rd.bind` rebuilds every read node of its first
argument, so the reads of lane `j` pass through one bind wrapper per enclosing lane, and a lane
function built as `fun k => if k = l then v else rest k` costs one closure call per lane to look
up. `collect` reads the lanes with right-nested binds (each read wrapped a constant number of
times) and combines the results once at the end; `listLoop_eq_with` proves both are the same read
program, and `laneTable` is an array-backed lane function equal to the closure chain
(`laneTable_eq`).

Each loop of the glue keeps its definition and gets a `@[csimp]` theorem in its own module, right
after it, that switches the compiled code to the fast form (`RjIsa.Perf.readLanesP_csimp`, ...).
Proofs about the loops still unfold the reference definitions.
-/

namespace RjIsa.Perf

open RjIsa.Operand

variable {α β γ δ : Type}

theorem Rd.bind_assoc (p : Rd α) (f : α → Rd β) (g : β → Rd γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | pure a => rfl
  | get x k ih => exact congrArg (Rd.get x) (funext ih)

theorem Rd.bind_pure (p : Rd α) : p.bind Rd.pure = p := by
  induction p with
  | pure a => rfl
  | get x k ih => exact congrArg (Rd.get x) (funext ih)

/-- The reference shape of a lane loop: `step l` for each `l` of the list in order, the results
combined from the right. -/
def listLoop (step : Nat → Rd γ) (comb : Nat → γ → δ → δ) (nil : δ) :
    List Nat → Rd δ
  | [] => .pure nil
  | l :: ls => (step l).bind fun r => (listLoop step comb nil ls).bind fun rs => .pure (comb l r rs)

theorem listLoop_cons (step : Nat → Rd γ) (comb : Nat → γ → δ → δ) (nil : δ) (l : Nat)
    (ls : List Nat) : listLoop step comb nil (l :: ls) =
      (step l).bind fun r => (listLoop step comb nil ls).bind fun rs => .pure (comb l r rs) :=
  rfl

/-- A bind distributes over a branch (the shape `do`-notation gives `let r ← if ..`). -/
theorem Rd.bind_ite {p : Prop} [Decidable p] (x y : Rd α) (f : α → Rd β) :
    (if p then x else y).bind f = if p then x.bind f else y.bind f := by
  split <;> rfl

/-- Run `step` on each lane of the list in order and collect `(lane, result)`, most recent first,
onto `acc`. Each read is wrapped by the bind of its own step only. -/
def collect (step : Nat → Rd γ) : List Nat → List (Nat × γ) → Rd (List (Nat × γ))
  | [], acc => .pure acc
  | l :: ls, acc => (step l).bind fun r => collect step ls ((l, r) :: acc)

/-- The combination of collected results (most recent first) as `listLoop` combines them. -/
def combineAcc (comb : Nat → γ → δ → δ) (nil : δ) (acc : List (Nat × γ)) : δ :=
  acc.foldl (fun d lr => comb lr.1 lr.2 d) nil

/-- `listLoop` with the reads collected first and `finish` combining them. -/
def listLoopWith (step : Nat → Rd γ) (finish : List (Nat × γ) → δ) (ls : List Nat) :
    Rd δ :=
  (collect step ls []).bind fun acc => .pure (finish acc)

theorem collect_bind (step : Nat → Rd γ) (comb : Nat → γ → δ → δ) (nil : δ) :
    ∀ (ls : List Nat) (acc : List (Nat × γ)),
      (collect step ls acc).bind (fun a => .pure (combineAcc comb nil a)) =
        (listLoop step comb nil ls).bind fun rs =>
          .pure (acc.foldl (fun d lr => comb lr.1 lr.2 d) rs)
  | [], _ => rfl
  | l :: ls, acc => by
    simp only [collect, listLoop, Rd.bind_assoc]
    congr 1
    funext r
    rw [collect_bind step comb nil ls ((l, r) :: acc)]
    rfl

/-- The collected loop is the reference loop. -/
theorem listLoop_eq_with (step : Nat → Rd γ) (comb : Nat → γ → δ → δ) (nil : δ)
    (finish : List (Nat × γ) → δ) (hf : ∀ acc, finish acc = combineAcc comb nil acc)
    (ls : List Nat) : listLoop step comb nil ls = listLoopWith step finish ls := by
  have h := collect_bind step comb nil ls []
  simp only [List.foldl_nil] at h
  rw [Rd.bind_pure] at h
  rw [← h]
  unfold listLoopWith
  have e : (fun acc => Rd.pure (finish acc)) = fun a => Rd.pure (combineAcc comb nil a) := by
    funext acc
    rw [hf]
  rw [e]

/-! ## Lane functions -/

/-- The lane function of collected `(lane, value)` pairs (most recent first) as the reference
loops build it: the first lane of the list order wins, `zero` elsewhere. -/
def laneChain (zero : β) (acc : List (Nat × β)) : Nat → β :=
  acc.foldl (fun f lr => fun k => if k = lr.1 then lr.2 else f k) fun _ => zero

/-- The table of collected pairs: every lane below the size starts at `zero`, then the pairs are
stored most recent first, so the oldest (first in list order) store of a lane is the last. -/
def laneArray (zero : β) (acc : List (Nat × β)) : Array β :=
  acc.foldl (fun a lr => a.set! lr.1 lr.2)
    (Array.replicate (acc.foldl (fun m lr => max m (lr.1 + 1)) 0) zero)

/-- `laneChain` as an array lookup. -/
def laneTable (zero : β) (acc : List (Nat × β)) : Nat → β :=
  let a := laneArray zero acc
  fun k => a.getD k zero

/-- `laneTable zero acc` with its table built once. `laneTable` compiles at its full arity (three
arguments), so a partial application of it rebuilds the table on every lookup; a function
returned in a pair is applied to the table built before it. -/
def laneTableP (zero : β) (acc : List (Nat × β)) : (Nat → β) × Unit :=
  let a := laneArray zero acc
  (fun k => a.getD k zero, ())

theorem foldl_max_ge (acc : List (Nat × β)) (m : Nat) :
    m ≤ acc.foldl (fun m lr => max m (lr.1 + 1)) m := by
  induction acc generalizing m with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_mem (acc : List (Nat × β)) (m : Nat) :
    ∀ lr ∈ acc, lr.1 < acc.foldl (fun m lr => max m (lr.1 + 1)) m := by
  induction acc generalizing m with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro lr h
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
        (foldl_max_ge xs _)
    · exact ih _ lr h

/-- Storing the pairs into a table whose size covers them, one after the other, agrees with the
closure chain started from the table's own lookup. -/
theorem foldl_set_getD (zero : β) :
    ∀ (acc : List (Nat × β)) (a : Array β), (∀ lr ∈ acc, lr.1 < a.size) →
      ∀ k, (acc.foldl (fun a lr => a.set! lr.1 lr.2) a).getD k zero =
        acc.foldl (fun f lr => fun k => if k = lr.1 then lr.2 else f k) (fun k => a.getD k zero) k
  | [], _, _, _ => rfl
  | x :: xs, a, h, k => by
    simp only [List.foldl_cons]
    have hx : x.1 < a.size := h x (List.mem_cons_self ..)
    have hs : ∀ lr ∈ xs, lr.1 < (a.set! x.1 x.2).size := by
      intro lr hm
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      exact h lr (List.mem_cons_of_mem _ hm)
    rw [foldl_set_getD zero xs _ hs k]
    have e : (fun k => (a.set! x.1 x.2).getD k zero) =
        fun k => if k = x.1 then x.2 else a.getD k zero := by
      funext j
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      by_cases hj : x.1 = j
      · subst hj; simp [hx]
      · simp [hj, Ne.symm hj]
    rw [e]

theorem laneTable_eq (zero : β) (acc : List (Nat × β)) :
    laneTable zero acc = laneChain zero acc := by
  funext k
  unfold laneTable laneChain laneArray
  rw [foldl_set_getD zero acc _ (by
    intro lr h
    simp only [Array.size_replicate]
    exact foldl_max_mem acc 0 lr h)]
  have e : (fun k => (Array.replicate (acc.foldl (fun m lr => max m (lr.1 + 1)) 0) zero).getD
      k zero) = fun _ => zero := by
    funext j
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> simp
  rw [e]

/-! ## Reader loops -/

/-- The writes of collected reads (most recent first), in list order. -/
def writesOf {W : Type} (acc : List (Nat × (β × List W))) : List W :=
  acc.foldl (fun ws lr => lr.2.2 ++ ws) []

/-- The result of a reader loop with writes from its collected reads: an array-backed lane
function (`laneTable`, its table built once) and the writes in order. -/
def readFinish {W : Type} (zero : β) (acc : List (Nat × (β × List W))) :
    (Nat → β) × List W :=
  let a := laneArray zero (acc.map fun lr => (lr.1, lr.2.1))
  (fun k => a.getD k zero, writesOf acc)

/-- How the reference reader loops combine a lane: its value in front of the lane function, its
writes in front of the writes. -/
def readComb {W : Type} (l : Nat) (r : β × List W) (rs : (Nat → β) × List W) :
    (Nat → β) × List W :=
  (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)

theorem foldl_readComb {W : Type} (acc : List (Nat × (β × List W))) (f0 : Nat → β)
    (w0 : List W) :
    acc.foldl (fun d lr => readComb lr.1 lr.2 d) (f0, w0) =
      ((acc.map fun lr => (lr.1, lr.2.1)).foldl
          (fun f lr => fun k => if k = lr.1 then lr.2 else f k) f0,
        acc.foldl (fun ws lr => lr.2.2 ++ ws) w0) := by
  induction acc generalizing f0 w0 with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem readFinish_eq {W : Type} (zero : β) (acc : List (Nat × (β × List W))) :
    readFinish zero acc = combineAcc readComb (fun _ => zero, []) acc := by
  show (laneTable zero (acc.map fun lr => (lr.1, lr.2.1)), writesOf acc) = _
  unfold combineAcc writesOf
  rw [foldl_readComb, laneTable_eq]
  rfl

/-- The finish of a reader loop without writes: the array-backed lane function. -/
theorem laneTable_eq_combine (zero : β) (acc : List (Nat × β)) :
    laneTable zero acc =
      combineAcc (fun l v r => fun k => if k = l then v else r k) (fun _ => zero) acc := by
  rw [laneTable_eq]
  rfl

/-- A reader loop without writes whose lanes combine into a lane function, with the function
built once from the collected reads (`laneTableP`). -/
def listLoopTable (step : Nat → Rd β) (zero : β) (ls : List Nat) : Rd (Nat → β) :=
  (collect step ls []).bind fun acc => .pure (laneTableP zero acc).1

theorem listLoop_eq_table (step : Nat → Rd β) (zero : β) (ls : List Nat) :
    listLoop step (fun l v r => fun k => if k = l then v else r k) (fun _ => zero) ls =
      listLoopTable step zero ls := by
  rw [listLoop_eq_with _ _ _ (fun acc => laneTable zero acc) (laneTable_eq_combine zero)]
  rfl

end RjIsa.Perf
