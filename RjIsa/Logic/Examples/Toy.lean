-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Equiv

/-!
# A toy instance of the machine interface

A register machine with three registers, a conditional branch and the non-normal step results
(`halt`, `trap`), used to show that the rules of `RjIsa.Logic.Hoare` and `RjIsa.Logic.Equiv` prove
loop properties for every trip count (`RjIsa.Logic.Examples.ToyLoops`).

Branch targets are offsets from the code's base, so code is position-independent
(`posIndep`), and region relocation applies (`runRegion_reloc`).

The symbolic-execution simp set is `step`, `exec`, `exitTest`, `TState.get`, `TState.set` and the
run equations (`run`, `runPlus`, `Step.then`); with the PC of every state a literal offset from
the base, `simp` executes a fixed number of steps.
-/

namespace RjIsa.Logic.Toy

/-- The registers. -/
inductive Reg where
  | r0 | r1 | r2
  deriving DecidableEq, Repr

/-- A state: the PC and three registers. -/
structure TState where
  pc : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  deriving DecidableEq, Repr

namespace TState

def get (s : TState) : Reg → Nat
  | .r0 => s.r0
  | .r1 => s.r1
  | .r2 => s.r2

def set (s : TState) : Reg → Nat → TState
  | .r0, v => { s with r0 := v }
  | .r1, v => { s with r1 := v }
  | .r2, v => { s with r2 := v }

end TState

/-- Instructions; branch targets are offsets from the base. -/
inductive Instr where
  /-- `d := k` -/
  | movi (d : Reg) (k : Nat)
  /-- `d := a + b` -/
  | add (d a b : Reg)
  /-- `d := d - k` (truncating) -/
  | subi (d : Reg) (k : Nat)
  /-- branch to `base + t` when `a = 0` -/
  | jz (a : Reg) (t : Nat)
  /-- jump to `base + t` -/
  | jmp (t : Nat)
  /-- end the program -/
  | halt
  /-- fault -/
  | trap
  deriving DecidableEq, Repr

/-- One instruction at base `base`. -/
def exec (base : Nat) (s : TState) : Instr → Step TState
  | .movi d k => .next { s.set d k with pc := s.pc + 1 }
  | .add d a b => .next { s.set d (s.get a + s.get b) with pc := s.pc + 1 }
  | .subi d k => .next { s.set d (s.get d - k) with pc := s.pc + 1 }
  | .jz a t => .next { s with pc := if s.get a = 0 then base + t else s.pc + 1 }
  | .jmp t => .next { s with pc := base + t }
  | .halt => .halt s
  | .trap => .fault s

/-- One step of `code` placed at `base`; a PC outside the code is a model gap. -/
def step (base : Nat) (code : List Instr) (s : TState) : Step TState :=
  if base ≤ s.pc then
    match code[s.pc - base]? with
    | some i => exec base s i
    | none => .gap s
  else .gap s

/-- The toy machine. -/
def machine : Machine (List Instr) TState Nat where
  pc := TState.pc
  setPc s p := { s with pc := p }
  step := step
  pc_setPc _ _ := rfl
  setPc_setPc _ _ _ := rfl

/-- Exit at one of the PCs. -/
def exitTest (exits : List Nat) (s : TState) : Bool := decide (s.pc ∈ exits)

@[simp] theorem region_sys (r : Region (List Instr) TState Nat) :
    r.sys machine = step r.base r.code := rfl

@[simp] theorem region_exitTest (r : Region (List Instr) TState Nat) :
    r.exitTest machine = exitTest r.exits := rfl

@[simp] theorem region_init (r : Region (List Instr) TState Nat) (s : TState) :
    r.init machine s = { s with pc := r.entry } := rfl

/-- An instruction executes the same at a shifted base and PC. -/
theorem exec_shift (base δ : Nat) (s : TState) (i : Instr) :
    exec (base + δ) { s with pc := s.pc + δ } i =
      (exec base s i).map (fun t => { t with pc := t.pc + δ }) := by
  cases i with
  | movi d k => cases d <;> simp [exec, TState.set, Step.map] <;> omega
  | add d a b =>
    cases d <;> cases a <;> cases b <;> simp [exec, TState.set, TState.get, Step.map] <;> omega
  | subi d k => cases d <;> simp [exec, TState.set, TState.get, Step.map] <;> omega
  | jz a t =>
    by_cases hz : s.get a = 0
    · have : ({ s with pc := s.pc + δ } : TState).get a = 0 := by cases a <;> exact hz
      simp [exec, Step.map, hz, this]; omega
    · have : ({ s with pc := s.pc + δ } : TState).get a ≠ 0 := by cases a <;> exact hz
      simp [exec, Step.map, hz, this]; omega
  | jmp t => simp [exec, Step.map]; omega
  | halt => rfl
  | trap => rfl

/-- Toy code is position-independent. -/
theorem posIndep (base : Nat) (code : List Instr) (δ : Nat) :
    machine.PosIndep base code δ := by
  intro s
  show step (base + δ) code { s with pc := s.pc + δ } = (step base code s).map _
  unfold step
  by_cases h : base ≤ s.pc
  · have h' : base + δ ≤ s.pc + δ := Nat.add_le_add_right h δ
    have hsub : s.pc + δ - (base + δ) = s.pc - base := Nat.add_sub_add_right s.pc δ base
    simp only [h, h', hsub, ↓reduceIte]
    split
    · exact exec_shift base δ s _
    · rfl
  · have h' : ¬base + δ ≤ s.pc + δ := fun h'' => h (Nat.le_of_add_le_add_right h'')
    simp [h, h', Step.map, machine, Machine.shift]

/-- A write footprint for a whole code: every instruction that continues keeps the registers
outside `W`. -/
theorem modifies_of_code {base : Nat} {code : List Instr} {ex : TState → Bool} {W : Reg → Prop}
    (h : ∀ i ∈ code, ∀ s t, exec base s i = .next t → Agree TState.get W s t) :
    Modifies (step base code) ex (fun _ => True) TState.get W := by
  intro s t _ _ hst
  refine ⟨trivial, ?_⟩
  unfold step at hst
  split at hst
  · split at hst
    · rename_i i hi
      exact h i (List.mem_of_getElem? hi) s t hst
    · cases hst
  · cases hst

end RjIsa.Logic.Toy
