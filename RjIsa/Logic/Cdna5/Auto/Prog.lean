-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Step

/-!
# Automated region proofs on gfx1250: straight-line runs

A region proof needs, for each instruction, its decoded form and the closed form `W` of its
writes on a `Ready` wave (`InstOk`: the plain issue at word `k` is `issuePost s (W s) n`, and
`W s` is plain). A straight-line program is a list of such issues covering the code (`ProgOk`);
from every `Ready` state at the region's entry it runs to the exit state `runW P s`, the nested
`issuePost` term (`run_prog`). `equiv_of_progs` turns two programs whose exit states agree on the
live-out cells into the V5 equivalence over `Logic.Cdna5.aluMachine`.
-/

namespace RjIsa.Logic.Cdna5.Auto

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Examples.V5 (fetch_at)
open RjIsa.Operand (Write)

/-- The issue at word `k` of the code at `b`: from every `Ready` state there the step is the plain
issue of the `n`-word instruction with the plain writes `W s`. -/
def InstOk (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat)
    (W : WaveState cfg → List Write) : Prop :=
  k < code.size ∧ ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
    PlainW (W s) ∧ (aluMachine cfg).step b code s = .next (issuePost s (W s) n)

/-- An instruction whose decoded form passes `PlainAlu` and whose body has the plain writes `W s`
on every `Ready` state. -/
theorem instOk_of_body {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {W : WaveState cfg → List Write}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (hb : ∀ s : WaveState cfg, Ready s → bodyRun d s = .ok { writes := W s })
    (hw : ∀ s : WaveState cfg, PlainW (W s)) : InstOk b code k n W := by
  refine ⟨hk, fun s hr hpc => ⟨hw s, ?_⟩⟩
  have hok : BodyOk d s := BodyOk.of_run (hb s hr) rfl rfl (hw s)
  rw [step_alu hp hr (by rw [hpc]; exact fetch_at b code k hk hs) hd hsz hok,
    writesOf_of_run (hb s hr)]

/-- The program: each instruction's size and writes, in order. -/
abbrev Prog := List (Nat × (WaveState cfg → List Write))

/-- The exit state of a program from `s`. -/
def runW : Prog → WaveState cfg → WaveState cfg
  | [], s => s
  | (n, W) :: P, s => runW P (issuePost s (W s) n)

@[simp] theorem runW_nil (s : WaveState cfg) : runW [] s = s := rfl
@[simp] theorem runW_cons (n : Nat) (W : WaveState cfg → List Write) (P : Prog)
    (s : WaveState cfg) : runW ((n, W) :: P) s = runW P (issuePost s (W s) n) := rfl

/-- The program covers the code from word `k`. -/
def ProgOk (b : BitVec 64) (code : Array (BitVec 32)) : Nat → Prog → Prop
  | k, [] => k = code.size
  | k, (n, W) :: P => InstOk b code k n W ∧ ProgOk b code (k + n) P

/-- **The straight-line run.** From a `Ready` state at word `k` the region runs to its end at the
program's exit state. -/
theorem run_prog {b : BitVec 64} {code : Array (BitVec 32)} (hs : code.size < 2 ^ 32) :
    ∀ (P : Prog) (k : Nat) (s : WaveState cfg), ProgOk b code k P → Ready s →
      s.pc = b + BitVec.ofNat 64 (4 * k) →
      Reach ((region b code).sys (aluMachine cfg)) ((region b code).exitTest (aluMachine cfg)) s
        (.exit (runW P s))
  | [], k, s, hP, _, hpc => by
    have hk : k = code.size := hP
    subst hk
    exact reach_end hpc hs
  | (n, W) :: P, k, s, ⟨⟨hk, hI⟩, hP⟩, hr, hpc => by
    obtain ⟨hw, hst⟩ := hI s hr hpc
    exact reach_next k hpc hk hs hst
      (run_prog hs P (k + n) _ hP (ready_post' n hr hw) (post_pc b (W s) n hpc))

theorem readCell_init (b : BitVec 64) (code : Array (BitVec 32)) (s : WaveState cfg) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    ((region b code).init (aluMachine cfg) s).readCell x = s.readCell x := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem execOf_init (b : BitVec 64) (code : Array (BitVec 32)) (s : WaveState cfg) :
    execOf ((region b code).init (aluMachine cfg) s) = execOf s := by
  rw [execOf_eq, execOf_eq, readCell_init b code s (x := .execHi) (by simp) (by simp),
    readCell_init b code s (x := .execLo) (by simp) (by simp)]

/-- **The V5 equivalence of two straight-line programs.** When the exit states of the two
programs from every `Ready` entry state agree on the cells `cs`, the regions are equivalent. -/
theorem equiv_of_progs {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {P₁ P₂ : Prog}
    {cs : List Cell} (hs₁ : c₁.size < 2 ^ 32) (hs₂ : c₂.size < 2 ^ 32)
    (hp₁ : ProgOk b₁ c₁ 0 P₁) (hp₂ : ProgOk b₂ c₂ 0 P₂)
    (he : ∀ s : WaveState cfg, Ready s → ∀ x ∈ cs,
      (runW P₁ ((region b₁ c₁).init (aluMachine cfg) s)).readCell x =
        (runW P₂ ((region b₂ c₂).init (aluMachine cfg) s)).readCell x) :
    Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂) :=
  equiv_of_runs b₁ b₂ c₁ c₂ cs fun s hr =>
    ⟨_, _, run_prog hs₁ P₁ 0 _ hp₁ (ready_init hr) (init_pc b₁ c₁ s),
      run_prog hs₂ P₂ 0 _ hp₂ (ready_init hr) (init_pc b₂ c₂ s), he s hr⟩

end RjIsa.Logic.Cdna5.Auto
