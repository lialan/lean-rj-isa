-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Equiv
import RjIsa.Verify.Operand

/-!
# The wave machine of a region

The machine interface over `WaveState c` (plan §2.9 V3: fuel, encoded text, entry PC and a wave).
A region's code is the encoded words of a kernel's PC range, placed at the range's first PC.

* `fetch base code pc`: the code words from `pc` to the end of the range; `none` when `pc` is not
  a word of the range. The issue step decodes this window, so an instruction that runs past the
  range's end is a decode failure (a model gap), never a decode of bytes outside the region.
* `machine c issue`: the step function fetches at the PC and issues; a PC outside the range is a
  model gap. `issue` is a parameter: `RjIsa.Logic.WavePilot` instantiates it with the issue step
  of plan §2.4.
* `Region.ofRange base code pre`: the region of the PC range `[base, base + 4 * code.size)`,
  entered at `base` and left at the end of the range or at any of the extra exits.
* Footprints are `RjIsa.Operand.Loc` sets read with `readLoc`; the PC is a location (`pcLo`,
  `pcHi`), so a footprint of code that advances the PC includes them. `agree_applyWrites` is the
  operand layer's frame lemma (`readLoc_applyWrites`) in the logic's terms.
* Relocation: fetching is position-independent (`fetch_shift`), so the machine steps a region's
  code position-independently whenever `issue` commutes with moving the PC (`posIndep_of_issue`).
-/

namespace RjIsa.Logic.Wave

open RjIsa.Operand

variable {c : WaveConfig}

/-- The words of `code` (placed at `base`) from `pc` to the end of the code; `none` when `pc` is
not the address of one of its words. -/
def fetch (base : BitVec 64) (code : Array (BitVec 32)) (pc : BitVec 64) :
    Option (Array (BitVec 32)) :=
  let off := (pc - base).toNat
  if off % 4 = 0 ∧ off / 4 < code.size then some (code.extract (off / 4) code.size) else none

/-- The wave machine over an issue step (`window → state → step`). -/
def machine (c : WaveConfig) (issue : Array (BitVec 32) → WaveState c → Step (WaveState c)) :
    Machine (Array (BitVec 32)) (WaveState c) (BitVec 64) where
  pc s := s.pc
  setPc s p := { s with pc := p }
  step base code s :=
    match fetch base code s.pc with
    | some w => issue w s
    | none => .gap s
  pc_setPc _ _ := rfl
  setPc_setPc _ _ _ := rfl

/-- The region of the PC range `[base, base + 4 * code.size)`: entered at `base`, left at the
end of the range or at one of `extra` (branch targets outside the range). -/
def Region.ofRange (base : BitVec 64) (code : Array (BitVec 32)) (pre : WaveState c → Prop)
    (extra : List (BitVec 64) := []) : Region (Array (BitVec 32)) (WaveState c) (BitVec 64) :=
  { code, base, entry := base, exits := (base + BitVec.ofNat 64 (4 * code.size)) :: extra, pre }

/-- The step at a fetched window. -/
theorem machine_step {issue : Array (BitVec 32) → WaveState c → Step (WaveState c)}
    {base : BitVec 64} {code : Array (BitVec 32)} {s : WaveState c} {w : Array (BitVec 32)}
    (h : fetch base code s.pc = some w) : (machine c issue).step base code s = issue w s := by
  simp [machine, h]

/-- The step outside the code: a model gap. -/
theorem machine_step_none {issue : Array (BitVec 32) → WaveState c → Step (WaveState c)}
    {base : BitVec 64} {code : Array (BitVec 32)} {s : WaveState c}
    (h : fetch base code s.pc = none) : (machine c issue).step base code s = .gap s := by
  simp [machine, h]

/-- Fetching is position-independent. -/
theorem fetch_shift (base δ pc : BitVec 64) (code : Array (BitVec 32)) :
    fetch (base + δ) code (pc + δ) = fetch base code pc := by
  have : pc + δ - (base + δ) = pc - base := by bv_omega
  simp only [fetch, this]

/-- The wave machine steps any code position-independently when the issue step commutes with
moving the PC (true of a form whose body does not read the PC; `s_getpc` is the exception). -/
theorem posIndep_of_issue {issue : Array (BitVec 32) → WaveState c → Step (WaveState c)}
    (base : BitVec 64) (code : Array (BitVec 32)) (δ : BitVec 64)
    (h : ∀ w s, issue w { s with pc := s.pc + δ } =
      (issue w s).map fun t => { t with pc := t.pc + δ }) :
    (machine c issue).PosIndep base code δ := by
  intro s
  show (match fetch (base + δ) code (s.pc + δ) with
    | some w => issue w { s with pc := s.pc + δ }
    | none => .gap { s with pc := s.pc + δ }) = _
  rw [fetch_shift]
  simp only [machine]
  cases fetch base code s.pc with
  | some w => exact h w s
  | none => rfl

/-- The operand layer's frame lemma in the logic's terms: applying writes changes no location
outside their write set. -/
theorem agree_applyWrites (s : WaveState c) (ws : List Write) :
    Agree (readLoc (c := c)) (· ∈ writeSet ws) s (applyWrites s ws) :=
  fun _ hl => (readLoc_applyWrites hl).symm

/-- Setting the PC changes no location but `pcLo` and `pcHi`. -/
theorem agree_setPc (s : WaveState c) (p : BitVec 64) :
    Agree (readLoc (c := c)) (fun l => l = .cell .pcLo ∨ l = .cell .pcHi) s { s with pc := p } := by
  intro l hl
  cases l with
  | cell x =>
    cases x <;> first | rfl | exact absurd (Or.inl rfl) hl | exact absurd (Or.inr rfl) hl
  | _ => rfl

end RjIsa.Logic.Wave
