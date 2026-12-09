import RjIsa.Logic.Examples.V5.Insts

/-!
# V5 case studies: cells across one issue

Frame facts for the post-issue states the V5 region proofs walk through: a write list that does
not name a cell leaves it alone (`nw_*`), the active-lane mask survives data writes (`act_post`),
and SCC, an SGPR or VCC read back what the issue wrote.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5

theorem nw_scc {x : Cell} (c : Bool) (hx : x ≠ .status) : Loc.cell x ∉ writeSet (writeSccW c) := by
  simp [writeSccW, writeSet, Write.locs, hx]

theorem nw_word {x y : Cell} (v : BitVec 32) (hx : x ≠ y) : Loc.cell x ∉ writeSet [.word y v] := by
  simp [writeSet, Write.word, Write.locs, hx]

theorem nw_vcc {x : Cell} (v : BitVec 64) (h1 : x ≠ .vccLo) (h2 : x ≠ .vccHi) :
    Loc.cell x ∉ writeSet (setVccRawW cfg v) := by
  have e1 : cfg.vccCell false = .vccLo := rfl
  have e2 : cfg.vccCell true = .vccHi := rfl
  simp [setVccRawW, writeSet, Write.word, Write.locs, e1, e2, h1, h2]

theorem nw_append {x : Cell} {ws ws' : List Write} (h : Loc.cell x ∉ writeSet ws)
    (h' : Loc.cell x ∉ writeSet ws') : Loc.cell x ∉ writeSet (ws ++ ws') := by
  simp only [writeSet, List.flatMap_append, List.mem_append, not_or] at h h' ⊢
  exact ⟨h, h'⟩

theorem nw_vWrites {x : Cell} {r : Nat} (m : BitVec 64) (F : Nat → BitVec 32) (ls : List Nat)
    (hx : ∀ l, x ≠ .vgpr r l) : Loc.cell x ∉ writeSet (vWrites r m F ls) := fun h => by
  obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
  exact hx l (Loc.cell.inj he)

theorem dataW_sgpr (k : Nat) (v : BitVec 32) : DataW [.word (.sgpr k) v] :=
  dataW_word _ v (by simp)

theorem act_post {s : WaveState cfg} {ws : List Write} (n : Nat) (h : DataW ws) :
    act (issuePost s (.clearError :: ws) n) = act s :=
  post_active n h

theorem scc_post (s : WaveState cfg) (c : Bool) (n : Nat) :
    (issuePost s (.clearError :: writeSccW c) n).readScc = c :=
  post_scc [] c n

theorem scc_keep {s : WaveState cfg} {ws : List Write} (n : Nat)
    (h : Loc.cell .status ∉ writeSet ws) : (issuePost s (.clearError :: ws) n).readScc = s.readScc := by
  show ((issuePost s (.clearError :: ws) n).readCell .status).getLsbD 0 =
    (s.readCell .status).getLsbD 0
  rw [post_cell h (by decide) (by decide)]

theorem sgpr_post (s : WaveState cfg) (k : Nat) (hb : (Cell.sgpr k).InBounds cfg) (v : BitVec 32)
    (n : Nat) : (issuePost s (.clearError :: [.word (.sgpr k) v]) n).readCell (.sgpr k) = v :=
  post_word _ v [] n hb (by simp [writeSet]) (by simp) (by simp)

theorem sgpr_post_scc (s : WaveState cfg) (k : Nat) (hb : (Cell.sgpr k).InBounds cfg)
    (v : BitVec 32) (c : Bool) (n : Nat) :
    (issuePost s (.clearError :: ([.word (.sgpr k) v] ++ writeSccW c)) n).readCell (.sgpr k) =
      v :=
  post_word _ v (writeSccW c) n hb (nw_scc c (by simp)) (by simp) (by simp)

theorem vcc_post (s : WaveState cfg) (v : BitVec 64) (n : Nat) :
    (issuePost s (.clearError :: setVccRawW cfg v) n).vccMask = v :=
  post_vccMask v n

theorem lane_post {s : WaveState cfg} {ws : List Write} (n : Nat) {r l : Nat}
    (h : Loc.cell (.vgpr r l) ∉ writeSet ws) :
    (issuePost s (.clearError :: ws) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) :=
  post_cell h (by simp) (by simp)

theorem sgpr_keep {s : WaveState cfg} {ws : List Write} (n : Nat) {k : Nat}
    (h : Loc.cell (.sgpr k) ∉ writeSet ws) :
    (issuePost s (.clearError :: ws) n).readCell (.sgpr k) = s.readCell (.sgpr k) :=
  post_cell h (by simp) (by simp)

theorem neg_one_64 : (-1 : BitVec 64) = BitVec.allOnes 64 := by decide
theorem neg_one_32 : (-1 : BitVec 32) = BitVec.allOnes 32 := by decide

theorem neg_one_getLsbD {l : Nat} (hl : l < 64) : (-1 : BitVec 64).getLsbD l = true := by
  rw [neg_one_64, BitVec.getLsbD_allOnes]
  exact decide_eq_true hl

theorem neg_one_or (x : BitVec 32) : (-1 : BitVec 32) ||| x = -1 := by
  rw [neg_one_32, BitVec.allOnes_or]

theorem zero_or32 (x : BitVec 32) : (0 : BitVec 32) ||| x = x := BitVec.zero_or
theorem zero_and32 (x : BitVec 32) : (0 : BitVec 32) &&& x = 0 := BitVec.zero_and
theorem zero_getLsbD (l : Nat) : (0 : BitVec 64).getLsbD l = false := BitVec.getLsbD_zero

end RjIsa.Logic.Examples.V5
