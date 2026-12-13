-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Cnd

/-!
# Automated region proofs on gfx1250: SALU

The generated cdna5 SALU bodies are one interpreter (`RjIsa.Glue.Cdna5.Scalar.run`) over a
`Spec`: the SCC guard of `S_CMOV*`, the `flags` local, the locals (`In`), the entry, the writes
(`Out`). The families here take the 32-bit integer specs without SCC guard, `flags` statements or
EXEC argument whose locals and writes are one of the shapes `SShape` (`shapeOf`):

| shape  | locals                              | writes   | examples                     |
|--------|-------------------------------------|----------|------------------------------|
| `s1`   | `a`, `d`                            | `d`      | `S_MOV_B32`, `S_BREV_B32`    |
| `s1c`  | `a`, `d`, `scc`                     | `d`, SCC | `S_NOT_B32`, `S_ABS_I32`     |
| `s2`   | `a`, `b`, `d`                       | `d`      | `S_MUL_I32`, `S_BFM_B32`     |
| `s2c`  | `a`, `b`, `d`, `scc`                | `d`, SCC | `S_ADD_CO_I32`, `S_AND_B32`  |
| `scmp` | `a`, `b`, `scc`                     | SCC      | `S_CMP_EQ_U32`               |
| `sci`  | SCC, `a`, `b`, `d`, `scc`           | `d`, SCC | `S_ADD_CO_CI_U32`            |
| `csel` | SCC, `SCC ? a : 0`, `!SCC ? b : 0`, `d` | `d`  | `S_CSELECT_B32`              |

On such a spec, sources read without reports (`SSrc`: an SGPR `s0`-`s101` or a constant) and a
destination SGPR `s0`-`s101` (`sdstOf?`), the body writes `wSalu`: the destination word, then SCC.
`MirrorS sh m K` states that the entry returns `K a b scc` on the shape's call frame (`.1` the
`d` output, `.2` the `scc` output); `RjIsa.Logic.Cdna5.Auto.SaluLanes` proves it for each entry
(`tools/isadiff/auto5_salu.py`). The TTMP rule of `lockedBody` (`preserveSccP`) does not apply to
a destination outside the TTMP selectors (`noTtmp`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Rd Write failed sccP readLoc getCell_run writeSccW)
open RjIsa.Exec.Cdna5.Salu (In Out opAt)

/-! ## Operands -/

/-- The SGPR (`s0`-`s101`) a plain scalar destination writes, or none. -/
def sdstOf? (o : Opnd) : Option Nat :=
  if o.writable && !o.isVgpr && decide (o.ev ≤ 101) then some o.ev else none

theorem writeScalar32P_sdst {o : Opnd} {k : Nat} (h : sdstOf? o = some k) (v : BitVec 32)
    (g : RjIsa.Operand.Loc → BitVec 64) :
    (writeScalar32P cfg o v).run g = [.word (.sgpr k) v] := by
  unfold sdstOf? at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨hw, hv⟩, hk⟩ := hc
    have hf : (cfg).family.isCdna4OrLower = false := rfl
    have h1 : o.ev ≤ RjIsa.Operand.Sel.sgprLast := by
      simp only [RjIsa.Operand.Sel.sgprLast]; omega
    have h2 : RjIsa.Operand.scalarGprOutOfRange cfg o.ev 1 = false := by
      simp [RjIsa.Operand.scalarGprOutOfRange, RjIsa.Operand.exceedsRoundedSgprAllocation, hf]
    have ho : RjIsa.Operand.ownsSgpr cfg o.ev 1 = true := by
      have hb : 102 ≤ (cfg).sgprBlock := by cfg_decide
      have hn : (cfg).numSgprs ≠ 0 := by cfg_decide
      simp [RjIsa.Operand.ownsSgpr, RegAllocation.contains, hn]
      omega
    simp [writeScalar32P, hv, writeScalarExecP, hw, RjIsa.Operand.resolveDstWriteP,
      IsaFamily.usesLegacyFlatScratchSgprs, hf, h1, h2, RjIsa.Operand.writeSgprW, ho]
  · cases h

/-- The scalar read of `o` is the source `k` (lane 0 of `srcV`), without reports. -/
def SSrc (o : Opnd) (k : SrcK) : Prop :=
  ∀ s : WaveState cfg, (readScalar32P cfg o).run (readLoc s) = (srcV s k 0, [])

theorem sSrc_sgpr {o : Opnd} {k : Nat} (h : ssrcOf? o = some k) : SSrc o (.sgpr k) :=
  scalarIs_sgpr h

theorem sSrc_const {o : Opnd} {v : BitVec 32}
    (h : ∀ g : RjIsa.Operand.Loc → BitVec 64, (readScalar32P cfg o).run g = (v, [])) :
    SSrc o (.const v) :=
  fun _ => h _

/-- A plain scalar-only source operand that selects EXEC_LO (126). -/
def execLoSrc (o : Opnd) : Bool :=
  !o.type.isVgprType && o.readsValue && o.lit64 == none && !o.type.isImmediate &&
    o.ev == RjIsa.Operand.Sel.execLo

theorem sSrc_execLo {o : Opnd} (h : execLoSrc o = true) : SSrc o .execLo := by
  intro s
  simp only [execLoSrc, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hf : (cfg).family.usesLegacyFlatScratchSgprs = false := rfl
  have hn : RjIsa.Operand.scalarSelectorIsNull (cfg).family 126 = false := rfl
  simp [readScalar32P, Opnd.isVgpr, h1, readScalarExecP, h2, h3, h4,
    RjIsa.Operand.resolveSrcScalarP, h5, hf, hn, RjIsa.Operand.Sel.execLo,
    RjIsa.Operand.Sel.sgprLast, RjIsa.Operand.Sel.vccLo, RjIsa.Operand.Sel.vccHi,
    RjIsa.Operand.Sel.ttmpFirst, RjIsa.Operand.Sel.ttmpLast, RjIsa.Operand.Cdna5.m0Ev,
    RjIsa.Operand.Sel.modernM0, RjIsa.Operand.noW, RjIsa.Operand.execRawP]

/-- The first destination is not a TTMP selector, so `lockedBody` does not restore SCC. -/
def noTtmp : List Opnd → Bool
  | [] => true
  | d :: _ => decide (d.ev < RjIsa.Operand.Sel.ttmpFirst) ||
      decide (RjIsa.Operand.Sel.ttmpLast < d.ev) || d.fieldless || d.type.isVgprOnly ||
      d.type.isImmediate

theorem preserveSccP_noTtmp {dsts : List Opnd} (h : noTtmp dsts = true) (b : Bool)
    (g : RjIsa.Operand.Loc → BitVec 64) :
    (RjIsa.Operand.Cdna5.preserveSccP b dsts).run g = false := by
  cases dsts with
  | nil => rfl
  | cons d ds =>
    simp only [noTtmp, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((h | h) | h) | h) | h
    · have h' : ¬ RjIsa.Operand.Sel.ttmpFirst ≤ d.ev := by omega
      cases b <;> simp [RjIsa.Operand.Cdna5.preserveSccP, Rd.run_bind, h']
    · have h' : ¬ d.ev ≤ RjIsa.Operand.Sel.ttmpLast := by omega
      cases b <;> simp [RjIsa.Operand.Cdna5.preserveSccP, Rd.run_bind, h']
    all_goals cases b <;> simp [RjIsa.Operand.Cdna5.preserveSccP, Rd.run_bind, h]

theorem lockedBody_run_noTtmp {f : Cdna5.Form} {i : Cdna5.Inst} (hn : noTtmp i.dsts = true)
    (body : Body) {g : RjIsa.Operand.Loc → BitVec 64} {r : Result}
    (h : (ExceptT.run body).run g = .ok r) :
    (ExceptT.run (Step.Cdna5.lockedBody f i body)).run g = .ok r := by
  simp only [Step.Cdna5.lockedBody, run_bindX, run_liftRd, preserveSccP_noTtmp hn,
    Bool.false_eq_true, ↓reduceIte, run_pureX, List.append_nil, h, Rd.run_pure']

/-- The body of a `body` kernel whose first destination is not a TTMP selector (SALU or not). -/
theorem bodyRun_of_noTtmp {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body} (hf : Table.forms5 d.cls = some f)
    (hk : f.kernel = .body bd) (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    {s : WaveState cfg} {r : Result}
    (h : (ExceptT.run (bd cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) = .ok r) :
    bodyRun d s = .ok r := by
  unfold bodyRun
  rw [hf]
  simp only [hk]
  exact lockedBody_run_noTtmp hn _ h

/-! ## Shapes -/

/-- The 32-bit SALU shapes the families take (module docstring). -/
inductive SShape where
  | s1 | s1c | s2 | s2c | scmp | sci | csel
  deriving DecidableEq, Repr

/-- The locals of a shape. -/
def SShape.ins : SShape → List In
  | .s1 => [.read32 0 32, .zero]
  | .s1c => [.read32 0 32, .zero, .zero]
  | .s2 => [.read32 0 32, .read32 1 32, .zero]
  | .s2c => [.read32 0 32, .read32 1 32, .zero, .zero]
  | .scmp => [.read32 0 32, .read32 1 32, .zero]
  | .sci => [.scc, .read32 0 32, .read32 1 32, .zero, .zero]
  | .csel => [.scc, .sel32 0 true, .sel32 1 false, .zero]

/-- The entry parameters of a shape (name, local, width). -/
def SShape.args : SShape → List (String × Nat × Nat)
  | .s1 => [("d", 1, 32), ("a", 0, 32)]
  | .s1c => [("d", 1, 32), ("a", 0, 32), ("scc", 2, 32)]
  | .s2 => [("d", 2, 32), ("a", 0, 32), ("b", 1, 32)]
  | .s2c => [("d", 2, 32), ("a", 0, 32), ("b", 1, 32), ("scc", 3, 32)]
  | .scmp => [("scc", 2, 32), ("a", 0, 32), ("b", 1, 32)]
  | .sci => [("d", 3, 32), ("a", 1, 32), ("b", 2, 32), ("input_scc", 0, 32), ("scc", 4, 32)]
  | .csel => [("d", 3, 32), ("a", 1, 32), ("b", 2, 32), ("input_scc", 0, 32)]

/-- Whether the shape writes a destination SGPR, and SCC. -/
def SShape.hasD : SShape → Bool
  | .scmp => false
  | _ => true

def SShape.hasScc : SShape → Bool
  | .s1c | .s2c | .scmp | .sci => true
  | _ => false

/-- The writes of a shape (with SCC when it writes it). -/
def SShape.outsOf (sh : SShape) : List Out :=
  (match sh with
    | .s1 | .s1c => [.scalar32 1 "d"]
    | .s2 | .s2c | .sci | .csel => [.scalar32 2 "d"]
    | .scmp => []) ++
  (if sh.hasScc then [.scc "scc"] else [])

/-- The shape of a spec, if it is one the families take. -/
def shapeOf (sp : Exec.Cdna5.Salu.Spec) : Option SShape :=
  if sp.sccGuard || !sp.flags.isEmpty || sp.execArg.isSome then none
  else [SShape.s1, .s1c, .s2, .s2c, .scmp, .sci, .csel].find? fun sh =>
    sp.ins == sh.ins && sp.args == sh.args && sp.outs == sh.outsOf

theorem shapeOf_spec {sp : Exec.Cdna5.Salu.Spec} {sh : SShape} (h : shapeOf sp = some sh) :
    sp.sccGuard = false ∧ sp.flags = [] ∧ sp.execArg = none ∧ sp.ins = sh.ins ∧
      sp.args = sh.args ∧ sp.outs = sh.outsOf := by
  unfold shapeOf at h
  split at h
  · cases h
  rename_i hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
    List.isEmpty_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨hg, hf⟩, hx⟩ := hc
  have hm := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨hi, ha⟩, ho⟩ := hm
  refine ⟨hg, ?_, hx, hi, ha, ho⟩
  simpa using hf

/-- The call frame of a shape on sources `a`, `b` and SCC `c`. -/
def SShape.frame (sh : SShape) (a b : BitVec 32) (c : Bool) : RjArith.Frame :=
  .complete (cfg).arithmeticFlags (some 0) none <| match sh with
    | .s1 => [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a)]
    | .s1c => [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("scc", .ofWord (0 : BitVec 32))]
    | .s2 => [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b)]
    | .s2c => [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b),
        ("scc", .ofWord (0 : BitVec 32))]
    | .scmp => [("scc", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b)]
    | .sci => [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b),
        ("input_scc", .ofWord (if c then 1 else 0 : BitVec 32)), ("scc", .ofWord (0 : BitVec 32))]
    | .csel => [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord (if c then a else 0)),
        ("b", .ofWord (if c then 0 else b)),
        ("input_scc", .ofWord (if c then 1 else 0 : BitVec 32))]

/-- The entry's result record on a shape: the `d` word and, when the shape writes SCC, the `scc`
word. -/
def SShape.out (sh : SShape) (r : BitVec 32 × BitVec 32) : RjArith.MirrorOut :=
  RjArith.Scalar.out <|
    (if sh.hasD then [.mask "d" r.1] else []) ++ (if sh.hasScc then [.mask "scc" r.2] else [])

/-- The entry `m` returns `K a b c` on the frame of shape `sh`. -/
def MirrorS (sh : SShape) (m : RjArith.Mirror)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) : Prop :=
  ∀ a b c, m (sh.frame a b c) = .ok (sh.out (K a b c))

/-- Prove `MirrorS sh entry K` (`RjIsa.Logic.Cdna5.Auto.SaluLanes`): on each input SCC, unfold
the shape's frame and result record, the frame accessors and the entry (`frame_simp`), then
compare by `rfl` (the prologue on the CU flags evaluates; the compares go through
`FpCompare.integerEntry`). -/
macro "salu_mirror" "[" e:term "]" : tactic => `(tactic| (
  intro a b c
  cases c <;>
  (simp only [SShape.frame, SShape.out, SShape.hasD, SShape.hasScc, Bool.false_eq_true,
      ↓reduceIte, List.nil_append, List.append_nil, List.cons_append]
   frame_simp [$e]
   first
     | rfl
     | (simp only [RjArith.Scalar.FpCompare.integerEntry]; rfl))))

/-! ## Writes -/

/-- A SALU result: SGPR `d` gets `v` (when there is a destination), then SCC is `c ≠ 0` (when
the body writes it). -/
def sWrites (d : Option Nat) (v : BitVec 32) (c : Option (BitVec 32)) : List Write :=
  (match d with
    | some k => [.word (.sgpr k) v]
    | none => []) ++
  (match c with
    | some c => writeSccW (c != 0)
    | none => [])

/-- The SCC input of a state. -/
def sccOf (s : WaveState cfg) : Bool := (s.readCell .status).getLsbD 0

/-- A SALU instruction of kernel `K` on sources `a`, `b` and SCC: `(K a b scc).1` into SGPR `d`
(when `d` is some), SCC from `(K a b scc).2` (when `c`). -/
def wSalu (d : Option Nat) (c : Bool) (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32)
    (a b : SrcK) (s : WaveState cfg) : List Write :=
  sWrites d (K (srcV s a 0) (srcV s b 0) (sccOf s)).1
    (if c then some (K (srcV s a 0) (srcV s b 0) (sccOf s)).2 else none)

theorem inBounds_status : Cell.status.InBounds cfg := trivial

theorem inBounds_sgpr {k : Nat} (h : k ≤ 101) : (Cell.sgpr k).InBounds cfg := by
  show k < (cfg).sgprBlock
  have : 102 ≤ (cfg).sgprBlock := by cfg_decide
  omega

theorem okWrite_sgpr {k : Nat} (hk : k ≤ 101) (v : BitVec 32) :
    okWrite (.word (.sgpr k) v) = true := by
  simp [okWrite, Write.word, inBounds_sgpr hk]

/-- The SCC write is plain (STATUS bit 0). -/
theorem okWrite_scc (v : BitVec 32) : okWrite (.bits .status (WaveState.bitMask 0) v) = true := by
  rfl

/-- `PlainW` of a list, one write at a time (the closer discharges `execOf_post'` this way). -/
theorem plainW_cons_iff (w : Write) (ws : List Write) :
    PlainW (w :: ws) ↔ okWrite w = true ∧ PlainW ws := by
  constructor
  · intro h
    exact ⟨h w (List.mem_cons_self ..), fun w' hw' => h w' (List.mem_cons_of_mem _ hw')⟩
  · intro ⟨h, h'⟩
    exact plainW_cons h h'

theorem plainW_writeSccW (b : Bool) : PlainW (writeSccW b) := by
  intro w hw
  simp only [writeSccW, List.mem_singleton] at hw
  subst hw
  cases b <;> cfg_decide

theorem plain_wSalu {d : Option Nat} (hd : d.all (· ≤ 101) = true) (c : Bool)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a b : SrcK) (s : WaveState cfg) :
    PlainW (wSalu d c K a b s) := by
  unfold wSalu sWrites
  apply plainW_append
  · cases d with
    | none => exact plainW_nil
    | some k =>
      simp only [Option.all_some, decide_eq_true_eq] at hd
      exact plainW_cons (okWrite_sgpr hd _) plainW_nil
  · cases c
    · exact plainW_nil
    · exact plainW_writeSccW _

/-! ## The body -/

theorem run_salu {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd} {g : RjIsa.Operand.Loc → BitVec 64}
    {vals : List (BitVec 64)} {out : RjArith.MirrorOut}
    (hg : sp.sccGuard = false) (hf : sp.flags = [])
    (hr : (Glue.Cdna5.Scalar.readIns cfg ops sp.ins).run g = (vals, []))
    (hm : sp.mirror (Glue.Cdna5.Scalar.frameOf (cfg).arithmeticFlags sp vals) = .ok out) :
    (ExceptT.run (Glue.Cdna5.Scalar.run cfg sp ops)).run g =
      .ok { writes := (Glue.Cdna5.Scalar.writeOuts cfg ops
        (Exec.Cdna5.Salu.outVal out sp vals) sp.outs).run g } := by
  have hfl : (Glue.Cdna5.Scalar.flagsP cfg sp).run g = (cfg).arithmeticFlags := by
    simp [Glue.Cdna5.Scalar.flagsP, hf]
  unfold Glue.Cdna5.Scalar.run
  simp only [run_bindX, run_liftRd, hg, Bool.false_eq_true, ↓reduceIte, Rd.run_pure',
    Bool.not_true, hfl, hr, failed_nil, callMirror, hm, run_pureX, List.nil_append]

/-- Whether the shape reads a second source. -/
def SShape.twoSrc : SShape → Bool
  | .s1 | .s1c => false
  | _ => true

/-- The operand of the destination SGPR. -/
def SShape.dOp : SShape → Nat
  | .s1 | .s1c => 1
  | _ => 2

/-- The destination SGPR of a shape on its operands (none when it writes none). -/
def SShape.dstOf (sh : SShape) (ops : List Opnd) : Option Nat :=
  if sh.hasD then sdstOf? (opAt ops sh.dOp) else none

/-- The locals of a shape on sources `a`, `b` and SCC `c`. -/
def SShape.vals (sh : SShape) (a b : BitVec 32) (c : Bool) : List (BitVec 64) :=
  match sh with
  | .s1 => [a.setWidth 64, 0]
  | .s1c => [a.setWidth 64, 0, 0]
  | .s2 | .scmp => [a.setWidth 64, b.setWidth 64, 0]
  | .s2c => [a.setWidth 64, b.setWidth 64, 0, 0]
  | .sci => [if c then 1 else 0, a.setWidth 64, b.setWidth 64, 0, 0]
  | .csel => [if c then 1 else 0, if c then a.setWidth 64 else 0, if c then 0 else b.setWidth 64,
      0]

section
variable {s : WaveState cfg}

theorem ofNat_mod32 (a : BitVec 32) :
    BitVec.ofNat 64 (a.toNat % 4294967296) = a.setWidth 64 := by
  rw [Nat.mod_eq_of_lt (by simpa using a.isLt)]
  simp

theorem readScc_eq (s : WaveState cfg) : s.readScc = sccOf s := rfl

theorem readIns_shape {sh : SShape} {ops : List Opnd} {ka kb : SrcK}
    (ha : SSrc (opAt ops 0) ka) (hb : sh.twoSrc = true → SSrc (opAt ops 1) kb) :
    (Glue.Cdna5.Scalar.readIns cfg ops sh.ins).run (readLoc s) =
      (sh.vals (srcV s ka 0) (srcV s kb 0) (sccOf s), []) := by
  have ha' := ha s
  cases sh
  case s1 | s1c =>
    simp [SShape.ins, SShape.vals, Glue.Cdna5.Scalar.readIns, Glue.Cdna5.Scalar.readIn,
      Rd.run_bind, ha', ofNat_mod32]
  all_goals
    have hb' := hb rfl s
    simp [SShape.ins, SShape.vals, Glue.Cdna5.Scalar.readIns, Glue.Cdna5.Scalar.readIn,
      Rd.run_bind, ha', hb', ofNat_mod32, readScc_eq]
  all_goals cases sccOf s <;> simp [ha', hb']

theorem frameOf_shape {sh : SShape} {sp : Exec.Cdna5.Salu.Spec} (hargs : sp.args = sh.args)
    (hx : sp.execArg = none) (a b : BitVec 32) (c : Bool) :
    Glue.Cdna5.Scalar.frameOf (cfg).arithmeticFlags sp (sh.vals a b c) = sh.frame a b c := by
  have h1 : a.toNat % 4294967296 = a.toNat := Nat.mod_eq_of_lt (by simpa using a.isLt)
  have h2 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by simpa using b.isLt)
  cases sh <;> cases c <;>
    simp [Glue.Cdna5.Scalar.frameOf, hargs, hx, SShape.args, SShape.vals, SShape.frame,
      Exec.Cdna5.Salu.argNat, Exec.Cdna5.Salu.val, RjArith.Operand.ofWord, h1, h2]

theorem setWidth64_ne' (x : BitVec 32) : (x.setWidth 64 != 0#64) = (x != 0#32) := by
  have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  have e : (x.setWidth 64 = 0#64) ↔ (x = 0#32) := by
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx] at this
      simpa using this
    · rintro rfl; rfl
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, e]

theorem writeOuts_shape {sh : SShape} {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd}
    {vals : List (BitVec 64)} {d : Option Nat} (hd : sh.dstOf ops = d) (hdd : d.isSome = sh.hasD)
    (r : BitVec 32 × BitVec 32) (g : RjIsa.Operand.Loc → BitVec 64) :
    (Glue.Cdna5.Scalar.writeOuts cfg ops (Exec.Cdna5.Salu.outVal (sh.out r) sp vals)
      sh.outsOf).run g = sWrites d r.1 (if sh.hasScc then some r.2 else none) := by
  cases sh <;> cases d <;>
    simp_all [SShape.outsOf, SShape.hasD, SShape.hasScc, SShape.dstOf, SShape.dOp, SShape.out,
      Glue.Cdna5.Scalar.writeOuts, Glue.Cdna5.Scalar.writeOut, Rd.run_bind,
      Exec.Cdna5.Salu.outVal, RjIsa.Exec.Salu.outNat?, RjArith.Scalar.out, RjArith.Output.mask,
      writeScalar32P_sdst, sWrites, setWidth64_ne']

/-- **The SALU body of a shape.** -/
theorem exec_salu {sh : SShape} {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd}
    {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32} {ka kb : SrcK} {d : Option Nat}
    (hsh : shapeOf sp = some sh) (hm : MirrorS sh sp.mirror K) (ha : SSrc (opAt ops 0) ka)
    (hb : sh.twoSrc = true → SSrc (opAt ops 1) kb) (hd : sh.dstOf ops = d)
    (hdd : d.isSome = sh.hasD) :
    (ExceptT.run (Glue.Cdna5.Scalar.run cfg sp ops)).run (readLoc s) =
      .ok { writes := wSalu d sh.hasScc K ka kb s } := by
  obtain ⟨hg, hf, hx, hi, hargs, ho⟩ := shapeOf_spec hsh
  have hr := readIns_shape (s := s) (sh := sh) ha hb
  rw [← hi] at hr
  have hmf : sp.mirror (Glue.Cdna5.Scalar.frameOf (cfg).arithmeticFlags sp
      (sh.vals (srcV s ka 0) (srcV s kb 0) (sccOf s))) =
      .ok (sh.out (K (srcV s ka 0) (srcV s kb 0) (sccOf s))) := by
    rw [frameOf_shape hargs hx]
    exact hm _ _ _
  rw [run_salu hg hf hr hmf, ho, writeOuts_shape hd hdd]
  unfold wSalu
  cases sh <;> rfl

end

theorem dstOf_le {sh : SShape} {ops : List Opnd} {d : Option Nat} (hd : sh.dstOf ops = d) :
    d.all (· ≤ 101) = true := by
  cases d with
  | none => rfl
  | some k =>
    unfold SShape.dstOf at hd
    split at hd
    · unfold sdstOf? at hd
      split at hd
      · rename_i hc
        cases hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp [hc.2]
      · cases hd
    · cases hd

/-- **A SALU instruction of a shape** (module docstring). -/
theorem instOk_salu {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {sh : SShape} {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd} {m : RjArith.Mirror}
    {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32} {ka kb : SrcK} {dd : Option Nat}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = Glue.Cdna5.Scalar.runForm cfg sp ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    (hsh : shapeOf sp = some sh) (hmir : sp.mirror = m) (hm : MirrorS sh m K)
    (ha : SSrc (opAt ops 0) ka) (hb : sh.twoSrc = true → SSrc (opAt ops 1) kb)
    (hdst : sh.dstOf ops = dd) (hdd : dd.isSome = sh.hasD) :
    InstOk b code k n (wSalu dd sh.hasScc K ka kb) :=
  instOk_of_body hp hk hs hd hsz
    (fun s _ => bodyRun_of_noTtmp hf hkern hn (by
      rw [hbody]
      unfold Glue.Cdna5.Scalar.runForm
      rw [hx]
      exact exec_salu hsh (hmir ▸ hm) ha hb hdst hdd))
    (plain_wSalu (dstOf_le hdst) _ K ka kb)

/-! ## Closer facts of the SALU kernels

The rewrite facts `lane_equiv`/`cell_equiv` use on the SALU kernels that keep their name (the
others unfold): the 32-bit sum of `S_ADD_CO_*`, and the symmetries of the kernels whose result and
SCC both commute in `a`, `b` (`S_ADD_CO_I32`'s signed overflow `~(a ^ b) & (a ^ d)` agrees with
`~(b ^ a) & (b ^ d)` bitwise: where `a` and `b` differ both are 0), of the results of
`S_MIN/MAX_{I,U}32` and `S_MUL_HI_{U,I}32` (their SCC, `a < b` or `a > b`, does not commute),
and of the `S_CMP_*` SCC. -/

theorem addCoI32_fst (a b : BitVec 32) : (RjArith.Scalar.addCoI32 a b).1 = a + b := rfl

theorem addCoI32_comm (a b : BitVec 32) :
    RjArith.Scalar.addCoI32 a b = RjArith.Scalar.addCoI32 b a := by
  have hb : ∀ x y z : Bool, (!(x ^^ y) && (x ^^ z)) = (!(y ^^ x) && (y ^^ z)) := by decide
  have h : ~~~(a ^^^ b) &&& (a ^^^ (a + b)) = ~~~(b ^^^ a) &&& (b ^^^ (b + a)) := by
    rw [BitVec.add_comm b a]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]
    exact hb _ _ _
  simp only [RjArith.Scalar.addCoI32, h, BitVec.add_comm b a]

theorem addCoU32_fst (a b : BitVec 32) : (RjArith.Scalar.addCoU32 a b).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [RjArith.Scalar.addCoU32, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem addCoU32_comm (a b : BitVec 32) :
    RjArith.Scalar.addCoU32 a b = RjArith.Scalar.addCoU32 b a := by
  simp only [RjArith.Scalar.addCoU32, BitVec.add_comm (a.setWidth 64)]

theorem addCoCiU32_comm (a b c : BitVec 32) :
    RjArith.Scalar.addCoCiU32 a b c = RjArith.Scalar.addCoCiU32 b a c := by
  simp only [RjArith.Scalar.addCoCiU32, BitVec.add_comm (a.setWidth 64)]

/-- A select on an unsigned compare against the swapped select on the swapped compare: equal when
equal keys give equal results. -/
theorem ite_ult_swap {a b x y : BitVec 32} (h : x = y → a = b) :
    (if x.ult y then a else b) = (if y.ult x then b else a) := by
  simp only [BitVec.ult, decide_eq_true_eq]
  by_cases h₁ : x.toNat < y.toNat
  · have h₂ : ¬ y.toNat < x.toNat := by omega
    simp only [h₁, h₂, ↓reduceIte]
  · by_cases h₂ : y.toNat < x.toNat
    · simp only [h₁, h₂, ↓reduceIte]
    · simp only [h₁, h₂, ↓reduceIte]
      exact (h (BitVec.eq_of_toNat_eq (by omega))).symm

theorem xor_sign_inj {a b : BitVec 32} (h : a ^^^ 0x80000000#32 = b ^^^ 0x80000000#32) :
    a = b := by
  have := congrArg (· ^^^ 0x80000000#32) h
  simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this

theorem minU32_fst_comm (a b : BitVec 32) :
    (RjArith.Scalar.minU32 a b).1 = (RjArith.Scalar.minU32 b a).1 :=
  ite_ult_swap (x := a) (y := b) id

theorem maxU32_fst_comm (a b : BitVec 32) :
    (RjArith.Scalar.maxU32 a b).1 = (RjArith.Scalar.maxU32 b a).1 :=
  ite_ult_swap (x := b) (y := a) Eq.symm

theorem minI32_fst_comm (a b : BitVec 32) :
    (RjArith.Scalar.minI32 a b).1 = (RjArith.Scalar.minI32 b a).1 :=
  ite_ult_swap (x := a ^^^ 0x80000000#32) (y := b ^^^ 0x80000000#32) xor_sign_inj

theorem maxI32_fst_comm (a b : BitVec 32) :
    (RjArith.Scalar.maxI32 a b).1 = (RjArith.Scalar.maxI32 b a).1 :=
  ite_ult_swap (x := b ^^^ 0x80000000#32) (y := a ^^^ 0x80000000#32) fun h => (xor_sign_inj h).symm

theorem mulHiU32_comm (a b : BitVec 32) :
    RjArith.Scalar.mulHiU32 a b = RjArith.Scalar.mulHiU32 b a := by
  simp only [RjArith.Scalar.mulHiU32, BitVec.mul_comm (a.setWidth 64)]

theorem mulHiI32_comm (a b : BitVec 32) :
    RjArith.Scalar.mulHiI32 a b = RjArith.Scalar.mulHiI32 b a := by
  simp only [RjArith.Scalar.mulHiI32, BitVec.mul_comm (RjArith.Int.Wide.extendInteger 32 true a)]

/-- A select on a cleared condition bit is the swapped select on the set bit (the negated
condition of `S_NOT_B32`). -/
theorem ite_eq_false_swap {α : Sort _} (c : Bool) (x y : α) :
    (if c = false then x else y) = if c = true then y else x := by
  cases c <;> rfl

/-! The SCC of `S_CMP_*`: `GT`/`GE` are `LT`/`LE` with swapped operands, `EQ`/`LG` commute
(trichotomy of the flipped words). -/


theorem ofBool_lt_swap {w : Nat} (x y : BitVec w) :
    BitVec.ofBool (x < y) = ~~~(BitVec.ofBool (y < x) ||| BitVec.ofBool (y == x)) := by
  have h : ∀ p q r : Bool, (p = true → q = false ∧ r = false) → (q = true → p = false ∧ r = false) →
      (r = true → p = false ∧ q = false) → (p || q || r) = true →
      BitVec.ofBool p = ~~~(BitVec.ofBool q ||| BitVec.ofBool r) := by decide
  apply h
  · intro h₁; simp only [decide_eq_true_eq, BitVec.lt_def] at h₁ ⊢
    refine ⟨?_, ?_⟩ <;> simp only [decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
      ← BitVec.toNat_inj] <;> omega
  · intro h₁; simp only [decide_eq_true_eq, BitVec.lt_def] at h₁ ⊢
    refine ⟨?_, ?_⟩ <;> simp only [decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
      ← BitVec.toNat_inj] <;> omega
  · intro h₁; simp only [beq_iff_eq] at h₁
    subst h₁
    simp
  · simp only [Bool.or_eq_true, decide_eq_true_eq, BitVec.lt_def, beq_iff_eq, ← BitVec.toNat_inj]
    omega

theorem ofBool_le_swap {w : Nat} (x y : BitVec w) :
    BitVec.ofBool (x < y) ||| BitVec.ofBool (x == y) = ~~~(BitVec.ofBool (y < x)) := by
  have h : ∀ p q r : Bool, (p = true → q = false ∧ r = false) → (q = true → p = false ∧ r = false) →
      (r = true → p = false ∧ q = false) → (p || q || r) = true →
      (BitVec.ofBool p ||| BitVec.ofBool r) = ~~~(BitVec.ofBool q) := by decide
  apply h (r := x == y)
  · intro h₁; simp only [decide_eq_true_eq, BitVec.lt_def] at h₁ ⊢
    refine ⟨?_, ?_⟩ <;> simp only [decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
      ← BitVec.toNat_inj] <;> omega
  · intro h₁; simp only [decide_eq_true_eq, BitVec.lt_def] at h₁ ⊢
    refine ⟨?_, ?_⟩ <;> simp only [decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
      ← BitVec.toNat_inj] <;> omega
  · intro h₁; simp only [beq_iff_eq] at h₁
    subst h₁
    simp
  · simp only [Bool.or_eq_true, decide_eq_true_eq, BitVec.lt_def, beq_iff_eq, ← BitVec.toNat_inj]
    omega

theorem integerScc_greater {w : Nat} (s : Bool) (a b : BitVec w) :
    RjArith.Scalar.FpCompare.integerScc s .greater b a =
      RjArith.Scalar.FpCompare.integerScc s .less a b := by
  simp only [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult]
  conv => rhs; rw [ofBool_lt_swap]

theorem integerScc_greaterEqual {w : Nat} (s : Bool) (a b : BitVec w) :
    RjArith.Scalar.FpCompare.integerScc s .greaterEqual b a =
      RjArith.Scalar.FpCompare.integerScc s .lessEqual a b := by
  simp only [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult]
  conv => rhs; rw [ofBool_le_swap]

theorem integerScc_equal_comm {w : Nat} (s : Bool) (a b : BitVec w) :
    RjArith.Scalar.FpCompare.integerScc s .equal a b =
      RjArith.Scalar.FpCompare.integerScc s .equal b a := by
  simp only [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult]
  congr 2
  exact Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm)

theorem integerScc_notEqual_comm {w : Nat} (s : Bool) (a b : BitVec w) :
    RjArith.Scalar.FpCompare.integerScc s .notEqual a b =
      RjArith.Scalar.FpCompare.integerScc s .notEqual b a := by
  simp only [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult]
  congr 3
  exact Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm)

end RjIsa.Logic.Cdna5.Auto
