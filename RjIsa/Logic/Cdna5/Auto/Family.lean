-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Prog
import RjIsa.Logic.Cdna5.Auto.Perm

/-!
# Automated region proofs on gfx1250: the instruction families

The closed-form writes of the families the generator (`tools/isadiff/auto5.py`) handles, and the
`InstOk` of an instruction of each family from per-instance facts that `rfl`/`decide` check:

* `instOk_empty`: a body without writes (`s_delay_alu`, `s_nop`, ... of SCTRL);
* `instOk_unary`: `execute_unary32` of a lane-wise entry (`MirrorU`) into a VGPR (`wUnary`);
* `instOk_perm`: `v_permlane16_b32`/`v_permlanex16_b32` without FI and BOUND_CTRL (`wPerm`;
  with FI or BOUND_CTRL: `RjIsa.Logic.Cdna5.Auto.instOk_permFb`, `wPermFb`).

Sources are VGPRs, SGPRs `s0`-`s101` or state-independent constants (`SrcK`, `srcV`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Write readLoc)

/-! ## Sources -/

/-- A source's kind: a VGPR, an SGPR, a constant or EXEC_LO (a scalar source). -/
inductive SrcK where
  | vgpr (r : Nat)
  | sgpr (k : Nat)
  | const (v : BitVec 32)
  | execLo
  deriving DecidableEq, Repr

/-- The register kind of a source operand, or none. -/
def srcK? (o : Opnd) : Option SrcK :=
  match vgprOf? o with
  | some r => some (.vgpr r)
  | none => (sgprOf? o).map .sgpr

/-- Lane `l` of a source on `s`. -/
def srcV (s : WaveState cfg) : SrcK → Nat → BitVec 32
  | .vgpr r, l => s.readCell (.vgpr r l)
  | .sgpr k, _ => s.readCell (.sgpr k)
  | .const v, _ => v
  | .execLo, _ => s.readCell .execLo

@[simp] theorem srcV_vgpr (s : WaveState cfg) (r l : Nat) :
    srcV s (.vgpr r) l = s.readCell (.vgpr r l) := rfl
@[simp] theorem srcV_sgpr (s : WaveState cfg) (k l : Nat) :
    srcV s (.sgpr k) l = s.readCell (.sgpr k) := rfl
@[simp] theorem srcV_const (s : WaveState cfg) (v : BitVec 32) (l : Nat) :
    srcV s (.const v) l = v := rfl
@[simp] theorem srcV_execLo (s : WaveState cfg) (l : Nat) :
    srcV s .execLo l = s.readCell .execLo := rfl

/-- A source operand read as its kind: a register `srcK?` names, or a constant whose read does
not depend on the state. -/
def SrcIs (o : Opnd) (k : SrcK) : Prop :=
  srcK? o = some k ∨ ∃ v, k = .const v ∧
    ∀ l (g : RjIsa.Operand.Loc → BitVec 64), (readLane32P cfg o l).run g = (v, [])

theorem srcIs_reg {o : Opnd} {k : SrcK} (h : srcK? o = some k) : SrcIs o k := .inl h

theorem srcIs_const {o : Opnd} {v : BitVec 32}
    (h : ∀ l (g : RjIsa.Operand.Loc → BitVec 64), (readLane32P cfg o l).run g = (v, [])) :
    SrcIs o (.const v) := .inr ⟨v, rfl, h⟩

theorem laneSrc_srcIs {s : WaveState cfg} (hb : s.vgprMsbMode = 0) {o : Opnd} {k : SrcK}
    (h : SrcIs o k) : LaneSrc s o (srcV s k) := by
  rcases h with h | ⟨v, rfl, hv⟩
  · unfold srcK? at h
    split at h
    · rename_i r hr
      cases h
      exact laneSrc_vgpr hb hr
    · rename_i hn
      cases hs : sgprOf? o with
      | none => rw [hs] at h; cases h
      | some k' =>
        rw [hs] at h
        cases h
        exact laneSrc_sgpr hs
  · exact laneSrc_const hv

/-! ## Families -/

/-- `execute_unary32` of the lane function `F` of source `a` into VGPR `r`: the EXEC lanes. -/
def wUnary (r : Nat) (F : BitVec 32 → BitVec 32) (a : SrcK) (s : WaveState cfg) : List Write :=
  vWrites r (execOf s) (fun l => F (srcV s a l)) (List.range 32)

/-- PERMLANE16 (`cross` false) or PERMLANEX16 of VGPR `a` into VGPR `r`, selectors `s[k1]`,
`s[k2]`. -/
def wPerm (cross : Bool) (r a k1 k2 : Nat) (s : WaveState cfg) : List Write :=
  vWrites r
    (permWr (permKind cross) (execOf s) (selOf (s.readCell (.sgpr k1)) (s.readCell (.sgpr k2))))
    (fun l => s.readCell (.vgpr a (permSrc (permKind cross)
      (selOf (s.readCell (.sgpr k1)) (s.readCell (.sgpr k2))) l)))
    (List.range 32)

/-- `execute_binary32` of the lane function `F` of sources `a`, `b` into VGPR `r`: the EXEC
lanes. -/
def wBinary (r : Nat) (F : BitVec 32 → BitVec 32 → BitVec 32) (a b : SrcK) (s : WaveState cfg) :
    List Write :=
  vWrites r (execOf s) (fun l => F (srcV s a l) (srcV s b l)) (List.range 32)

/-- No writes. -/
def wNone (_ : WaveState cfg) : List Write := []

theorem plain_wUnary {r : Nat} (hr : r < 1024) (F : BitVec 32 → BitVec 32) (a : SrcK)
    (s : WaveState cfg) : PlainW (wUnary r F a s) :=
  plainW_vWrites_range hr _ _

theorem plain_wPerm (cross : Bool) {r : Nat} (hr : r < 1024) (a k1 k2 : Nat) (s : WaveState cfg) :
    PlainW (wPerm cross r a k1 k2 s) :=
  plainW_vWrites_range hr _ _

theorem plain_wBinary {r : Nat} (hr : r < 1024) (F : BitVec 32 → BitVec 32 → BitVec 32)
    (a b : SrcK) (s : WaveState cfg) : PlainW (wBinary r F a b s) :=
  plainW_vWrites_range hr _ _

theorem plain_wNone (s : WaveState cfg) : PlainW (wNone s) := plainW_nil

/-- The body of a `body` kernel of a non-SALU form. -/
theorem bodyRun_of {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body} (hf : Table.forms5 d.cls = some f)
    (hk : f.kernel = .body bd) (hsalu : f.isSalu = false) {s : WaveState cfg} {r : Result}
    (h : (ExceptT.run (bd cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) = .ok r) :
    bodyRun d s = .ok r := by
  unfold bodyRun
  rw [hf]
  simp only [hk]
  exact lockedBody_run hsalu _ _ h

/-- An instruction without writes. -/
theorem instOk_empty {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} (hp : PlainAlu d.cls = true) (hk : k < code.size)
    (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hb : ∀ s : WaveState cfg, bodyRun d s = .ok { writes := [] }) :
    InstOk b code k n wNone :=
  instOk_of_body hp hk hs hd hsz (fun s _ => hb s) plain_wNone

/-- An `execute_unary32` instruction of a lane-wise entry. -/
theorem instOk_unary {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32} {dst a : Opnd} {r : Nat}
    {ka : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorU m F)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executeUnary32 cfg name m (cfg).arithmeticFlags 0 dst { o := a } 0xF 0xF)
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) :
    InstOk b code k n (wUnary r F ka) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_unary hr.bank hr.wmEq hdst (laneSrc_srcIs hr.bank ha) hm))
    (plain_wUnary (vgprOf?_lt hdst) F ka)

/-- An `execute_binary32` instruction of a lane-wise entry. -/
theorem instOk_binary {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32 → BitVec 32}
    {dst a c : Opnd} {r : Nat} {ka kc : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorB m F)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executeBinary32 cfg name m (cfg).arithmeticFlags 0 dst { o := a } { o := c } 0xF
        0xF false)
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) (hc : SrcIs c kc) :
    InstOk b code k n (wBinary r F ka kc) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_binary hr.bank hr.wmEq hdst (laneSrc_srcIs hr.bank ha) (laneSrc_srcIs hr.bank hc)
        hm))
    (plain_wBinary (vgprOf?_lt hdst) F ka kc)

/-- A PERMLANE16/X16 instruction without FI and BOUND_CTRL. -/
theorem instOk_perm (cross : Bool) {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {dst src sel hiSel : Opnd} {r a k1 k2 : Nat}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false 0 dst
        { o := src } { o := sel } { o := hiSel })
    (hdst : vgprOf? dst = some r) (ha : vgprOf? src = some a) (h1 : ssrcOf? sel = some k1)
    (h2 : ssrcOf? hiSel = some k2) :
    InstOk b code k n (wPerm cross r a k1 k2) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_permlane cross hr.bank hr.wmEq hdst ha h1 h2))
    (plain_wPerm cross (vgprOf?_lt hdst) a k1 k2)

end RjIsa.Logic.Cdna5.Auto
