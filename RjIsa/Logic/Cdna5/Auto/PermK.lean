-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Salu

/-!
# Automated region proofs on gfx1250: PERMLANE16/X16 with constant selectors

`instOk_perm` (`RjIsa.Logic.Cdna5.Auto.Family`) takes the two lane selectors of
`v_permlane16_b32`/`v_permlanex16_b32 vD, vA, sel, hiSel` as SGPRs `s0`-`s101`. The selectors are
scalar reads (`srcScalar32P`), so they may also be an inline constant (`v_permlane16_b32 v1, v1,
1, 2`) or a 32-bit literal (`v_permlane16_b32 v1, v1, s2, 0xc1d1`, VOP3 with a literal, three
words). Here each selector is a scalar source of the SALU family (`SSrc`: an SGPR `s0`-`s101` or a
state-independent constant), read as `srcV s k 0`:

* `wPermK cross r a k₁ k₂`: the writes (`exec_permlaneV` of `Perm` on the two selector words);
* `wPerm_eq_wPermK`: `wPerm` (SGPR selectors) is the instance `.sgpr k₁`, `.sgpr k₂`;
* `instOk_permK`: the family lemma, without FI and BOUND_CTRL as `instOk_perm`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Write readLoc)

/-- PERMLANE16 (`cross` false) or PERMLANEX16 of VGPR `a` into VGPR `r`, the selector words read
from the scalar sources `k₁`, `k₂` (an SGPR or a constant). -/
def wPermK (cross : Bool) (r a : Nat) (k₁ k₂ : SrcK) (s : WaveState cfg) : List Write :=
  vWrites r (permWr (permKind cross) (execOf s) (selOf (srcV s k₁ 0) (srcV s k₂ 0)))
    (fun l => s.readCell (.vgpr a (permSrc (permKind cross) (selOf (srcV s k₁ 0) (srcV s k₂ 0)) l)))
    (List.range 32)

/-- The SGPR-selector writes are the instance of two SGPR sources. -/
theorem wPerm_eq_wPermK (cross : Bool) (r a k₁ k₂ : Nat) :
    (wPerm cross r a k₁ k₂ : WaveState cfg → List Write) = wPermK cross r a (.sgpr k₁) (.sgpr k₂) :=
  rfl

theorem plain_wPermK (cross : Bool) {r : Nat} (hr : r < 1024) (a : Nat) (k₁ k₂ : SrcK)
    (s : WaveState cfg) : PlainW (wPermK cross r a k₁ k₂ s) :=
  plainW_vWrites_range hr _ _

/-- A scalar source's read as `srcScalar32P` (no staged value). -/
theorem srcScalar_sSrc {o : Opnd} {k : SrcK} (h : SSrc o k) (s : WaveState cfg) :
    (srcScalar32P cfg { o := o }).run (readLoc s) = (srcV s k 0, []) :=
  h s

/-- A PERMLANE16/X16 instruction without FI and BOUND_CTRL, with selectors that are SGPRs or
constants. -/
theorem instOk_permK (cross : Bool) {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {dst src sel hiSel : Opnd} {r a : Nat} {k₁ k₂ : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false 0 dst
        { o := src } { o := sel } { o := hiSel })
    (hdst : vgprOf? dst = some r) (ha : vgprOf? src = some a) (h1 : SSrc sel k₁)
    (h2 : SSrc hiSel k₂) :
    InstOk b code k n (wPermK cross r a k₁ k₂) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_permlaneV cross hr.bank hr.wmEq hdst ha (srcScalar_sSrc h1 s)
        (srcScalar_sSrc h2 s)))
    (plain_wPermK cross (vgprOf?_lt hdst) a k₁ k₂)

end RjIsa.Logic.Cdna5.Auto
