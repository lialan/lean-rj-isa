-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.PermFb
import RjIsa.Logic.Cdna5.Auto.PermK

/-!
# Automated region proofs on gfx1250: PERMLANE16/X16 with FI or BOUND_CTRL and constant selectors

`instOk_permFb` (`PermFb`) takes the two lane selectors as SGPRs `s0`-`s101`. As in `PermK`, each
selector may be a scalar source of the SALU family (`SSrc`: an SGPR `s0`-`s101`, an inline
constant or a 32-bit literal), read as `srcV s k 0`:

* `wPermFbK cross fi r a k₁ k₂`: the writes (`exec_permlaneFbV` of `PermFb` on the two selector
  words);
* `wPermFb_eq_wPermFbK`: `wPermFb` (SGPR selectors) is the instance `.sgpr k₁`, `.sgpr k₂`;
* `instOk_permFbK`: the family lemma, with FI or BOUND_CTRL as `instOk_permFb`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Write readLoc)

/-- The value lane `l` takes, the selector words read from the scalar sources `k₁`, `k₂`: VGPR `a`
at the source lane when that lane is in EXEC or FI is set, otherwise zero. -/
def permValFbK (cross fi : Bool) (a : Nat) (k₁ k₂ : SrcK) (s : WaveState cfg) (l : Nat) :
    BitVec 32 :=
  if ((execOf s).getLsbD (permSrc (permKind cross) (selOf (srcV s k₁ 0) (srcV s k₂ 0)) l) ||
      fi) = true then
    s.readCell (.vgpr a (permSrc (permKind cross) (selOf (srcV s k₁ 0) (srcV s k₂ 0)) l))
  else 0

/-- PERMLANE16 (`cross` false) or PERMLANEX16 of VGPR `a` into VGPR `r` with FI `fi` or
BOUND_CTRL, the selector words read from the scalar sources `k₁`, `k₂`: every EXEC lane. -/
def wPermFbK (cross fi : Bool) (r a : Nat) (k₁ k₂ : SrcK) (s : WaveState cfg) : List Write :=
  vWrites r (execOf s) (permValFbK cross fi a k₁ k₂ s) (List.range 32)

/-- The SGPR-selector writes are the instance of two SGPR sources. -/
theorem wPermFb_eq_wPermFbK (cross fi : Bool) (r a k₁ k₂ : Nat) :
    (wPermFb cross fi r a k₁ k₂ : WaveState cfg → List Write) =
      wPermFbK cross fi r a (.sgpr k₁) (.sgpr k₂) :=
  rfl

theorem plain_wPermFbK (cross fi : Bool) {r : Nat} (hr : r < 1024) (a : Nat) (k₁ k₂ : SrcK)
    (s : WaveState cfg) : PlainW (wPermFbK cross fi r a k₁ k₂ s) :=
  plainW_vWrites_range hr _ _

/-- A PERMLANE16/X16 instruction with FI `fi` or BOUND_CTRL `bc`, with selectors that are SGPRs
or constants. -/
theorem instOk_permFbK (cross fi bc : Bool) (hfb : (fi || bc) = true) {b : BitVec 64}
    {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {dst src sel hiSel : Opnd} {r a : Nat} {k₁ k₂ : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executePermlane16 cfg (plName cross) (plMirror cross) cross false (plMods fi bc)
        dst { o := src } { o := sel } { o := hiSel })
    (hdst : vgprOf? dst = some r) (ha : vgprOf? src = some a) (h1 : SSrc sel k₁)
    (h2 : SSrc hiSel k₂) :
    InstOk b code k n (wPermFbK cross fi r a k₁ k₂) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_permlaneFbV cross fi bc hfb hr.bank hr.wmEq hdst ha (srcScalar_sSrc h1 s)
        (srcScalar_sSrc h2 s)))
    (plain_wPermFbK cross fi (vgprOf?_lt hdst) a k₁ k₂)

end RjIsa.Logic.Cdna5.Auto
