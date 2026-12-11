-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.Prog

/-!
# The memory instructions of a generated program

`loadOk_of` and `storeAt_of` state the facts of one decoded `s_load_b32/b64/b96/b128` (no
SOFFSET) and one `global_store_b32/b64` with SADDR in the form a generated proof closes by
evaluation (`decide`, `rfl`): the decode, the form, the issue metadata, the body's request and the
register ranges.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.MemLift

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem

/-- `sA` reads only cells. -/
theorem sA_cells (B : Nat) (off : Int) (g g' : Loc → BitVec 64)
    (h : ∀ x, g (.cell x) = g' (.cell x)) : sA B off g = sA B off g' := by
  simp only [sA, cellOf, h]

/-- **A scalar load** `s_load` of `cnt` dwords into `s[D ..]` from SBASE `s[B:B+1]` plus `off`. -/
theorem loadOk_of {b : BitVec 64} {code : Array (BitVec 32)} {k n D cnt B : Nat} {off : Int}
    {d : Decode.Cdna5.DecodedInst} {name : String} {mt : Mtype}
    (hk : k < code.size)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Smem.load cnt 4 false)))
    (htok : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map (·.info.tokens) =
      some [.kmcnt, .kmcnt])
    (hbody : ∀ g, (ExceptT.run (Mem.Cdna5.Smem.load cnt 4 false cfg
      (Step.Cdna5.instOfDecoded d))).run g =
        .ok { result := { writes := [] }, req := some (.scalar (sloadReq D cnt mt (sA B off g))) })
    (ho : ownsSgpr cfg D cnt = true) (hs : cnt ≤ 16)
    (hi : ∀ i < cnt, (Cell.sgpr (D + i)).InBounds cfg) :
    LoadOk b code k n D cnt (sA B off) := by
  obtain ⟨vt, hvt, htk⟩ : ∃ vt, Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
      vt.info.tokens = [.kmcnt, .kmcnt] := by
    revert htok
    cases Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) with
    | none => intro h; cases h
    | some vt => intro h; exact ⟨vt, rfl, Option.some.inj h⟩
  exact ⟨hk, ⟨d, name, mt, vt, hd, hsz, hm, hform, hvt, htk, hbody⟩, ho, hs, hi, sA_cells B off⟩

/-- **A global store** `global_store_b32/b64 v[V], v[R ..], s[S:S+1] offset:ioff` (SADDR, VGPR
offset). -/
theorem storeAt_of {b : BitVec 64} {code : Array (BitVec 32)} {k n cnt S V R : Nat}
    {ioff : BitVec 64} {d : Decode.Cdna5.DecodedInst} {name : String}
    (hk : k < code.size)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name ((gstoreSpec name cnt).body {})))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.global, [.storecnt]))
    (hcnt : cnt = 1 ∨ cnt = 2) (hF : SaddrOk (Mem.Cdna5.Flat.Fields.ofWords d.words))
    (hoV : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords d.words).vaddr 1 = true)
    (hoR : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords d.words).vsrc cnt = true)
    (hS : (Mem.Cdna5.Flat.Fields.ofWords d.words).saddr = S)
    (hV : (Mem.Cdna5.Flat.Fields.ofWords d.words).vaddr = V)
    (hR : (Mem.Cdna5.Flat.Fields.ofWords d.words).vsrc = R)
    (hI : Mem.Cdna5.Flat.signedIoffset (Mem.Cdna5.Flat.Fields.ofWords d.words) = ioff) :
    StoreAt b code k n cnt S V R ioff := by
  obtain ⟨vt, hvt, hva, htk⟩ : ∃ vt, Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
      vt.addressing = .global ∧ vt.info.tokens = [.storecnt] := by
    revert hmeta
    cases Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) with
    | none => intro h; cases h
    | some vt =>
      intro h
      have h' := Option.some.inj h
      exact ⟨vt, rfl, congrArg Prod.fst h', congrArg Prod.snd h'⟩
  exact ⟨_, ⟨hk, ⟨d, name, vt, hd, hsz, hm, hform, hvt, hva, htk, rfl⟩, hcnt, hF, hoV, hoR⟩,
    hS, hV, hR, hI⟩

end RjIsa.Logic.Cdna5.MemLift
