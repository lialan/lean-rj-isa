-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.StoreBody
import RjIsa.Logic.Cdna5.MemLift.Machine

/-!
# The machine step of a global store

`machine_step_gstore` (`StoreOk`: a decoded `global_store_b32/b64` with SADDR and owned
registers): under VGPR-MSB mode 0, with the VGPR offset `C` on every EXEC lane and every byte of
the store in bounds on a data page, the step writes each EXEC lane's data bytes at `gAddr5` in
lane order (`storeMem`); the wave is the plain issue without writes, the counters come back and
the code stays loaded.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.MemLift

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem
open RjIsa.Verify.MachineMem (Scripted DataOk)

variable {inp : Inputs}

theorem gstore_body (name : String) (n : Nat) (i : Cdna5.Inst) (g : Loc → BitVec 64) :
    (ExceptT.run ((gstoreSpec name n).body {} cfg i)).run g =
      .ok (((gstoreSpec name n).run {} cfg (Mem.Cdna5.Flat.Fields.ofWords i.words)).run g) := by
  simp [Mem.Cdna5.Flat.Spec.body, liftRd, ExceptT.lift, ExceptT.run, ExceptT.mk, Rd.run_map]

theorem readLoc_lockedPre (s : WaveState cfg) : readLoc (Mem.Cdna5.lockedPre s) = readLoc s := by
  funext l
  cases l with
  | cell x => cases x <;> rfl
  | trapField f => cases f <;> rfl
  | cu f => cases f <;> rfl
  | _ => rfl

/-- The global store at word `k`: a decoded GLOBAL store of `cnt` (1 or 2) dwords with SADDR
whose encoding fields are `F`, the SADDR pair and the VGPRs owned. -/
structure StoreOk (b : BitVec 64) (code : Array (BitVec 32)) (k n cnt : Nat)
    (F : Mem.Cdna5.Flat.Fields) : Prop where
  lt : k < code.size
  spec : ∃ (d : Decode.Cdna5.DecodedInst) (name : String) (vt : Variant),
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) ∧ d.words.size = n ∧ Machine.Cdna5.isMemClass d.cls = true ∧
    Table.forms5 d.cls = some (Mem.Cdna5.memForm name ((gstoreSpec name cnt).body {})) ∧
    Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
    vt.addressing = .global ∧ vt.info.tokens = [.storecnt] ∧
    Mem.Cdna5.Flat.Fields.ofWords d.words = F
  hcnt : cnt = 1 ∨ cnt = 2
  saddr : SaddrOk F
  ownV : ownsVgpr cfg F.vaddr 1 = true
  ownR : ownsVgpr cfg F.vsrc cnt = true

/-- A memory update that writes only data bytes keeps the code. -/
theorem wordAt_of_data {m m' : Backing} {L : Layout} {b : Nat} {n j : Nat}
    (hlines : MachineLift.CodeLines L b n) (hj : j < n)
    (h : ∀ x, m'.get x ≠ m.get x → L.isCode x = false) :
    MachineLift.wordAt m' (b + 4 * j) = MachineLift.wordAt m (b + 4 * j) := by
  rw [MachineLift.wordAt, MachineLift.wordAt, MachineLift.getN_four, MachineLift.getN_four]
  have hc : ∀ i < 4, m'.get (b + 4 * j + i) = m.get (b + 4 * j + i) := by
    intro i hi
    by_cases hne : m'.get (b + 4 * j + i) = m.get (b + 4 * j + i)
    · exact hne
    exfalso
    have h1 := h _ hne
    have h2 := (hlines.2 (b + 4 * j + i) (by unfold MachineLift.lineOf; omega)
      (by unfold MachineLift.lineOf; omega)).2
    rw [h1] at h2
    cases h2
  rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]

/-- **The machine step of a global store** (`global_store_b32/b64 vaddr, vdata, s[S:S+1]`):
under VGPR-MSB mode 0, with the VGPR offset `C` on every EXEC lane, each EXEC lane in lane order
writes its data VGPRs' bytes at `gAddr5`; the wave is the plain issue without writes (STOREcnt
acquired and released at the completion), the code stays loaded. -/
theorem machine_step_gstore (b : BitVec 64) {code : Array (BitVec 32)} {st : Isa.cdna5.State cfg}
    {k n cnt : Nat} {F : Mem.Cdna5.Flat.Fields} {C : BitVec 32}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hS : StoreOk b code k n cnt F) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hm : st.slot.wave.vgprMsbMode = 0)
    (hC : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true →
      st.slot.wave.readCell (.vgpr F.vaddr l) = C)
    (hA : (gAddr5 st.slot.wave F C).toNat + 4 * cnt ≤ 2 ^ 64)
    (hdata : ∀ x, (gAddr5 st.slot.wave F C).toNat ≤ x →
      x < (gAddr5 st.slot.wave F C).toNat + 4 * cnt → DataOk st.cu.mem.vm.layout .write x)
    (hs : Scripted st.cu.mem.vm) (hvs : st.slot.wave.wait.vscnt.toNat < 63) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      u.slot.wave = issuePost st.slot.wave [] n ∧
      u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.mem.get = storeMem st.cu.mem.vm.mem.get st.slot.wave.execMask
        (gAddr5 st.slot.wave F C).toNat (4 * cnt) (laneByte st.slot.wave F.vsrc) ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted u.cu.mem.vm ∧
      Verify.AccessLog.LogExt st.cu.mem.vm u.cu.mem.vm
        ((Lanes.lanesOf st.slot.wave.execMask.toNat 32).flatMap fun _ =>
          Verify.AccessLog.transferKeys st.cu.mem.vm.layout.pageBytes .write
            (gAddr5 st.slot.wave F C).toNat (4 * cnt)) := by
  obtain ⟨d, name, vt, hd, hsz, hmc, hform, hmeta, hva, htok, hF⟩ := hS.spec
  have hpg : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  obtain ⟨hrun, hq⟩ := gstoreReq_of name cnt hS.hcnt F st.slot.wave C hm hS.saddr hS.ownV hS.ownR
    hC
  have hbody : (ExceptT.run ((gstoreSpec name cnt).body {} cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc st.slot.wave) =
      .ok { result := { writes := [] }, req := some (.global (gstoreQ name cnt F st.slot.wave)) } := by
    rw [gstore_body]
    have hw : (Step.Cdna5.instOfDecoded d).words = d.words := rfl
    rw [hw, hF, hrun]
  have key : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn) ∧ dn.fx.cancelled = false ∧ dn.post = issuePost st.slot.wave [] n ∧
        dn.mem.vm.mem.get = storeMem st.cu.mem.vm.mem.get st.slot.wave.execMask
          (gAddr5 st.slot.wave F C).toNat (4 * cnt) (laneByte st.slot.wave F.vsrc) ∧
        dn.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted dn.mem.vm ∧
        Verify.AccessLog.LogExt vm dn.mem.vm
          ((Lanes.lanesOf st.slot.wave.execMask.toNat 32).flatMap fun _ =>
          Verify.AccessLog.transferKeys st.cu.mem.vm.layout.pageBytes .write
            (gAddr5 st.slot.wave F C).toNat (4 * cnt)) := by
    intro w ic vm hf hdw hvl hvm hvs'
    have hs' : Scripted vm := fun j => by
      show vm.script j = _
      rw [hvs']; exact hs j
    have hbl : (ExceptT.run ((gstoreSpec name cnt).body {} cfg (Step.Cdna5.instOfDecoded d))).run
        (readLoc (Mem.Cdna5.lockedPre st.slot.wave)) =
        .ok { result := { writes := [] }, req := some (.global (gstoreQ name cnt F st.slot.wave)) } := by
      rw [readLoc_lockedPre]; exact hbody
    have ht : Machine.Cdna5.handsOverTensor cfg Table.forms5 w st.slot.wave = false :=
      handsOverTensor_memForm hdw hform hbl (fun _ h => by cases h)
    rw [Verify.MachineCdna5Mem.memIssueAll_of_not_tensor _ ht]
    obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := memIssue_gstore (m := { st.cu.mem with vm })
      hdw hsz hform hmeta hva htok hbody hq hA
      (fun x h1 h2 => by show DataOk vm.layout .write x; rw [hvl]; exact hdata x h1 h2) hs'
      (by show 0 < vm.layout.pageBytes; rw [hvl]; exact hpg) hvs
    refine ⟨dn, h1, h2, h3, ?_, ?_, h6, ?_⟩
    · rw [h4]; show storeMem vm.mem.get _ _ _ _ = _; rw [hvm]
    · rw [h5]; exact hvl
    · have e : vm.layout.pageBytes = st.cu.mem.vm.layout.pageBytes := by rw [hvl]
      exact e ▸ h7
  obtain ⟨w, ic, vm, hf, hdw, hvl, hvm, hvs'⟩ := fetch_decode hl hS.lt hpc hd
  obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := key w ic vm hf hdw hvl hvm hvs'
  have hfl : Verify.AccessLog.LogExt st.cu.mem.vm vm [] :=
    Verify.AccessLog.fetch_lines_log hl.fit hl.lines hS.lt (by rw [← hpc]; exact hf)
  have hpw : Auto.PlainW ([] : List Write) := fun _ h => by cases h
  have hiss' : RjIsa.Step.issuable dn.post = true := by
    rw [h3, issuable_issuePost n (Auto.status_applyWrites hpw _ (.inl rfl))
      (Auto.status_applyWrites hpw _ (.inr (.inl rfl)))
      (Auto.status_applyWrites hpw _ (.inr (.inr rfl)))]
    exact hiss
  have hcode : ∀ j (h : j < code.size),
      MachineLift.wordAt dn.mem.vm.mem (b.toNat + 4 * j) = code[j] := by
    intro j hj
    rw [wordAt_of_data hl.lines hj (m := st.cu.mem.vm.mem)]
    · exact hl.words j hj
    · intro x hx
      rw [h4] at hx
      by_cases hin : (gAddr5 st.slot.wave F C).toNat ≤ x ∧
          x < (gAddr5 st.slot.wave F C).toNat + 4 * cnt
      · exact (hdata x hin.1 hin.2).2
      · exact absurd (storeMem_out hin) hx
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := machine_step_mem (inp := inp) b hiss hrel hidle hl hS.lt
    hpc hd hmc (fun w' ic' vm' hf' hdw' hvl' hvm' hvs'' => by
      rw [hf] at hf'
      cases hf'
      exact h1) h2 hiss'
    (by rw [h3, issuePost_sleep]; exact hidle.sleep)
    (by rw [h3, issuePost_trap]; exact hidle.pend)
    h5 hcode
  refine ⟨u, u1, by rw [u2, h3], u4, u5, u6, ?_, ?_, ?_, ?_⟩
  · rw [u3, h4]
  · rw [u3, h5]
  · rw [u3]; exact h6
  · rw [u3]; exact hfl.trans h7

end RjIsa.Logic.Cdna5.MemLift
