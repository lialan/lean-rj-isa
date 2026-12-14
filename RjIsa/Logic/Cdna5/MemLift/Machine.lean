-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.Load
import RjIsa.Logic.Cdna5.Auto.Step

/-!
# One gfx1250 machine step of a memory instruction

`machine_step_mem`: a memory issue that finishes at once (`memIssueAll … = .done`, nothing
cancelled) is one step of the wave machine, the code still loaded. `machine_step_sload`: the
step of a scalar load, whose SGPRs `D ..` get the little-endian words of the backing at its
address, the backing, layout and script kept and the wait counters back to their values (KMcnt
acquired and released at the completion).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.MemLift

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem
open RjIsa.Verify.MachineMem (Scripted DataOk)

variable {inp : Inputs}

/-! ## The clock view and a plain issue -/

theorem applyWrite_cu (s : WaveState cfg) (x : CuView) (w : Write) :
    applyWrite { s with cu := x } w = { applyWrite s w with cu := x } := by
  cases w with
  | bits y m v => cases y <;> rfl
  | error e => rfl
  | clearError => rfl

theorem applyWrites_cu (s : WaveState cfg) (x : CuView) (ws : List Write) :
    applyWrites { s with cu := x } ws = { applyWrites s ws with cu := x } := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    show applyWrites (applyWrite { s with cu := x } w) ws =
      { applyWrites (applyWrite s w) ws with cu := x }
    rw [applyWrite_cu]
    exact ih _

/-- A plain issue commutes with the clock view of the inputs. -/
theorem issuePost_cuSet (s : WaveState cfg) (x : CuView) (ws : List Write) (n : Nat) :
    issuePost { s with cu := x } ws n = { issuePost s ws n with cu := x } := by
  have h : issuePre { s with cu := x } = { issuePre s with cu := x } := rfl
  unfold issuePost
  rw [h, applyWrites_cu]
  rfl

/-- A plain issue commutes with the clock view of the inputs. -/
theorem issuePost_withClocks (k : EnvCursor) (s : WaveState cfg) (ws : List Write) (n : Nat) :
    withClocks inp k (issuePost s ws n) = issuePost (withClocks inp k s) ws n := by
  have e : issuePost (withClocks inp k s) ws n =
      { issuePost s ws n with cu := (withClocks inp k s).cu } := issuePost_cuSet s _ ws n
  rw [e]
  have hc : (issuePost s ws n).cu = s.cu := issuePost_cu s ws n
  simp only [withClocks, hc]

/-! ## The machine step of a finished memory issue -/

/-- `Verify.MachineCdna5Mem.step_mem_done` with the trap entries and the clock cursor. -/
theorem step_mem_done' {st : Isa.cdna5.State cfg} {w : Array (BitVec 32)} {ic : ICache} {vm : Vm}
    {d : Decode.Cdna5.DecodedInst} {k : Nat} {dn : Mem.Issue.Done cfg}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hi : Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
      .ok (.done dn))
    (hc : dn.fx.cancelled = false) :
    (Isa.cdna5.step Table.forms5 inp st).1.slot.wave = dn.post ∧
      (Isa.cdna5.step Table.forms5 inp st).2 = .live ∧
      (Isa.cdna5.step Table.forms5 inp st).1.slot.retained = none ∧
      (Isa.cdna5.step Table.forms5 inp st).1.cu.mem = dn.mem ∧
      (Isa.cdna5.step Table.forms5 inp st).1.slot.obs.trapEntries = st.slot.obs.trapEntries ∧
      (Isa.cdna5.step Table.forms5 inp st).1.cu.cursor = st.cu.cursor := by
  rw [Isa.step_issue hh hrel hret hrun hp hsl]
  have hd' : Machine.Cdna5.decode w = .ok (d, k) := hd
  simp only [Isa.issue, Verify.MachineCdna5Step.preIssue_none st.slot hpend, hf, hd', hm,
    ↓reduceIte, hi, doneStatus, hc, Bool.false_eq_true]
  refine ⟨trivial, trivial, hret, trivial, ?_, trivial⟩
  split <;> rfl

/-- The fetch at word `k` of loaded code: the window decodes as the code from `k`, and the address
space keeps its layout, bytes and script. -/
theorem fetch_decode {b : BitVec 64} {code : Array (BitVec 32)} {st : Isa.cdna5.State cfg}
    {k n : Nat} {d : Decode.Cdna5.DecodedInst} (hl : Loaded b code st) (hk : k < code.size)
    (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n)) :
    ∃ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) ∧
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) ∧
      vm.layout = st.cu.mem.vm.layout ∧ vm.mem = st.cu.mem.vm.mem ∧ vm.script = st.cu.mem.vm.script := by
  obtain ⟨ic', vm', hf, hly, hmm⟩ := fetch_loaded hl hk
  rw [← hpc] at hf
  have hdc := Decode.Cdna5.decode_consumed (Decode.Cdna5.decode_eq_some.mpr hd)
  have hsz : (code.extract k code.size).size = code.size - k := by simp
  have hw' := MachineLift.window_take (b := b.toNat) (k := k) (n := n) rfl hl.words
    (by have := hdc.2.1; simp only [Decode.Cdna5.maxWords] at this; omega) (by omega)
  rw [← hpc] at hw'
  exact ⟨_, ic', vm', hf, Decode.Cdna5.decodeWindow_congr hd hw', hly, hmm,
    (Verify.MachineMem.sl_fetch hf).1⟩

/-- **A finished memory issue is one machine step.** A wave that can issue at word `k` of loaded
code, whose instruction is a memory class whose issue finishes (`memIssueAll … = .done dn`, not
cancelled) with a post-state that can issue and the bytes and layout kept, steps to `dn.post`
and `dn.mem`, the code still loaded. -/
theorem machine_step_mem (b : BitVec 64) {code : Array (BitVec 32)} {st : Isa.cdna5.State cfg}
    {k n : Nat} {d : Decode.Cdna5.DecodedInst} {dn : Mem.Issue.Done cfg}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hk : k < code.size) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hi : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn))
    (hc : dn.fx.cancelled = false) (hiss' : RjIsa.Step.issuable dn.post = true)
    (hsl' : dn.post.sleep.cycles = 0) (hpt' : dn.post.trap.pendingMemoryTrap = .none)
    (hly : dn.mem.vm.layout = st.cu.mem.vm.layout) (hcode : ∀ j (h : j < code.size),
      MachineLift.wordAt dn.mem.vm.mem (b.toNat + 4 * j) = code[j]) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧ u.slot.wave = dn.post ∧
      u.cu.mem = dn.mem ∧ u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u := by
  obtain ⟨w, ic, vm, hf, hdw, hvl, hvm, hvs⟩ := fetch_decode hl hk hpc hd
  have hrun : st.slot.wave.run = .running := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq] at hiss; exact hiss.1
  have hp : st.slot.wave.debugPaused = false := by
    simp only [RjIsa.Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hiss
    exact hiss.2
  have hh : st.slot.wave.isHalted = false := WavePilot.isHalted_of_issuable hiss
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := step_mem_done' (inp := inp) hh hrel hidle.ret hrun hp
    hidle.sleep hidle.pend hf hdw hm (hi w ic vm hf hdw hvl hvm hvs) hc
  refine ⟨(Isa.cdna5.step Table.forms5 inp st).1, ?_, h1, h4, h6, ⟨h3, ?_, ?_⟩, ?_⟩
  · rw [mmachine_step, toLogic_of_snd h2]
    exact toLogic_live h5 (by rw [h1]; exact MachineWave.runnable_of_issuable hiss')
  · rw [h1]; exact hsl'
  · rw [h1]; exact hpt'
  · refine ⟨hl.fit, fun j hj => ?_, ?_⟩
    · show MachineLift.wordAt (Isa.cdna5.step Table.forms5 inp st).1.cu.mem.vm.mem _ = _
      rw [h4]; exact hcode j hj
    · show MachineLift.CodeLines (Isa.cdna5.step Table.forms5 inp st).1.cu.mem.vm.layout _ _
      rw [h4, hly]; exact hl.lines

/-! ## Scalar loads -/

theorem handsOverTensor_memForm {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {b : Mem.Cdna5.MemFn} {s : WaveState cfg} {q : Mem.Cdna5.MemRequest}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name b))
    (hb : (ExceptT.run (b cfg (Step.Cdna5.instOfDecoded d))).run (readLoc (Mem.Cdna5.lockedPre s)) =
      .ok { result := { writes := [] }, req := some q })
    (hq : ∀ t, q ≠ .tensor t) :
    Machine.Cdna5.handsOverTensor cfg Table.forms5 w s = false := by
  have hcls : (Step.Cdna5.instOfDecoded d).cls = d.cls := rfl
  unfold Machine.Cdna5.handsOverTensor
  rw [hd]
  simp only [hcls, hform, Option.bind_some, formRequest_memForm hb]
  split
  · rename_i t h
    cases h
    exact absurd rfl (hq t)
  · rfl

theorem memIssueAll_sload {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {n D : Nat} {mt : Mtype} {Af : (Loc → BitVec 64) → BitVec 64} {vt : Variant}
    {s : WaveState cfg} {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Smem.load n 4 false)))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (htok : kmTok vt.info.tokens = true)
    (hbody : ∀ g, (ExceptT.run (Mem.Cdna5.Smem.load n 4 false cfg
      (Step.Cdna5.instOfDecoded d))).run g =
        .ok { result := { writes := [] }, req := some (.scalar (sloadReq D n mt (Af g))) })
    (hD : ownsSgpr cfg D n = true) (hn : n ≤ 16)
    (hA : (Af (readLoc s)).toNat + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ x, (Af (readLoc s)).toNat ≤ x → x < (Af (readLoc s)).toNat + 4 * n →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes)
    (hkm : s.wait.kmcnt.toNat < 30) (hlg : s.wait.lgkmcnt.toNat < 62) :
    ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧
      dn.post = issuePost s (loadW m.vm.mem.get D n (Af (readLoc s))) k ∧
      dn.mem.vm.mem = m.vm.mem ∧ dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      Verify.AccessLog.LogExt m.vm dn.mem.vm
        (Verify.AccessLog.transferKeys m.vm.layout.pageBytes .read (Af (readLoc s)).toNat
          (4 * n)) := by
  have ht : Machine.Cdna5.handsOverTensor cfg Table.forms5 w s = false :=
    handsOverTensor_memForm hd hform (hbody _) (fun _ h => by cases h)
  rw [Verify.MachineCdna5Mem.memIssueAll_of_not_tensor _ ht]
  exact memIssue_sload hd hsz hform hmeta htok hbody hD hn hA hdata hs hp hkm hlg

theorem okWrite_sgpr {i : Nat} (h : (Cell.sgpr i).InBounds cfg) (v : BitVec 32) :
    Auto.okWrite (.word (.sgpr i) v) = true := by
  simp [Auto.okWrite, Write.word, h]

theorem plainW_loadW (f : Nat → BitVec 8) {D n : Nat} (A : BitVec 64)
    (h : ∀ i < n, (Cell.sgpr (D + i)).InBounds cfg) : Auto.PlainW (loadW f D n A) := by
  intro w hw
  simp only [loadW, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  exact okWrite_sgpr (h i hi) _

/-- **The machine step of a scalar load** (`s_load_b32/b64/b96/b128` into SGPRs, a decoded form
of `Smem.load`): the SGPRs `D ..` get the little-endian words of the backing at the address; the
backing, the layout and the script stay; the wait counters come back (KMcnt acquired, then
released at the completion). -/
theorem machine_step_sload (b : BitVec 64) {code : Array (BitVec 32)} {st : Isa.cdna5.State cfg}
    {k n D cnt : Nat} {name : String} {mt : Mtype} {Af : (Loc → BitVec 64) → BitVec 64}
    {vt : Variant} {d : Decode.Cdna5.DecodedInst}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hk : k < code.size) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Smem.load cnt 4 false)))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (htok : kmTok vt.info.tokens = true)
    (hbody : ∀ g, (ExceptT.run (Mem.Cdna5.Smem.load cnt 4 false cfg
      (Step.Cdna5.instOfDecoded d))).run g =
        .ok { result := { writes := [] }, req := some (.scalar (sloadReq D cnt mt (Af g))) })
    (hD : ownsSgpr cfg D cnt = true) (hcnt : cnt ≤ 16)
    (hb : ∀ i < cnt, (Cell.sgpr (D + i)).InBounds cfg)
    (hA : (Af (readLoc st.slot.wave)).toNat + 4 * cnt ≤ 2 ^ 64)
    (hdata : ∀ x, (Af (readLoc st.slot.wave)).toNat ≤ x →
      x < (Af (readLoc st.slot.wave)).toNat + 4 * cnt → DataOk st.cu.mem.vm.layout .read x)
    (hs : Scripted st.cu.mem.vm)
    (hkm : st.slot.wave.wait.kmcnt.toNat < 30) (hlg : st.slot.wave.wait.lgkmcnt.toNat < 62) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      u.slot.wave = issuePost st.slot.wave
        (loadW st.cu.mem.vm.mem.get D cnt (Af (readLoc st.slot.wave))) n ∧
      u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
      Scripted u.cu.mem.vm ∧
      Verify.AccessLog.LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.transferKeys st.cu.mem.vm.layout.pageBytes .read
          (Af (readLoc st.slot.wave)).toNat (4 * cnt)) := by
  have hpw := plainW_loadW st.cu.mem.vm.mem.get (Af (readLoc st.slot.wave)) hb
  have hpg : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  -- the issue on the fetched address space
  have key : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn) ∧ dn.fx.cancelled = false ∧
        dn.post = issuePost st.slot.wave
          (loadW st.cu.mem.vm.mem.get D cnt (Af (readLoc st.slot.wave))) n ∧
        dn.mem.vm.mem = st.cu.mem.vm.mem ∧ dn.mem.vm.layout = st.cu.mem.vm.layout ∧
        Scripted dn.mem.vm ∧
        Verify.AccessLog.LogExt vm dn.mem.vm
          (Verify.AccessLog.transferKeys st.cu.mem.vm.layout.pageBytes .read
            (Af (readLoc st.slot.wave)).toNat (4 * cnt)) := by
    intro w ic vm hf hdw hvl hvm hvs
    have hs' : Scripted vm := fun j => by
      show vm.script j = _
      rw [hvs]; exact hs j
    obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := memIssueAll_sload (m := { st.cu.mem with vm })
      hdw hsz hform hmeta htok hbody hD hcnt hA
      (fun x h1 h2 => by show DataOk vm.layout .read x; rw [hvl]; exact hdata x h1 h2) hs'
      (by show 0 < vm.layout.pageBytes; rw [hvl]; exact hpg) hkm hlg
    refine ⟨dn, h1, h2, ?_, ?_, ?_, h6, ?_⟩
    · rw [h3]; show issuePost _ (loadW vm.mem.get _ _ _) _ = _; rw [hvm]
    · rw [h4]; exact hvm
    · rw [h5]; exact hvl
    · have e : vm.layout.pageBytes = st.cu.mem.vm.layout.pageBytes := by rw [hvl]
      exact e ▸ h7
  obtain ⟨w, ic, vm, hf, hdw, hvl, hvm, hvs⟩ := fetch_decode hl hk hpc hd
  obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := key w ic vm hf hdw hvl hvm hvs
  have hfl : Verify.AccessLog.LogExt st.cu.mem.vm vm [] :=
    Verify.AccessLog.fetch_lines_log hl.fit hl.lines hk (by rw [← hpc]; exact hf)
  have hiss' : RjIsa.Step.issuable dn.post = true := by
    rw [h3, issuable_issuePost n (Auto.status_applyWrites hpw _ (.inl rfl))
      (Auto.status_applyWrites hpw _ (.inr (.inl rfl)))
      (Auto.status_applyWrites hpw _ (.inr (.inr rfl)))]
    exact hiss
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := machine_step_mem (inp := inp) b hiss hrel hidle hl hk hpc
    hd hm (fun w' ic' vm' hf' hdw' hvl' hvm' hvs' => by
      rw [hf] at hf'
      cases hf'
      exact h1) h2 hiss'
    (by rw [h3, issuePost_sleep]; exact hidle.sleep)
    (by rw [h3, issuePost_trap]; exact hidle.pend)
    h5 (fun j hj => by rw [h4]; exact hl.words j hj)
  refine ⟨u, u1, by rw [u2, h3], u4, u5, u6, ?_, ?_, ?_, ?_⟩
  · rw [u3, h4]
  · rw [u3, h5]
  · rw [u3]; exact h6
  · rw [u3]; exact hfl.trans h7

end RjIsa.Logic.Cdna5.MemLift
