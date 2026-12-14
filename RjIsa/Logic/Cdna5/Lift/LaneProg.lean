-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneStore

/-!
# Machine-level programs with per-lane stores

A program layer beside the library's `MemLift.MProg`: an instruction (`LI`) is an `MI` (ALU
issue, wait, scalar load, uniform store, CMPX issue, `S_CBRANCH_EXECZ`) or a per-lane global
store (`LI.lstore`, `machine_step_lstore`). `lrun` is the exit wave and bytes, `lacc` the data
accesses (one per EXEC lane for a per-lane store), `LCond` the run-time conditions (the uniform
store's `MI.cond`; for a per-lane store, `LaneAsc`: its EXEC lanes ascend).

`lrun_reach` is `MemLift.mrun_reach` for these programs: from the run invariant `MInv` at word `k`,
a program that covers the code (`LOk`), whose targets the counters satisfy (`LTargetsOk`), whose
conditions hold and whose accesses complete, the machine region runs to its exit, where the wave
with the inputs' clocks and the bytes are `lrun`'s and the run invariant holds again.
`lrun_frame`: a cell outside the footprint (`LFpOk`) keeps its value.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Logic
open RjIsa.Logic.Cdna5 (Idle Loaded mmachine mregion issuePost readCell_issuePost_of)
open RjIsa.Logic.Cdna5.MemLift
open RjIsa.Logic.Examples.Cdna5 (Ready exitTest_at execOf)
open RjIsa.Logic.Cdna5.Auto (InstOkW postW PlainW ready_postW wait_postW pc_postW InstOkX BrOk
  brPost ready_postX ready_brPost wait_brPost readCell_brPost brPost_of_ne brPost_of_eq
  brTarget_end pc_brTaken)
open RjIsa.Verify.MachineMem (Scripted DataOk mem_lanesOf)
open RjIsa.Verify.AccessLog (LogKey LogExt transferKeys laneKeys)

-- Generic over the wave's register counts (`Gfx1250Regs`); the launch supplies its own.
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


variable {inp : Inputs}

/-! ## Programs -/

/-- An instruction of a machine-level program with per-lane stores. -/
inductive LI where
  /-- An instruction of the library's machine-level programs. -/
  | mi (i : MI)
  /-- A global store of `cnt` dwords from `v[R ..]` at SADDR `s[S:S+1]` plus the VGPR offset
  `v[V]` (per lane) times `sc` plus `ioff`. -/
  | lstore (n cnt S V R sc : Nat) (ioff : BitVec 64)

/-- A machine-level program with per-lane stores. -/
abbrev LProg := List LI

/-- The wave after the instruction (a branch: its post-state). -/
def LI.wave : LI → WaveState cfg → Bytes → WaveState cfg
  | .mi i, s, M => i.wave s M
  | .lstore n .., s, _ => issuePost s [] n

/-- The bytes after the instruction. -/
def LI.mem : LI → WaveState cfg → Bytes → Bytes
  | .mi i, s, M => i.mem s M
  | .lstore _ cnt S V R sc ioff, s, M =>
    lstoreMem M (execOf s) (laneAddrs s S V sc ioff) (4 * cnt) (laneByte s R)

/-- The data accesses of the instruction: a per-lane store's EXEC lanes, in lane order. -/
def LI.acc : LI → WaveState cfg → List DataAccess
  | .mi i, s => i.acc s
  | .lstore _ cnt S V _ sc ioff, s =>
    (Lanes.lanesOf (execOf s).toNat 32).map fun l => ⟨.write, laneAddr s S V sc ioff l, 4 * cnt⟩

/-- The run-time condition of the instruction: a per-lane store's EXEC lanes ascend. -/
def LI.cond : LI → WaveState cfg → Prop
  | .mi i, s => i.cond s
  | .lstore _ cnt S V _ sc ioff, s => LaneAsc (execOf s) (laneAddrs s S V sc ioff) (4 * cnt)

/-- The wait target the instruction installs. -/
def LI.target : LI → Option WaitTarget
  | .mi i => i.target
  | .lstore .. => none

/-- The exit state of a program: a taken branch ends it. -/
def lrun : LProg → WaveState cfg × Bytes → WaveState cfg × Bytes
  | [], x => x
  | .mi (.brz n j) :: P, (s, M) =>
    if execOf s = 0 then (brPost s n j, M) else lrun P (brPost s n j, M)
  | .mi (.alu n W g) :: P, (s, M) =>
    lrun P ((LI.mi (.alu n W g)).wave s M, (LI.mi (.alu n W g)).mem s M)
  | .mi (.load n D cnt A) :: P, (s, M) =>
    lrun P ((LI.mi (.load n D cnt A)).wave s M, (LI.mi (.load n D cnt A)).mem s M)
  | .mi (.store n cnt S V R ioff C) :: P, (s, M) =>
    lrun P ((LI.mi (.store n cnt S V R ioff C)).wave s M,
      (LI.mi (.store n cnt S V R ioff C)).mem s M)
  | .mi (.xalu n W) :: P, (s, M) =>
    lrun P ((LI.mi (.xalu n W)).wave s M, (LI.mi (.xalu n W)).mem s M)
  | .lstore n cnt S V R sc ioff :: P, (s, M) =>
    lrun P ((LI.lstore n cnt S V R sc ioff).wave s M, (LI.lstore n cnt S V R sc ioff).mem s M)

/-- The data accesses of a program's run. -/
def lacc : LProg → WaveState cfg × Bytes → List DataAccess
  | [], _ => []
  | .mi (.brz n j) :: P, (s, M) => if execOf s = 0 then [] else lacc P (brPost s n j, M)
  | .mi (.alu n W g) :: P, (s, M) =>
    (LI.mi (.alu n W g)).acc s ++
      lacc P ((LI.mi (.alu n W g)).wave s M, (LI.mi (.alu n W g)).mem s M)
  | .mi (.load n D cnt A) :: P, (s, M) =>
    (LI.mi (.load n D cnt A)).acc s ++
      lacc P ((LI.mi (.load n D cnt A)).wave s M, (LI.mi (.load n D cnt A)).mem s M)
  | .mi (.store n cnt S V R ioff C) :: P, (s, M) =>
    (LI.mi (.store n cnt S V R ioff C)).acc s ++
      lacc P ((LI.mi (.store n cnt S V R ioff C)).wave s M,
        (LI.mi (.store n cnt S V R ioff C)).mem s M)
  | .mi (.xalu n W) :: P, (s, M) =>
    (LI.mi (.xalu n W)).acc s ++ lacc P ((LI.mi (.xalu n W)).wave s M, (LI.mi (.xalu n W)).mem s M)
  | .lstore n cnt S V R sc ioff :: P, (s, M) =>
    (LI.lstore n cnt S V R sc ioff).acc s ++
      lacc P ((LI.lstore n cnt S V R sc ioff).wave s M, (LI.lstore n cnt S V R sc ioff).mem s M)

/-- **The log keys of the instruction** on the wave `s`, on pages of `pb` bytes: `MI.keys`; a
per-lane store's lane-ordered runs (`Verify.AccessLog.laneKeys`). -/
def LI.keys (pb : Nat) : LI → WaveState cfg → List LogKey
  | .mi i, s => i.keys pb s
  | .lstore _ cnt S V _ sc ioff, s => laneKeys pb .write (execOf s) (laneAddrs s S V sc ioff) (4 * cnt)

/-- **The log keys of a program's run**, instruction by instruction (a taken branch ends it). -/
def lkeys (pb : Nat) : LProg → WaveState cfg × Bytes → List LogKey
  | [], _ => []
  | .mi (.brz n j) :: P, (s, M) => if execOf s = 0 then [] else lkeys pb P (brPost s n j, M)
  | i :: P, (s, M) => i.keys pb s ++ lkeys pb P (i.wave s M, i.mem s M)

/-- The run-time conditions of a program's run. -/
def LCond : LProg → WaveState cfg × Bytes → Prop
  | [], _ => True
  | .mi (.brz n j) :: P, (s, M) => execOf s = 0 ∨ LCond P (brPost s n j, M)
  | .mi (.alu n W g) :: P, (s, M) =>
    (LI.mi (.alu n W g)).cond s ∧
      LCond P ((LI.mi (.alu n W g)).wave s M, (LI.mi (.alu n W g)).mem s M)
  | .mi (.load n D cnt A) :: P, (s, M) =>
    (LI.mi (.load n D cnt A)).cond s ∧
      LCond P ((LI.mi (.load n D cnt A)).wave s M, (LI.mi (.load n D cnt A)).mem s M)
  | .mi (.store n cnt S V R ioff C) :: P, (s, M) =>
    (LI.mi (.store n cnt S V R ioff C)).cond s ∧
      LCond P ((LI.mi (.store n cnt S V R ioff C)).wave s M,
        (LI.mi (.store n cnt S V R ioff C)).mem s M)
  | .mi (.xalu n W) :: P, (s, M) =>
    (LI.mi (.xalu n W)).cond s ∧ LCond P ((LI.mi (.xalu n W)).wave s M, (LI.mi (.xalu n W)).mem s M)
  | .lstore n cnt S V R sc ioff :: P, (s, M) =>
    (LI.lstore n cnt S V R sc ioff).cond s ∧
      LCond P ((LI.lstore n cnt S V R sc ioff).wave s M, (LI.lstore n cnt S V R sc ioff).mem s M)

/-- Every wait target the program installs is satisfied by the counters `w`. -/
def LTargetsOk (w : WaitCounters) : LProg → Prop
  | [] => True
  | i :: P => (i.target.all fun t => t.satisfied w) = true ∧ LTargetsOk w P

/-- The per-lane global store at word `k`: `StoreOkL` with the SADDR `S`, the VGPR offset `V`,
the data `R`, the scale `sc` and the offset field `ioff`. -/
def LStoreAt (b : BitVec 64) (code : Array (BitVec 32)) (k n cnt S V R sc : Nat)
    (ioff : BitVec 64) : Prop :=
  ∃ F, StoreOkL b code k n cnt F ∧ F.saddr = S ∧ F.vaddr = V ∧ F.vsrc = R ∧ scaleOf F cnt = sc ∧
    Mem.Cdna5.Flat.signedIoffset F = ioff

/-- **A per-lane global store** `global_store_b32/b64 v[V], v[R ..], s[S:S+1] offset:ioff
[scale_offset]` (SADDR, per-lane VGPR offset), in the form a proof closes by evaluation. -/
theorem lstoreAt_of {b : BitVec 64} {code : Array (BitVec 32)} {k n cnt S V R sc : Nat}
    {ioff : BitVec 64} {d : Decode.Cdna5.DecodedInst} {name : String}
    (hk : k < code.size)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name ((gstoreSpec name cnt).body {})))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.global, [.storecnt]))
    (hcnt : cnt = 1 ∨ cnt = 2) (hF : SaddrOkL (Mem.Cdna5.Flat.Fields.ofWords d.words))
    (hoV : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords d.words).vaddr 1 = true)
    (hoR : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords d.words).vsrc cnt = true)
    (hS : (Mem.Cdna5.Flat.Fields.ofWords d.words).saddr = S)
    (hV : (Mem.Cdna5.Flat.Fields.ofWords d.words).vaddr = V)
    (hR : (Mem.Cdna5.Flat.Fields.ofWords d.words).vsrc = R)
    (hsc : scaleOf (Mem.Cdna5.Flat.Fields.ofWords d.words) cnt = sc)
    (hI : Mem.Cdna5.Flat.signedIoffset (Mem.Cdna5.Flat.Fields.ofWords d.words) = ioff) :
    LStoreAt b code k n cnt S V R sc ioff := by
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
    hS, hV, hR, hsc, hI⟩

/-- The program covers the code from word `k`. -/
def LOk (b : BitVec 64) (code : Array (BitVec 32)) : Nat → LProg → Prop
  | k, [] => k = code.size
  | k, .mi (.alu n W g) :: P => InstOkW b code k n W g ∧ LOk b code (k + n) P
  | k, .mi (.load n D cnt A) :: P => LoadOk b code k n D cnt A ∧ LOk b code (k + n) P
  | k, .mi (.store n cnt S V R ioff _) :: P =>
    StoreAt b code k n cnt S V R ioff ∧ LOk b code (k + n) P
  | k, .mi (.xalu n W) :: P => InstOkX b code k n W ∧ LOk b code (k + n) P
  | k, .mi (.brz n j) :: P => BrOk b code k n j ∧ LOk b code (k + n) P
  | k, .lstore n cnt S V R sc ioff :: P =>
    LStoreAt b code k n cnt S V R sc ioff ∧ LOk b code (k + n) P

/-! ## The run -/

/-- **The machine run of a program with per-lane stores.** From a state meeting the run invariant
at word `k`, whose program covers the code, whose conditions hold and whose accesses complete,
the machine region runs to its exit, where the wave with the inputs' clocks and the backing's
bytes are the program's exit state, and the run invariant holds there. -/
theorem lrun_reach_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} (hs : code.size < 2 ^ 32)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vscnt.toNat < 63)
    (Pr : Isa.cdna5.State cfg → Prop) :
    ∀ (P : LProg) (k : Nat) (st : Isa.cdna5.State cfg) (s : WaveState cfg) (M : Bytes),
      LOk b code k P → LTargetsOk w0 P → MInv inp b code w0 L st s M →
      s.pc = b + BitVec.ofNat 64 (4 * k) → LCond P (s, M) →
      (∀ a ∈ lacc P (s, M), AccessOk L a) →
      ∃ u, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
          ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
        MInv inp b code w0 L u (lrun P (s, M)).1 (lrun P (s, M)).2 ∧
        LogExt st.cu.mem.vm u.cu.mem.vm (lkeys L.pageBytes P (s, M))
  | [], k, st, s, M, hP, _, hJ, hpc, _, _ => by
    have hk : k = code.size := hP
    subst hk
    refine ⟨st, Reach.of_ex ?_, hJ, LogExt.refl _⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code code.size hpc (Nat.le_refl _) hs]
    simp
  | .mi (.alu n W g) :: P, k, st, s, M, ⟨⟨hk, hI⟩, hP⟩, ⟨htg, hT⟩, hJ, hpc, ⟨_, hcP⟩, hacc => by
    have hsat : (g.all fun t => t.satisfied s.wait) = true := by rw [hJ.wait]; exact htg
    obtain ⟨hpl, hst⟩ := hI s hJ.ready hsat hpc
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ := RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst hJ.wave
      hJ.ready.iss hJ.idle hJ.loaded
    have hJ' : MInv inp b code w0 L u (postW s (W s) n g) M :=
      ⟨h2, by rw [h6]; exact hJ.mem, ready_postW n g hJ.ready hpl,
        by rw [wait_postW]; exact hJ.wait,
        h3, h4, fun j => by rw [h7]; exact hJ.script j, by rw [h5]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3⟩ := lrun_reach_log hrel hs hroom Pr P (k + n) u _ M hP hT hJ'
      (pc_postW b (W s) n g hpc) hcP
      (fun a ha => hacc a (List.mem_append_right _ ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, hlg.trans hv3⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hk) hs]
    simp [Nat.ne_of_lt hk]
  | .mi (.load n D cnt A) :: P, k, st, s, M, ⟨hL, hP⟩, ⟨_, hT⟩, hJ, hpc, ⟨_, hcP⟩, hacc => by
    obtain ⟨d, name, mt, vt, hd, hsz, hm, hform, hmeta, htok, hbody⟩ := hL.spec
    have hraw : A (readLoc st.slot.wave) = A (readLoc s) := by
      rw [← hJ.wave]
      exact hL.cells _ _ fun x => by
        show (st.slot.wave.readCell x).setWidth 64 =
          ((withClocks inp st.cu.cursor st.slot.wave).readCell x).setWidth 64
        rw [readCell_withClocks]
    have ha : AccessOk L ⟨.read, A (readLoc s), 4 * cnt⟩ :=
      hacc _ (List.mem_append_left _ (List.mem_singleton_self _))
    have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hJ.loaded.fit
    have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
      rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hJ.wave, hpc,
        pc_toNat hfit (Nat.le_of_lt hL.lt)]
    have hw : st.slot.wave.wait = w0 := by rw [← hJ.wait, ← hJ.wave]; rfl
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, hlg⟩ := machine_step_sload (inp := inp) b
      (by rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hJ.wave];
          exact hJ.ready.iss)
      (hrel _) hJ.idle hJ.loaded hL.lt hpc' hd hsz hm hform hmeta htok hbody hL.owns hL.small
      hL.inb (by rw [hraw]; exact ha.1)
      (fun x h1 h2 => by
        rw [hJ.layout]
        rw [hraw] at h1 h2
        have := ha.2 (x - (A (readLoc s)).toNat) (show _ < 4 * cnt by omega)
        simp only at this
        rwa [show (A (readLoc s)).toNat + (x - (A (readLoc s)).toNat) = x by omega] at this)
      hJ.script (by rw [hw]; exact hroom.1) (by rw [hw]; exact hroom.2.1)
    have hpw := plainW_loadW M (A (readLoc s)) hL.inb
    have hpost : withClocks inp u.cu.cursor u.slot.wave =
        issuePost s (loadW M D cnt (A (readLoc s))) n := by
      rw [h2, h3, issuePost_withClocks, hJ.wave, hraw, hJ.mem]
    have hJ' : MInv inp b code w0 L u (issuePost s (loadW M D cnt (A (readLoc s))) n) M :=
      ⟨hpost, by rw [h6]; exact hJ.mem, RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready hpw,
        by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8, by rw [h7]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3⟩ := lrun_reach_log hrel hs hroom Pr P (k + n) u _ M hP hT hJ'
      (Examples.Cdna5.post_pc b _ n hpc) hcP
      (fun a ha => hacc a (List.mem_append_right _ ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, by rw [hJ.layout, hraw] at hlg; exact hlg.trans hv3⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hL.lt) hs]
    simp [Nat.ne_of_lt hL.lt]
  | .mi (.store n cnt S V R ioff C) :: P, k, st, s, M, ⟨⟨F, hS, hFS, hFV, hFR, hFI⟩, hP⟩,
      ⟨_, hT⟩, hJ, hpc, ⟨hc, hcP⟩, hacc => by
    have ha : AccessOk L ⟨.write, stAddr s S C ioff, 4 * cnt⟩ :=
      hacc _ (List.mem_append_left _ (List.mem_singleton_self _))
    have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hJ.loaded.fit
    have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
      rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hJ.wave, hpc,
        pc_toNat hfit (Nat.le_of_lt hS.lt)]
    have hw : st.slot.wave.wait = w0 := by rw [← hJ.wait, ← hJ.wave]; rfl
    have hrc : ∀ x, st.slot.wave.readCell x = s.readCell x := fun x => by
      rw [← hJ.wave, readCell_withClocks]
    have hex : st.slot.wave.execMask = execOf s := by
      rw [show execOf s = s.execMask from Vint.execMaskP_readLoc s, ← hJ.wave]; rfl
    have haddr : gAddr5 st.slot.wave F C = stAddr s S C ioff := by
      simp only [gAddr5, stAddr, gAddr, hrc, hFS, hFI]
    have hlb : laneByte st.slot.wave F.vsrc = laneByte s R := by
      funext l j
      simp only [laneByte, hrc, hFR]
    have hm : st.slot.wave.vgprMsbMode = 0 := by
      have := hJ.ready.bank
      rw [← hJ.wave] at this
      exact this
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, hlg⟩ := machine_step_gstore (inp := inp) b
      (by rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hJ.wave];
          exact hJ.ready.iss)
      (hrel _) hJ.idle hJ.loaded hS hpc' hm
      (fun l hl he => by
        rw [hrc, hFV]
        exact hc l hl (by rw [← hex]; exact he))
      (by rw [haddr]; exact ha.1)
      (fun x h1 h2 => by
        rw [hJ.layout]
        rw [haddr] at h1 h2
        have := ha.2 (x - (stAddr s S C ioff).toNat) (show _ < 4 * cnt by omega)
        simp only at this
        rwa [show (stAddr s S C ioff).toNat + (x - (stAddr s S C ioff).toNat) = x by omega]
          at this)
      hJ.script (by rw [hw]; exact hroom.2.2)
    have hpost : withClocks inp u.cu.cursor u.slot.wave = issuePost s [] n := by
      rw [h2, h3, issuePost_withClocks, hJ.wave]
    have hJ' : MInv inp b code w0 L u (issuePost s [] n)
        (storeMem M (execOf s) (stAddr s S C ioff).toNat (4 * cnt) (laneByte s R)) :=
      ⟨hpost, by rw [h6, hJ.mem, hex, haddr, hlb],
        RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready (fun _ h => by cases h),
        by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8, by rw [h7]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3⟩ := lrun_reach_log hrel hs hroom Pr P (k + n) u _ _ hP hT hJ'
      (Examples.Cdna5.post_pc b _ n hpc) hcP
      (fun a ha => hacc a (List.mem_append_right _ ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, by rw [hJ.layout, hex, haddr] at hlg; exact hlg.trans hv3⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hS.lt) hs]
    simp [Nat.ne_of_lt hS.lt]
  | .mi (.xalu n W) :: P, k, st, s, M, ⟨⟨hk, hI⟩, hP⟩, ⟨_, hT⟩, hJ, hpc, ⟨_, hcP⟩, hacc => by
    obtain ⟨hpw, hsh, hst⟩ := hI s hJ.ready hpc
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ := RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst hJ.wave
      hJ.ready.iss hJ.idle hJ.loaded
    have hJ' : MInv inp b code w0 L u (issuePost s (W s) n) M :=
      ⟨h2, by rw [h6]; exact hJ.mem, ready_postX n hJ.ready hpw hsh,
        by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h3, h4,
        fun j => by rw [h7]; exact hJ.script j, by rw [h5]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3⟩ := lrun_reach_log hrel hs hroom Pr P (k + n) u _ M hP hT hJ'
      (Examples.Cdna5.post_pc b _ n hpc) hcP
      (fun a ha => hacc a (List.mem_append_right _ ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, hlg.trans hv3⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hk) hs]
    simp [Nat.ne_of_lt hk]
  | .mi (.brz n j) :: P, k, st, s, M, ⟨hB, hP⟩, ⟨_, hT⟩, hJ, hpc, hc, hacc => by
    have hst := hB.2.2 s hJ.ready hpc
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ := RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst hJ.wave
      hJ.ready.iss hJ.idle hJ.loaded
    have hJ' : MInv inp b code w0 L u (brPost s n j) M :=
      ⟨h2, by rw [h6]; exact hJ.mem, ready_brPost n j hJ.ready,
        by rw [wait_brPost]; exact hJ.wait, h3, h4, fun j => by rw [h7]; exact hJ.script j,
        by rw [h5]; exact hJ.layout⟩
    have hex : (mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp) st = false := by
      rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hB.1) hs]
      simp [Nat.ne_of_lt hB.1]
    by_cases h0 : execOf s = 0
    · have hpcT : (brPost s n j).pc = b + BitVec.ofNat 64 (4 * code.size) := by
        rw [brPost_of_eq n j h0, pc_brTaken, brTarget_end hB hpc]
      refine ⟨u, Reach.next hex h1 (Reach.of_ex ?_), ?_, ?_⟩
      · rw [exitTest_m b code Pr h2, exitTest_at b code code.size hpcT (Nat.le_refl _) hs]
        simp
      · simp only [lrun, h0, ↓reduceIte]; exact hJ'
      · simp only [lkeys, h0, ↓reduceIte]; exact hlg
    · have hpcN : (brPost s n j).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
        rw [brPost_of_ne n j h0]; exact Examples.Cdna5.post_pc b _ n hpc
      obtain ⟨v, hv1, hv2, hv3⟩ := lrun_reach_log hrel hs hroom Pr P (k + n) u _ M hP hT hJ' hpcN
        (hc.resolve_left h0) (fun a ha => hacc a (by simp only [lacc, h0, ↓reduceIte]; exact ha))
      refine ⟨v, Reach.next hex h1 hv1, ?_, ?_⟩
      · simp only [lrun, h0, ↓reduceIte]; exact hv2
      · simp only [lkeys, h0, ↓reduceIte]; exact hlg.trans hv3
  | .lstore n cnt S V R sc ioff :: P, k, st, s, M, ⟨⟨F, hS, hFS, hFV, hFR, hFsc, hFI⟩, hP⟩,
      ⟨_, hT⟩, hJ, hpc, ⟨hc, hcP⟩, hacc => by
    have ha : ∀ l < 32, (execOf s).getLsbD l = true →
        AccessOk L ⟨.write, laneAddr s S V sc ioff l, 4 * cnt⟩ := fun l hl he =>
      hacc _ (List.mem_append_left _ (List.mem_map.2 ⟨l, mem_lanesOf.2 ⟨hl, by
        rw [BitVec.testBit_toNat]; exact he⟩, rfl⟩))
    have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hJ.loaded.fit
    have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
      rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hJ.wave, hpc,
        pc_toNat hfit (Nat.le_of_lt hS.lt)]
    have hw : st.slot.wave.wait = w0 := by rw [← hJ.wait, ← hJ.wave]; rfl
    have hrc : ∀ x, st.slot.wave.readCell x = s.readCell x := fun x => by
      rw [← hJ.wave, readCell_withClocks]
    have hex : st.slot.wave.execMask = execOf s := by
      rw [show execOf s = s.execMask from Vint.execMaskP_readLoc s, ← hJ.wave]; rfl
    have haddr : laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F cnt)
        (Mem.Cdna5.Flat.signedIoffset F) = laneAddrs s S V sc ioff := by
      funext l
      simp only [laneAddrs, laneAddr, hrc, hFS, hFV, hFsc, hFI]
    have hlb : laneByte st.slot.wave F.vsrc = laneByte s R := by
      funext l j
      simp only [laneByte, hrc, hFR]
    have hm : st.slot.wave.vgprMsbMode = 0 := by
      have := hJ.ready.bank
      rw [← hJ.wave] at this
      exact this
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, hlg⟩ := machine_step_lstore (inp := inp) b
      (by rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hJ.wave];
          exact hJ.ready.iss)
      (hrel _) hJ.idle hJ.loaded hS hpc' hm (by rw [hex, haddr]; exact hc)
      (fun l hl he => by rw [haddr]; exact (ha l hl (by rw [← hex]; exact he)).1)
      (fun l hl he x h1 h2 => by
        rw [hJ.layout]
        rw [haddr] at h1 h2
        have := (ha l hl (by rw [← hex]; exact he)).2 (x - laneAddrs s S V sc ioff l)
          (show _ < 4 * cnt by omega)
        simp only at this
        rwa [show (laneAddr s S V sc ioff l).toNat + (x - laneAddrs s S V sc ioff l) = x by
          simp only [laneAddrs] at h1 ⊢; omega] at this)
      hJ.script (by rw [hw]; exact hroom.2.2)
    have hpost : withClocks inp u.cu.cursor u.slot.wave = issuePost s [] n := by
      rw [h2, h3, issuePost_withClocks, hJ.wave]
    have hJ' : MInv inp b code w0 L u (issuePost s [] n)
        (lstoreMem M (execOf s) (laneAddrs s S V sc ioff) (4 * cnt) (laneByte s R)) :=
      ⟨hpost, by rw [h6, hJ.mem, hex, haddr, hlb],
        RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready (fun _ h => by cases h),
        by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8, by rw [h7]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3⟩ := lrun_reach_log hrel hs hroom Pr P (k + n) u _ _ hP hT hJ'
      (Examples.Cdna5.post_pc b _ n hpc) hcP
      (fun a ha => hacc a (List.mem_append_right _ ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, by rw [hJ.layout, hex, haddr] at hlg; exact hlg.trans hv3⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hS.lt) hs]
    simp [Nat.ne_of_lt hS.lt]

/-- `lrun_reach_log` without the log. -/
theorem lrun_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} (hs : code.size < 2 ^ 32)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vscnt.toNat < 63)
    (Pr : Isa.cdna5.State cfg → Prop) (P : LProg) (k : Nat) (st : Isa.cdna5.State cfg)
    (s : WaveState cfg) (M : Bytes) (hP : LOk b code k P) (hT : LTargetsOk w0 P)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k))
    (hc : LCond P (s, M)) (hacc : ∀ a ∈ lacc P (s, M), AccessOk L a) :
    ∃ u, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b code w0 L u (lrun P (s, M)).1 (lrun P (s, M)).2 := by
  obtain ⟨u, h1, h2, -⟩ := lrun_reach_log hrel hs hroom Pr P k st s M hP hT hJ hpc hc hacc
  exact ⟨u, h1, h2⟩

/-! ## Frame -/

/-- Every instruction of the program writes inside the footprint `W`. -/
def LFpOk (W : Cell → Bool) : LProg → Prop
  | [] => True
  | .mi (.alu _ f _) :: P =>
    (∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (f s)) ∧ LFpOk W P
  | .mi (.load _ D cnt _) :: P => (∀ i < cnt, W (.sgpr (D + i)) = true) ∧ LFpOk W P
  | .mi (.store ..) :: P => LFpOk W P
  | .mi (.xalu _ f) :: P =>
    (∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (f s)) ∧ LFpOk W P
  | .mi (.brz ..) :: P => LFpOk W P
  | .lstore .. :: P => LFpOk W P

/-- **The frame of a program with per-lane stores**: a cell outside the footprint keeps its
value. -/
theorem lrun_frame {W : Cell → Bool} (hpc : W .pcLo = true ∧ W .pcHi = true) :
    ∀ (P : LProg) (s : WaveState cfg) (M : Bytes), LFpOk W P → ∀ x, W x = false →
      (lrun P (s, M)).1.readCell x = s.readCell x
  | [], _, _, _, _, _ => rfl
  | .mi (.alu n f g) :: P, s, M, ⟨hf, hP⟩, x, hx => by
    show (lrun P (postW s (f s) n g, M)).1.readCell x = _
    rw [lrun_frame hpc P _ M hP x hx]
    exact readCell_postW s (f s) n g (hf s x hx) (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
  | .mi (.load n D cnt A) :: P, s, M, ⟨hf, hP⟩, x, hx => by
    show (lrun P (issuePost s (loadW M D cnt (A (readLoc s))) n, M)).1.readCell x = _
    rw [lrun_frame hpc P _ M hP x hx]
    refine readCell_issuePost_of s _ n (fun hm => ?_) (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
    obtain ⟨i, hi, rfl⟩ := writeSet_loadW _ _ _ _ hm
    rw [hf i hi] at hx
    cases hx
  | .mi (.store n cnt S V R ioff C) :: P, s, M, hP, x, hx => by
    show (lrun P (issuePost s [] n, _)).1.readCell x = _
    rw [lrun_frame hpc P _ _ hP x hx]
    exact readCell_issuePost_of s [] n (by simp [writeSet])
      (Export.Cdna5.ne_of_footprint hx hpc.1) (Export.Cdna5.ne_of_footprint hx hpc.2)
  | .mi (.xalu n f) :: P, s, M, ⟨hf, hP⟩, x, hx => by
    show (lrun P (issuePost s (f s) n, M)).1.readCell x = _
    rw [lrun_frame hpc P _ M hP x hx]
    exact readCell_issuePost_of s (f s) n (hf s x hx) (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
  | .mi (.brz n j) :: P, s, M, hP, x, hx => by
    have h := readCell_brPost s n j (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
    by_cases h0 : execOf s = 0
    · simp only [lrun, h0, ↓reduceIte]; exact h
    · simp only [lrun, h0, ↓reduceIte]; rw [lrun_frame hpc P _ M hP x hx]; exact h
  | .lstore n cnt S V R sc ioff :: P, s, M, hP, x, hx => by
    show (lrun P (issuePost s [] n, _)).1.readCell x = _
    rw [lrun_frame hpc P _ _ hP x hx]
    exact readCell_issuePost_of s [] n (by simp [writeSet])
      (Export.Cdna5.ne_of_footprint hx hpc.1) (Export.Cdna5.ne_of_footprint hx hpc.2)

end RjIsa.Logic.Cdna5.Lift
