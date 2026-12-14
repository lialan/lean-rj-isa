-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.StoreMachine
import RjIsa.Logic.Cdna5.Auto.Wait
import RjIsa.Logic.Cdna5.Auto.Branch
import RjIsa.Logic.Export.Cdna5.Adapt

/-!
# Machine-level programs with memory

A generated memory proof runs each side as a machine-level program (`MProg`): its plain ALU
instructions and waits (`MI.alu`, through `InstOkW` and `machine_step_alu`), its scalar loads
(`MI.load`, `LoadOk`, `machine_step_sload`) and its global stores (`MI.store`, `StoreAt`,
`machine_step_gstore`). `mrun` is the program's exit wave and bytes, `macc` the data accesses
it makes (each as a `DataAccess` of the state before it) and `MCond` the stores' run-time
condition (the VGPR offset is the program's constant `C` on every EXEC lane).

`mrun_reach`: from an idle, loaded, scripted state whose wait counters satisfy every target the
program installs (`TargetsOk`), whose program covers the code (`MOk`), meets `MCond` and whose
accesses complete (`AccessOk`), the machine region runs to its exit, where the wave (with the
inputs' clocks) and the backing's bytes are `mrun`'s. `mrun_frame`: a cell outside the
program's footprint (`MFpOk`) keeps its value.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.MemLift

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Logic
open RjIsa.Logic.Examples.Cdna5 (Ready region exitTest_at execOf)
open RjIsa.Logic.Cdna5.Auto (InstOkW postW PlainW ready_postW wait_postW pc_postW InstOkX BrOk brPost
  ready_postX ready_brPost wait_brPost readCell_brPost brPost_of_ne brPost_of_eq brTarget_end pc_brTaken readCell_brPost)
open RjIsa.Verify.MachineMem (Scripted DataOk)

variable {inp : Inputs}

/-! ## Accesses -/

/-- The bytes of the data memory: the backing's `get`. -/
abbrev Bytes := Nat → BitVec 8

/-- A data access: its kind, first address and size in bytes. -/
structure DataAccess where
  kind : AccessKind
  addr : BitVec 64
  size : Nat

/-- The access completes on the layout `L`: it ends below `2^64` and every byte is on a data
page (not a code page) of a run that allows its kind. -/
def AccessOk (L : Layout) (a : DataAccess) : Prop :=
  a.addr.toNat + a.size ≤ 2 ^ 64 ∧ ∀ i < a.size, DataOk L a.kind (a.addr.toNat + i)

/-! ## Address terms -/

/-- A scalar memory address: the dword-aligned base `hi:lo` plus the dword-aligned offset. -/
def smemAddr (lo hi : BitVec 32) (off : Int) : BitVec 64 :=
  (pack hi lo &&& ~~~(BitVec.ofNat 64 3)) + (BitVec.ofInt 64 off &&& ~~~(BitVec.ofNat 64 3))

/-- A global address: SADDR `hi:lo` plus the sign-extended VGPR offset plus the offset field. -/
def gAddr (lo hi voff : BitVec 32) (ioff : BitVec 64) : BitVec 64 :=
  pack hi lo + voff.signExtend 64 * BitVec.ofNat 64 1 + ioff

/-- The 32-bit cell `x` of the reads `g`. -/
def cellOf (g : Loc → BitVec 64) (x : Cell) : BitVec 32 := (g (.cell x)).setWidth 32

@[simp] theorem cellOf_readLoc (s : WaveState cfg) (x : Cell) :
    cellOf (readLoc s) x = s.readCell x := by
  simp [cellOf, readLoc]

theorem readCell_withClocks (inp : Inputs) (c : RjIsa.EnvCursor) (w : WaveState cfg) (x : Cell) :
    (withClocks inp c w).readCell x = w.readCell x := by
  cases x <;> rfl

/-- The address of `s_load` with SBASE `s[B:B+1]` and the immediate offset `off` (no SOFFSET), as
a function of the reads. -/
def sA (B : Nat) (off : Int) (g : Loc → BitVec 64) : BitVec 64 :=
  smemAddr (cellOf g (.sgpr B)) (cellOf g (.sgpr (B + 1))) off

/-- The address of a global store with SADDR `s[S:S+1]`, the VGPR offset `C` and the offset field
`ioff`. -/
def stAddr (s : WaveState cfg) (S : Nat) (C : BitVec 32) (ioff : BitVec 64) : BitVec 64 :=
  gAddr (s.readCell (.sgpr S)) (s.readCell (.sgpr (S + 1))) C ioff

/-! ## Programs -/

/-- An instruction of a machine-level program. -/
inductive MI where
  /-- An issue-level step: the plain issue of the writes `W s` that installs the wait target
  `g` (`Auto.InstOkW`): ALU instructions and satisfied waits. -/
  | alu (n : Nat) (W : WaveState cfg → List Write) (g : Option WaitTarget)
  /-- A scalar load of `cnt` dwords into `s[D ..]` from the address `A` of the reads. -/
  | load (n D cnt : Nat) (A : (Loc → BitVec 64) → BitVec 64)
  /-- A global store of `cnt` dwords from `v[R ..]` at SADDR `s[S:S+1]` plus the VGPR offset
  `v[V]` plus `ioff`, `v[V]` being `C` on every EXEC lane (`MI.cond`). -/
  | store (n cnt S V R : Nat) (ioff : BitVec 64) (C : BitVec 32)
  /-- An issue whose writes `W s` may set EXEC, only removing lanes (`Auto.InstOkX`: CMPX). -/
  | xalu (n : Nat) (W : WaveState cfg → List Write)
  /-- `S_CBRANCH_EXECZ` of `n` words with SIMM16 `j` to the code's end (`Auto.BrOk`): taken, the
  run ends. -/
  | brz (n j : Nat)

/-- A machine-level program. -/
abbrev MProg := List MI

/-- The wave after the instruction. -/
def MI.wave : MI → WaveState cfg → Bytes → WaveState cfg
  | .alu n W g, s, _ => postW s (W s) n g
  | .load n D cnt A, s, M => issuePost s (loadW M D cnt (A (readLoc s))) n
  | .store n .., s, _ => issuePost s [] n
  | .xalu n W, s, _ => issuePost s (W s) n
  | .brz n j, s, _ => brPost s n j

/-- The bytes after the instruction. -/
def MI.mem : MI → WaveState cfg → Bytes → Bytes
  | .alu .., _, M => M
  | .load .., _, M => M
  | .xalu .., _, M => M
  | .brz .., _, M => M
  | .store _ cnt S _ R ioff C, s, M =>
    storeMem M (execOf s) (stAddr s S C ioff).toNat (4 * cnt) (laneByte s R)

/-- The data accesses of the instruction. -/
def MI.acc : MI → WaveState cfg → List DataAccess
  | .alu .., _ => []
  | .load _ _ cnt A, s => [⟨.read, A (readLoc s), 4 * cnt⟩]
  | .store _ cnt S _ _ ioff C, s => [⟨.write, stAddr s S C ioff, 4 * cnt⟩]
  | .xalu .., _ => []
  | .brz .., _ => []

/-- The wait targets the instruction installs. -/
def MI.target : MI → Option WaitTarget
  | .alu _ _ g => g
  | .load .. => none
  | .store .. => none
  | .xalu .. => none
  | .brz .. => none

/-- The run-time condition of the instruction: a store's VGPR offset is `C` on every EXEC lane. -/
def MI.cond : MI → WaveState cfg → Prop
  | .store _ _ _ V _ _ C, s => ∀ l < 32, (execOf s).getLsbD l = true → s.readCell (.vgpr V l) = C
  | _, _ => True

/-- The exit state of a program: a taken branch ends it. -/
def mrun : MProg → WaveState cfg × Bytes → WaveState cfg × Bytes
  | [], x => x
  | .alu n W g :: P, (s, M) => mrun P ((MI.alu n W g).wave s M, (MI.alu n W g).mem s M)
  | .load n D cnt A :: P, (s, M) =>
    mrun P ((MI.load n D cnt A).wave s M, (MI.load n D cnt A).mem s M)
  | .store n cnt S V R ioff C :: P, (s, M) =>
    mrun P ((MI.store n cnt S V R ioff C).wave s M, (MI.store n cnt S V R ioff C).mem s M)
  | .xalu n W :: P, (s, M) => mrun P ((MI.xalu n W).wave s M, (MI.xalu n W).mem s M)
  | .brz n j :: P, (s, M) => if execOf s = 0 then (brPost s n j, M) else mrun P (brPost s n j, M)

/-- The data accesses of a program's run. -/
def macc : MProg → WaveState cfg × Bytes → List DataAccess
  | [], _ => []
  | .alu n W g :: P, (s, M) =>
    (MI.alu n W g).acc s ++ macc P ((MI.alu n W g).wave s M, (MI.alu n W g).mem s M)
  | .load n D cnt A :: P, (s, M) =>
    (MI.load n D cnt A).acc s ++
      macc P ((MI.load n D cnt A).wave s M, (MI.load n D cnt A).mem s M)
  | .store n cnt S V R ioff C :: P, (s, M) =>
    (MI.store n cnt S V R ioff C).acc s ++
      macc P ((MI.store n cnt S V R ioff C).wave s M, (MI.store n cnt S V R ioff C).mem s M)
  | .xalu n W :: P, (s, M) =>
    (MI.xalu n W).acc s ++ macc P ((MI.xalu n W).wave s M, (MI.xalu n W).mem s M)
  | .brz n j :: P, (s, M) => if execOf s = 0 then [] else macc P (brPost s n j, M)

/-- **The log keys of the instruction** on the wave `s`, on pages of `pb` bytes
(`Verify.AccessLog.transferKeys`): a scalar load's page chunks; a global store's page chunks once
per EXEC lane, in lane order (every lane stores at the same address); nothing for the others. -/
def MI.keys (pb : Nat) : MI → WaveState cfg → List Verify.AccessLog.LogKey
  | .load _ _ cnt A, s => Verify.AccessLog.transferKeys pb .read (A (readLoc s)).toNat (4 * cnt)
  | .store _ cnt S _ _ ioff C, s => (Lanes.lanesOf (execOf s).toNat 32).flatMap fun _ =>
    Verify.AccessLog.transferKeys pb .write (stAddr s S C ioff).toNat (4 * cnt)
  | _, _ => []

/-- **The log keys of a program's run**, instruction by instruction (a taken branch ends it). -/
def mkeys (pb : Nat) : MProg → WaveState cfg × Bytes → List Verify.AccessLog.LogKey
  | [], _ => []
  | .brz n j :: P, (s, M) => if execOf s = 0 then [] else mkeys pb P (brPost s n j, M)
  | i :: P, (s, M) => i.keys pb s ++ mkeys pb P (i.wave s M, i.mem s M)

/-- The run-time conditions of a program's run. -/
def MCond : MProg → WaveState cfg × Bytes → Prop
  | [], _ => True
  | .alu n W g :: P, (s, M) =>
    (MI.alu n W g).cond s ∧ MCond P ((MI.alu n W g).wave s M, (MI.alu n W g).mem s M)
  | .load n D cnt A :: P, (s, M) =>
    (MI.load n D cnt A).cond s ∧
      MCond P ((MI.load n D cnt A).wave s M, (MI.load n D cnt A).mem s M)
  | .store n cnt S V R ioff C :: P, (s, M) =>
    (MI.store n cnt S V R ioff C).cond s ∧
      MCond P ((MI.store n cnt S V R ioff C).wave s M, (MI.store n cnt S V R ioff C).mem s M)
  | .xalu n W :: P, (s, M) =>
    (MI.xalu n W).cond s ∧ MCond P ((MI.xalu n W).wave s M, (MI.xalu n W).mem s M)
  | .brz n j :: P, (s, M) => execOf s = 0 ∨ MCond P (brPost s n j, M)

/-- Every wait target the program installs is satisfied by the counters `w`. -/
def TargetsOk (w : WaitCounters) : MProg → Prop
  | [] => True
  | i :: P => (i.target.all fun t => t.satisfied w) = true ∧ TargetsOk w P

/-- The scalar load at word `k`: a decoded form of `Smem.load cnt` whose request is the load of
`s[D .. D + cnt)` from `A`, with one or two KMcnt tokens (`kmTok`). -/
structure LoadOk (b : BitVec 64) (code : Array (BitVec 32)) (k n D cnt : Nat)
    (A : (Loc → BitVec 64) → BitVec 64) : Prop where
  lt : k < code.size
  spec : ∃ (d : Decode.Cdna5.DecodedInst) (name : String) (mt : Mtype) (vt : Variant),
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) ∧ d.words.size = n ∧ Machine.Cdna5.isMemClass d.cls = true ∧
    Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Smem.load cnt 4 false)) ∧
    Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
    kmTok vt.info.tokens = true ∧
    ∀ g, (ExceptT.run (Mem.Cdna5.Smem.load cnt 4 false cfg (Step.Cdna5.instOfDecoded d))).run g =
      .ok { result := { writes := [] }, req := some (.scalar (sloadReq D cnt mt (A g))) }
  owns : ownsSgpr cfg D cnt = true
  small : cnt ≤ 16
  inb : ∀ i < cnt, (Cell.sgpr (D + i)).InBounds cfg
  cells : ∀ g g' : Loc → BitVec 64, (∀ x, g (.cell x) = g' (.cell x)) → A g = A g'

/-- The global store at word `k`: `StoreOk` with the SADDR `S`, the VGPR offset `V`, the data
`R` and the offset field `ioff`. -/
def StoreAt (b : BitVec 64) (code : Array (BitVec 32)) (k n cnt S V R : Nat) (ioff : BitVec 64) :
    Prop :=
  ∃ F, StoreOk b code k n cnt F ∧ F.saddr = S ∧ F.vaddr = V ∧ F.vsrc = R ∧
    Mem.Cdna5.Flat.signedIoffset F = ioff

/-- The program covers the code from word `k`. -/
def MOk (b : BitVec 64) (code : Array (BitVec 32)) : Nat → MProg → Prop
  | k, [] => k = code.size
  | k, .alu n W g :: P => InstOkW b code k n W g ∧ MOk b code (k + n) P
  | k, .load n D cnt A :: P => LoadOk b code k n D cnt A ∧ MOk b code (k + n) P
  | k, .store n cnt S V R ioff _ :: P => StoreAt b code k n cnt S V R ioff ∧ MOk b code (k + n) P
  | k, .xalu n W :: P => InstOkX b code k n W ∧ MOk b code (k + n) P
  | k, .brz n j :: P => BrOk b code k n j ∧ MOk b code (k + n) P

/-! ## One issue-level step on the machine, with the script -/

/-- `Logic.Cdna5.machine_step_region` with the script of the address space kept. -/
theorem machine_step_alu (hrel : ∀ k, inp.releases k = [])
    {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState cfg} {st : Isa.cdna5.State cfg}
    (hst : (aluMachine cfg Table.forms5).step b code s = .next t)
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hidle : Idle st) (hl : Loaded b code st) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = t ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      u.cu.mem.vm.script = st.cu.mem.vm.script ∧
      Verify.AccessLog.LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  change (match Wave.fetch b code s.pc with
    | some w => aluStep cfg Table.forms5 w s
    | none => .gap s) = _ at hst
  split at hst
  · rename_i w hw
    have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hl.fit
    obtain ⟨k, hk, hpc, rfl⟩ := MachineLift.fetch_pc hfit hw
    obtain ⟨hn, hpl⟩ := aluStep_next hst
    obtain ⟨⟨d, n, hd, -⟩, -⟩ := plainIssue_iff hpl
    have hd5 : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
        (code.extract k code.size) = .ok (d, n) := hd
    have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
      rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hs]; exact hpc
    obtain ⟨ic', vm', hf, hly, hmm⟩ := fetch_loaded hl hk
    rw [← hpc'] at hf
    have hdc := Decode.Cdna5.decode_consumed (Decode.Cdna5.decode_eq_some.mpr hd5)
    have hsz : (code.extract k code.size).size = code.size - k := by simp
    have hwords : ∀ j (h : j < code.size),
        MachineLift.wordAt st.cu.mem.vm.mem (b.toNat + 4 * j) = code[j] := hl.words
    have hw' := MachineLift.window_take (b := b.toNat) (k := k) (n := n) rfl hwords
      (by have := hdc.2.1; simp only [Decode.Cdna5.maxWords] at this; omega) (by omega)
    rw [← hpc'] at hw'
    obtain ⟨u, h1, h2, h3, h4⟩ := Logic.Cdna5.machine_step_alu b hs hiss (hrel _) hidle hf hd5 hw' hst
    exact ⟨u, h1, h2, h3, hl.of_vm (by rw [h4]; exact hly) (by rw [h4]; exact hmm),
      by rw [h4]; exact hly, by rw [h4]; exact hmm,
      by rw [h4]; exact (Verify.MachineMem.sl_fetch hf).1,
      by rw [h4]; exact Verify.AccessLog.fetch_lines_log hl.fit hl.lines hk (by rw [← hpc']; exact hf)⟩
  · cases hst

/-! ## The run -/

/-- The run invariant: the wave with the inputs' clocks is `s`, the backing's bytes are `M`, `s`
is `Ready` with the counters `w0`, nothing pending, the code loaded, the script completing and
the layout `L`. -/
structure MInv (inp : Inputs) (b : BitVec 64) (code : Array (BitVec 32)) (w0 : WaitCounters)
    (L : Layout) (st : Isa.cdna5.State cfg) (s : WaveState cfg) (M : Bytes) : Prop where
  wave : withClocks inp st.cu.cursor st.slot.wave = s
  mem : st.cu.mem.vm.mem.get = M
  ready : Ready s
  wait : s.wait = w0
  idle : Idle st
  loaded : Loaded b code st
  script : Scripted st.cu.mem.vm
  layout : st.cu.mem.vm.layout = L

theorem pc_toNat {b : BitVec 64} {code : Array (BitVec 32)} {k : Nat}
    (hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64) (hk : k ≤ code.size) :
    (b + BitVec.ofNat 64 (4 * k)).toNat = b.toNat + 4 * k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem exitTest_m (b : BitVec 64) (code : Array (BitVec 32)) (Pr : Isa.cdna5.State cfg → Prop)
    {st : Isa.cdna5.State cfg} {s : WaveState cfg}
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) :
    (mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp) st =
      (region b code).exitTest (aluMachine cfg Table.forms5) s := by
  rw [← hs]; rfl

/-- **The machine run of a program.** From a state meeting the run invariant at word `k`, whose
program's accesses complete, the machine region runs to its exit, where the wave with the
inputs' clocks and the backing's bytes are the program's exit state. -/
theorem mrun_reach_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} (hs : code.size < 2 ^ 32)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vscnt.toNat < 63)
    (Pr : Isa.cdna5.State cfg → Prop) :
    ∀ (P : MProg) (k : Nat) (st : Isa.cdna5.State cfg) (s : WaveState cfg) (M : Bytes),
      MOk b code k P → TargetsOk w0 P → MInv inp b code w0 L st s M →
      s.pc = b + BitVec.ofNat 64 (4 * k) → MCond P (s, M) →
      (∀ a ∈ macc P (s, M), AccessOk L a) →
      ∃ u, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
          ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
        withClocks inp u.cu.cursor u.slot.wave = (mrun P (s, M)).1 ∧
        u.cu.mem.vm.mem.get = (mrun P (s, M)).2 ∧
        Verify.AccessLog.LogExt st.cu.mem.vm u.cu.mem.vm (mkeys L.pageBytes P (s, M))
  | [], k, st, s, M, hP, _, hJ, hpc, _, _ => by
    have hk : k = code.size := hP
    subst hk
    refine ⟨st, Reach.of_ex ?_, hJ.wave, hJ.mem, Verify.AccessLog.LogExt.refl _⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code code.size hpc (Nat.le_refl _) hs]
    simp
  | .alu n W g :: P, k, st, s, M, ⟨⟨hk, hI⟩, hP⟩, ⟨htg, hT⟩, hJ, hpc, ⟨_, hcP⟩, hacc => by
    have hsat : (g.all fun t => t.satisfied s.wait) = true := by rw [hJ.wait]; exact htg
    obtain ⟨hpl, hst⟩ := hI s hJ.ready hsat hpc
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ := machine_step_alu hrel hst hJ.wave hJ.ready.iss
      hJ.idle hJ.loaded
    have hJ' : MInv inp b code w0 L u (postW s (W s) n g) M :=
      ⟨h2, by rw [h6]; exact hJ.mem, ready_postW n g hJ.ready hpl, by rw [wait_postW]; exact hJ.wait,
        h3, h4, fun j => by rw [h7]; exact hJ.script j, by rw [h5]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := mrun_reach_log hrel hs hroom Pr P (k + n) u _ M hP hT hJ'
      (pc_postW b (W s) n g hpc) hcP (fun a ha => hacc a (by simp only [macc, MI.acc, MI.wave, MI.mem]; exact List.mem_append_right _ ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, hv3, hlg.trans hv4⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hk) hs]
    simp [Nat.ne_of_lt hk]
  | .load n D cnt A :: P, k, st, s, M, ⟨hL, hP⟩, ⟨_, hT⟩, hJ, hpc, ⟨_, hcP⟩, hacc => by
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
      ⟨hpost, by rw [h6]; exact hJ.mem, Auto.ready_post' n hJ.ready hpw,
        by rw [Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8, by rw [h7]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := mrun_reach_log hrel hs hroom Pr P (k + n) u _ M hP hT hJ'
      (Examples.Cdna5.post_pc b _ n hpc) hcP
      (fun a ha => hacc a (List.mem_append_right _ ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, hv3, by rw [hJ.layout, hraw] at hlg; exact hlg.trans hv4⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hL.lt) hs]
    simp [Nat.ne_of_lt hL.lt]
  | .store n cnt S V R ioff C :: P, k, st, s, M, ⟨⟨F, hS, hFS, hFV, hFR, hFI⟩, hP⟩, ⟨_, hT⟩, hJ,
      hpc, ⟨hc, hcP⟩, hacc => by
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
        rwa [show (stAddr s S C ioff).toNat + (x - (stAddr s S C ioff).toNat) = x by omega] at this)
      hJ.script (by rw [hw]; exact hroom.2.2)
    have hpost : withClocks inp u.cu.cursor u.slot.wave = issuePost s [] n := by
      rw [h2, h3, issuePost_withClocks, hJ.wave]
    have hJ' : MInv inp b code w0 L u (issuePost s [] n)
        (storeMem M (execOf s) (stAddr s S C ioff).toNat (4 * cnt) (laneByte s R)) :=
      ⟨hpost, by rw [h6, hJ.mem, hex, haddr, hlb],
        Auto.ready_post' n hJ.ready (fun _ h => by cases h),
        by rw [Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8, by rw [h7]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := mrun_reach_log hrel hs hroom Pr P (k + n) u _ _ hP hT hJ'
      (Examples.Cdna5.post_pc b _ n hpc) hcP
      (fun a ha => hacc a (List.mem_append_right _ ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, hv3, by rw [hJ.layout, hex, haddr] at hlg; exact hlg.trans hv4⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hS.lt) hs]
    simp [Nat.ne_of_lt hS.lt]

  | .xalu n W :: P, k, st, s, M, ⟨⟨hk, hI⟩, hP⟩, ⟨_, hT⟩, hJ, hpc, ⟨_, hcP⟩, hacc => by
    obtain ⟨hpw, hsh, hst⟩ := hI s hJ.ready hpc
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ := machine_step_alu hrel hst hJ.wave hJ.ready.iss
      hJ.idle hJ.loaded
    have hJ' : MInv inp b code w0 L u (issuePost s (W s) n) M :=
      ⟨h2, by rw [h6]; exact hJ.mem, ready_postX n hJ.ready hpw hsh,
        by rw [Auto.wait_issuePost]; exact hJ.wait, h3, h4, fun j => by rw [h7]; exact hJ.script j,
        by rw [h5]; exact hJ.layout⟩
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := mrun_reach_log hrel hs hroom Pr P (k + n) u _ M hP hT hJ'
      (Examples.Cdna5.post_pc b _ n hpc) hcP
      (fun a ha => hacc a (by simp only [macc, MI.acc, MI.wave, MI.mem]; exact ha))
    refine ⟨v, Reach.next ?_ h1 hv1, hv2, hv3, hlg.trans hv4⟩
    rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hk) hs]
    simp [Nat.ne_of_lt hk]
  | .brz n j :: P, k, st, s, M, ⟨hB, hP⟩, ⟨_, hT⟩, hJ, hpc, hc, hacc => by
    have hst := hB.2.2 s hJ.ready hpc
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ := machine_step_alu hrel hst hJ.wave hJ.ready.iss
      hJ.idle hJ.loaded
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
      refine ⟨u, Reach.next hex h1 (Reach.of_ex ?_), ?_, ?_, ?_⟩
      · rw [exitTest_m b code Pr h2, exitTest_at b code code.size hpcT (Nat.le_refl _) hs]
        simp
      · simp only [mrun, h0, ↓reduceIte]; exact h2
      · simp only [mrun, h0, ↓reduceIte]; rw [h6]; exact hJ.mem
      · simp only [mkeys, h0, ↓reduceIte]; exact hlg
    · have hpcN : (brPost s n j).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
        rw [brPost_of_ne n j h0]; exact Examples.Cdna5.post_pc b _ n hpc
      obtain ⟨v, hv1, hv2, hv3, hv4⟩ := mrun_reach_log hrel hs hroom Pr P (k + n) u _ M hP hT hJ' hpcN
        (hc.resolve_left h0) (fun a ha => hacc a (by simp only [macc, h0, ↓reduceIte]; exact ha))
      refine ⟨v, Reach.next hex h1 hv1, ?_, ?_, ?_⟩
      · simp only [mrun, h0, ↓reduceIte]; exact hv2
      · simp only [mrun, h0, ↓reduceIte]; exact hv3
      · simp only [mkeys, h0, ↓reduceIte]; exact hlg.trans hv4

/-- `mrun_reach_log` without the log. -/
theorem mrun_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} (hs : code.size < 2 ^ 32)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vscnt.toNat < 63)
    (Pr : Isa.cdna5.State cfg → Prop) (P : MProg) (k : Nat) (st : Isa.cdna5.State cfg)
    (s : WaveState cfg) (M : Bytes) (hP : MOk b code k P) (hT : TargetsOk w0 P)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k))
    (hc : MCond P (s, M)) (hacc : ∀ a ∈ macc P (s, M), AccessOk L a) :
    ∃ u, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      withClocks inp u.cu.cursor u.slot.wave = (mrun P (s, M)).1 ∧
      u.cu.mem.vm.mem.get = (mrun P (s, M)).2 := by
  obtain ⟨u, h1, h2, h3, -⟩ := mrun_reach_log hrel hs hroom Pr P k st s M hP hT hJ hpc hc hacc
  exact ⟨u, h1, h2, h3⟩

/-! ## Branches not taken

`maccN` and `MCondN` follow every branch's fall-through: the accesses of a run are among them
(`macc_sub`; a taken branch ends the run, with no more accesses), and their conditions give the
run's (`mcond_of`; a taken branch needs none). -/

/-- The accesses of a program's instructions, each branch not taken. -/
def maccN : MProg → WaveState cfg × Bytes → List DataAccess
  | [], _ => []
  | .alu n W g :: P, (s, M) =>
    (MI.alu n W g).acc s ++ maccN P ((MI.alu n W g).wave s M, (MI.alu n W g).mem s M)
  | .load n D cnt A :: P, (s, M) =>
    (MI.load n D cnt A).acc s ++
      maccN P ((MI.load n D cnt A).wave s M, (MI.load n D cnt A).mem s M)
  | .store n cnt S V R ioff C :: P, (s, M) =>
    (MI.store n cnt S V R ioff C).acc s ++
      maccN P ((MI.store n cnt S V R ioff C).wave s M, (MI.store n cnt S V R ioff C).mem s M)
  | .xalu n W :: P, (s, M) =>
    (MI.xalu n W).acc s ++ maccN P ((MI.xalu n W).wave s M, (MI.xalu n W).mem s M)
  | .brz n _ :: P, (s, M) => maccN P (issuePost s [] n, M)

/-- The run-time conditions of a program's instructions, each branch not taken. -/
def MCondN : MProg → WaveState cfg × Bytes → Prop
  | [], _ => True
  | .alu n W g :: P, (s, M) =>
    (MI.alu n W g).cond s ∧ MCondN P ((MI.alu n W g).wave s M, (MI.alu n W g).mem s M)
  | .load n D cnt A :: P, (s, M) =>
    (MI.load n D cnt A).cond s ∧
      MCondN P ((MI.load n D cnt A).wave s M, (MI.load n D cnt A).mem s M)
  | .store n cnt S V R ioff C :: P, (s, M) =>
    (MI.store n cnt S V R ioff C).cond s ∧
      MCondN P ((MI.store n cnt S V R ioff C).wave s M, (MI.store n cnt S V R ioff C).mem s M)
  | .xalu n W :: P, (s, M) =>
    (MI.xalu n W).cond s ∧ MCondN P ((MI.xalu n W).wave s M, (MI.xalu n W).mem s M)
  | .brz n _ :: P, (s, M) => MCondN P (issuePost s [] n, M)

theorem macc_sub : ∀ (P : MProg) (x : WaveState cfg × Bytes) {a : DataAccess},
    a ∈ macc P x → a ∈ maccN P x
  | [], _, _, h => h
  | .alu .. :: P, (s, M), _, h | .load .. :: P, (s, M), _, h | .store .. :: P, (s, M), _, h
  | .xalu .. :: P, (s, M), _, h => by
    simp only [macc, maccN, List.mem_append] at h ⊢
    exact h.imp id (macc_sub P _)
  | .brz n j :: P, (s, M), _, h => by
    simp only [macc] at h
    by_cases h0 : execOf s = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, brPost_of_ne n j h0] at h
      exact macc_sub P _ h

theorem mcond_of : ∀ (P : MProg) (x : WaveState cfg × Bytes), MCondN P x → MCond P x
  | [], _, h => h
  | .alu .. :: P, (s, M), h | .load .. :: P, (s, M), h | .store .. :: P, (s, M), h
  | .xalu .. :: P, (s, M), h => ⟨h.1, mcond_of P _ h.2⟩
  | .brz n j :: P, (s, M), h => by
    by_cases h0 : execOf s = 0
    · exact .inl h0
    · exact .inr (by rw [brPost_of_ne n j h0]; exact mcond_of P _ h)

/-! ## Frame -/

/-- Every instruction of the program writes inside the footprint `W`. -/
def MFpOk (W : Cell → Bool) : MProg → Prop
  | [] => True
  | .alu _ f _ :: P => (∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (f s)) ∧
    MFpOk W P
  | .load _ D cnt _ :: P => (∀ i < cnt, W (.sgpr (D + i)) = true) ∧ MFpOk W P
  | .store .. :: P => MFpOk W P
  | .xalu _ f :: P => (∀ (s : WaveState cfg) x, W x = false → Loc.cell x ∉ writeSet (f s)) ∧
    MFpOk W P
  | .brz .. :: P => MFpOk W P

theorem writeSet_loadW (f : Bytes) (D n : Nat) (A : BitVec 64) {x : Cell}
    (h : Loc.cell x ∈ writeSet (loadW f D n A)) : ∃ i < n, x = .sgpr (D + i) := by
  simp only [writeSet, loadW, List.flatMap_map, List.mem_flatMap, List.mem_range, Write.word,
    Write.locs, List.mem_singleton, Loc.cell.injEq] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, rfl⟩

theorem readCell_postW (s : WaveState cfg) (ws : List Write) (n : Nat) (g : Option WaitTarget)
    {x : Cell} (hx : Loc.cell x ∉ writeSet ws) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (postW s ws n g).readCell x = s.readCell x := by
  cases g with
  | none => exact readCell_issuePost_of s ws n hx h1 h2
  | some t =>
    show ({ issuePost s ws n with waitTarget := t } : WaveState cfg).readCell x = _
    rw [Auto.readCell_waitTarget]
    exact readCell_issuePost_of s ws n hx h1 h2

/-- **The frame of a program**: a cell outside the footprint keeps its value. -/
theorem mrun_frame {W : Cell → Bool} (hpc : W .pcLo = true ∧ W .pcHi = true) :
    ∀ (P : MProg) (s : WaveState cfg) (M : Bytes), MFpOk W P → ∀ x, W x = false →
      (mrun P (s, M)).1.readCell x = s.readCell x
  | [], _, _, _, _, _ => rfl
  | .alu n f g :: P, s, M, ⟨hf, hP⟩, x, hx => by
    show (mrun P (postW s (f s) n g, M)).1.readCell x = _
    rw [mrun_frame hpc P _ M hP x hx]
    exact readCell_postW s (f s) n g (hf s x hx) (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
  | .load n D cnt A :: P, s, M, ⟨hf, hP⟩, x, hx => by
    show (mrun P (issuePost s (loadW M D cnt (A (readLoc s))) n, M)).1.readCell x = _
    rw [mrun_frame hpc P _ M hP x hx]
    refine readCell_issuePost_of s _ n (fun hm => ?_) (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
    obtain ⟨i, hi, rfl⟩ := writeSet_loadW _ _ _ _ hm
    rw [hf i hi] at hx
    cases hx
  | .store n cnt S V R ioff C :: P, s, M, hP, x, hx => by
    show (mrun P (issuePost s [] n, _)).1.readCell x = _
    rw [mrun_frame hpc P _ _ hP x hx]
    exact readCell_issuePost_of s [] n (by simp [writeSet]) (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
  | .xalu n f :: P, s, M, ⟨hf, hP⟩, x, hx => by
    show (mrun P (issuePost s (f s) n, M)).1.readCell x = _
    rw [mrun_frame hpc P _ M hP x hx]
    exact readCell_issuePost_of s (f s) n (hf s x hx) (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
  | .brz n j :: P, s, M, hP, x, hx => by
    have h := readCell_brPost s n j (Export.Cdna5.ne_of_footprint hx hpc.1)
      (Export.Cdna5.ne_of_footprint hx hpc.2)
    by_cases h0 : execOf s = 0
    · simp only [mrun, h0, ↓reduceIte]; exact h
    · simp only [mrun, h0, ↓reduceIte]; rw [mrun_frame hpc P _ M hP x hx]; exact h

end RjIsa.Logic.Cdna5.MemLift
