-- SPDX-License-Identifier: MIT
import RjIsa.Machine.AsyncMode
import RjIsa.Logic.Cdna5.Lift.LaneLoad

/-!
# The gfx1250 operations of the asynchronous mode

The operations (`RjIsa.Machine.AsyncMode.Op`) of the instructions the lifting covers, from the
closed forms of `RjIsa.Logic.Cdna5.Lift`:

| Operation | Instruction | Request |
|---|---|---|
| `sloadOp cls n D cnt S off` | `s_load_*` of class `cls` | KMcnt (the tokens of `classTokens cls`), XCNT, no order class; writes `loadW` |
| `lloadOp n D S V sc ioff` | `global_load_b32` (class 1539) | LOADcnt (`classTokens 1539`), XCNT, order class 0; writes `lloadW` |
| `lstoreOp n cnt S V R sc ioff` | `global_store_b32/b64` (class 1545 for b32) | STOREcnt (`classTokens cls`), XCNT, order class 1; bytes `lstoreMem` |
| `aluOp n W g` | an ALU issue or `s_wait_<c>` (`Auto.InstOkW`) | none; the wait target `g` is the wait |
| `xwaitOp n thr` | `s_wait_xcnt thr` | none; waits for XCNT at most `thr` |
| `endOp` | `s_endpgm` | - |

A request is the issue `issuePost s [] n` (the PC advances) and, at its completion, the writes or
bytes of the closed form on the wave of its capture point and the bytes of the completion.

**The machine step is the synchronous run of the operation** (`sload_schedule`,
`lload_schedule`, `lstore_schedule`, `alu_schedule`): from the run invariant `MInv`, the step of
`mmachine` reaches `MInv` at the wave and bytes of `Op.sync` (the request captured and completed
right after its issue). With `RjIsa.Machine.AsyncMode.sync_schedule`, the synchronous machine is
one schedule of the asynchronous mode.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.AsyncOps

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Logic
open RjIsa.Logic.Cdna5 (mmachine issuePost readCell_issuePost_of)
open RjIsa.Logic.Cdna5.MemLift
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Logic.Examples.Cdna5 (execOf execOf_eq)
open RjIsa.Logic.Cdna5.Auto (InstOkW postW PlainW)
open RjIsa.Machine.AsyncMode (Op Guard Body Req ofTokens)

set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R

variable {inp : Inputs}

/-! ## The issue of a request -/

theorem readCell_adv (s : WaveState cfg) (n : Nat) {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s [] n).readCell x = s.readCell x :=
  readCell_issuePost_of s [] n (by simp [writeSet]) h1 h2

theorem readLoc_adv (s : WaveState cfg) (n : Nat) {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    readLoc (issuePost s [] n) (.cell x) = readLoc s (.cell x) := by
  show (WaveState.readCell _ x).setWidth 64 = (s.readCell x).setWidth 64
  rw [readCell_adv s n h1 h2]

theorem applyWrite_setPc {c : WaveConfig} (t : WaveState c) (p : BitVec 64) (w : Write)
    (h : ∀ x m v, w = .bits x m v → x ≠ .pcLo ∧ x ≠ .pcHi) :
    applyWrite { t with pc := p } w = { applyWrite t w with pc := p } := by
  cases w with
  | bits x m v =>
    have hx := h x m v rfl
    cases x <;> first | rfl | exact absurd rfl hx.1 | exact absurd rfl hx.2
  | error e => rfl
  | clearError => rfl

/-- A plain write is not a PC write. -/
theorem plain_not_pc {w : Write} (h : Auto.okWrite w = true) :
    ∀ x m v, w = .bits x m v → x ≠ .pcLo ∧ x ≠ .pcHi := by
  intro x m v hw
  subst hw
  refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> subst hx <;> simp [Auto.okWrite] at h

theorem applyWrites_setPc (t : WaveState cfg) (p : BitVec 64) (ws : List Write) (h : PlainW ws) :
    applyWrites { t with pc := p } ws = { applyWrites t ws with pc := p } := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    simp only [Operand.applyWrites_cons]
    rw [applyWrite_setPc t p w (plain_not_pc (h w List.mem_cons_self))]
    exact ih _ fun w' hw => h w' (List.mem_cons_of_mem _ hw)

/-- **Issue, then complete**: the plain writes `ws` applied after the issue are the plain issue of
`ws`. -/
theorem raiseAluCauses_zero {c : WaveConfig} (t : WaveState c) : Step.raiseAluCauses t 0 = t := by
  simp [Step.raiseAluCauses]

theorem applyWrites_adv (s : WaveState cfg) (n : Nat) (ws : List Write) (h : PlainW ws) :
    applyWrites (issuePost s [] n) ws = issuePost s ws n := by
  simp only [issuePost, raiseAluCauses_zero, Operand.applyWrites_nil]
  exact applyWrites_setPc _ _ ws h

theorem execOf_adv (s : WaveState cfg) (n : Nat) : execOf (issuePost s [] n) = execOf s := by
  rw [execOf_eq, execOf_eq, readCell_adv s n (by simp) (by simp),
    readCell_adv s n (by simp) (by simp)]

theorem laneAddrs_adv (s : WaveState cfg) (n S V sc : Nat) (ioff : BitVec 64) :
    laneAddrs (issuePost s [] n) S V sc ioff = laneAddrs s S V sc ioff := by
  funext l
  simp only [laneAddrs, laneAddr, readCell_adv s n (x := .sgpr S) (by simp) (by simp),
    readCell_adv s n (x := .sgpr (S + 1)) (by simp) (by simp),
    readCell_adv s n (x := .vgpr V l) (by simp) (by simp)]

theorem laneByte_adv (s : WaveState cfg) (n R : Nat) :
    laneByte (issuePost s [] n) R = laneByte s R := by
  funext l j
  simp only [laneByte, readCell_adv s n (x := .vgpr (R + j / 4) l) (by simp) (by simp)]

theorem sA_adv (s : WaveState cfg) (n S : Nat) (off : Int) :
    sA S off (readLoc (issuePost s [] n)) = sA S off (readLoc s) := by
  simp only [sA, cellOf, readLoc_adv s n (x := .sgpr S) (by simp) (by simp),
    readLoc_adv s n (x := .sgpr (S + 1)) (by simp) (by simp)]

/-! ## The operations -/

/-- The counter tokens of a class in the issue metadata (`issue_counters`). -/
def classTokens (cls : Nat) : List WaitCounterType :=
  match Mem.Cdna5.Gen.Meta.classMeta cls with
  | none => []
  | some m => (m.variant 0).info.tokens

/-- The request of class `cls`: its counter and tokens from the issue metadata, counted by XCNT
until its capture point, in the order class `ord`. -/
def reqOf (cls : Nat) (ord : Option Nat) (ws : WaveState cfg → (Nat → BitVec 8) → List Write)
    (mem : WaveState cfg → (Nat → BitVec 8) → (Nat → BitVec 8)) : Req cfg where
  ctr := (ofTokens (classTokens cls)).1
  inc := (ofTokens (classTokens cls)).2
  xc := true
  ord := ord
  ws := ws
  mem := mem

/-- A request that issues as `issuePost s [] n`. -/
def reqOp (cls : Nat) (ord : Option Nat) (n : Nat)
    (ws : WaveState cfg → (Nat → BitVec 8) → List Write)
    (mem : WaveState cfg → (Nat → BitVec 8) → (Nat → BitVec 8)) : Op cfg :=
  ⟨.none, .req (reqOf cls ord ws mem) fun s => issuePost s [] n⟩

/-- `s_load` of class `cls` (`n` words) of `cnt` dwords into `s[D ..]` from `s[S:S+1] + off`. -/
def sloadOp (cls n D cnt S : Nat) (off : Int) : Op cfg :=
  reqOp cls none n (fun sc M => loadW M D cnt (sA S off (readLoc sc))) fun _ M => M

/-- `global_load_b32 v[D], v[V], s[S:S+1]` (`n` words, scale `sc`, offset field `ioff`). -/
def lloadOp (n D S V sc : Nat) (ioff : BitVec 64) : Op cfg :=
  reqOp 1539 (some 0) n (fun s M => lloadW M (execOf s) (laneAddrs s S V sc ioff) D)
    fun _ M => M

/-- A global store of class `cls` of `cnt` dwords from `v[R ..]`, `v[V]`, `s[S:S+1]`. -/
def lstoreOp (cls n cnt S V R sc : Nat) (ioff : BitVec 64) : Op cfg :=
  reqOp cls (some 1) n (fun _ _ => [])
    fun s M => lstoreMem M (execOf s) (laneAddrs s S V sc ioff) (4 * cnt) (laneByte s R)

/-- The wait of a wait target. -/
def guardOf : Option WaitTarget → Guard
  | some t => .target t
  | none => .none

/-- An issue of the writes `W s` that installs the wait target `g` (`Auto.InstOkW`). -/
def aluOp (n : Nat) (W : WaveState cfg → List Write) (g : Option WaitTarget) : Op cfg :=
  ⟨guardOf g, .alu fun s M => (postW s (W s) n g, M)⟩

/-- `s_wait_xcnt thr` (`n` words): no write, no wait target in the synchronous machine
(`sWaitXcntSopp`). -/
def xwaitOp (n thr : Nat) : Op cfg :=
  ⟨.xcnt thr, .alu fun s M => (postW s [] n none, M)⟩

/-- `s_endpgm`. -/
def endOp : Op cfg := ⟨.none, .endpgm⟩

/-! ## The synchronous run of each operation -/

theorem sloadOp_sync (cls n D cnt S : Nat) (off : Int) (s : WaveState cfg) (M : Nat → BitVec 8)
    (hp : PlainW (loadW M D cnt (sA S off (readLoc s)))) :
    (sloadOp cls n D cnt S off).sync (s, M) =
      (issuePost s (loadW M D cnt (sA S off (readLoc s))) n, M) := by
  simp only [sloadOp, reqOp, reqOf, Op.sync, sA_adv]
  rw [applyWrites_adv s n _ hp]

theorem lloadOp_sync (n D S V sc : Nat) (ioff : BitVec 64) (s : WaveState cfg) (M : Nat → BitVec 8)
    (hp : PlainW (lloadW M (execOf s) (laneAddrs s S V sc ioff) D)) :
    (lloadOp n D S V sc ioff).sync (s, M) =
      (issuePost s (lloadW M (execOf s) (laneAddrs s S V sc ioff) D) n, M) := by
  simp only [lloadOp, reqOp, reqOf, Op.sync, execOf_adv, laneAddrs_adv]
  rw [applyWrites_adv s n _ hp]

theorem lstoreOp_sync (cls n cnt S V R sc : Nat) (ioff : BitVec 64) (s : WaveState cfg)
    (M : Nat → BitVec 8) :
    (lstoreOp cls n cnt S V R sc ioff).sync (s, M) =
      (issuePost s [] n,
        lstoreMem M (execOf s) (laneAddrs s S V sc ioff) (4 * cnt) (laneByte s R)) := by
  simp only [lstoreOp, reqOp, reqOf, Op.sync, execOf_adv, laneAddrs_adv, laneByte_adv,
    Operand.applyWrites_nil]

theorem aluOp_sync (n : Nat) (W : WaveState cfg → List Write) (g : Option WaitTarget)
    (s : WaveState cfg) (M : Nat → BitVec 8) : (aluOp n W g).sync (s, M) = (postW s (W s) n g, M) :=
  rfl

theorem xwaitOp_sync (n thr : Nat) (s : WaveState cfg) (M : Nat → BitVec 8) :
    (xwaitOp n thr).sync (s, M) = (postW s [] n none, M) := rfl

/-! ## The machine step is the synchronous run -/

/-- **A scalar load.** The machine step from `MInv` reaches `MInv` at the synchronous run of
`sloadOp`. -/
theorem sload_schedule (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Nat → BitVec 8} {k cls n D cnt S : Nat} {off : Int}
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62)
    (hL : LoadOk b code k n D cnt (sA S off))
    (ha : AccessOk L ⟨.read, sA S off (readLoc s), 4 * cnt⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u ((sloadOp cls n D cnt S off).sync (s, M)).1
        ((sloadOp cls n D cnt S off).sync (s, M)).2 := by
  obtain ⟨u, h1, h2⟩ := minv_sload hrel hroom hL ha hJ hpc
  rw [sloadOp_sync cls n D cnt S off s M (plainW_loadW M _ hL.inb)]
  exact ⟨u, h1, h2⟩

/-- **A per-lane global load.** -/
theorem lload_schedule (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Nat → BitVec 8} {k n D S V sc : Nat} {ioff : BitVec 64}
    (hroom : w0.vmcnt.toNat < 63) (hS : LLoadAt b code k n D S V sc ioff)
    (hc : LaneAsc (execOf s) (laneAddrs s S V sc ioff) 4)
    (ha : ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.read, laneAddr s S V sc ioff l, 4⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u ((lloadOp n D S V sc ioff).sync (s, M)).1
        ((lloadOp n D S V sc ioff).sync (s, M)).2 := by
  obtain ⟨u, h1, h2⟩ := minv_lload hrel hroom hS hc ha hJ hpc
  obtain ⟨F, hF, hFD, -⟩ := hS
  rw [lloadOp_sync n D S V sc ioff s M
    (Auto.plainW_vWrites_range (by rw [← hFD]; exact hF.dlt) _ _)]
  exact ⟨u, h1, h2⟩

/-- **A per-lane global store.** -/
theorem lstore_schedule (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Nat → BitVec 8} {k cls n cnt S V R sc : Nat} {ioff : BitVec 64}
    (hroom : w0.vscnt.toNat < 63) (hS : LStoreAt b code k n cnt S V R sc ioff)
    (hc : LaneAsc (execOf s) (laneAddrs s S V sc ioff) (4 * cnt))
    (ha : ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.write, laneAddr s S V sc ioff l, 4 * cnt⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u ((lstoreOp cls n cnt S V R sc ioff).sync (s, M)).1
        ((lstoreOp cls n cnt S V R sc ioff).sync (s, M)).2 := by
  rw [lstoreOp_sync]
  exact minv_lstore hrel hroom hS hc ha hJ hpc

/-- **An ALU issue or a satisfied wait** (`s_wait_xcnt` is `xwaitOp`, whose synchronous run is
`aluOp n (fun _ => []) none`'s). -/
theorem alu_schedule (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg}
    {M : Nat → BitVec 8} {k n : Nat} {W : WaveState cfg → List Write} {g : Option WaitTarget}
    (hI : InstOkW b code k n W g) (htg : (g.all fun t => t.satisfied w0) = true)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u ((aluOp n W g).sync (s, M)).1 ((aluOp n W g).sync (s, M)).2 :=
  minv_alu hrel hI htg hJ hpc

end RjIsa.Logic.Cdna5.AsyncOps
