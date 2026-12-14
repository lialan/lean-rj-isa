-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneProg

/-!
# The machine step of a per-lane global load

`global_load_b32 v[D], v[V], s[S:S+1] [offset:ioff] [scale_offset]` with SADDR: every EXEC lane
`l` reads the four bytes at its own address `laneAddr s S V sc ioff l` (as for the per-lane store,
`RjIsa.Logic.Cdna5.Lift.LaneStore`) and writes their little-endian dword into `v[D]` lane `l`.

The gfx1250 machine issues a global load as one step (`Machine.Cdna5.issueRouted1`): the wave
acquires LOADcnt (`vmcnt`), the transfers read the bytes into the response, the completion
(`Mem.Pipeline.writeVgprResult`) writes the destination lanes, and the wave releases LOADcnt. So
after the issue the destination holds the loaded dwords and the counters are those before the
issue (`lload_post`, with `vmcnt < 63`). An `s_wait_loadcnt 0` after the loads is then a wait on
counters that are already zero.

* `gload_runS`: the body of a GLOBAL load with SADDR forms the request of `gaddrReqS` with the
  destination `v[D]` (`gloadQS`); `gloadReqL_of`: that request is a per-lane load request
  (`GLoadReqL`).
* `transferRequests_reads`: the load transfers of a request list read the backing into the
  response, request after request (`readReq`); `foldl_readReq_runs`: for good lane-ordered runs,
  lane by lane (`laneRead`); `lloadResp_getD`: byte `4 l + j` of the response is byte `j` at lane
  `l`'s address on an EXEC lane, `0` elsewhere.
* `writeVgprResult_lload`: the completion writes `wordOf M (a l)` into `v[D]` lane `l` for every
  EXEC lane, the writes `lloadW` (`Logic.Examples.Cdna5.vWrites`).
* `memIssue_lload`, `machine_step_lload`: the memory issue and the machine step: the wave is
  `issuePost s (lloadW ..) n`, the bytes, the layout and the script stay.
* `reach_step`, `reach_end`, `minv_alu`, `minv_sload`, `minv_lstore`, `minv_lload`: one machine
  step of a region keeps the run invariant `MInv` (an ALU issue or a satisfied wait, a scalar
  load, a per-lane store, a per-lane load); a region proof chains them by hand.

As for the store, the lanes must ascend (`LaneAsc`): the coalescer then takes the lane-ordered
path. Other lane orders take the reordered paths of `Lanes.coalescedRuns`, which this file does
not cover.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem RjIsa.Logic
open RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.MemLift
open RjIsa.Verify.MachineMem (Scripted DataOk mem_lanesOf foldl_add_req)
open RjIsa.Verify.AccessLog (LogExt transferKeys)

-- Generic over the wave's register counts (`Gfx1250Regs`); the launch supplies its own.
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R

variable {inp : Inputs}

/-! ## The body -/

/-- A GLOBAL load descriptor of one dword (`global_load_b32`). -/
def gloadSpec (name : String) : Mem.Cdna5.Flat.Spec :=
  { name, seg := .global, shape := .load, elemSize := 4, numElems := 1 }

/-- The request a GLOBAL load with SADDR hands over: the lane addresses of `gaddrReqS`, the
destination `v[vdst]`. -/
def gloadQS (name : String) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg) :
    Mem.Cdna5.VectorReq :=
  gaddrReqS F s { (gloadSpec name).baseReq F with dstRegBase := some F.vdst } F.vaddr

set_option maxHeartbeats 1000000 in
/-- **The body of a GLOBAL load with SADDR** (any `scale_offset`) under VGPR-MSB mode 0: the
request of `gloadQS`, no write, no event. -/
theorem gload_runS (name : String) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (hm : s.vgprMsbMode = 0) (hF : SaddrOkL F) :
    ((gloadSpec name).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] }, req := some (.global (gloadQS name F s)) } := by
  have hg : ∀ env, _ := fun env =>
    gaddr_runS env F s { (gloadSpec name).baseReq F with dstRegBase := some F.vdst } F.vaddr rfl
      hF (vgprP_run s hm _ _)
  simp only [gloadSpec] at hg
  simp [Mem.Cdna5.Flat.Spec.run, gloadSpec, Mem.Cdna5.Flat.Spec.setsDst,
    Mem.Cdna5.Flat.Spec.transposeEventsP, hg, vgprP_run s hm, gloadQS]

theorem gload_body (name : String) (i : Cdna5.Inst) (g : Loc → BitVec 64) :
    (ExceptT.run ((gloadSpec name).body {} cfg i)).run g =
      .ok (((gloadSpec name).run {} cfg (Mem.Cdna5.Flat.Fields.ofWords i.words)).run g) := by
  simp [Mem.Cdna5.Flat.Spec.body, liftRd, ExceptT.lift, ExceptT.run, ExceptT.mk, Rd.run_map]

/-- The request of a plain one-dword global load into `v[D]` on the lanes of `E`, lane `l` at
`a l`. -/
structure GLoadReqL (q : Mem.Cdna5.VectorReq) (E : BitVec 64) (a : Nat → Nat) (D : Nat) :
    Prop where
  lanes : q.laneMask = E
  exec : q.execMask = E
  wf : q.wfSize = 32
  ne : q.numElems = 1
  es : q.elemSize = 4
  addr : ∀ l ∈ Lanes.lanesOf E.toNat 32, Lanes.addr q.addrs l = a l
  dst : q.dstRegBase = some D
  isLoad : q.isLoad = true
  atomic : q.atomicOp = .none
  scratch : q.requiresScratchBacking = false
  swizzle : q.scratchSwizzle = false
  elems : q.elementLaneMasks = #[]
  transpose : q.transpose = 0
  ldsDst : q.ldsDst = false
  ds2 : q.ds2Active = false
  ldsSrc : q.ldsSrc = false
  cluster : q.clusterMulticast = false
  block : q.isBlockTransfer = false
  buf : q.bufferComponents = 0
  sext : q.signExtend = false
  d16hi : q.d16Hi = false
  d16lo : q.d16Lo = false

/-- **The request of a GLOBAL load** of one dword with SADDR, under VGPR-MSB mode 0: every EXEC
lane loads from its lane address (scale `scaleOf F 1`) into `v[vdst]`. -/
theorem gloadReqL_of (name : String) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (hm : s.vgprMsbMode = 0) (hF : SaddrOkL F) (hoV : ownsVgpr cfg F.vaddr 1 = true) :
    ((gloadSpec name).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] }, req := some (.global (gloadQS name F s)) } ∧
    GLoadReqL (gloadQS name F s) s.execMask
      (laneAddrs s F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F)) F.vdst := by
  refine ⟨gload_runS name F s hm hF, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  intro l hl
  obtain ⟨hl1, hl2⟩ := mem_lanesOf.1 hl
  have hE : s.execMask.getLsbD l = true := by rw [← BitVec.testBit_toNat]; exact hl2
  rw [Verify.MachineMem.addrs_getD _ (by omega)]
  have ha : Mem.Cdna5.Flat.active cfg s.execMask l = true := by
    simp [Mem.Cdna5.Flat.active, hE]
    exact hl1
  show ((Vector.ofFn fun l : Fin 64 =>
    if Mem.Cdna5.Flat.active cfg s.execMask l.val then
      pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr)) +
        ((regionLanesP cfg F.vaddr 1 s.execMask 0).run (readLoc s) l.val).signExtend 64 *
          BitVec.ofNat 64 (if F.scaleOffset then 4 * 1 else 1) +
          Mem.Cdna5.Flat.signedIoffset F
    else _)[l]'(by omega)).toNat = _
  rw [Vector.getElem_ofFn]
  simp only [ha, ↓reduceIte]
  rw [regionLanesP_run5 s F.vaddr 1 s.execMask 0 hoV hl1 hE]
  rfl

/-! ## The transfers -/

/-- The request list of a load whose EXEC lanes ascend: one request per lane-ordered run. -/
theorem reqsOf_lload {q : Mem.Cdna5.VectorReq} {E : BitVec 64} {a : Nat → Nat} {D : Nat}
    (h : GLoadReqL q E a D) (hasc : LaneAsc E a 4)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 ≤ 2 ^ 64) :
    Verify.MachineMem.reqsOf q.toVectorReq E =
      { requests := ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4).map
          (runReq 4)).toArray } := by
  have hlane : ∀ l < 32, E.toNat.testBit l = true →
      Lanes.addr q.toVectorReq.addrs l = a l := fun l h1 h2 => h.addr l (mem_lanesOf.2 ⟨h1, h2⟩)
  unfold Verify.MachineMem.reqsOf
  by_cases hE : (E != 0) = true
  · rw [ite_eq_left hE]
    unfold appendRequests
    have hel : q.toVectorReq.elementLaneMasks = #[] := h.elems
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hel, Array.isEmpty_empty,
      Bool.not_true]
    have hst : q.toVectorReq.numElems * q.toVectorReq.elemSize = 4 := by
      show q.numElems * q.elemSize = 4
      rw [h.ne, h.es]
    have hwf : q.toVectorReq.wfSize = 32 := h.wf
    rw [hst, hwf, coalescedRuns_asc (by decide)
      (fun p l hpl hl hp hlb => by
        have hp32 : p < 32 := by omega
        rw [hlane p hp32 hp, hlane l hl hlb]
        exact hasc p l hpl hl (by rw [← BitVec.testBit_toNat]; exact hp)
          (by rw [← BitVec.testBit_toNat]; exact hlb))
      (fun l hl hlb => by
        rw [hlane l hl hlb]; exact htop l hl (by rw [← BitVec.testBit_toNat]; exact hlb))]
    rw [foldl_add_req (runReq 4) (fun p r hr => by simp only [hr, ↓reduceIte]; rfl)
      (fun r hr => ((laneOrderedRuns_runs _ _ _ (by decide : 0 < 4)).1 r hr).1)]
    show ({ requests := #[] ++ _ } : Progress) = _
    rw [Array.empty_append]
  · have hz : E = 0 := by simpa using hE
    rw [ite_eq_right hE, hz]
    have : Lanes.lanesOf (0 : BitVec 64).toNat 32 = [] := lanesOf_nil_of_mod (by simp)
    unfold Lanes.laneOrderedRuns
    rw [this]
    rfl

/-- The bytes of the response after request `r` reads the backing `g`. -/
def readReq (g : Nat → BitVec 8) (buf : Nat → BitVec 8) (r : TReq) : Nat → BitVec 8 := fun j =>
  if r.offset ≤ j ∧ j < r.offset + r.size then g (r.address + (j - r.offset)) else buf j

/-- A read request the transfers complete: plain, its slots in the response, its bytes data
bytes. -/
structure RReqOk (L : Layout) (N : Nat) (r : TReq) : Prop where
  plain : r.reordered = 0
  fits : r.offset + r.size ≤ N
  top : r.address + r.size ≤ 2 ^ 64
  data : ∀ x, r.address ≤ x → x < r.address + r.size → DataOk L .read x

/-- **The load transfers of a request list**: every request from the progress index completes
and reads its bytes of the backing into its slots of the response (`readReq`); the backing, the
layout, the script and the LDS stay. -/
theorem transferRequests_reads (L : Layout) (hp : 0 < L.pageBytes) (N : Nat) :
    ∀ (fuel : Nat) (st : VState) (m : MemSys),
      (∀ r ∈ st.progress.requests.toList.drop st.progress.index, RReqOk L N r) →
      st.progress.completed = 0 → st.req.isLoad = true → st.response.size = N →
      st.progress.requests.size - st.progress.index < fuel →
      m.vm.layout = L → Scripted m.vm →
      (transferRequests fuel st m).1 = .complete ∧
      (transferRequests fuel st m).2.1.req = st.req ∧
      (transferRequests fuel st m).2.1.response.size = N ∧
      (fun j => (transferRequests fuel st m).2.1.response.getD j 0) =
        (st.progress.requests.toList.drop st.progress.index).foldl (readReq m.vm.mem.get)
          (fun j => st.response.getD j 0) ∧
      (transferRequests fuel st m).2.2.vm.mem = m.vm.mem ∧
      (transferRequests fuel st m).2.2.vm.layout = L ∧
      Scripted (transferRequests fuel st m).2.2.vm ∧
      (transferRequests fuel st m).2.2.lds = m.lds
  | 0, _, _, _, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, st, m, hR, hc, hl, hN, hf, hL, hs => by
    by_cases hi : st.progress.index < st.progress.requests.size
    · have hget : st.progress.requests[st.progress.index]? =
          some st.progress.requests[st.progress.index] := Array.getElem?_eq_getElem hi
      have hd := Verify.MachineMem.drop_cons_of_lt hi
      have hr := hR st.progress.requests[st.progress.index] (by rw [hd]; exact List.mem_cons_self ..)
      generalize hq : st.progress.requests[st.progress.index] = q at hget hr hd
      have hreord : (q.reordered != 0) = false := by simp [hr.plain]
      unfold transferRequests
      simp only [hget, hreord, Bool.false_eq_true, ↓reduceIte, hl, hc, Bool.not_false,
        Bool.true_and, Bool.false_and]
      rw [Verify.MachineMem.transfer_eq _ _ _ _ _ _ _ hr.top]
      have hdx : ∀ x, q.address + 0 ≤ x → x < q.address + q.size →
          DataOk m.vm.layout .read x := by
        intro x h1 h2
        rw [hL]
        exact hr.data x (by omega) h2
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := Verify.MachineMem.transferLoop_read q.address q.size
        q.offset (q.size + 1) 0 m.vm st.response hs (by rw [hL]; exact hp) (by omega)
        (Nat.zero_le _) (by have := hr.fits; omega) hdx
      generalize htr : Vm.transferLoop (q.size + 1) m.vm .read q.address q.size q.offset 0
        st.response = tr at t1 t2 t3 t4 t5 t6
      obtain ⟨o, done, buf, vm⟩ := tr
      simp only at t1 t2 t3 t4 t5 t6
      subst t1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      try simp only [Nat.add_zero] at t3
      obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := transferRequests_reads L hp N fuel
        { st with
          response := buf
          progress := { st.progress with index := st.progress.index + 1, completed := 0 } }
        { m with vm := vm }
        (fun r hr' => by
          have : r ∈ st.progress.requests.toList.drop st.progress.index := by
            rw [hd]; exact List.mem_cons_of_mem _ hr'
          exact hR r this)
        rfl hl (by show buf.size = N; rw [t2, hN])
        (by show st.progress.requests.size - (st.progress.index + 1) < fuel; omega)
        (by show vm.layout = L; rw [t5, hL]) t6
      refine ⟨i1, i2, i3, ?_, i5.trans t4, i6, i7, i8⟩
      rw [i4, hd, List.foldl_cons]
      show List.foldl (readReq vm.mem.get) (fun j => buf.getD j 0) _ = _
      rw [t4]
      congr 1
      funext j
      rw [t3 j]
      simp only [readReq]
    · have hget : st.progress.requests[st.progress.index]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [Verify.MachineMem.transferRequests_none hget]
      refine ⟨rfl, rfl, hN, ?_, rfl, hL, hs, rfl⟩
      rw [Verify.MachineMem.drop_nil_of_le (by omega)]
      rfl

/-! ## The response of good runs -/

/-- The read of lane `l`: the `S` bytes of the backing `g` at `a l` into the lane's slot. -/
def laneRead (a : Nat → Nat) (S : Nat) (g : Nat → BitVec 8) (buf : Nat → BitVec 8) (l : Nat) :
    Nat → BitVec 8 :=
  fun j => if l * S ≤ j ∧ j < l * S + S then g (a l + (j - l * S)) else buf j

theorem readReq_range (g : Nat → BitVec 8) (a : Nat → Nat) {S : Nat} (f A : Nat) :
    ∀ (k : Nat) (buf : Nat → BitVec 8), (∀ i < k, a (f + i) = A + i * S) →
      readReq g buf ⟨A, f * S, k * S, 0⟩ = (List.range' f k).foldl (laneRead a S g) buf
  | 0, buf, _ => by
    funext j
    simp only [readReq, Nat.zero_mul, Nat.add_zero, List.range'_zero, List.foldl_nil]
    rw [ite_eq_right (by omega)]
  | k + 1, buf, h => by
    rw [List.range'_1_concat, List.foldl_append, ← readReq_range g a f A k buf
      (fun i hi => h i (by omega))]
    have hk := h k (by omega)
    funext j
    simp only [List.foldl_cons, List.foldl_nil, laneRead, readReq, hk]
    have e1 : (f + k) * S = f * S + k * S := Nat.add_mul ..
    have e2 : (k + 1) * S = k * S + S := Nat.succ_mul ..
    rw [e1, e2]
    by_cases hx : f * S + k * S ≤ j ∧ j < f * S + k * S + S
    · rw [ite_eq_left hx, ite_eq_left (by omega)]
      congr 1
      omega
    · rw [ite_eq_right hx]
      by_cases hy : f * S ≤ j ∧ j < f * S + k * S
      · rw [ite_eq_left hy, ite_eq_left (by omega)]
      · rw [ite_eq_right hy, ite_eq_right (by omega)]

theorem readReq_runG {addrs : Array Nat} {S : Nat} (hS : 0 < S) (g : Nat → BitVec 8)
    (buf : Nat → BitVec 8) {r : Lanes.Run} (h : RunG addrs S r) :
    readReq g buf (runReq S r) = (runLanes S r).foldl (laneRead (Lanes.addr addrs) S g) buf := by
  obtain ⟨-, k, -, hsz, ha⟩ := h
  have hk : r.size / S = k := by rw [hsz, Nat.mul_div_cancel _ hS]
  unfold runReq runLanes
  rw [hk]
  show readReq g buf ⟨r.address, r.firstLane * S, r.size, 0⟩ = _
  rw [hsz]
  exact readReq_range g _ r.firstLane r.address k buf ha

/-- **The requests of good runs** read the lanes of the runs in order. -/
theorem foldl_readReq_runs {addrs : Array Nat} {S : Nat} (hS : 0 < S) (g : Nat → BitVec 8) :
    ∀ (rs : List Lanes.Run) (buf : Nat → BitVec 8), (∀ r ∈ rs, RunG addrs S r) →
      (rs.map (runReq S)).foldl (readReq g) buf =
        (rs.flatMap (runLanes S)).foldl (laneRead (Lanes.addr addrs) S g) buf
  | [], _, _ => rfl
  | r :: rs, buf, h => by
    rw [List.map_cons, List.foldl_cons, List.flatMap_cons, List.foldl_append,
      readReq_runG hS g buf (h r (List.mem_cons_self ..))]
    exact foldl_readReq_runs hS g rs _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem foldl_laneRead_congr {a₁ a₂ : Nat → Nat} {S : Nat} (g : Nat → BitVec 8) :
    ∀ (ls : List Nat) (buf : Nat → BitVec 8), (∀ l ∈ ls, a₁ l = a₂ l) →
      ls.foldl (laneRead a₁ S g) buf = ls.foldl (laneRead a₂ S g) buf
  | [], _, _ => rfl
  | l :: ls, buf, h => by
    rw [List.foldl_cons, List.foldl_cons]
    have e : laneRead a₁ S g buf l = laneRead a₂ S g buf l := by
      funext j
      simp only [laneRead, h l (List.mem_cons_self ..)]
    rw [e]
    exact foldl_laneRead_congr g ls _ fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

/-- The lane reads of four bytes in any order: byte `j` is byte `j % 4` of lane `j / 4`'s read
when that lane is in the list. -/
theorem foldl_laneRead_apply (a : Nat → Nat) (g : Nat → BitVec 8) :
    ∀ (ls : List Nat) (buf : Nat → BitVec 8) (j : Nat),
      ls.foldl (laneRead a 4 g) buf j = if j / 4 ∈ ls then g (a (j / 4) + j % 4) else buf j
  | [], _, j => by simp
  | l :: ls, buf, j => by
    rw [List.foldl_cons, foldl_laneRead_apply a g ls _ j]
    simp only [laneRead, List.mem_cons]
    by_cases h1 : j / 4 ∈ ls
    · simp [h1]
    · rw [ite_eq_right h1]
      by_cases h2 : l * 4 ≤ j ∧ j < l * 4 + 4
      · have e : j / 4 = l := by omega
        rw [ite_eq_left h2, ite_eq_left (.inl e), e]
        congr 1
        omega
      · have e : ¬ (j / 4 = l ∨ j / 4 ∈ ls) := by
          rintro (h | h)
          · exact h2 (by omega)
          · exact h1 h
        rw [ite_eq_right h2, ite_eq_right e]

/-- The response of a per-lane one-dword load: byte `j % 4` at lane `j / 4`'s address for an
EXEC lane below 32, else `0`. -/
def lloadResp (g : Nat → BitVec 8) (E : BitVec 64) (a : Nat → Nat) (j : Nat) : BitVec 8 :=
  if j / 4 ∈ Lanes.lanesOf E.toNat 32 then g (a (j / 4) + j % 4) else 0

/-- `texelAccess` on a plain load: the response is zeroed to its size, then the requests of the
lanes are built and transferred. -/
theorem texelAccess_load_eq' {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys)
    (E : BitVec 64) (hsc : st.req.requiresScratchBacking = false)
    (hsw : st.req.scratchSwizzle = false) (hat : st.req.atomicOp = .none)
    (hl : st.req.isLoad = true) (hr : st.response = #[]) (hpr : st.progress = {}) :
    texelAccess s st m E =
      ((transferRequests ((Verify.MachineMem.reqsOf st.req E).requests.size + 1)
          { st with response := zeros (st.req.wfSize * st.req.numElems * st.req.elemSize),
                    progress := Verify.MachineMem.reqsOf st.req E } m).1, none,
        (transferRequests ((Verify.MachineMem.reqsOf st.req E).requests.size + 1)
          { st with response := zeros (st.req.wfSize * st.req.numElems * st.req.elemSize),
                    progress := Verify.MachineMem.reqsOf st.req E } m).2.1,
        (transferRequests ((Verify.MachineMem.reqsOf st.req E).requests.size + 1)
          { st with response := zeros (st.req.wfSize * st.req.numElems * st.req.elemSize),
                    progress := Verify.MachineMem.reqsOf st.req E } m).2.2) := by
  unfold texelAccess
  simp only [hsc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsw, hat, bne_self_eq_false,
    hl, hr, Array.isEmpty_empty, Bool.true_and, hpr, Verify.MachineMem.and_not_zero64,
    beq_self_eq_true]
  rfl

/-- **The transfers of a per-lane load whose EXEC lanes ascend** complete and fill the response
with `lloadResp`; the backing, the layout, the script and the LDS stay. -/
theorem texelAccess_lload {c : WaveConfig} (s : WaveState c) {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {D : Nat} (h : GLoadReqL q E a D) (hasc : LaneAsc E a 4)
    (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', texelAccess s ({ req := q.toVectorReq, pipe := .global, issuePc := pc } : VState) m E =
      (.complete, none, st', m') ∧ st'.req = q.toVectorReq ∧
      (∀ j, st'.response.getD j 0 = lloadResp m.vm.mem.get E a j) ∧
      m'.vm.mem = m.vm.mem ∧ m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .read r.address r.size) := by
  rw [texelAccess_load_eq' s _ m E h.scratch h.swizzle h.atomic h.isLoad rfl rfl,
    reqsOf_lload h hasc htop]
  obtain ⟨hR, hflat⟩ := laneOrderedRuns_runs q.toVectorReq.addrs E.toNat 32 (by decide : 0 < 4)
  generalize Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4 = R at hR hflat
  have hlane : ∀ r ∈ R, ∀ i < r.size / 4, r.firstLane + i ∈ Lanes.lanesOf E.toNat 32 := by
    intro r hr i hi
    rw [← hflat]
    exact List.mem_flatMap.2 ⟨r, hr, by simp [runLanes]; omega⟩
  have hE : ∀ l ∈ Lanes.lanesOf E.toNat 32, l < 32 ∧ E.getLsbD l = true := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_lanesOf.1 hl
    exact ⟨h1, by rw [← BitVec.testBit_toNat]; exact h2⟩
  have hsz : q.toVectorReq.wfSize * q.toVectorReq.numElems * q.toVectorReq.elemSize = 128 := by
    show q.wfSize * q.numElems * q.elemSize = 128
    rw [h.wf, h.ne, h.es]
  rw [hsz]
  have hz : (zeros 128).size = 128 := by simp [zeros]
  have hRd : ∀ r ∈ (R.map (runReq 4)).toArray.toList.drop 0, RReqOk m.vm.layout 128 r :=
    fun r hr => by
      simp only [List.drop_zero, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨-, k, hk, hsize, ha⟩ := hR r0 hr0
      have hdiv : r0.size / 4 = k := by rw [hsize, Nat.mul_div_cancel _ (by decide)]
      have hin : ∀ i < k, r0.firstLane + i ∈ Lanes.lanesOf E.toNat 32 :=
        fun i hi => hlane r0 hr0 i (by omega)
      have haddr : ∀ i < k, a (r0.firstLane + i) = r0.address + i * 4 := fun i hi => by
        rw [← h.addr _ (hin i hi)]; exact ha i hi
      obtain ⟨hl32, hlE⟩ := hE _ (hin (k - 1) (by omega))
      have htk := htop _ hl32 hlE
      rw [haddr (k - 1) (by omega)] at htk
      have e1 : (k - 1) * 4 + 4 = k * 4 := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact (Nat.succ_mul k' 4).symm
      refine ⟨rfl, ?_, ?_, fun x h1 h2 => ?_⟩
      · show r0.firstLane * 4 + r0.size ≤ 128
        rw [hsize]
        omega
      · show r0.address + r0.size ≤ 2 ^ 64
        rw [hsize]; omega
      · simp only [runReq] at h1 h2
        rw [hsize] at h2
        have hd := Nat.div_add_mod (x - r0.address) 4
        have hm := Nat.mod_lt (x - r0.address) (by decide : 0 < 4)
        generalize (x - r0.address) / 4 = i at hd
        have hik : i < k := by omega
        obtain ⟨hl1, hl2⟩ := hE _ (hin i hik)
        refine hdata _ hl1 hl2 x ?_ ?_ <;> rw [haddr i hik] <;> omega
  obtain ⟨t1, t0, -, t3, t4, t5, t6, t7⟩ := transferRequests_reads m.vm.layout hp 128
    ((R.map (runReq 4)).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc, response := zeros 128,
      progress := { requests := (R.map (runReq 4)).toArray } }
    m hRd rfl h.isLoad hz (by simp) rfl hs
  obtain ⟨-, lg, -, -⟩ := Verify.AccessLog.transferRequests_log m.vm.layout hp .read
    ((R.map (runReq 4)).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc, response := zeros 128,
      progress := { requests := (R.map (runReq 4)).toArray } }
    m (fun r hr => have w := hRd r hr; ⟨w.plain, w.top, (fun h => by cases h), w.data⟩)
    (by rw [show q.toVectorReq.isLoad = true from h.isLoad]; rfl) rfl (by simp) rfl hs
  refine ⟨_, _, Prod.ext t1 (Prod.ext rfl rfl), t0, fun j => ?_, t4, t5, t6, t7,
    lg.keys (by simp [List.flatMap_map, runReq])⟩
  have e := congrFun t3 j
  simp only [List.drop_zero] at e
  rw [e, foldl_readReq_runs (by decide) _ R _ hR, hflat,
    foldl_laneRead_congr (a₂ := a) _ _ _ (fun l hl => h.addr l hl), foldl_laneRead_apply]
  unfold lloadResp
  split
  · rfl
  · exact Verify.MachineMem.getD_zeros 128 j

/-! ## The completion -/

/-- The four bytes of a response slot. -/
theorem slice_lload {resp : Array (BitVec 8)} {g : Nat → BitVec 8} {E : BitVec 64}
    {a : Nat → Nat} (hr : ∀ j, resp.getD j 0 = lloadResp g E a j) {l : Nat}
    (hl : l ∈ Lanes.lanesOf E.toNat 32) :
    BitVec.ofNat 32 (leValue (slice resp (l * 4) 4)) = wordOf g (a l) := by
  have e : slice resp (l * 4) 4 = #[g (a l), g (a l + 1), g (a l + 2), g (a l + 3)] := by
    have hs : (slice resp (l * 4) 4).size = 4 := by simp [slice]
    apply Array.ext
    · rw [hs]; rfl
    · intro j h1 _
      rw [hs] at h1
      simp only [slice, Array.getElem_map, Array.getElem_range]
      rw [hr]
      unfold lloadResp
      have e1 : (l * 4 + j) / 4 = l := by omega
      have e2 : (l * 4 + j) % 4 = j := by omega
      rw [e1, e2, ite_eq_left hl]
      obtain _ | _ | _ | _ | j := j
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  rw [e]
  rfl

theorem foldl_congr_mem {α β : Type} {f₁ f₂ : α → β → α} :
    ∀ (ls : List β) (x : α), (∀ y ∈ ls, ∀ z, f₁ z y = f₂ z y) → ls.foldl f₁ x = ls.foldl f₂ x
  | [], _, _ => rfl
  | y :: ls, x, h => by
    rw [List.foldl_cons, List.foldl_cons, h y (List.mem_cons_self ..)]
    exact foldl_congr_mem ls _ fun y' hy' => h y' (List.mem_cons_of_mem _ hy')

/-- **The completion of a per-lane one-dword load** writes `wordOf g (a l)` into `v[D]` lane `l`
for every EXEC lane, in ascending lane order. -/
theorem writeVgprResult_lload (Y : WaveState cfg) {q : Mem.Cdna5.VectorReq} {E : BitVec 64}
    {a : Nat → Nat} {D : Nat} (h : GLoadReqL q E a D) (g : Nat → BitVec 8)
    {resp : Array (BitVec 8)} (hr : ∀ j, resp.getD j 0 = lloadResp g E a j)
    (hD : ownsVgpr cfg D 1 = true) :
    writeVgprResult Y q.toVectorReq resp E =
      (Lanes.lanesOf E.toNat 32).foldl (fun Y l => Y.writeCell (.vgpr D l) (wordOf g (a l))) Y := by
  have hat : q.toVectorReq.atomicOp = .none := h.atomic
  have hcnt : destinationVgprCount q.toVectorReq = 1 := by
    have hb : q.toVectorReq.bufferComponents = 0 := h.buf
    have hn : q.toVectorReq.numElems = 1 := h.ne
    have he : q.toVectorReq.elemSize = 4 := h.es
    simp [destinationVgprCount, hb, hn, he, hat]
  have hdst : q.toVectorReq.dstRegBase = some D := h.dst
  have hex : q.toVectorReq.execMask = E := h.exec
  have hwf : q.toVectorReq.wfSize = 32 := h.wf
  have hn : q.toVectorReq.numElems = 1 := h.ne
  have he : q.toVectorReq.elemSize = 4 := h.es
  have hse : q.toVectorReq.signExtend = false := h.sext
  have hhi : q.toVectorReq.d16Hi = false := h.d16hi
  have hlo : q.toVectorReq.d16Lo = false := h.d16lo
  have hoob : Mem.lanesOf (E &&& ~~~E) 32 = [] := by
    have : E &&& ~~~E = 0 := by simp
    rw [this]
    exact Verify.MachineMem.lanesOf_bv_zero 32
  unfold writeVgprResult
  simp only [hat, hcnt, hdst, hex, hwf, hn, he, hse, hhi, hlo, Option.getD_some, hD,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hoob, List.foldl_nil]
  apply foldl_congr_mem
  intro l hl Z
  simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.zero_mul,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.min_self, Bool.or_self,
    Bool.and_false]
  rw [show Mem.lanesOf E 32 = Lanes.lanesOf E.toNat 32 from rfl] at *
  rw [slice_lload hr hl]

/-! ## The wave after the issue -/

/-- The VGPR writes of a per-lane one-dword load into `v[D]`: lane `l` of `E` gets the dword of
the bytes `g` at `a l`. -/
def lloadW (g : Nat → BitVec 8) (E : BitVec 64) (a : Nat → Nat) (D : Nat) : List Write :=
  Examples.Cdna5.vWrites D E (fun l => wordOf g (a l)) (List.range 32)

theorem applyWrites_vWrites (D : Nat) (E : BitVec 64) (F : Nat → BitVec 32) :
    ∀ (ls : List Nat) (Y : WaveState cfg), applyWrites Y (Examples.Cdna5.vWrites D E F ls) =
      (ls.filter (E.toNat.testBit ·)).foldl (fun Y l => Y.writeCell (.vgpr D l) (F l)) Y
  | [], _ => rfl
  | l :: ls, Y => by
    rw [Examples.Cdna5.vWrites_cons, RjIsa.Operand.applyWrites_append, List.filter_cons,
      BitVec.testBit_toNat]
    by_cases hl : E.getLsbD l = true
    · simp only [hl, ↓reduceIte, List.foldl_cons]
      rw [← applyWrites_vWrites D E F ls]
      show applyWrites (applyWrite Y (.word (.vgpr D l) (F l))) _ = _
      rw [Operand.applyWrite_word]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      exact applyWrites_vWrites D E F ls Y

theorem writeCell_vgpr_wait (x : WaveState cfg) (r l : Nat) (v : BitVec 32) (w : WaitCounters) :
    ({ x with wait := w } : WaveState cfg).writeCell (.vgpr r l) v =
      { x.writeCell (.vgpr r l) v with wait := w } := rfl

theorem foldl_writeVgpr_wait (D : Nat) (F : Nat → BitVec 32) (w : WaitCounters) :
    ∀ (L : List Nat) (x : WaveState cfg),
      L.foldl (fun s l => s.writeCell (.vgpr D l) (F l)) ({ x with wait := w } : WaveState cfg) =
        { L.foldl (fun s l => s.writeCell (.vgpr D l) (F l)) x with wait := w }
  | [], _ => rfl
  | l :: L, x => by
    simp only [List.foldl_cons]
    rw [writeCell_vgpr_wait]
    exact foldl_writeVgpr_wait D F w L _

theorem foldl_writeVgpr_wait_eq (D : Nat) (F : Nat → BitVec 32) :
    ∀ (L : List Nat) (x : WaveState cfg),
      (L.foldl (fun s l => s.writeCell (.vgpr D l) (F l)) x).wait = x.wait
  | [], _ => rfl
  | l :: L, x => by
    simp only [List.foldl_cons]
    rw [foldl_writeVgpr_wait_eq D F L]
    rfl

/-- Acquiring then releasing one LOADcnt token restores a VMCNT below the maximum. -/
theorem loadcnt_roundtrip (w : WaitCounters) (h : w.vmcnt.toNat < 63) :
    [WaitCounterType.loadcnt].foldl WaitCounters.decrement
      ([WaitCounterType.loadcnt].foldl WaitCounters.increment w) = w := by
  have hv : BitVec.ofNat 8 (min (w.vmcnt.toNat + 1) WaitCounters.vmcntMax) - 1 = w.vmcnt := by
    apply BitVec.eq_of_toNat_eq
    have := w.vmcnt.isLt
    have h1 : (1 : BitVec 8).toNat = 1 := rfl
    simp only [WaitCounters.vmcntMax, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    omega
  simp only [List.foldl_cons, List.foldl_nil, WaitCounters.increment, WaitCounters.decrement,
    WaitCounters.satInc, hv]

/-- The post-state of a load issue is the plain issue of its VGPR writes when the LOADcnt round
trip is the identity. -/
theorem lload_post (s : WaveState cfg) (k D : Nat) (E : BitVec 64) (F : Nat → BitVec 32)
    (p : BitVec 64) (hp : p = s.pc + BitVec.ofNat 64 (4 * k)) (hv : s.wait.vmcnt.toNat < 63) :
    ({ Mem.Issue.release ((Lanes.lanesOf E.toNat 32).foldl
        (fun Y l => Y.writeCell (.vgpr D l) (F l))
        (Mem.Issue.acquire (issuePre s) [.loadcnt])) [.loadcnt] with pc := p } : WaveState cfg) =
      issuePost s (Examples.Cdna5.vWrites D E F (List.range 32)) k := by
  unfold issuePost
  rw [WaveSctrl.raiseAluCauses_zero, applyWrites_vWrites, hp]
  have hw := loadcnt_roundtrip s.wait hv
  have ha : Mem.Issue.acquire (issuePre s) [.loadcnt] =
      { issuePre s with wait := List.foldl WaitCounters.increment (issuePre s).wait [.loadcnt] } :=
    rfl
  rw [ha, foldl_writeVgpr_wait]
  simp only [Mem.Issue.release]
  rw [foldl_writeVgpr_wait_eq]
  rw [show (issuePre s).wait = s.wait from rfl, hw]
  rfl

/-! ## The issue -/

/-- The gfx1250 initiation of a per-lane global load whose EXEC lanes ascend: its transfers. -/
theorem initiate5_lload (s : WaveState cfg) {q : Mem.Cdna5.VectorReq} {E : BitVec 64}
    {a : Nat → Nat} {D : Nat} (h : GLoadReqL q E a D) (hasc : LaneAsc E a 4) (pc : BitVec 64)
    (m : MemSys) (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', Mem.Cdna5.Pipe.initiate s
        { p := .vector { req := q.toVectorReq, pipe := .global, issuePc := pc } } m =
      (.complete, none, { p := .vector st', privateMemviol := false }, m') ∧
      st'.req = q.toVectorReq ∧ (∀ j, st'.response.getD j 0 = lloadResp m.vm.mem.get E a j) ∧
      m'.vm.mem = m.vm.mem ∧ m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .read r.address r.size) := by
  obtain ⟨st', m', e, r1, r2, r3, r4, r5, r6, r7⟩ :=
    texelAccess_lload s h hasc pc m htop hdata hs hp
  refine ⟨st', m', ?_, r1, r2, r3, r4, r5, r6, r7⟩
  have hl : q.toVectorReq.laneMask = E := h.lanes
  have hat : Mem.rejectsAtomic q.toVectorReq false = false := by
    simp [Mem.rejectsAtomic, h.atomic]
  have hpa : Mem.rejectsPrivateAtomic q.toVectorReq E = false := by
    simp [Mem.rejectsPrivateAtomic, h.scratch]
  have hpl : (Pipeline.global == Pipeline.local) = false := rfl
  unfold Mem.Cdna5.Pipe.initiate Mem.Cdna5.Pipe.initiateGlobal
  simp only [hl, hat, hpa, hpl, Bool.false_eq_true, ↓reduceIte, Verify.MachineMem.zero_and64,
    Verify.MachineMem.and_not_zero64, Verify.MachineMem.zero_bne64, e,
    Verify.MachineMem.zero_beq64, Bool.or_true]

/-- The gfx1250 completion of a plain load is the VGPR completion of its request's lanes. -/
theorem complete5_load (s : WaveState cfg) (st : VState) (m : MemSys)
    (hl : st.req.isLoad = true) (hds2 : st.req.ds2Active = false) (ht : st.req.transpose = 0)
    (hlds : st.req.ldsDst = false) (hb : st.req.bufferComponents = 0) :
    Mem.Cdna5.Pipe.complete s { p := .vector st, privateMemviol := false } m =
      some (writeVgprResult s st.req st.response st.req.laneMask, m) := by
  have htr : Mem.Cdna5.Pipe.transposed st = some st := by
    simp [Mem.Cdna5.Pipe.transposed, ht]
  have hld : Mem.Cdna5.Pipe.ldsDstLanes st = st := by
    simp [Mem.Cdna5.Pipe.ldsDstLanes, hlds]
  unfold Mem.Cdna5.Pipe.complete
  simp only [Bool.false_eq_true, ↓reduceIte, htr, Option.bind_some, hld,
    Verify.MachineMem.completeVector_load s st m.lds hb hl hlds hds2 ht, Option.map_some]

theorem memIssue_lload {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {bf : Mem.Cdna5.MemFn} {vt : Variant} {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {D : Nat} {s : WaveState cfg} {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name bf))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (hva : vt.addressing = .global) (htok : vt.info.tokens = [.loadcnt])
    (hbody : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) =
      .ok { result := { writes := [] }, req := some (.global q) })
    (hq : GLoadReqL q E a D) (hasc : LaneAsc E a 4) (hD : ownsVgpr cfg D 1 = true)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) (hvm : s.wait.vmcnt.toNat < 63) :
    ∃ dn, Machine.Cdna5.memIssue cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧ dn.post = issuePost s (lloadW m.vm.mem.get E a D) k ∧
      dn.mem.vm.mem = m.vm.mem ∧ dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      LogExt m.vm dn.mem.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .read r.address r.size) := by
  have hwf : Step.Cdna5.wrongFamily cfg = none := rfl
  have hcls : (Step.Cdna5.instOfDecoded d).cls = d.cls := rfl
  have hb' : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc (issuePre s)) = .ok { result := { writes := [] }, req := some (.global q) } := by
    rw [readLoc_issuePre]; exact hbody
  unfold Machine.Cdna5.memIssue
  rw [hd]
  simp only [hwf, hcls, hform]
  rw [executeLocked_memForm (q := .global q) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    exact hb')]
  rw [formRequest_memForm (q := .global q) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    exact hb')]
  simp only [WaveSctrl.raiseAluCauses_zero, issuePre_eq]
  have he : (issuePre s).execError.isSome = false := rfl
  have hc : ((issuePre s).trap.pendingAluCauses &&& (issuePre s).aluExceptionTrapEnables != 0) =
      false := by
    show ((0 : BitVec 32) &&& _ != 0) = false
    simp
  have hm : ((Mem.Cdna5.memForm name bf).mem.isNone &&
      (Mem.Cdna5.memForm name bf).memAt.isNone &&
      (Mem.Cdna5.Gen.Meta.classMeta d.cls).isSome) = false := rfl
  simp only [he, hc, hm, Bool.false_eq_true, ↓reduceIte]
  have hlsd : Mem.Cdna5.Pipe.ldsSourceData (cfg).waveSize.lanes (issuePre s).exec m.lds q = q := by
    simp [Mem.Cdna5.Pipe.ldsSourceData, hq.ldsSrc]
  have hun : Mem.Cdna5.Pipe.unmodeled (issuePre s).ident.clusterSize.toNat q = none := by
    simp [Mem.Cdna5.Pipe.unmodeled, hq.cluster]
  have hrv : ∀ pc, _ := fun pc => routeVector5_global (issuePre s) (some vt) q.toVectorReq
    pc (by simp [hva])
  have htag : ((Mem.Cdna5.MemRequest.global q).tag == "local") = false := rfl
  simp only [Machine.Cdna5.issueRequest1, hmeta, hlsd, hun, htag, Bool.false_eq_true,
    ↓reduceIte, hrv, hq.block]
  unfold Machine.Cdna5.issueRouted1
  have htk : ∀ pc, Mem.Issue.tokensOf (some vt)
      (.vector { req := q.toVectorReq, pipe := .global, issuePc := pc }) =
      [.loadcnt] := by
    intro pc
    simp [Mem.Issue.tokensOf, htok]
  simp only [htk]
  obtain ⟨st', m', hI, i1, i2, i3, i4, i5, i6, i7⟩ := initiate5_lload
    (Mem.Issue.acquire (issuePre s) [.loadcnt]) hq hasc s.clearExecError.pc
    (Mem.Issue.stamp (Mem.Issue.acquire (issuePre s) [.loadcnt]) m) htop hdata hs hp
  simp only [hI]
  have hcu : (VmOutcome.complete == VmOutcome.unavailable) = false := rfl
  have hcc : (VmOutcome.complete == VmOutcome.complete) = true := rfl
  have hC := complete5_load (Mem.Issue.acquire (issuePre s) [.loadcnt]) st' m'
    (by rw [i1]; exact hq.isLoad) (by rw [i1]; exact hq.ds2) (by rw [i1]; exact hq.transpose)
    (by rw [i1]; exact hq.ldsDst) (by rw [i1]; exact hq.buf)
  simp only [hcu, hcc, Bool.false_eq_true, ↓reduceIte, hC]
  have hW : writeVgprResult (Mem.Issue.acquire (issuePre s) [.loadcnt]) st'.req st'.response
      st'.req.laneMask = (Lanes.lanesOf E.toNat 32).foldl
        (fun Y l => Y.writeCell (.vgpr D l) (wordOf m.vm.mem.get (a l)))
        (Mem.Issue.acquire (issuePre s) [.loadcnt]) := by
    rw [i1, show q.toVectorReq.laneMask = E from hq.lanes]
    exact writeVgprResult_lload _ hq m.vm.mem.get i2 hD
  simp only [hW]
  subst hsz
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact lload_post s _ D E _ _ rfl hvm
  · exact i3
  · exact i4
  · exact i5
  · exact LogExt.congr_right (LogExt.congr_left i7 rfl rfl rfl) rfl rfl rfl

/-! ## The machine step -/

/-- The global load at word `k`: a decoded GLOBAL load of one dword with SADDR whose encoding
fields are `F` (any `scale_offset`), the SADDR pair, the VGPR offset and the destination owned. -/
structure LoadOkL (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat)
    (F : Mem.Cdna5.Flat.Fields) : Prop where
  lt : k < code.size
  spec : ∃ (d : Decode.Cdna5.DecodedInst) (name : String) (vt : Variant),
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) ∧ d.words.size = n ∧ Machine.Cdna5.isMemClass d.cls = true ∧
    Table.forms5 d.cls = some (Mem.Cdna5.memForm name ((gloadSpec name).body {})) ∧
    Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
    vt.addressing = .global ∧ vt.info.tokens = [.loadcnt] ∧
    Mem.Cdna5.Flat.Fields.ofWords d.words = F
  saddr : SaddrOkL F
  ownV : ownsVgpr cfg F.vaddr 1 = true
  ownD : ownsVgpr cfg F.vdst 1 = true
  dlt : F.vdst < 1024

/-- **The machine step of a per-lane global load** (`global_load_b32 vdst, vaddr, s[S:S+1]`, any
`scale_offset`): under VGPR-MSB mode 0, when the EXEC lanes' addresses ascend (`LaneAsc`) and
every lane's four bytes are in bounds on a readable data page, the wave is the plain issue of the
writes `lloadW`: each EXEC lane of `v[vdst]` gets the little-endian dword at its lane address
(LOADcnt acquired and released at the completion). The bytes, the layout and the script stay; the
code stays loaded. -/
theorem machine_step_lload (b : BitVec 64) {code : Array (BitVec 32)}
    {st : Isa.cdna5.State cfg} {k n : Nat} {F : Mem.Cdna5.Flat.Fields}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hS : LoadOkL b code k n F) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hm : st.slot.wave.vgprMsbMode = 0)
    (hasc : LaneAsc st.slot.wave.execMask
      (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F)) 4)
    (htop : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true →
      laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F) l +
        4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true → ∀ x,
      laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F) l
        ≤ x →
      x < laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F)
        l + 4 → DataOk st.cu.mem.vm.layout .read x)
    (hs : Scripted st.cu.mem.vm) (hvm : st.slot.wave.wait.vmcnt.toNat < 63) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      u.slot.wave = issuePost st.slot.wave (lloadW st.cu.mem.vm.mem.get st.slot.wave.execMask
        (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F))
        F.vdst) n ∧
      u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted u.cu.mem.vm ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .read st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F)) 4) := by
  obtain ⟨d, name, vt, hd, hsz, hmc, hform, hmeta, hva, htok, hF⟩ := hS.spec
  have hpg : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  obtain ⟨hrun, hq⟩ := gloadReqL_of name F st.slot.wave hm hS.saddr hS.ownV
  have hbody : (ExceptT.run ((gloadSpec name).body {} cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc st.slot.wave) =
      .ok { result := { writes := [] }
            req := some (.global (gloadQS name F st.slot.wave)) } := by
    rw [gload_body]
    have hw : (Step.Cdna5.instOfDecoded d).words = d.words := rfl
    rw [hw, hF, hrun]
  have key : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn) ∧ dn.fx.cancelled = false ∧
        dn.post = issuePost st.slot.wave (lloadW st.cu.mem.vm.mem.get st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F))
          F.vdst) n ∧
        dn.mem.vm.mem = st.cu.mem.vm.mem ∧
        dn.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted dn.mem.vm ∧
        LogExt vm dn.mem.vm (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .read st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F)) 4) := by
    intro w ic vm hf hdw hvl hvm' hvs'
    have hs' : Scripted vm := fun j => by
      show vm.script j = _
      rw [hvs']; exact hs j
    have hbl : (ExceptT.run ((gloadSpec name).body {} cfg (Step.Cdna5.instOfDecoded d))).run
        (readLoc (Mem.Cdna5.lockedPre st.slot.wave)) =
        .ok { result := { writes := [] }
              req := some (.global (gloadQS name F st.slot.wave)) } := by
      rw [readLoc_lockedPre]; exact hbody
    have ht : Machine.Cdna5.handsOverTensor cfg Table.forms5 w st.slot.wave = false :=
      handsOverTensor_memForm hdw hform hbl (fun _ h => by cases h)
    rw [Verify.MachineCdna5Mem.memIssueAll_of_not_tensor _ ht]
    obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := memIssue_lload (m := { st.cu.mem with vm })
      hdw hsz hform hmeta hva htok hbody hq hasc hS.ownD htop
      (fun l h1 h2 x h3 h4 => by
        show DataOk vm.layout .read x; rw [hvl]; exact hdata l h1 h2 x h3 h4) hs'
      (by show 0 < vm.layout.pageBytes; rw [hvl]; exact hpg) hvm
    refine ⟨dn, h1, h2, ?_, ?_, ?_, h6, ?_⟩
    · rw [h3]; show issuePost _ (lloadW vm.mem.get _ _ _) n = _; rw [hvm']
    · rw [h4]; exact hvm'
    · rw [h5]; exact hvl
    · have e : vm.layout.pageBytes = st.cu.mem.vm.layout.pageBytes := by rw [hvl]
      rw [Verify.AccessLog.laneOrderedRuns_laneArr (by decide) hq.addr] at h7
      exact e ▸ h7
  obtain ⟨w, ic, vm, hf, hdw, hvl, hvm', hvs'⟩ := fetch_decode hl hS.lt hpc hd
  obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := key w ic vm hf hdw hvl hvm' hvs'
  have hfl : LogExt st.cu.mem.vm vm [] :=
    Verify.AccessLog.fetch_lines_log hl.fit hl.lines hS.lt (by rw [← hpc]; exact hf)
  have hpw : Auto.PlainW (lloadW st.cu.mem.vm.mem.get st.slot.wave.execMask
      (laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1) (Mem.Cdna5.Flat.signedIoffset F))
      F.vdst) := Auto.plainW_vWrites_range hS.dlt _ _
  have hiss' : RjIsa.Step.issuable dn.post = true := by
    rw [h3, issuable_issuePost n (Auto.status_applyWrites hpw _ (.inl rfl))
      (Auto.status_applyWrites hpw _ (.inr (.inl rfl)))
      (Auto.status_applyWrites hpw _ (.inr (.inr rfl)))]
    exact hiss
  have hcode : ∀ j (h : j < code.size),
      MachineLift.wordAt dn.mem.vm.mem (b.toNat + 4 * j) = code[j] := by
    intro j hj
    rw [h4]; exact hl.words j hj
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := machine_step_mem (inp := inp) b hiss hrel hidle hl hS.lt
    hpc hd hmc (fun w' ic' vm' hf' hdw' hvl' hvm'' hvs'' => by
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

/-- The per-lane global load at word `k`: `LoadOkL` with the destination `D`, the SADDR `S`, the
VGPR offset `V`, the scale `sc` and the offset field `ioff`. -/
def LLoadAt (b : BitVec 64) (code : Array (BitVec 32)) (k n D S V sc : Nat) (ioff : BitVec 64) :
    Prop :=
  ∃ F, LoadOkL b code k n F ∧ F.vdst = D ∧ F.saddr = S ∧ F.vaddr = V ∧ scaleOf F 1 = sc ∧
    Mem.Cdna5.Flat.signedIoffset F = ioff

/-- **A per-lane global load** `global_load_b32 v[D], v[V], s[S:S+1] offset:ioff [scale_offset]`
(SADDR, per-lane VGPR offset), in the form a proof closes by evaluation. -/
theorem lloadAt_of {b : BitVec 64} {code : Array (BitVec 32)} {k n D S V sc : Nat}
    {ioff : BitVec 64} {d : Decode.Cdna5.DecodedInst} {name : String}
    (hk : k < code.size)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name ((gloadSpec name).body {})))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.global, [.loadcnt]))
    (hF : SaddrOkL (Mem.Cdna5.Flat.Fields.ofWords d.words))
    (hoV : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords d.words).vaddr 1 = true)
    (hoD : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords d.words).vdst 1 = true)
    (hD : (Mem.Cdna5.Flat.Fields.ofWords d.words).vdst = D) (hD' : D < 1024)
    (hS : (Mem.Cdna5.Flat.Fields.ofWords d.words).saddr = S)
    (hV : (Mem.Cdna5.Flat.Fields.ofWords d.words).vaddr = V)
    (hsc : scaleOf (Mem.Cdna5.Flat.Fields.ofWords d.words) 1 = sc)
    (hI : Mem.Cdna5.Flat.signedIoffset (Mem.Cdna5.Flat.Fields.ofWords d.words) = ioff) :
    LLoadAt b code k n D S V sc ioff := by
  obtain ⟨vt, hvt, hva, htk⟩ : ∃ vt, Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
      vt.addressing = .global ∧ vt.info.tokens = [.loadcnt] := by
    revert hmeta
    cases Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) with
    | none => intro h; cases h
    | some vt =>
      intro h
      have h' := Option.some.inj h
      exact ⟨vt, rfl, congrArg Prod.fst h', congrArg Prod.snd h'⟩
  exact ⟨_, ⟨hk, ⟨d, name, vt, hd, hsz, hm, hform, hvt, hva, htk, rfl⟩, hF, hoV, hoD,
    by rw [hD]; exact hD'⟩, hD, hS, hV, hsc, hI⟩

/-! ## One step of the run invariant -/

section
open RjIsa.Logic.Examples.Cdna5 (exitTest_at execOf)
open RjIsa.Logic.Cdna5.Auto (InstOkW postW ready_postW wait_postW pc_postW)

/-- A machine step from a state whose PC is at word `k < code.size` of the region, followed by a
run of the region from the next state, is a run of the region. -/
theorem reach_step {b : BitVec 64} {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout}
    {Pr : Isa.cdna5.State cfg → Prop} {st u : Isa.cdna5.State cfg} {s : WaveState cfg}
    {M : Bytes} {k : Nat} {o : Outcome (Isa.cdna5.State cfg)}
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k))
    (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (h1 : (mmachine cfg Table.forms5 inp).step b () st = .next u)
    (h2 : Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
      ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) u o) :
    Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
      ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st o := by
  refine Reach.next ?_ h1 h2
  rw [exitTest_m b code Pr hJ.wave, exitTest_at b code k hpc (Nat.le_of_lt hk) hs]
  simp [Nat.ne_of_lt hk]

/-- The run of a region at its end: the state is the exit. -/
theorem reach_end {b : BitVec 64} {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout}
    {Pr : Isa.cdna5.State cfg → Prop} {st : Isa.cdna5.State cfg} {s : WaveState cfg}
    {M : Bytes} (hJ : MInv inp b code w0 L st s M)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * code.size)) (hs : code.size < 2 ^ 32) :
    Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
      ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit st) := by
  refine Reach.of_ex ?_
  rw [exitTest_m b code Pr hJ.wave, exitTest_at b code code.size hpc (Nat.le_refl _) hs]
  simp

/-- An issue-level step (ALU instruction or satisfied wait) keeps the run invariant. -/
theorem minv_alu_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n : Nat} {W : WaveState cfg → List Write} {g : Option WaitTarget}
    (hI : InstOkW b code k n W g) (htg : (g.all fun t => t.satisfied w0) = true)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (postW s (W s) n g) M ∧
      LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  obtain ⟨-, hI⟩ := hI
  have hsat : (g.all fun t => t.satisfied s.wait) = true := by rw [hJ.wait]; exact htg
  obtain ⟨hpl, hst⟩ := hI s hJ.ready hsat hpc
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ := RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst
    hJ.wave hJ.ready.iss hJ.idle hJ.loaded
  exact ⟨u, h1, ⟨h2, by rw [h6]; exact hJ.mem, ready_postW n g hJ.ready hpl,
    by rw [wait_postW]; exact hJ.wait, h3, h4, fun j => by rw [h7]; exact hJ.script j,
    by rw [h5]; exact hJ.layout⟩, hlg⟩

/-- `minv_alu_log` without the log. -/
theorem minv_alu (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n : Nat} {W : WaveState cfg → List Write} {g : Option WaitTarget}
    (hI : InstOkW b code k n W g) (htg : (g.all fun t => t.satisfied w0) = true)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (postW s (W s) n g) M := by
  obtain ⟨u, h1, h2, -⟩ := minv_alu_log hrel hI htg hJ hpc
  exact ⟨u, h1, h2⟩

/-- A scalar load keeps the run invariant: the wave is the plain issue of its SGPR writes. -/
theorem minv_sload_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n D cnt : Nat} {A : (Loc → BitVec 64) → BitVec 64}
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62)
    (hL : LoadOk b code k n D cnt A) (ha : AccessOk L ⟨.read, A (readLoc s), 4 * cnt⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (loadW M D cnt (A (readLoc s))) n) M ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (transferKeys L.pageBytes .read (A (readLoc s)).toNat (4 * cnt)) := by
  obtain ⟨d, name, mt, vt, hd, hsz, hm, hform, hmeta, htok, hbody⟩ := hL.spec
  have hraw : A (readLoc st.slot.wave) = A (readLoc s) := by
    rw [← hJ.wave]
    exact hL.cells _ _ fun x => by
      show (st.slot.wave.readCell x).setWidth 64 =
        ((withClocks inp st.cu.cursor st.slot.wave).readCell x).setWidth 64
      rw [readCell_withClocks]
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
    hJ.script (by rw [hw]; exact hroom.1) (by rw [hw]; exact hroom.2)
  have hpw := plainW_loadW M (A (readLoc s)) hL.inb
  have hpost : withClocks inp u.cu.cursor u.slot.wave =
      issuePost s (loadW M D cnt (A (readLoc s))) n := by
    rw [h2, h3, issuePost_withClocks, hJ.wave, hraw, hJ.mem]
  exact ⟨u, h1, ⟨hpost, by rw [h6]; exact hJ.mem,
    RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready hpw,
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8,
    by rw [h7]; exact hJ.layout⟩, by rw [hJ.layout, hraw] at hlg; exact hlg⟩

/-- `minv_sload_log` without the log. -/
theorem minv_sload (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n D cnt : Nat} {A : (Loc → BitVec 64) → BitVec 64}
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62)
    (hL : LoadOk b code k n D cnt A) (ha : AccessOk L ⟨.read, A (readLoc s), 4 * cnt⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (loadW M D cnt (A (readLoc s))) n) M := by
  obtain ⟨u, h1, h2, -⟩ := minv_sload_log hrel hroom hL ha hJ hpc
  exact ⟨u, h1, h2⟩

/-- A per-lane global store keeps the run invariant: the wave is the plain issue without writes,
the bytes are `lstoreMem`. -/
theorem minv_lstore_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n cnt S V R sc : Nat} {ioff : BitVec 64}
    (hroom : w0.vscnt.toNat < 63) (hS : LStoreAt b code k n cnt S V R sc ioff)
    (hc : LaneAsc (execOf s) (laneAddrs s S V sc ioff) (4 * cnt))
    (ha : ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.write, laneAddr s S V sc ioff l, 4 * cnt⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s [] n)
        (lstoreMem M (execOf s) (laneAddrs s S V sc ioff) (4 * cnt) (laneByte s R)) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys L.pageBytes .write (execOf s) (laneAddrs s S V sc ioff) (4 * cnt)) := by
  obtain ⟨F, hS, hFS, hFV, hFR, hFsc, hFI⟩ := hS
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
    hJ.script (by rw [hw]; exact hroom)
  have hpost : withClocks inp u.cu.cursor u.slot.wave = issuePost s [] n := by
    rw [h2, h3, issuePost_withClocks, hJ.wave]
  exact ⟨u, h1, ⟨hpost, by rw [h6, hJ.mem, hex, haddr, hlb],
    RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready (fun _ h => by cases h),
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8,
    by rw [h7]; exact hJ.layout⟩, by rw [hJ.layout, hex, haddr] at hlg; exact hlg⟩

/-- `minv_lstore_log` without the log. -/
theorem minv_lstore (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n cnt S V R sc : Nat} {ioff : BitVec 64}
    (hroom : w0.vscnt.toNat < 63) (hS : LStoreAt b code k n cnt S V R sc ioff)
    (hc : LaneAsc (execOf s) (laneAddrs s S V sc ioff) (4 * cnt))
    (ha : ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.write, laneAddr s S V sc ioff l, 4 * cnt⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s [] n)
        (lstoreMem M (execOf s) (laneAddrs s S V sc ioff) (4 * cnt) (laneByte s R)) := by
  obtain ⟨u, h1, h2, -⟩ := minv_lstore_log hrel hroom hS hc ha hJ hpc
  exact ⟨u, h1, h2⟩

/-- **A per-lane global load keeps the run invariant**: the wave is the plain issue of the
writes `lloadW M (execOf s) (laneAddrs ..) D` (each EXEC lane of `v[D]` gets the dword of the
bytes `M` at its lane address), the bytes stay. -/
theorem minv_lload_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n D S V sc : Nat} {ioff : BitVec 64}
    (hroom : w0.vmcnt.toNat < 63) (hS : LLoadAt b code k n D S V sc ioff)
    (hc : LaneAsc (execOf s) (laneAddrs s S V sc ioff) 4)
    (ha : ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.read, laneAddr s S V sc ioff l, 4⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (lloadW M (execOf s) (laneAddrs s S V sc ioff) D) n)
        M ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys L.pageBytes .read (execOf s) (laneAddrs s S V sc ioff) 4) := by
  obtain ⟨F, hS, hFD, hFS, hFV, hFsc, hFI⟩ := hS
  have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hJ.loaded.fit
  have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
    rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hJ.wave, hpc,
      pc_toNat hfit (Nat.le_of_lt hS.lt)]
  have hw : st.slot.wave.wait = w0 := by rw [← hJ.wait, ← hJ.wave]; rfl
  have hrc : ∀ x, st.slot.wave.readCell x = s.readCell x := fun x => by
    rw [← hJ.wave, readCell_withClocks]
  have hex : st.slot.wave.execMask = execOf s := by
    rw [show execOf s = s.execMask from Vint.execMaskP_readLoc s, ← hJ.wave]; rfl
  have haddr : laneAddrs st.slot.wave F.saddr F.vaddr (scaleOf F 1)
      (Mem.Cdna5.Flat.signedIoffset F) = laneAddrs s S V sc ioff := by
    funext l
    simp only [laneAddrs, laneAddr, hrc, hFS, hFV, hFsc, hFI]
  have hm : st.slot.wave.vgprMsbMode = 0 := by
    have := hJ.ready.bank
    rw [← hJ.wave] at this
    exact this
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, hlg⟩ := machine_step_lload (inp := inp) b
    (by rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hJ.wave];
        exact hJ.ready.iss)
    (hrel _) hJ.idle hJ.loaded hS hpc' hm (by rw [hex, haddr]; exact hc)
    (fun l hl he => by rw [haddr]; exact (ha l hl (by rw [← hex]; exact he)).1)
    (fun l hl he x h1 h2 => by
      rw [hJ.layout]
      rw [haddr] at h1 h2
      have := (ha l hl (by rw [← hex]; exact he)).2 (x - laneAddrs s S V sc ioff l)
        (show _ < 4 by omega)
      simp only at this
      rwa [show (laneAddr s S V sc ioff l).toNat + (x - laneAddrs s S V sc ioff l) = x by
        simp only [laneAddrs] at h1 ⊢; omega] at this)
    hJ.script (by rw [hw]; exact hroom)
  have hpw : Auto.PlainW (lloadW M (execOf s) (laneAddrs s S V sc ioff) D) :=
    Auto.plainW_vWrites_range (by rw [← hFD]; exact hS.dlt) _ _
  have hpost : withClocks inp u.cu.cursor u.slot.wave =
      issuePost s (lloadW M (execOf s) (laneAddrs s S V sc ioff) D) n := by
    rw [h2, h3, issuePost_withClocks, hJ.wave, hJ.mem, hex, haddr, hFD]
  exact ⟨u, h1, ⟨hpost, by rw [h6]; exact hJ.mem,
    RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready hpw,
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8,
    by rw [h7]; exact hJ.layout⟩, by rw [hJ.layout, hex, haddr] at hlg; exact hlg⟩

/-- `minv_lload_log` without the log. -/
theorem minv_lload (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n D S V sc : Nat} {ioff : BitVec 64}
    (hroom : w0.vmcnt.toNat < 63) (hS : LLoadAt b code k n D S V sc ioff)
    (hc : LaneAsc (execOf s) (laneAddrs s S V sc ioff) 4)
    (ha : ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.read, laneAddr s S V sc ioff l, 4⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (lloadW M (execOf s) (laneAddrs s S V sc ioff) D) n)
        M := by
  obtain ⟨u, h1, h2, -⟩ := minv_lload_log hrel hroom hS hc ha hJ hpc
  exact ⟨u, h1, h2⟩

end

end RjIsa.Logic.Cdna5.Lift
