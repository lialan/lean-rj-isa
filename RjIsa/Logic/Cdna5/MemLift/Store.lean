-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.Load

/-!
# The lanes of a uniform global store

A global store whose EXEC lanes all write at one address `A` (a VGPR offset uniform on the EXEC
lanes), `stride` bytes each: the coalesced runs of the lanes are single-lane runs in lane order
(`coalescedRuns_uniform`), lane `l`'s request takes the payload at `l * stride` (`laneReq`), and
transferring the requests writes each lane's bytes at `A` in lane order
(`transferRequests_writes`, under `WReqOk`: every request in bounds on a data page).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.MemLift

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem
open RjIsa.Verify.MachineMem (Scripted DataOk mem_lanesOf lanesOf_pairwise transferLoop_write
  transfer_eq drop_cons_of_lt drop_nil_of_le transferRequests_none)

/-! ## The lane runs of a store with one address on every lane -/

/-- The run of lane `l` alone at `A`. -/
def single (A stride l : Nat) : Lanes.Run := ⟨A, 1 <<< l, l, stride, true⟩

theorem go_none_uniform {addrs : Array Nat} {mask A stride : Nat} (hs : 0 < stride)
    (full : Bool) (hfull : full = true → Lanes.addr addrs 0 = A)
    (hu : ∀ l, l < 32 → mask.testBit l = true → Lanes.addr addrs l = A) :
    ∀ (rest : List Nat) (prev : Nat), prev < 32 → mask.testBit prev = true →
      (∀ l ∈ rest, l < 32 ∧ mask.testBit l = true) →
      Lanes.coalescedRuns.go addrs mask 32 stride full prev rest = none
  | [], _, _, _, _ => by simp only [Lanes.coalescedRuns.go]
  | lane :: rest, prev, hp, hpa, hr => by
    obtain ⟨h2, h3⟩ := hr lane (List.mem_cons_self ..)
    have e1 := hu prev hp hpa
    have e2 := hu lane h2 h3
    have hov : Lanes.provesLaneOverlap addrs mask prev lane stride = true := by
      unfold Lanes.provesLaneOverlap
      have hm : prev ∈ Lanes.lanesOf mask (prev + 1) := mem_lanesOf.2 ⟨by omega, hpa⟩
      have hany : (Lanes.lanesOf mask (prev + 1)).any (fun p =>
          decide ((if Lanes.addr addrs lane > Lanes.addr addrs p then
            Lanes.addr addrs lane - Lanes.addr addrs p
            else Lanes.addr addrs p - Lanes.addr addrs lane) < stride)) = true := by
        rw [List.any_eq_true]
        refine ⟨prev, hm, ?_⟩
        rw [e1, e2]
        simp [hs]
      simp only [hany, Bool.or_true]
    have hm0 : (if full && decide (lane > 1) && Lanes.addr addrs lane == Lanes.addr addrs 0 + stride
        then Lanes.interleavedRowMask addrs lane 32 stride else 0) = 0 := by
      cases full with
      | false => simp
      | true =>
        have := hfull rfl
        rw [e2, this]
        simp only [Bool.true_and]
        have : stride ≠ 0 := by omega
        simp [this]
    simp only [Lanes.coalescedRuns.go]
    have hc : (decide (Lanes.addr addrs prev > Lanes.maxU64 - stride) ||
        decide (Lanes.addr addrs lane < Lanes.addr addrs prev + stride) ||
        (lane != prev + 1 && Lanes.addr addrs lane == Lanes.addr addrs prev + stride)) = true := by
      rw [e1, e2]
      simp [hs]
    rw [ite_eq_left hc]
    simp only [hm0, hov, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]

theorem lanesOf_nil_of_mod {mask : Nat} (hz : mask % 2 ^ 32 = 0) : Lanes.lanesOf mask 32 = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro l hl
  rw [mem_lanesOf] at hl
  have := Nat.testBit_mod_two_pow mask 32 l
  rw [hz, Nat.zero_testBit, hl.2] at this
  simp [hl.1] at this

/-- The step of `laneOrderedRuns` on lane `l`. -/
def stepU (addrs : Array Nat) (stride : Nat) (acc : List Lanes.Run × Option Lanes.Run) (l : Nat) :
    List Lanes.Run × Option Lanes.Run :=
  match acc.2 with
  | some r =>
    let last := r.firstLane + r.size / stride - 1
    if last + 1 == l && Lanes.addr addrs last ≤ Lanes.maxU64 - stride &&
        Lanes.addr addrs l == Lanes.addr addrs last + stride then
      (acc.1, some { r with laneMask := r.laneMask ||| (1 <<< l), size := r.size + stride })
    else (acc.1 ++ [r], some ⟨Lanes.addr addrs l, 1 <<< l, l, stride, true⟩)
  | none => (acc.1, some ⟨Lanes.addr addrs l, 1 <<< l, l, stride, true⟩)

theorem foldl_stepU {addrs : Array Nat} {A stride : Nat} (hs : 0 < stride) :
    ∀ (xs : List Nat) (rs : List Lanes.Run) (l0 : Nat), (∀ x ∈ xs, Lanes.addr addrs x = A) →
      Lanes.addr addrs l0 = A →
      (xs.foldl (stepU addrs stride) (rs, some (single A stride l0))).1 ++
        (xs.foldl (stepU addrs stride) (rs, some (single A stride l0))).2.toList =
        rs ++ (l0 :: xs).map (single A stride)
  | [], rs, l0, _, _ => by simp
  | x :: xs, rs, l0, hx, h0 => by
    have ex := hx x (List.mem_cons_self ..)
    have hstep : stepU addrs stride (rs, some (single A stride l0)) x =
        (rs ++ [single A stride l0], some (single A stride x)) := by
      have hd : stride / stride = 1 := Nat.div_self hs
      have : stride ≠ 0 := by omega
      simp [stepU, single, hd, ex, h0, this]
    rw [List.foldl_cons, hstep, foldl_stepU hs xs _ x (fun y hy => hx y (List.mem_cons_of_mem _ hy)) ex]
    simp

theorem laneOrderedRuns_uniform {addrs : Array Nat} {mask A stride : Nat} (hs : 0 < stride)
    (hu : ∀ l ∈ Lanes.lanesOf mask 32, Lanes.addr addrs l = A) :
    Lanes.laneOrderedRuns addrs mask 32 stride =
      (Lanes.lanesOf mask 32).map (single A stride) := by
  have e : Lanes.laneOrderedRuns addrs mask 32 stride =
      ((Lanes.lanesOf mask 32).foldl (stepU addrs stride) ([], none)).1 ++
        ((Lanes.lanesOf mask 32).foldl (stepU addrs stride) ([], none)).2.toList := rfl
  rw [e]
  revert hu
  generalize Lanes.lanesOf mask 32 = ls
  intro hu
  cases ls with
  | nil => rfl
  | cons l0 xs =>
    have h0 := hu l0 (List.mem_cons_self ..)
    have hst : stepU addrs stride ([], none) l0 = ([], some (single A stride l0)) := by
      simp [stepU, single, h0]
    rw [List.foldl_cons, hst, foldl_stepU hs xs [] l0
      (fun y hy => hu y (List.mem_cons_of_mem _ hy)) h0]
    simp

/-- A store whose lanes share one address is cut into one run per lane, in lane order. -/
theorem coalescedRuns_uniform {addrs : Array Nat} {mask A stride : Nat} (hs : 0 < stride)
    (hu : ∀ l ∈ Lanes.lanesOf mask 32, Lanes.addr addrs l = A) :
    Lanes.coalescedRuns addrs mask 32 stride = (Lanes.lanesOf mask 32).map (single A stride) := by
  have hu' : ∀ l, l < 32 → mask.testBit l = true → Lanes.addr addrs l = A :=
    fun l h1 h2 => hu l (mem_lanesOf.2 ⟨h1, h2⟩)
  unfold Lanes.coalescedRuns
  by_cases h : (mask % 2 ^ 32 == 0 || stride == 0) = true
  · rw [ite_eq_left h]
    have hz : mask % 2 ^ 32 = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact h
      · omega
    rw [lanesOf_nil_of_mod hz]
    rfl
  · rw [ite_eq_right h]
    have hfull : (mask % 2 ^ 32 == 2 ^ 32 - 1) = true → Lanes.addr addrs 0 = A := by
      intro h
      apply hu' 0 (by omega)
      have h' : mask % 2 ^ 32 = 2 ^ 32 - 1 := by simpa using h
      have := Nat.testBit_mod_two_pow mask 32 0
      rw [h'] at this
      simpa using this.symm
    have hg : Lanes.coalescedRuns.go addrs mask 32 stride (mask % 2 ^ 32 == 2 ^ 32 - 1)
        ((Lanes.lanesOf mask 32).headD 0) ((Lanes.lanesOf mask 32).drop 1) = none := by
      have hm : ∀ l, l ∈ Lanes.lanesOf mask 32 → l < 32 ∧ mask.testBit l = true :=
        fun l h => mem_lanesOf.1 h
      revert hm
      generalize Lanes.lanesOf mask 32 = ls
      intro hm
      cases ls with
      | nil => rfl
      | cons f rest =>
        obtain ⟨hf1, hf2⟩ := hm f (List.mem_cons_self ..)
        exact go_none_uniform hs _ hfull hu' rest f hf1 hf2
          (fun l hl => hm l (List.mem_cons_of_mem _ hl))
    simp only [hg]
    exact laneOrderedRuns_uniform hs hu

/-! ## The request list -/

/-- The request of lane `l`'s run. -/
def laneReq (A stride l : Nat) : TReq := ⟨A, l * stride, stride, 0⟩

theorem foldl_add_runs {stride : Nat} (g : Progress → Lanes.Run → Progress)
    (hg : ∀ p r, r.laneOrdered = true → g p r = p.add ⟨r.address, r.firstLane * stride, r.size, 0⟩)
    (A : Nat) :
    ∀ (ls : List Nat) (p : Progress), (ls.map (single A stride)).foldl g p =
      { p with requests := p.requests ++ (ls.map (laneReq A stride)).toArray }
  | [], p => by simp
  | l :: ls, p => by
    rw [List.map_cons, List.foldl_cons, hg p _ rfl, foldl_add_runs g hg A ls]
    have e : p.requests.push (laneReq A stride l) ++ (ls.map (laneReq A stride)).toArray =
        p.requests ++ ((l :: ls).map (laneReq A stride)).toArray := by
      apply Array.ext'
      simp
    show ({ p with requests := p.requests.push (laneReq A stride l) ++
      (ls.map (laneReq A stride)).toArray } : Progress) = _
    rw [e]

/-! ## The transfers of a request list -/

/-- The bytes after request `r` writes from `buf`. -/
def writeReq (buf : Array (BitVec 8)) (g : Nat → BitVec 8) (r : TReq) : Nat → BitVec 8 := fun x =>
  if r.address ≤ x ∧ x < r.address + r.size then buf.getD (r.offset + (x - r.address)) 0 else g x

/-- A write request the transfers complete: plain, its slots in the payload, its bytes data
bytes. -/
structure WReqOk (L : Layout) (N : Nat) (r : TReq) : Prop where
  plain : r.reordered = 0
  fits : r.offset + r.size ≤ N
  top : r.address + r.size ≤ 2 ^ 64
  data : ∀ x, r.address ≤ x → x < r.address + r.size → DataOk L .write x

theorem transferRequests_writes (L : Layout) (hp : 0 < L.pageBytes) :
    ∀ (fuel : Nat) (st : VState) (m : MemSys),
      (∀ r ∈ st.progress.requests.toList.drop st.progress.index,
        WReqOk L st.req.storeData.size r) →
      st.progress.completed = 0 → st.req.isLoad = false →
      st.progress.requests.size - st.progress.index < fuel →
      m.vm.layout = L → Scripted m.vm →
      (transferRequests fuel st m).1 = .complete ∧
      (transferRequests fuel st m).2.1.req = st.req ∧
      (transferRequests fuel st m).2.2.vm.mem.get =
        (st.progress.requests.toList.drop st.progress.index).foldl (writeReq st.req.storeData)
          m.vm.mem.get ∧
      (transferRequests fuel st m).2.2.vm.layout = L ∧
      Scripted (transferRequests fuel st m).2.2.vm ∧
      (transferRequests fuel st m).2.2.lds = m.lds
  | 0, _, _, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, st, m, hR, hc, hl, hf, hL, hs => by
    by_cases hi : st.progress.index < st.progress.requests.size
    · have hget : st.progress.requests[st.progress.index]? =
          some st.progress.requests[st.progress.index] := Array.getElem?_eq_getElem hi
      have hd := drop_cons_of_lt hi
      have hr := hR st.progress.requests[st.progress.index] (by rw [hd]; exact List.mem_cons_self ..)
      generalize hq : st.progress.requests[st.progress.index] = q at hget hr hd
      have hreord : (q.reordered != 0) = false := by simp [hr.plain]
      unfold transferRequests
      simp only [hget, hreord, Bool.false_eq_true, ↓reduceIte, hl, hc, Bool.not_false,
        Bool.and_false]
      rw [transfer_eq _ _ _ _ _ _ _ hr.top]
      have hdx : ∀ x, q.address + 0 ≤ x → x < q.address + q.size →
          DataOk m.vm.layout .write x := by
        intro x h1 h2
        rw [hL]
        exact hr.data x (by omega) h2
      obtain ⟨t1, t2, t3, t4⟩ := transferLoop_write q.address q.size q.offset (q.size + 1) 0
        m.vm st.req.storeData hs (by rw [hL]; exact hp) (by omega) (Nat.zero_le _)
        hr.fits hdx
      generalize htr : Vm.transferLoop (q.size + 1) m.vm .write q.address q.size q.offset 0
        st.req.storeData = tr at t1 t2 t3 t4
      obtain ⟨o, done, buf, vm⟩ := tr
      simp only at t1 t2 t3 t4
      subst t1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, i0, i2, i3, i4, i5⟩ := transferRequests_writes L hp fuel
        { st with
          progress := { st.progress with index := st.progress.index + 1, completed := 0 } }
        { m with vm := vm }
        (fun r hr' => by
          have : r ∈ st.progress.requests.toList.drop st.progress.index := by
            rw [hd]; exact List.mem_cons_of_mem _ hr'
          exact hR r this)
        rfl hl
        (by show st.progress.requests.size - (st.progress.index + 1) < fuel; omega)
        (by show vm.layout = L; rw [t3, hL]) t4
      refine ⟨i1, i0, ?_, i3, i4, i5⟩
      rw [i2, hd, List.foldl_cons]
      congr 1
      funext x
      show vm.mem.get x = _
      rw [t2 x]
      simp only [writeReq, Nat.add_zero]
    · have hget : st.progress.requests[st.progress.index]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [transferRequests_none hget]
      refine ⟨rfl, rfl, ?_, hL, hs, rfl⟩
      rw [drop_nil_of_le (by omega)]
      rfl

end RjIsa.Logic.Cdna5.MemLift
