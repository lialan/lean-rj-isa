-- SPDX-License-Identifier: MIT
import RjIsa.Verify.MachineMem

/-!
# The access log of completed transfers

The address space records every data access of the backing in its log (`Mem.Vm.log`, one
`Access` per backing call, in completion order) and every reported fault in `Mem.Vm.faults`.
This file states what a transfer that completes leaves in them.

* `LogKey`, `key`: what an entry records of the access itself: the operation, a read's access
  kind, the first address, the size, the outcome and whether the outcome was injected. The other
  fields (the bytes, the wave's counters at the access) are not part of the key.
* `LogExt v v' ks`: the address space `v'` is `v` with entries appended to the log whose keys are
  `ks`, the fault-reporter calls and the translation-fault count kept.
* `pageChunks`, `chunkKey`, `transferKeys`: a translated transfer of `n` bytes at `a` over data
  bytes reaches the backing once per page (`Vm.transferLoop` cuts at the page end), so it logs one
  complete entry per page chunk, in address order.
* `transferLoop_log`, `transfer_log`, `transferRequests_log`: the transfers log exactly these
  entries.
* `fetch_code_log`: an instruction fetch on code lines logs nothing (a code-page read is a fetch,
  `Vm.read`).
-/

set_option maxRecDepth 100000

namespace RjIsa.Verify.AccessLog

open RjIsa RjIsa.Mem RjIsa.Machine
open RjIsa.Verify.MachineMem (Scripted DataOk)

/-! ## Log keys -/

/-- What a log entry records of the access itself. -/
structure LogKey where
  op : AccessOp
  kind : Option AccessKind
  addr : Nat
  size : Nat
  outcome : VmOutcome
  injected : Bool
  deriving DecidableEq, Repr

/-- The key of a log entry. -/
def key (a : Access) : LogKey := ⟨a.op, a.kind, a.addr, a.size, a.outcome, a.injected⟩

/-- `v'` is `v` with entries of keys `ks` appended to the log; the fault-reporter calls and the
translation-fault count are kept. -/
def LogExt (v v' : Vm) (ks : List LogKey) : Prop :=
  (∃ es : List Access, v'.log = v.log ++ es.toArray ∧ es.map key = ks) ∧
    v'.faults = v.faults ∧ v'.translationFaults = v.translationFaults

theorem LogExt.refl (v : Vm) : LogExt v v [] := ⟨⟨[], by simp, rfl⟩, rfl, rfl⟩

theorem LogExt.of_eq {v v' : Vm} (h1 : v'.log = v.log) (h2 : v'.faults = v.faults)
    (h3 : v'.translationFaults = v.translationFaults) : LogExt v v' [] :=
  ⟨⟨[], by simp [h1], rfl⟩, h2, h3⟩

theorem LogExt.trans {u v w : Vm} {k₁ k₂ : List LogKey} (h₁ : LogExt u v k₁)
    (h₂ : LogExt v w k₂) : LogExt u w (k₁ ++ k₂) := by
  obtain ⟨⟨e₁, l₁, m₁⟩, f₁, t₁⟩ := h₁
  obtain ⟨⟨e₂, l₂, m₂⟩, f₂, t₂⟩ := h₂
  refine ⟨⟨e₁ ++ e₂, ?_, by rw [List.map_append, m₁, m₂]⟩, f₂.trans f₁, t₂.trans t₁⟩
  rw [l₂, l₁, Array.append_assoc]
  simp

/-- Rewrite the keys of a `LogExt`. -/
theorem LogExt.keys {v v' : Vm} {k k' : List LogKey} (h : LogExt v v' k) (e : k = k') :
    LogExt v v' k' := e ▸ h

theorem LogExt.congr_left {v w v' : Vm} {k : List LogKey} (h : LogExt w v' k)
    (h1 : w.log = v.log) (h2 : w.faults = v.faults)
    (h3 : w.translationFaults = v.translationFaults) : LogExt v v' k :=
  (LogExt.of_eq h1 h2 h3).trans h |>.keys (List.nil_append _)

theorem LogExt.congr_right {v w v' : Vm} {k : List LogKey} (h : LogExt v w k)
    (h1 : v'.log = w.log) (h2 : v'.faults = w.faults)
    (h3 : v'.translationFaults = w.translationFaults) : LogExt v v' k :=
  h.trans (LogExt.of_eq h1 h2 h3) |>.keys (List.append_nil _)

/-! ## The page chunks of a transfer -/

/-- The chunks `(address, bytes)` of a translated transfer of `[addr + done, addr + total)` on
pages of `pb` bytes: each ends at its page end or at the transfer's end (`Vm.transferLoop`). -/
def pageChunks (pb addr total : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, done =>
    if total ≤ done then []
    else (addr + done, min (total - done) (pb - (addr + done) % pb)) ::
      pageChunks pb addr total fuel (done + min (total - done) (pb - (addr + done) % pb))

/-- The key of a complete, not injected backing access of kind `k` to a chunk: a write for
`write`, a read of kind `k` otherwise. -/
def chunkKey (k : AccessKind) (c : Nat × Nat) : LogKey :=
  if k == .write then ⟨.write, none, c.1, c.2, .complete, false⟩
  else ⟨.read, some k, c.1, c.2, .complete, false⟩

/-- **The log keys of a translated transfer** of `n` bytes at `a`, of kind `k`, on pages of
`pb` bytes: one complete access per page chunk, in address order. -/
def transferKeys (pb : Nat) (k : AccessKind) (a n : Nat) : List LogKey :=
  (pageChunks pb a n (n + 1) 0).map (chunkKey k)

/-- Every chunk lies in the transfer's range. -/
theorem pageChunks_sub {pb addr total : Nat} :
    ∀ (fuel done : Nat), ∀ c ∈ pageChunks pb addr total fuel done,
      addr + done ≤ c.1 ∧ c.1 + c.2 ≤ addr + total
  | 0, _, c, h => by simp [pageChunks] at h
  | fuel + 1, done, c, h => by
    unfold pageChunks at h
    split at h
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h
      · constructor
        · exact Nat.le_refl _
        · show addr + done + min (total - done) (pb - (addr + done) % pb) ≤ addr + total
          have := Nat.min_le_left (total - done) (pb - (addr + done) % pb)
          omega
      · have := pageChunks_sub fuel _ c h
        omega

/-- **Every key of a transfer** is a complete access of kind `k` inside `[a, a + n)`. -/
theorem mem_transferKeys {pb : Nat} {k : AccessKind} {a n : Nat} {key : LogKey}
    (h : key ∈ transferKeys pb k a n) :
    a ≤ key.addr ∧ key.addr + key.size ≤ a + n ∧ key.outcome = .complete ∧
      key.injected = false ∧
      (key.op = .write ∧ key.kind = none ∧ k = .write ∨
        key.op = .read ∧ key.kind = some k ∧ k ≠ .write) := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  have := pageChunks_sub (pb := pb) (addr := a) (total := n) (n + 1) 0 c hc
  unfold chunkKey
  by_cases hk : k = .write
  · subst hk
    exact ⟨by simp only [beq_self_eq_true, ↓reduceIte]; omega,
      by simp only [beq_self_eq_true, ↓reduceIte]; omega, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · have : (k == .write) = false := by simpa using hk
    rw [this]
    exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
      by simp only [Bool.false_eq_true, ↓reduceIte]; omega, rfl, rfl, .inr ⟨rfl, rfl, hk⟩⟩

/-! ## One backing access -/

theorem touch_log (v : Vm) (a n : Nat) : (v.touch a n).log = v.log ∧
    (v.touch a n).faults = v.faults ∧ (v.touch a n).translationFaults = v.translationFaults := by
  unfold Vm.touch
  generalize v = w
  induction List.range n generalizing w with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i L ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (if w.pages.contains (w.layout.pageOf (a + i)) then w
      else { w with pages := w.pages.push (w.layout.pageOf (a + i)) })
    rw [h1, h2, h3]
    split <;> exact ⟨rfl, rfl, rfl⟩

theorem push_log (v : Vm) (e : Access) :
    LogExt v (v.push e) [key { e with vmcnt := v.counters.1, lgkmcnt := v.counters.2 }] :=
  ⟨⟨[{ e with vmcnt := v.counters.1, lgkmcnt := v.counters.2 }], by simp [Vm.push], rfl⟩,
    rfl, rfl⟩

/-- A complete read of data bytes logs one complete read. -/
theorem read_log {v : Vm} (h : Scripted v) {a n : Nat} (k : AccessKind)
    (hc : v.layout.isCode a = false) (hb : v.layout.inBounds a n = true) :
    LogExt v (v.read a n k).2.2 [⟨.read, some k, a, n, .complete, false⟩] := by
  have hcode : (n != 0 && v.layout.isCode a && v.layout.isCode (a + n - 1)) = false := by
    simp [hc]
  obtain ⟨t1, t2, t3⟩ := touch_log { v with index := v.index + 1 } a n
  simp only [Vm.read, hcode, Bool.false_eq_true, ↓reduceIte,
    Verify.MachineMem.admit_ok h hb, beq_self_eq_true]
  exact LogExt.congr_left (push_log _ _) t1 t2 t3

/-- A complete write of data bytes logs one complete write. -/
theorem write_log {v : Vm} (h : Scripted v) {a : Nat} {bs : Array (BitVec 8)}
    (hb : v.layout.inBounds a bs.size = true) :
    LogExt v (v.write a bs).2 [⟨.write, none, a, bs.size, .complete, false⟩] := by
  obtain ⟨t1, t2, t3⟩ := touch_log { v with index := v.index + 1 } a bs.size
  simp only [Vm.write, Verify.MachineMem.admit_ok h hb, beq_self_eq_true, ↓reduceIte]
  exact LogExt.congr_left (push_log _ _) t1 t2 t3

/-! ## Transfers -/

/-- **A translated transfer over data bytes** completes and logs one complete access per page
chunk (`pageChunks`), keeping the layout and the script; a write's bytes come from `buf`, which
holds them. -/
theorem transferLoop_log (k : AccessKind) (addr total off : Nat) :
    ∀ (fuel done : Nat) (v : Vm) (buf : Array (BitVec 8)), Scripted v →
      0 < v.layout.pageBytes → total - done < fuel →
      (k = .write → off + total ≤ buf.size) →
      (∀ x, addr + done ≤ x → x < addr + total → DataOk v.layout k x) →
      (Vm.transferLoop fuel v k addr total off done buf).1 = .complete ∧
      LogExt v (Vm.transferLoop fuel v k addr total off done buf).2.2.2
        ((pageChunks v.layout.pageBytes addr total fuel done).map (chunkKey k)) ∧
      (Vm.transferLoop fuel v k addr total off done buf).2.2.2.layout = v.layout ∧
      Scripted (Vm.transferLoop fuel v k addr total off done buf).2.2.2
  | 0, _, _, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, done, v, buf, hs, hp, hf, hbuf, hx => by
    unfold Vm.transferLoop pageChunks
    by_cases hdt : total ≤ done
    · simp only [hdt, ↓reduceIte, List.map_nil]
      exact ⟨trivial, LogExt.refl _, trivial, hs⟩
    · have hok := hx (addr + done) (Nat.le_refl _) (by omega)
      have hmod : (addr + done) % v.layout.pageBytes < v.layout.pageBytes := Nat.mod_lt _ hp
      have hch : min (total - done) (v.layout.pageBytes - (addr + done) % v.layout.pageBytes)
          ≠ 0 := by omega
      generalize hchunk : min (total - done)
        (v.layout.pageBytes - (addr + done) % v.layout.pageBytes) = chunk at hch
      have hcle : chunk ≤ total - done := by rw [← hchunk]; exact Nat.min_le_left _ _
      have hin : ∀ i < chunk, ∃ r, v.layout.runOf? (addr + done + i) = some r := fun i hi =>
        (hx (addr + done + i) (by omega) (by omega)).1.elim fun r hr => ⟨r, hr.1⟩
      simp only [hdt, ↓reduceIte, Verify.MachineMem.translate_ok hok, hchunk, List.map_cons]
      by_cases hk : k = .write
      · subst hk
        have hbs := hbuf rfl
        have hsz : (buf.extract (off + done) (off + done + chunk)).size = chunk := by
          simp only [Array.size_extract]; omega
        have hb : v.layout.inBounds (addr + done)
            (buf.extract (off + done) (off + done + chunk)).size = true := by
          rw [hsz]; exact Verify.MachineMem.inBounds_of hch hin
        obtain ⟨r1, -, r3, r4⟩ := Verify.MachineMem.write_ok hs hb
        have hl := write_log hs hb
        simp only [beq_self_eq_true, ↓reduceIte]
        generalize hwr : v.write (addr + done) (buf.extract (off + done) (off + done + chunk)) = wr
          at r1 r3 r4 hl
        obtain ⟨o, v1⟩ := wr
        simp only at r1 r3 r4 hl
        subst r1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i1, i2, i3, i4⟩ := transferLoop_log .write addr total off fuel (done + chunk) v1
          buf r4 (by rw [r3]; exact hp) (by omega) hbuf
          (fun x h1 h2 => by rw [r3]; exact hx x (by omega) h2)
        refine ⟨i1, ?_, by rw [i3, r3], i4⟩
        rw [r3] at i2
        refine (hl.trans i2).keys ?_
        rw [hsz]
        rfl
      · have hkw : (k == .write) = false := by simpa using hk
        obtain ⟨r1, -, -, r4, r5⟩ := Verify.MachineMem.read_ok hs k hch hok.2
          (Verify.MachineMem.inBounds_of hch hin)
        have hl := read_log hs k hok.2 (n := chunk) (Verify.MachineMem.inBounds_of hch hin)
        simp only [hkw, Bool.false_eq_true, ↓reduceIte]
        generalize hrd : v.read (addr + done) chunk k = rd at r1 r4 r5 hl
        obtain ⟨o, bs, v1⟩ := rd
        simp only at r1 r4 r5 hl
        subst r1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i1, i2, i3, i4⟩ := transferLoop_log k addr total off fuel (done + chunk) v1
          (writeAt buf (off + done) bs) r5 (by rw [r4]; exact hp) (by omega)
          (fun h => absurd h hk) (fun x h1 h2 => by rw [r4]; exact hx x (by omega) h2)
        refine ⟨i1, ?_, by rw [i3, r4], i4⟩
        rw [r4] at i2
        refine (hl.trans i2).keys ?_
        simp only [chunkKey, hkw, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append]

/-- `transferLoop_log` for `Vm.transfer` from `done = 0`. -/
theorem transfer_log (v : Vm) (k : AccessKind) (addr total off : Nat) (buf : Array (BitVec 8))
    (hs : Scripted v) (hp : 0 < v.layout.pageBytes) (htop : addr + total ≤ 2 ^ 64)
    (hbuf : k = .write → off + total ≤ buf.size)
    (hx : ∀ x, addr ≤ x → x < addr + total → DataOk v.layout k x) :
    (v.transfer k addr total off 0 buf).1 = .complete ∧
      LogExt v (v.transfer k addr total off 0 buf).2.2.2
        (transferKeys v.layout.pageBytes k addr total) ∧
      (v.transfer k addr total off 0 buf).2.2.2.layout = v.layout ∧
      Scripted (v.transfer k addr total off 0 buf).2.2.2 := by
  rw [Verify.MachineMem.transfer_eq _ _ _ _ _ _ _ htop]
  exact transferLoop_log k addr total off (total + 1) 0 v buf hs hp (by omega) hbuf
    (fun x h1 h2 => hx x (by omega) h2)

/-- A plain request the transfers complete on the layout `L` for the kind `k`: its range below
`2^64` and on data bytes for `k`; a write's bytes in the payload. -/
structure TReqOk (L : Layout) (k : AccessKind) (N : Nat) (r : TReq) : Prop where
  plain : r.reordered = 0
  top : r.address + r.size ≤ 2 ^ 64
  fits : k = .write → r.offset + r.size ≤ N
  data : ∀ x, r.address ≤ x → x < r.address + r.size → DataOk L k x

/-- **The request transfers log** each request's page chunks, request after request, all
complete; the layout and the script stay. -/
theorem transferRequests_log (L : Layout) (hp : 0 < L.pageBytes) (k : AccessKind) :
    ∀ (fuel : Nat) (st : VState) (m : MemSys),
      (∀ r ∈ st.progress.requests.toList.drop st.progress.index,
        TReqOk L k st.req.storeData.size r) →
      (if st.req.isLoad then AccessKind.read else .write) = k →
      st.progress.completed = 0 →
      st.progress.requests.size - st.progress.index < fuel →
      m.vm.layout = L → Scripted m.vm →
      (transferRequests fuel st m).1 = .complete ∧
      LogExt m.vm (transferRequests fuel st m).2.2.vm
        ((st.progress.requests.toList.drop st.progress.index).flatMap fun r =>
          transferKeys L.pageBytes k r.address r.size) ∧
      (transferRequests fuel st m).2.2.vm.layout = L ∧
      Scripted (transferRequests fuel st m).2.2.vm
  | 0, _, _, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, st, m, hR, hk, hc, hf, hL, hs => by
    by_cases hi : st.progress.index < st.progress.requests.size
    · have hget : st.progress.requests[st.progress.index]? =
          some st.progress.requests[st.progress.index] := Array.getElem?_eq_getElem hi
      have hd := Verify.MachineMem.drop_cons_of_lt hi
      have hr := hR st.progress.requests[st.progress.index]
        (by rw [hd]; exact List.mem_cons_self ..)
      generalize hq : st.progress.requests[st.progress.index] = q at hget hr hd
      have hreord : (q.reordered != 0) = false := by simp [hr.plain]
      have hbuf : k = .write → q.offset + q.size ≤
          (if false = true then st.progress.reordered else if st.req.isLoad = true then
            st.response else st.req.storeData).size := by
        intro hw
        cases hl : st.req.isLoad
        · simpa using hr.fits hw
        · rw [hl] at hk; simp at hk; exact absurd hw (by rw [← hk]; decide)
      unfold transferRequests
      simp only [hget, hreord, hk, hc]
      obtain ⟨t1, t2, t3, t4⟩ := transfer_log m.vm k q.address q.size q.offset _ hs
        (by rw [hL]; exact hp) hr.top hbuf (fun x h1 h2 => by rw [hL]; exact hr.data x h1 h2)
      generalize htr : m.vm.transfer k q.address q.size q.offset 0
        (if false = true then st.progress.reordered else if st.req.isLoad = true then
          st.response else st.req.storeData) = tr at t1 t2 t3 t4
      obtain ⟨o, done, buf, vm⟩ := tr
      simp only at t1 t2 t3 t4
      subst t1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      have ih := transferRequests_log L hp k fuel
      generalize hst : (if (!false && st.req.isLoad) = true then { st with response := buf }
        else st) = st0
      have hreq : st0.req = st.req := by rw [← hst]; split <;> rfl
      have hpr : st0.progress = st.progress := by rw [← hst]; split <;> rfl
      obtain ⟨i1, i2, i3, i4⟩ := ih
        { st0 with progress := { ({ st.progress with completed := done } : Progress) with
            index := st.progress.index + 1, completed := 0 } }
        { m with vm := vm }
        (fun r hr' => by
          have : r ∈ st.progress.requests.toList.drop st.progress.index := by
            rw [hd]
            refine List.mem_cons_of_mem _ ?_
            simpa using hr'
          simpa [hreq] using hR r this)
        (by simpa [hreq] using hk) rfl
        (by show st.progress.requests.size - (st.progress.index + 1) < fuel; omega)
        (by show vm.layout = L; rw [t3, hL]) t4
      refine ⟨i1, ?_, i3, i4⟩
      rw [hL] at t2
      refine (t2.trans i2).keys ?_
      rw [hd, List.flatMap_cons]
    · have hget : st.progress.requests[st.progress.index]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [Verify.MachineMem.transferRequests_none hget]
      refine ⟨rfl, ?_, hL, hs⟩
      rw [Verify.MachineMem.drop_nil_of_le (by omega)]
      exact LogExt.refl _

/-! ## Instruction fetches -/

/-- An execute transfer over code pages logs nothing and reports no fault. -/
theorem transferLoop_exec_log {L : Layout} (hp : 0 < L.pageBytes) (addr total off : Nat) :
    ∀ (fuel done : Nat) (v : Vm) (buf : Array (BitVec 8)), v.layout = L → total - done < fuel →
      (∀ x, addr + done ≤ x → x < addr + total →
        (∃ r, L.runOf? x = some r ∧ r.perm.executable = true) ∧ L.isCode x = true) →
      LogExt v (Vm.transferLoop fuel v .execute addr total off done buf).2.2.2 [] ∧
        (Vm.transferLoop fuel v .execute addr total off done buf).2.2.2.layout = L
  | 0, _, _, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, done, v, buf, hl, hf, hx => by
    unfold Vm.transferLoop
    by_cases hd : total ≤ done
    · simp only [hd, ↓reduceIte]
      exact ⟨LogExt.refl _, hl⟩
    · obtain ⟨⟨r, hr, he⟩, hc⟩ := hx (addr + done) (Nat.le_refl _) (by omega)
      have hmod : (addr + done) % L.pageBytes < L.pageBytes := Nat.mod_lt _ hp
      have htr : v.layout.translate (addr + done) .execute =
          some (L.pageBytes - (addr + done) % L.pageBytes) := by
        rw [hl]; exact Logic.MachineLift.translate_exec hr he
      have hch : min (total - done) (L.pageBytes - (addr + done) % L.pageBytes) ≠ 0 := by omega
      have hc1 : v.layout.isCode (addr + done) = true := by rw [hl]; exact hc
      have hc2 : v.layout.isCode (addr + done +
          min (total - done) (L.pageBytes - (addr + done) % L.pageBytes) - 1) = true := by
        rw [hl]; exact (hx _ (by omega) (by omega)).2
      have hrd := Logic.MachineLift.read_code v .execute hch hc1 hc2
      simp only [hd, ↓reduceIte, htr, hrd]
      have hw : (AccessKind.execute == AccessKind.write) = false := rfl
      have hcmp : (VmOutcome.complete != VmOutcome.complete) = false := rfl
      simp only [hw, hcmp, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, i2⟩ := transferLoop_exec_log hp addr total off fuel
        (done + min (total - done) (L.pageBytes - (addr + done) % L.pageBytes))
        { v with fetches := v.fetches + 1 } _ hl
        (by omega) (fun x h1 h2 => hx x (by omega) h2)
      exact ⟨LogExt.congr_left i1 rfl rfl rfl, i2⟩

/-- One chunk of a fetch on code lines logs nothing. -/
theorem fetchChunk_code_log {ic ic' : ICache} {vm vm' : Vm} (a n : Nat)
    (hp : 0 < vm.layout.pageBytes) (hfit : Logic.MachineLift.lineOf a + 64 ≤ 2 ^ 64)
    (hx : ∀ x, Logic.MachineLift.lineOf a ≤ x → x < Logic.MachineLift.lineOf a + 64 →
      (∃ r, vm.layout.runOf? x = some r ∧ r.perm.executable = true) ∧ vm.layout.isCode x = true)
    (h : fetchChunk ic vm a n = .ok (ic', vm')) :
    LogExt vm vm' [] ∧ vm'.layout = vm.layout := by
  unfold fetchChunk at h
  have hl : a - a % ICache.lineBytes = Logic.MachineLift.lineOf a := rfl
  simp only [hl] at h
  by_cases hres : ic.resident (Logic.MachineLift.lineOf a) = true
  · simp only [hres, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨LogExt.refl _, rfl⟩
  · obtain ⟨⟨r, hr, he⟩, -⟩ := hx (Logic.MachineLift.lineOf a) (Nat.le_refl _) (by omega)
    have htr := Logic.MachineLift.translate_exec hr he
    have hnm : ¬ ((ICache.lineBytes != 0) = true ∧
        Logic.MachineLift.lineOf a + ICache.lineBytes > 2 ^ 64) := by
      simp only [ICache.lineBytes]
      omega
    obtain ⟨h1, h2⟩ := Logic.MachineLift.transferLoop_exec hp (Logic.MachineLift.lineOf a) ICache.lineBytes 0
      (ICache.lineBytes + 1) 0 vm (zeros ICache.lineBytes) rfl (by simp [ICache.lineBytes])
      (fun x h1 h2 => hx x (by omega) (by simpa [ICache.lineBytes] using h2))
    obtain ⟨l1, l2⟩ := transferLoop_exec_log hp (Logic.MachineLift.lineOf a) ICache.lineBytes 0
      (ICache.lineBytes + 1) 0 vm (zeros ICache.lineBytes) rfl (by simp [ICache.lineBytes])
      (fun x h1 h2 => hx x (by omega) (by simpa [ICache.lineBytes] using h2))
    have htf : vm.transfer .execute (Logic.MachineLift.lineOf a) ICache.lineBytes 0 0
        (zeros ICache.lineBytes) =
        Vm.transferLoop (ICache.lineBytes + 1) vm .execute (Logic.MachineLift.lineOf a)
          ICache.lineBytes 0 0 (zeros ICache.lineBytes) := by
      unfold Vm.transfer
      split
      · rename_i h; exact absurd h (by simpa using hnm)
      · rfl
    simp only [hres, Bool.false_eq_true, ↓reduceIte, htr, htf, h1, beq_self_eq_true,
      Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨l1, l2⟩

/-- **A fetch on code lines logs nothing** and reports no fault. -/
theorem fetch_code_log {ic ic' : ICache} {vm vm' : Vm} {pc lo hi : Nat} {w : Array (BitVec 32)}
    (hp : 0 < vm.layout.pageBytes) (hhi : hi ≤ 2 ^ 64)
    (hx : ∀ x, lo ≤ x → x < hi →
      (∃ r, vm.layout.runOf? x = some r ∧ r.perm.executable = true) ∧ vm.layout.isCode x = true)
    (hlo : lo ≤ Logic.MachineLift.lineOf pc) (hup : Logic.MachineLift.lineOf (pc + 15) + 64 ≤ hi)
    (h : fetch ic vm pc = .ok (w, ic', vm')) : LogExt vm vm' [] := by
  have hfold : ∀ (L : List (Nat × Nat)), (∀ ch ∈ L, Logic.MachineLift.lineOf pc ≤
      Logic.MachineLift.lineOf ch.1 ∧ Logic.MachineLift.lineOf ch.1 ≤ Logic.MachineLift.lineOf (pc + 15)) →
      ∀ (ic ic' : ICache) (v v' : Vm), v.layout = vm.layout →
      L.foldlM (fun (acc : ICache × Vm) (ch : Nat × Nat) => fetchChunk acc.1 acc.2 ch.1 ch.2)
        (ic, v) = .ok (ic', v') → LogExt v v' [] := by
    intro L
    induction L with
    | nil =>
      intro _ ic ic' v v' _ h
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact LogExt.refl _
    | cons ch L ih =>
      intro hL ic ic' v v' hv h
      simp only [List.foldlM_cons] at h
      cases hx1 : fetchChunk ic v ch.1 ch.2 with
      | error e => rw [hx1] at h; cases h
      | ok p =>
        rw [hx1] at h
        obtain ⟨ic2, v2⟩ := p
        obtain ⟨h1, h2⟩ := hL ch (List.mem_cons_self ..)
        obtain ⟨l1, l2⟩ := fetchChunk_code_log (ic := ic) (vm := v) ch.1 ch.2
          (by rw [hv]; exact hp) (by simp only [Logic.MachineLift.lineOf] at h2 hup ⊢; omega)
          (fun x hx1 hx2 => by
            rw [hv]
            exact hx x (by simp only [Logic.MachineLift.lineOf] at h1 hlo hx1 ⊢; omega)
              (by simp only [Logic.MachineLift.lineOf] at h2 hup hx2 ⊢; omega)) hx1
        exact (l1.trans (ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) ic2 ic' v2 v'
          (l2.trans hv) h)).keys rfl
  unfold fetch at h
  split at h
  · rename_i ic2 vm2 hf
    cases h
    exact hfold _ (Logic.MachineLift.chunks_lines pc) ic ic' vm vm' rfl hf
  · cases h

/-- **A fetch at a word of code on code lines logs nothing** (`Logic.MachineLift.fetch_loaded`'s
lines). -/
theorem fetch_lines_log {ic ic' : ICache} {vm vm' : Vm} {b : BitVec 64} {n k : Nat}
    {w : Array (BitVec 32)} (hfit : b.toNat + 4 * n + 16 ≤ 2 ^ 64)
    (hl : Logic.MachineLift.CodeLines vm.layout b.toNat n) (hk : k < n)
    (h : fetch ic vm (b.toNat + 4 * k) = .ok (w, ic', vm')) : LogExt vm vm' [] := by
  refine fetch_code_log hl.1 (lo := Logic.MachineLift.lineOf b.toNat)
    (hi := Logic.MachineLift.lineOf (b.toNat + 4 * n + 11) + 64) ?_ hl.2
    (Logic.MachineLift.lineOf_mono (by omega)) ?_ h
  · simp only [Logic.MachineLift.lineOf]; omega
  · have := Logic.MachineLift.lineOf_mono (a := b.toNat + 4 * k + 15)
      (b := b.toNat + 4 * n + 11) (by omega)
    omega

/-! ## The lane-ordered runs of lane addresses -/

/-- The lane addresses `a` of a wave32 as an address array (`Lanes.addr`). -/
def laneArr (a : Nat → Nat) : Array Nat := (Array.range 32).map a

theorem addr_laneArr (a : Nat → Nat) {l : Nat} (h : l < 32) : Lanes.addr (laneArr a) l = a l := by
  simp [Lanes.addr, laneArr, Array.getD_eq_getD_getElem?, h]

/-- **The log keys of a per-lane access** of `S` bytes on the EXEC lanes `E` at the lane
addresses `a`, of kind `k`, on pages of `pb` bytes: the lane-ordered runs of the lanes in
ascending lane order (`Lanes.laneOrderedRuns`), each run's page chunks in address order. -/
def laneKeys (pb : Nat) (k : AccessKind) (E : BitVec 64) (a : Nat → Nat) (S : Nat) :
    List LogKey :=
  (Lanes.laneOrderedRuns (laneArr a) E.toNat 32 S).flatMap fun r =>
    transferKeys pb k r.address r.size

theorem foldl_stepR_congr {addrs addrs' : Array Nat} {S : Nat} (hS : 0 < S) (good : Nat → Prop)
    (hg : ∀ l, good l → Lanes.addr addrs l = Lanes.addr addrs' l) :
    ∀ (xs : List Nat) (acc : List Lanes.Run × Option Lanes.Run), (∀ l ∈ xs, good l) →
      (∀ r, acc.2 = some r → ∃ k, 0 < k ∧ r.size = k * S ∧ good (r.firstLane + k - 1)) →
      xs.foldl (Verify.MachineMem.stepR addrs S) acc =
        xs.foldl (Verify.MachineMem.stepR addrs' S) acc
  | [], _, _, _ => rfl
  | x :: xs, acc, hx, hacc => by
    have gx := hx x (List.mem_cons_self ..)
    have ex := hg x gx
    obtain ⟨rs, cur⟩ := acc
    have hstep : Verify.MachineMem.stepR addrs S (rs, cur) x =
        Verify.MachineMem.stepR addrs' S (rs, cur) x := by
      cases cur with
      | none => simp only [Verify.MachineMem.stepR, ex]
      | some r =>
        obtain ⟨k, hk, hsz, hgl⟩ := hacc r rfl
        have hdiv : r.size / S = k := by rw [hsz, Nat.mul_div_cancel _ hS]
        simp only [Verify.MachineMem.stepR, hdiv, ex, hg _ hgl]
    have hinv : ∀ r, (Verify.MachineMem.stepR addrs S (rs, cur) x).2 = some r →
        ∃ k, 0 < k ∧ r.size = k * S ∧ good (r.firstLane + k - 1) := by
      intro r hr
      cases cur with
      | none =>
        simp only [Verify.MachineMem.stepR, Option.some.injEq] at hr
        subst hr
        exact ⟨1, Nat.one_pos, (Nat.one_mul S).symm, by simpa using gx⟩
      | some r0 =>
        obtain ⟨k, hk, hsz, -⟩ := hacc r0 rfl
        have hdiv : r0.size / S = k := by rw [hsz, Nat.mul_div_cancel _ hS]
        simp only [Verify.MachineMem.stepR, hdiv] at hr
        split at hr
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          simp only [Option.some.injEq] at hr
          subst hr
          refine ⟨k + 1, by omega, by rw [hsz, Nat.succ_mul], ?_⟩
          show good (r0.firstLane + (k + 1) - 1)
          rw [show r0.firstLane + (k + 1) - 1 = x by omega]
          exact gx
        · simp only [Option.some.injEq] at hr
          subst hr
          exact ⟨1, Nat.one_pos, (Nat.one_mul S).symm, by simpa using gx⟩
    rw [List.foldl_cons, List.foldl_cons, ← hstep]
    exact foldl_stepR_congr hS good hg xs _ (fun l hl => hx l (List.mem_cons_of_mem _ hl)) hinv

/-- The lane-ordered runs depend on the addresses of the mask's lanes only. -/
theorem laneOrderedRuns_congr {addrs addrs' : Array Nat} {mask S : Nat} (hS : 0 < S)
    (h : ∀ l ∈ Lanes.lanesOf mask 32, Lanes.addr addrs l = Lanes.addr addrs' l) :
    Lanes.laneOrderedRuns addrs mask 32 S = Lanes.laneOrderedRuns addrs' mask 32 S := by
  rw [Verify.MachineMem.laneOrderedRuns_eq, Verify.MachineMem.laneOrderedRuns_eq,
    foldl_stepR_congr hS (· ∈ Lanes.lanesOf mask 32) h _ _ (fun _ h => h)
      (fun r h => by cases h)]

/-- The lane-ordered runs of the lanes of `E` at `a`, from any address array that agrees with
`a` on the lanes of `E`. -/
theorem laneOrderedRuns_laneArr {addrs : Array Nat} {E : BitVec 64} {a : Nat → Nat} {S : Nat}
    (hS : 0 < S) (h : ∀ l ∈ Lanes.lanesOf E.toNat 32, Lanes.addr addrs l = a l) :
    Lanes.laneOrderedRuns addrs E.toNat 32 S = Lanes.laneOrderedRuns (laneArr a) E.toNat 32 S :=
  laneOrderedRuns_congr hS fun l hl => by
    rw [h l hl, addr_laneArr a (Verify.MachineMem.mem_lanesOf.1 hl).1]

end RjIsa.Verify.AccessLog
