-- SPDX-License-Identifier: MIT
import RjIsa.Logic.MachineLift
import RjIsa.Verify.MemSys
import RjIsa.Verify.Machine

/-!
# One machine step of `global_load_dword` / `global_store_dword` (gfx950, SADDR)

The two theorems at the end, `machine_step_global_load_dword` (class 1448) and
`machine_step_global_store_dword` (class 1456), take one step of the one-wave machine
(`Logic.MachineWave.machine cfg Table.forms`) over a GLOBAL dword access with a scalar base
(`seg` 2, `saddr` not `0x7F`, `acc` 0). This is the memory path such a step takes.

**Issue.** The wave is idle (no retained request, no sleep), no release is due, and it is ready:
MODE.VSKIP clear, `gprIdxEn` clear, `Step.issuable` (RUNNING, not debug- or STATUS-paused). The
fetch at the PC reads the 8-byte instruction out of loaded code and keeps the backing, the layout
and the fault script. `memIssue` clears the execution error and the pending ALU causes, runs the
locked body (`flatLoad` / `flatStore`, no writes but the error clear, no causes, no allowances),
and qualifies the body's vector request to a `.global` request. A load qualifies only when
`vdst` is an owned destination. `issueRequest1` routes it unchanged: GLOBAL addressing has no
shared-aperture lanes, so nothing moves to the LDS.

**Address.** Let `S = pack s[sa+1] s[sa]`. Lane `l` addresses
`S + zext v[addr][l] + offset` modulo `2^64`. The theorems ask for affine lanes,
`v[addr][l] = o + 4 l` on the EXEC lanes, and set `A = (S + o + offset).toNat`. Under
`A + 256 ≤ 2^64` nothing wraps, so lane `l`'s dword is `[A + 4 l, A + 4 l + 4)`. The request is one
4-byte element per lane, lane-ordered, on EXEC (`laneMask = execMask = EXEC`, 64 lanes). It is
not swizzled, atomic, buffer, LDS-bound, a transpose or a scratch access.

**vmcnt.** The request's tokens are `[vmcnt]`. `issueRequest1` acquires them (`satInc`, saturating
at 63) before initiation and releases them (`decrement`) after completion, inside the same step.
With `vmcnt < 63` the round trip is the identity, so the step leaves `wait` exactly as it found it.
The memory system is stamped with that unchanged counter. A later `s_waitcnt vmcnt(0)` therefore
sees the pre-issue counter: the access has already landed, and the wait gates only on whatever
was outstanding before it.

**In flight.** None survives the step. `initiate` runs the per-lane transfers of the
lane-ordered runs at once. Each transfer completes: the VM's fault script is all `.complete`
(`Scripted`), and every touched byte is mapped, permitted for the access, and not code (`DataOk`
on the EXEC lanes' 4 bytes). The response is then completed in the same issue, so the machine
step ends `.next` with no retained request and the CU cursor kept.

**Completion.** Load: the response holds byte `A + j` at index `j` on the EXEC lanes' bytes
(`j < 256`, `EXEC[j / 4]`) and 0 elsewhere. `writeVgprResult` writes `vdst` lane `l` from
`leValue` of bytes `4 l .. 4 l + 3`, so `vdst[l] = wordAt mem (A + 4 l)`. Nothing else in the
register file changes. The write ignores `vgprWriteMask` (it uses `writeCell`, not the masked
VGPR write). The backing is unchanged. Store: the payload is the `data` VGPR's EXEC lanes,
little-endian. The backing gets byte `(v[data][(x-A)/4] >>> 8((x-A) % 4))` at each `x` in an EXEC
lane's dword, and every other byte, the code in particular, is kept. So
`wordAt mem' (A + 4 l) = v[data][l]`, and the code stays `Loaded`. The wave's registers are kept.

**After the step.** The PC is `pc + 8`. `wait`, EXEC, MODE, `gprIdxEn`, `vgprWriteMask`, the run
state, STATUS, the trap flags `Step.issuable` reads and the sleep are kept, so the wave is still
idle and ready. Every cell but the PC is kept, except the load's `vdst` EXEC lanes. The memory
system keeps its layout, its LDS and `Scripted`. The VM's access index (`Vm.next`) moves on and its
access log grows, so the VM itself is kept only up to `Scripted`.
-/

namespace RjIsa.Verify.MachineMem

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem

/-! ## Byte buffers -/

theorem getD_setIfInBounds (b : Array (BitVec 8)) (i j : Nat) (v : BitVec 8) :
    (b.setIfInBounds i v).getD j 0 = if i = j ∧ j < b.size then v else b.getD j 0 := by
  by_cases hj : j < b.size
  · by_cases hij : i = j
    · subst hij
      simp [Array.getD_eq_getD_getElem?, hj]
    · simp [Array.getD_eq_getD_getElem?, hij]
  · simp [Array.getD_eq_getD_getElem?, hj]

theorem fold_set (buf : Array (BitVec 8)) (off : Nat) (g : Nat → BitVec 8) :
    ∀ k, (Nat.fold k (fun i _ b => b.setIfInBounds (off + i) (g i)) buf).size = buf.size ∧
      ∀ j, (Nat.fold k (fun i _ b => b.setIfInBounds (off + i) (g i)) buf).getD j 0 =
        if off ≤ j ∧ j < off + k ∧ j < buf.size then g (j - off) else buf.getD j 0 := by
  intro k
  induction k with
  | zero =>
    refine ⟨rfl, fun j => ?_⟩
    simp only [Nat.fold_zero]
    split
    · omega
    · rfl
  | succ k ih =>
    rw [Nat.fold_succ]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [Array.size_setIfInBounds, h1], fun j => ?_⟩
    rw [getD_setIfInBounds, h1, h2]
    by_cases hj : off + k = j
    · subst hj
      by_cases hs : off + k < buf.size
      · simp [hs]
      · simp [hs]
    · by_cases ha : off ≤ j ∧ j < off + k ∧ j < buf.size
      · have hb : off ≤ j ∧ j < off + (k + 1) ∧ j < buf.size := by omega
        simp [hj, ha, hb]
      · have hb : ¬ (off ≤ j ∧ j < off + (k + 1) ∧ j < buf.size) := by omega
        simp [hj, ha, hb]

theorem writeAt_spec (buf bs : Array (BitVec 8)) (off : Nat) :
    (writeAt buf off bs).size = buf.size ∧ ∀ j, (writeAt buf off bs).getD j 0 =
      if off ≤ j ∧ j < off + bs.size ∧ j < buf.size then bs.getD (j - off) 0 else buf.getD j 0 := by
  have he : writeAt buf off bs =
      Nat.fold bs.size (fun i _ b => b.setIfInBounds (off + i) (bs.getD i 0)) buf := by
    unfold writeAt
    congr 1
    funext i h b
    simp [Array.getD_eq_getD_getElem?, h]
  rw [he]
  exact fold_set buf off (fun i => bs.getD i 0) bs.size

theorem getN_getD (m : Backing) (a n i : Nat) :
    (m.getN a n).getD i 0 = if i < n then m.get (a + i) else 0 := by
  by_cases h : i < n
  · simp [Backing.getN, Array.getD_eq_getD_getElem?, h]
  · simp [Backing.getN, Array.getD_eq_getD_getElem?, h]

theorem size_getN (m : Backing) (a n : Nat) : (m.getN a n).size = n := by
  simp [Backing.getN]

/-! ## The address space -/

/-- The address space's script completes every data access (no injected outcome). -/
def Scripted (v : Vm) : Prop := ∀ j, v.script j = .complete

/-- A byte a data access of kind `k` may use: in a mapped page run whose permissions allow `k`,
and not on a code page (a code-page read would be an instruction fetch). -/
def DataOk (L : Layout) (k : AccessKind) (x : Nat) : Prop :=
  (∃ r, L.runOf? x = some r ∧ r.perm.allows k = true) ∧ L.isCode x = false

theorem next_scripted {v : Vm} (h : Scripted v) :
    v.next = (none, { v with index := v.index + 1 }) := by
  simp [Vm.next, h v.index]

theorem touch_inv (v : Vm) (a n : Nat) : (v.touch a n).mem = v.mem ∧
    (v.touch a n).layout = v.layout ∧ (v.touch a n).script = v.script := by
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

theorem admit_ok {v : Vm} (h : Scripted v) {a n : Nat} (hb : v.layout.inBounds a n = true) :
    v.admit a n = (.complete, false, { v with index := v.index + 1 }) := by
  simp [Vm.admit, hb, next_scripted h]

theorem inBounds_of {L : Layout} {a n : Nat} (hn : n ≠ 0)
    (h : ∀ i < n, ∃ r, L.runOf? (a + i) = some r) : L.inBounds a n = true := by
  simp only [Layout.inBounds, Layout.mapped]
  rw [Bool.and_eq_true]
  refine ⟨by simpa using hn, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  obtain ⟨r, hr⟩ := h i (List.mem_range.1 hi)
  simp [hr]

theorem read_ok {v : Vm} (h : Scripted v) {a n : Nat} (k : AccessKind) (_hn : n ≠ 0)
    (hc : v.layout.isCode a = false) (hb : v.layout.inBounds a n = true) :
    (v.read a n k).1 = .complete ∧ (v.read a n k).2.1 = v.mem.getN a n ∧
      (v.read a n k).2.2.mem = v.mem ∧ (v.read a n k).2.2.layout = v.layout ∧
      Scripted (v.read a n k).2.2 := by
  have hcode : (n != 0 && v.layout.isCode a && v.layout.isCode (a + n - 1)) = false := by
    simp [hc]
  obtain ⟨t1, t2, t3⟩ := touch_inv { v with index := v.index + 1 } a n
  simp only [Vm.read, hcode, Bool.false_eq_true, ↓reduceIte, admit_ok h hb, beq_self_eq_true]
  exact ⟨trivial, trivial, t1, t2, fun j => by
    show (({ v with index := v.index + 1 } : Vm).touch a n).script j = _
    rw [t3]; exact h j⟩

theorem write_ok {v : Vm} (h : Scripted v) {a : Nat} {bs : Array (BitVec 8)}
    (hb : v.layout.inBounds a bs.size = true) :
    (v.write a bs).1 = .complete ∧ (v.write a bs).2.mem = v.mem.setN a bs.toList ∧
      (v.write a bs).2.layout = v.layout ∧ Scripted (v.write a bs).2 := by
  obtain ⟨t1, t2, t3⟩ := touch_inv { v with index := v.index + 1 } a bs.size
  simp only [Vm.write, admit_ok h hb, beq_self_eq_true, ↓reduceIte]
  exact ⟨by first | trivial | rfl, by first | trivial | rfl, t2, fun j => by
    show (({ v with index := v.index + 1 } : Vm).touch a bs.size).script j = _
    rw [t3]; exact h j⟩

theorem translate_ok {L : Layout} {x : Nat} {k : AccessKind} (h : DataOk L k x) :
    L.translate x k = some (L.pageBytes - x % L.pageBytes) := by
  obtain ⟨⟨r, hr, ha⟩, -⟩ := h
  simp [Layout.translate, hr, ha]

/-- A translated read of `[addr, addr + total)` over data bytes completes, puts the backing's
bytes into `buf` from `off + done`, and changes neither the backing nor the layout. -/
theorem transferLoop_read (addr total off : Nat) :
    ∀ (fuel done : Nat) (v : Vm) (buf : Array (BitVec 8)), Scripted v →
      0 < v.layout.pageBytes → total - done < fuel → done ≤ total → off + total ≤ buf.size →
      (∀ x, addr + done ≤ x → x < addr + total → DataOk v.layout .read x) →
      (Vm.transferLoop fuel v .read addr total off done buf).1 = .complete ∧
      (Vm.transferLoop fuel v .read addr total off done buf).2.2.1.size = buf.size ∧
      (∀ j, (Vm.transferLoop fuel v .read addr total off done buf).2.2.1.getD j 0 =
        if off + done ≤ j ∧ j < off + total then v.mem.get (addr + (j - off))
        else buf.getD j 0) ∧
      (Vm.transferLoop fuel v .read addr total off done buf).2.2.2.mem = v.mem ∧
      (Vm.transferLoop fuel v .read addr total off done buf).2.2.2.layout = v.layout ∧
      Scripted (Vm.transferLoop fuel v .read addr total off done buf).2.2.2
  | 0, _, _, _, _, _, hf, _, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, done, v, buf, hs, hp, hf, hd, hbuf, hx => by
    unfold Vm.transferLoop
    by_cases hdt : total ≤ done
    · simp only [hdt, ↓reduceIte]
      refine ⟨trivial, trivial, fun j => ?_, trivial, trivial, hs⟩
      have : ¬ (off + done ≤ j ∧ j < off + total) := by omega
      simp [this]
    · have hok := hx (addr + done) (Nat.le_refl _) (by omega)
      have hmod : (addr + done) % v.layout.pageBytes < v.layout.pageBytes := Nat.mod_lt _ hp
      have hch : min (total - done) (v.layout.pageBytes - (addr + done) % v.layout.pageBytes)
          ≠ 0 := by omega
      generalize hchunk : min (total - done)
        (v.layout.pageBytes - (addr + done) % v.layout.pageBytes) = chunk at hch
      have hcle : chunk ≤ total - done := by rw [← hchunk]; exact Nat.min_le_left _ _
      have hb : v.layout.inBounds (addr + done) chunk = true :=
        inBounds_of hch fun i hi => (hx (addr + done + i) (by omega) (by omega)).1.elim
          fun r hr => ⟨r, hr.1⟩
      obtain ⟨r1, r2, r3, r4, r5⟩ := read_ok hs .read hch hok.2 hb
      have hw : (AccessKind.read == AccessKind.write) = false := rfl
      simp only [hdt, ↓reduceIte, translate_ok hok, hchunk, hw, Bool.false_eq_true]
      generalize hrd : v.read (addr + done) chunk .read = rd at r1 r2 r3 r4 r5
      obtain ⟨o, bs, v1⟩ := rd
      simp only at r1 r2 r3 r4 r5
      subst r1 r2
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w1, w2⟩ := writeAt_spec buf (v.mem.getN (addr + done) chunk) (off + done)
      have ih := transferLoop_read addr total off fuel (done + chunk) v1
        (writeAt buf (off + done) (v.mem.getN (addr + done) chunk)) r5 (by rw [r4]; exact hp)
        (by omega) (by omega) (by rw [w1]; exact hbuf)
        (fun x h1 h2 => by rw [r4]; exact hx x (by omega) h2)
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
      refine ⟨i1, by rw [i2, w1], fun j => ?_, by rw [i4, r3], by rw [i5, r4], i6⟩
      rw [i3, r3, w2, size_getN, getN_getD]
      by_cases h1 : off + (done + chunk) ≤ j ∧ j < off + total
      · have : ¬ (off + done ≤ j ∧ j < off + done + chunk ∧ j < buf.size) := by omega
        simp only [h1, and_self, ↓reduceIte]
        have : off + done ≤ j ∧ j < off + total := by omega
        simp [this]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : off + done ≤ j ∧ j < off + done + chunk ∧ j < buf.size
        · have h3 : j - (off + done) < chunk := by omega
          have h4 : off + done ≤ j ∧ j < off + total := by omega
          simp only [h2, and_self, ↓reduceIte, h3, h4]
          congr 1
          omega
        · have h4 : ¬ (off + done ≤ j ∧ j < off + total) := by omega
          simp [h2, h4]

theorem extract_getD (buf : Array (BitVec 8)) (a b i : Nat) (h : b ≤ buf.size) (hi : i < b - a) :
    (buf.extract a b).toList.getD i 0 = buf.getD (a + i) 0 := by
  have h1 : i < (buf.extract a b).size := by simp only [Array.size_extract]; omega
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getElem?_eq_getElem h1,
    Array.getElem_extract, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (show a + i < buf.size by omega)]

/-- A translated write of `[addr, addr + total)` over data bytes completes and puts `buf`'s bytes
from `off + done` into the backing there, keeping the layout. -/
theorem transferLoop_write (addr total off : Nat) :
    ∀ (fuel done : Nat) (v : Vm) (buf : Array (BitVec 8)), Scripted v →
      0 < v.layout.pageBytes → total - done < fuel → done ≤ total → off + total ≤ buf.size →
      (∀ x, addr + done ≤ x → x < addr + total → DataOk v.layout .write x) →
      (Vm.transferLoop fuel v .write addr total off done buf).1 = .complete ∧
      (∀ x, (Vm.transferLoop fuel v .write addr total off done buf).2.2.2.mem.get x =
        if addr + done ≤ x ∧ x < addr + total then buf.getD (off + (x - addr)) 0
        else v.mem.get x) ∧
      (Vm.transferLoop fuel v .write addr total off done buf).2.2.2.layout = v.layout ∧
      Scripted (Vm.transferLoop fuel v .write addr total off done buf).2.2.2
  | 0, _, _, _, _, _, hf, _, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, done, v, buf, hs, hp, hf, hd, hbuf, hx => by
    unfold Vm.transferLoop
    by_cases hdt : total ≤ done
    · simp only [hdt, ↓reduceIte]
      refine ⟨trivial, fun x => ?_, trivial, hs⟩
      have : ¬ (addr + done ≤ x ∧ x < addr + total) := by omega
      simp [this]
    · have hok := hx (addr + done) (Nat.le_refl _) (by omega)
      have hmod : (addr + done) % v.layout.pageBytes < v.layout.pageBytes := Nat.mod_lt _ hp
      have hch : min (total - done) (v.layout.pageBytes - (addr + done) % v.layout.pageBytes)
          ≠ 0 := by omega
      generalize hchunk : min (total - done)
        (v.layout.pageBytes - (addr + done) % v.layout.pageBytes) = chunk at hch
      have hcle : chunk ≤ total - done := by rw [← hchunk]; exact Nat.min_le_left _ _
      have hsz : (buf.extract (off + done) (off + done + chunk)).size = chunk := by
        simp only [Array.size_extract]; omega
      have hb : v.layout.inBounds (addr + done)
          (buf.extract (off + done) (off + done + chunk)).size = true := by
        rw [hsz]
        exact inBounds_of hch fun i hi => (hx (addr + done + i) (by omega) (by omega)).1.elim
          fun r hr => ⟨r, hr.1⟩
      obtain ⟨r1, r2, r3, r4⟩ := write_ok hs hb
      have hw : (AccessKind.write == AccessKind.write) = true := rfl
      simp only [hdt, ↓reduceIte, translate_ok hok, hchunk, hw]
      generalize hwr : v.write (addr + done) (buf.extract (off + done) (off + done + chunk)) = wr
        at r1 r2 r3 r4
      obtain ⟨o, v1⟩ := wr
      simp only at r1 r2 r3 r4
      subst r1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have ih := transferLoop_write addr total off fuel (done + chunk) v1 buf r4
        (by rw [r3]; exact hp) (by omega) (by omega) hbuf
        (fun x h1 h2 => by rw [r3]; exact hx x (by omega) h2)
      obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨i1, fun x => ?_, by rw [i3, r3], i4⟩
      rw [i2, r2, MemSys.Backing.get_setN, Array.length_toList, hsz]
      by_cases h1 : addr + (done + chunk) ≤ x ∧ x < addr + total
      · have : addr + done ≤ x ∧ x < addr + total := by omega
        simp [h1, this]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : addr + done ≤ x ∧ x < addr + done + chunk
        · have h4 : addr + done ≤ x ∧ x < addr + total := by omega
          simp only [h2, and_self, ↓reduceIte, h4]
          rw [extract_getD buf _ _ _ (by omega) (by omega)]
          congr 1
          omega
        · have h4 : ¬ (addr + done ≤ x ∧ x < addr + total) := by omega
          simp [h2, h4]

theorem transfer_eq (v : Vm) (k : AccessKind) (addr total off done : Nat) (buf : Array (BitVec 8))
    (h : addr + total ≤ 2 ^ 64) :
    v.transfer k addr total off done buf = Vm.transferLoop (total + 1) v k addr total off done buf := by
  unfold Vm.transfer
  have : ¬ ((total != 0 && decide (addr + total > 2 ^ 64)) = true) := by simp; omega
  simp only [this, Bool.false_eq_true, ↓reduceIte]

/-! ## The request transfers -/

/-- A lane-ordered translated request of an access at `A`: its bytes are at `A + offset`, its
slots lie in the `N`-byte response or payload, and its bytes are data bytes for `k`. -/
structure ReqOk (L : Layout) (k : AccessKind) (A N : Nat) (r : TReq) : Prop where
  addr : r.address = A + r.offset
  plain : r.reordered = 0
  fits : r.offset + r.size ≤ N
  data : ∀ x, A + r.offset ≤ x → x < A + r.offset + r.size → DataOk L k x

/-- Byte `j` of the response or payload is in a request of `rs`. -/
def covered (rs : List TReq) (j : Nat) : Bool :=
  rs.any fun q => decide (q.offset ≤ j ∧ j < q.offset + q.size)

theorem covered_cons (q : TReq) (rs : List TReq) (j : Nat) :
    covered (q :: rs) j = (decide (q.offset ≤ j ∧ j < q.offset + q.size) || covered rs j) := by
  simp [covered]

theorem drop_cons_of_lt {R : Array TReq} {i : Nat} (h : i < R.size) :
    R.toList.drop i = R[i] :: R.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), Array.getElem_toList]

theorem drop_nil_of_le {R : Array TReq} {i : Nat} (h : R.size ≤ i) : R.toList.drop i = [] := by
  apply List.drop_eq_nil_of_le
  simpa using h

theorem transferRequests_none {fuel : Nat} {st : VState} {m : MemSys}
    (h : st.progress.requests[st.progress.index]? = none) :
    transferRequests (fuel + 1) st m = (.complete, st, m) := by
  unfold transferRequests
  simp only [h]

/-- The load transfers: every request from the progress index completes and puts the backing's
bytes at `A + j` into byte `j` of the response; the memory system keeps its backing, layout and
LDS. -/
theorem transferRequests_load (A N : Nat) (L : Layout) (hp : 0 < L.pageBytes)
    (hA : A + N ≤ 2 ^ 64) :
    ∀ (fuel : Nat) (st : VState) (m : MemSys),
      (∀ r ∈ st.progress.requests.toList, ReqOk L .read A N r) →
      st.progress.completed = 0 → st.req.isLoad = true → st.response.size = N →
      st.progress.requests.size - st.progress.index < fuel →
      m.vm.layout = L → Scripted m.vm →
      (transferRequests fuel st m).1 = .complete ∧
      (transferRequests fuel st m).2.1.req = st.req ∧
      (transferRequests fuel st m).2.1.response.size = N ∧
      (∀ j, (transferRequests fuel st m).2.1.response.getD j 0 =
        if covered (st.progress.requests.toList.drop st.progress.index) j then
          m.vm.mem.get (A + j)
        else st.response.getD j 0) ∧
      (transferRequests fuel st m).2.2.vm.mem = m.vm.mem ∧
      (transferRequests fuel st m).2.2.vm.layout = L ∧
      Scripted (transferRequests fuel st m).2.2.vm ∧
      (transferRequests fuel st m).2.2.lds = m.lds
  | 0, _, _, _, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, st, m, hR, hc, hl, hN, hf, hL, hs => by
    by_cases hi : st.progress.index < st.progress.requests.size
    · have hget : st.progress.requests[st.progress.index]? =
          some st.progress.requests[st.progress.index] := Array.getElem?_eq_getElem hi
      have hmem : st.progress.requests[st.progress.index] ∈ st.progress.requests.toList := by
        simp
      have hr := hR _ hmem
      generalize hq : st.progress.requests[st.progress.index] = q at hget hr hmem
      have hreord : (q.reordered != 0) = false := by simp [hr.plain]
      unfold transferRequests
      simp only [hget, hreord, Bool.false_eq_true, ↓reduceIte, hl, hc, Bool.not_false,
        Bool.true_and]
      have hfit : q.address + q.size ≤ 2 ^ 64 := by have := hr.fits; rw [hr.addr]; omega
      rw [transfer_eq _ _ _ _ _ _ _ hfit]
      have hdx : ∀ x, q.address + 0 ≤ x → x < q.address + q.size → DataOk m.vm.layout .read x := by
        intro x h1 h2
        have := hr.addr
        rw [hL]
        exact hr.data x (by omega) (by omega)
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := transferLoop_read q.address q.size q.offset (q.size + 1) 0
        m.vm st.response hs (by rw [hL]; exact hp) (by omega) (Nat.zero_le _)
        (by have := hr.fits; omega) hdx
      generalize htr : Vm.transferLoop (q.size + 1) m.vm .read q.address q.size q.offset 0
        st.response = tr at t1 t2 t3 t4 t5 t6
      obtain ⟨o, done, buf, vm⟩ := tr
      simp only at t1 t2 t3 t4 t5 t6
      subst t1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      try simp only [Nat.add_zero] at t3
      obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := transferRequests_load A N L hp hA fuel
        { st with
          response := buf
          progress := { st.progress with index := st.progress.index + 1, completed := 0 } }
        { m with vm := vm } hR rfl hl (by show buf.size = N; rw [t2, hN])
        (by show st.progress.requests.size - (st.progress.index + 1) < fuel; omega)
        (by show vm.layout = L; rw [t5, hL]) t6
      refine ⟨i1, i2, i3, fun j => (i4 j).trans ?_, i5.trans t4, i6, i7, i8⟩
      show (if covered (st.progress.requests.toList.drop (st.progress.index + 1)) j = true then
          vm.mem.get (A + j) else buf.getD j 0) = _
      rw [t4, drop_cons_of_lt hi, hq, covered_cons]
      by_cases h1 : covered (st.progress.requests.toList.drop (st.progress.index + 1)) j = true
      · simp [h1]
      · rw [ite_eq_right h1, t3 j]
        by_cases h2 : q.offset ≤ j ∧ j < q.offset + q.size
        · have e2 : (decide (q.offset ≤ j ∧ j < q.offset + q.size) ||
              covered (st.progress.requests.toList.drop (st.progress.index + 1)) j) = true := by
            simp [h2]
          rw [ite_eq_left h2, ite_eq_left e2]
          congr 1
          have := hr.addr
          omega
        · have e2 : ¬ ((decide (q.offset ≤ j ∧ j < q.offset + q.size) ||
              covered (st.progress.requests.toList.drop (st.progress.index + 1)) j) = true) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            rintro (h | h)
            · exact h2 h
            · exact h1 h
          rw [ite_eq_right h2, ite_eq_right e2]
    · have hget : st.progress.requests[st.progress.index]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [transferRequests_none hget]
      refine ⟨rfl, rfl, hN, fun j => ?_, rfl, hL, hs, rfl⟩
      rw [drop_nil_of_le (by omega)]
      simp [covered]

/-- The store transfers: every request from the progress index completes and puts byte `x - A`
of the payload at every backing byte `x` a request covers; the layout and the LDS stay. -/
theorem transferRequests_store (A N : Nat) (L : Layout) (hp : 0 < L.pageBytes)
    (hA : A + N ≤ 2 ^ 64) :
    ∀ (fuel : Nat) (st : VState) (m : MemSys),
      (∀ r ∈ st.progress.requests.toList, ReqOk L .write A N r) →
      st.progress.completed = 0 → st.req.isLoad = false → st.req.storeData.size = N →
      st.progress.requests.size - st.progress.index < fuel →
      m.vm.layout = L → Scripted m.vm →
      (transferRequests fuel st m).1 = .complete ∧
      (transferRequests fuel st m).2.1.req = st.req ∧
      (∀ x, (transferRequests fuel st m).2.2.vm.mem.get x =
        if A ≤ x ∧ covered (st.progress.requests.toList.drop st.progress.index) (x - A) then
          st.req.storeData.getD (x - A) 0
        else m.vm.mem.get x) ∧
      (transferRequests fuel st m).2.2.vm.layout = L ∧
      Scripted (transferRequests fuel st m).2.2.vm ∧
      (transferRequests fuel st m).2.2.lds = m.lds
  | 0, _, _, _, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, st, m, hR, hc, hl, hN, hf, hL, hs => by
    by_cases hi : st.progress.index < st.progress.requests.size
    · have hget : st.progress.requests[st.progress.index]? =
          some st.progress.requests[st.progress.index] := Array.getElem?_eq_getElem hi
      have hmem : st.progress.requests[st.progress.index] ∈ st.progress.requests.toList := by
        simp
      have hr := hR _ hmem
      generalize hq : st.progress.requests[st.progress.index] = q at hget hr hmem
      have hreord : (q.reordered != 0) = false := by simp [hr.plain]
      unfold transferRequests
      simp only [hget, hreord, Bool.false_eq_true, ↓reduceIte, hl, hc, Bool.not_false,
        Bool.and_false]
      have hfit : q.address + q.size ≤ 2 ^ 64 := by have := hr.fits; rw [hr.addr]; omega
      rw [transfer_eq _ _ _ _ _ _ _ hfit]
      have hdx : ∀ x, q.address + 0 ≤ x → x < q.address + q.size →
          DataOk m.vm.layout .write x := by
        intro x h1 h2
        have := hr.addr
        rw [hL]
        exact hr.data x (by omega) (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := transferLoop_write q.address q.size q.offset (q.size + 1) 0
        m.vm st.req.storeData hs (by rw [hL]; exact hp) (by omega) (Nat.zero_le _)
        (by have := hr.fits; omega) hdx
      generalize htr : Vm.transferLoop (q.size + 1) m.vm .write q.address q.size q.offset 0
        st.req.storeData = tr at t1 t2 t3 t4
      obtain ⟨o, done, buf, vm⟩ := tr
      simp only at t1 t2 t3 t4
      subst t1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      try simp only [Nat.add_zero] at t2
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := transferRequests_store A N L hp hA fuel
        { st with
          progress := { st.progress with index := st.progress.index + 1, completed := 0 } }
        { m with vm := vm } hR rfl hl hN
        (by show st.progress.requests.size - (st.progress.index + 1) < fuel; omega)
        (by show vm.layout = L; rw [t3, hL]) t4
      refine ⟨i1, i2, fun x => (i3 x).trans ?_, i4, i5, i6⟩
      show (if A ≤ x ∧ covered (st.progress.requests.toList.drop (st.progress.index + 1))
          (x - A) = true then st.req.storeData.getD (x - A) 0 else vm.mem.get x) = _
      rw [t2 x, drop_cons_of_lt hi, hq, covered_cons]
      have ha := hr.addr
      by_cases h1 : A ≤ x ∧ covered (st.progress.requests.toList.drop (st.progress.index + 1))
          (x - A) = true
      · have e2 : A ≤ x ∧ (decide (q.offset ≤ x - A ∧ x - A < q.offset + q.size) ||
            covered (st.progress.requests.toList.drop (st.progress.index + 1)) (x - A)) =
            true := ⟨h1.1, by simp [h1.2]⟩
        rw [ite_eq_left h1, ite_eq_left e2]
      · rw [ite_eq_right h1]
        by_cases h2 : q.address ≤ x ∧ x < q.address + q.size
        · have e2 : A ≤ x ∧ (decide (q.offset ≤ x - A ∧ x - A < q.offset + q.size) ||
              covered (st.progress.requests.toList.drop (st.progress.index + 1)) (x - A)) =
              true := by
            refine ⟨by omega, ?_⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl (by omega)
          rw [ite_eq_left h2, ite_eq_left e2]
          congr 1
          omega
        · have e2 : ¬ (A ≤ x ∧ (decide (q.offset ≤ x - A ∧ x - A < q.offset + q.size) ||
              covered (st.progress.requests.toList.drop (st.progress.index + 1)) (x - A)) =
              true) := by
            rintro ⟨hx, hc'⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc'
            rcases hc' with hc' | hc'
            · omega
            · exact h1 ⟨hx, hc'⟩
          rw [ite_eq_right h2, ite_eq_right e2]
    · have hget : st.progress.requests[st.progress.index]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [transferRequests_none hget]
      refine ⟨rfl, rfl, fun x => ?_, hL, hs, rfl⟩
      rw [drop_nil_of_le (by omega)]
      simp [covered]

/-! ## The lane runs of an affine access -/

/-- The lanes of `mask` below 64 have consecutive dword slots from `A`. -/
def Affine (addrs : Array Nat) (mask A : Nat) : Prop :=
  ∀ l, l < 64 → mask.testBit l = true → Lanes.addr addrs l = A + 4 * l

theorem mem_lanesOf {mask wf l : Nat} :
    l ∈ Lanes.lanesOf mask wf ↔ l < wf ∧ mask.testBit l = true := by
  simp [Lanes.lanesOf]

theorem lanesOf_pairwise (mask wf : Nat) : (Lanes.lanesOf mask wf).Pairwise (· < ·) :=
  List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range

/-- The coalescing scan finds nothing out of lane order in an affine access. -/
theorem go_none {addrs : Array Nat} {mask A : Nat} (full : Bool) (hA : A + 256 ≤ 2 ^ 64)
    (haff : Affine addrs mask A) :
    ∀ (rest : List Nat) (prev : Nat), prev < 64 → mask.testBit prev = true →
      (∀ l ∈ rest, prev < l ∧ l < 64 ∧ mask.testBit l = true) → rest.Pairwise (· < ·) →
      Lanes.coalescedRuns.go addrs mask 64 4 full prev rest = none
  | [], _, _, _, _, _ => by simp only [Lanes.coalescedRuns.go]
  | lane :: rest, prev, hp, hpa, hr, hpw => by
    obtain ⟨h1, h2, h3⟩ := hr lane (List.mem_cons_self ..)
    have e1 := haff prev hp hpa
    have e2 := haff lane h2 h3
    simp only [Lanes.coalescedRuns.go]
    split
    · rename_i hc
      rw [e1, e2] at hc
      simp only [Lanes.maxU64, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        bne_iff_ne, ne_eq, beq_iff_eq] at hc
      rcases hc with (hc | hc) | hc
      · have := of_decide_eq_true hc; omega
      · omega
      · omega
    · exact go_none full hA haff rest lane h2 h3
        (fun l hl => ⟨(List.pairwise_cons.1 hpw).1 l hl, (hr l (List.mem_cons_of_mem _ hl)).2⟩)
        (List.pairwise_cons.1 hpw).2

/-- An affine access is cut into its lane-ordered runs. -/
theorem coalescedRuns_affine {addrs : Array Nat} {mask A : Nat} (hA : A + 256 ≤ 2 ^ 64)
    (haff : Affine addrs mask A) :
    Lanes.coalescedRuns addrs mask 64 4 = Lanes.laneOrderedRuns addrs mask 64 4 := by
  unfold Lanes.coalescedRuns
  split
  · rename_i h
    have hz : mask % 2 ^ 64 = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      omega
    have hl : Lanes.lanesOf mask 64 = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro l hl
      rw [mem_lanesOf] at hl
      have := Nat.testBit_mod_two_pow mask 64 l
      rw [hz, Nat.zero_testBit, hl.2] at this
      simp [hl.1] at this
    simp [Lanes.laneOrderedRuns, hl]
  · have hg : ∀ full, Lanes.coalescedRuns.go addrs mask 64 4 full
        ((Lanes.lanesOf mask 64).headD 0) ((Lanes.lanesOf mask 64).drop 1) = none := by
      intro full
      have hp := lanesOf_pairwise mask 64
      have hm : ∀ l, l ∈ Lanes.lanesOf mask 64 → l < 64 ∧ mask.testBit l = true :=
        fun l h => mem_lanesOf.1 h
      revert hp hm
      generalize Lanes.lanesOf mask 64 = ls
      intro hp hm
      cases ls with
      | nil => rfl
      | cons f rest =>
        obtain ⟨hf1, hf2⟩ := hm f (List.mem_cons_self ..)
        exact go_none _ hA haff rest f hf1 hf2
          (fun l hl => ⟨(List.pairwise_cons.1 hp).1 l hl, hm l (List.mem_cons_of_mem _ hl)⟩)
          (List.pairwise_cons.1 hp).2
    simp only [hg]

/-- The step of `laneOrderedRuns` on lane `l`. -/
def stepR (addrs : Array Nat) (stride : Nat) (acc : List Lanes.Run × Option Lanes.Run) (l : Nat) :
    List Lanes.Run × Option Lanes.Run :=
  match acc.2 with
  | some r =>
    let last := r.firstLane + r.size / stride - 1
    if last + 1 == l && Lanes.addr addrs last ≤ Lanes.maxU64 - stride &&
        Lanes.addr addrs l == Lanes.addr addrs last + stride then
      (acc.1, some { r with laneMask := r.laneMask ||| (1 <<< l), size := r.size + stride })
    else (acc.1 ++ [r], some ⟨Lanes.addr addrs l, 1 <<< l, l, stride, true⟩)
  | none => (acc.1, some ⟨Lanes.addr addrs l, 1 <<< l, l, stride, true⟩)

theorem laneOrderedRuns_eq (addrs : Array Nat) (mask wf stride : Nat) :
    Lanes.laneOrderedRuns addrs mask wf stride =
      ((Lanes.lanesOf mask wf).foldl (stepR addrs stride) ([], none)).1 ++
        ((Lanes.lanesOf mask wf).foldl (stepR addrs stride) ([], none)).2.toList := rfl

/-- A lane-ordered run of dword lanes from `A`: its lanes are active and below 64. -/
def RunOk (mask A : Nat) (r : Lanes.Run) : Prop :=
  r.laneOrdered = true ∧ r.address = A + 4 * r.firstLane ∧ r.size % 4 = 0 ∧ 0 < r.size ∧
    ∀ l, r.firstLane ≤ l → l < r.firstLane + r.size / 4 → l < 64 ∧ mask.testBit l = true

/-- The runs of a scan state: the finished ones, then the open one. -/
def Runs (acc : List Lanes.Run × Option Lanes.Run) : List Lanes.Run := acc.1 ++ acc.2.toList

/-- The scan invariant after the lanes `S`: every run is good and covers only active lanes, and
every lane of `S` is in a run. -/
def Inv (mask A : Nat) (acc : List Lanes.Run × Option Lanes.Run) (S : List Nat) : Prop :=
  (∀ r ∈ Runs acc, RunOk mask A r) ∧
    ∀ l ∈ S, ∃ r ∈ Runs acc, r.firstLane ≤ l ∧ l < r.firstLane + r.size / 4

theorem runOk_single {addrs : Array Nat} {mask A l : Nat} (haff : Affine addrs mask A)
    (hl : l < 64) (hla : mask.testBit l = true) :
    RunOk mask A ⟨Lanes.addr addrs l, 1 <<< l, l, 4, true⟩ :=
  ⟨rfl, haff l hl hla, by simp, by simp, fun l' h1 h2 => by
    have : l' = l := by simp only at h1 h2; omega
    rw [this]; exact ⟨hl, hla⟩⟩

theorem stepR_inv {addrs : Array Nat} {mask A : Nat} (haff : Affine addrs mask A)
    (acc : List Lanes.Run × Option Lanes.Run) (S : List Nat) (l : Nat) (hl : l < 64)
    (hla : mask.testBit l = true) (h : Inv mask A acc S) :
    Inv mask A (stepR addrs 4 acc l) (S ++ [l]) := by
  obtain ⟨rs, cur⟩ := acc
  obtain ⟨h1, h2⟩ := h
  have hnew := runOk_single (addrs := addrs) haff hl hla
  cases cur with
  | none =>
    have hmem : (⟨Lanes.addr addrs l, 1 <<< l, l, 4, true⟩ : Lanes.Run) ∈
        Runs (rs, some ⟨Lanes.addr addrs l, 1 <<< l, l, 4, true⟩) := by simp [Runs]
    simp only [stepR]
    refine ⟨fun q hq => ?_, fun l' hl' => ?_⟩
    · simp only [Runs, Option.toList_some, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | hq
      · exact h1 q (by simp [Runs, hq])
      · rw [hq]; exact hnew
    · simp only [List.mem_append, List.mem_singleton] at hl'
      rcases hl' with hl' | hl'
      · obtain ⟨q, hq, hq1, hq2⟩ := h2 l' hl'
        exact ⟨q, by simp only [Runs, Option.toList_none, List.append_nil] at hq; simp [Runs, hq],
          hq1, hq2⟩
      · exact ⟨_, hmem, by show l ≤ l'; omega, by show l' < l + 4 / 4; omega⟩
  | some r =>
    have hr : RunOk mask A r := h1 r (by simp [Runs])
    obtain ⟨ho, ha, hs4, hs0, hlanes⟩ := hr
    simp only [stepR]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have hlast : r.firstLane + r.size / 4 = l := by omega
      have hok : RunOk mask A { r with laneMask := r.laneMask ||| (1 <<< l), size := r.size + 4 } := by
        refine ⟨ho, ha, ?_, ?_, fun l'' a b => ?_⟩
        · show (r.size + 4) % 4 = 0; omega
        · show 0 < r.size + 4; omega
        · change r.firstLane ≤ l'' at a
          change l'' < r.firstLane + (r.size + 4) / 4 at b
          by_cases hlt : l'' < r.firstLane + r.size / 4
          · exact hlanes l'' a hlt
          · have : l'' = l := by omega
            rw [this]; exact ⟨hl, hla⟩
      have hmem : { r with laneMask := r.laneMask ||| (1 <<< l), size := r.size + 4 } ∈
          Runs (rs, some { r with laneMask := r.laneMask ||| (1 <<< l), size := r.size + 4 }) := by
        simp [Runs]
      refine ⟨fun q hq => ?_, fun l' hl' => ?_⟩
      · simp only [Runs, Option.toList_some, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | hq
        · exact h1 q (by simp [Runs, hq])
        · rw [hq]; exact hok
      · simp only [List.mem_append, List.mem_singleton] at hl'
        rcases hl' with hl' | hl'
        · obtain ⟨q, hq, hq1, hq2⟩ := h2 l' hl'
          simp only [Runs, Option.toList_some, List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · exact ⟨q, by simp [Runs, hq], hq1, hq2⟩
          · rw [hq] at hq1 hq2
            exact ⟨_, hmem, hq1, by show l' < r.firstLane + (r.size + 4) / 4; omega⟩
        · exact ⟨_, hmem, by show r.firstLane ≤ l'; omega,
            by show l' < r.firstLane + (r.size + 4) / 4; omega⟩
    · have hmem : (⟨Lanes.addr addrs l, 1 <<< l, l, 4, true⟩ : Lanes.Run) ∈
          Runs (rs ++ [r], some ⟨Lanes.addr addrs l, 1 <<< l, l, 4, true⟩) := by simp [Runs]
      refine ⟨fun q hq => ?_, fun l' hl' => ?_⟩
      · simp only [Runs, Option.toList_some, List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | hq) | hq
        · exact h1 q (by simp [Runs, hq])
        · rw [hq]; exact ⟨ho, ha, hs4, hs0, hlanes⟩
        · rw [hq]; exact hnew
      · simp only [List.mem_append, List.mem_singleton] at hl'
        rcases hl' with hl' | hl'
        · obtain ⟨q, hq, hq1, hq2⟩ := h2 l' hl'
          refine ⟨q, ?_, hq1, hq2⟩
          simp only [Runs, Option.toList_some] at hq ⊢
          exact List.mem_append_left _ hq
        · exact ⟨_, hmem, by show l ≤ l'; omega, by show l' < l + 4 / 4; omega⟩

theorem foldl_inv {addrs : Array Nat} {mask A : Nat} (haff : Affine addrs mask A) :
    ∀ (ls : List Nat) (acc : List Lanes.Run × Option Lanes.Run) (S : List Nat),
      (∀ l ∈ ls, l < 64 ∧ mask.testBit l = true) → Inv mask A acc S →
      Inv mask A (ls.foldl (stepR addrs 4) acc) (S ++ ls)
  | [], acc, S, _, h => by simpa using h
  | l :: ls, acc, S, hls, h => by
    have h' := foldl_inv haff ls (stepR addrs 4 acc l) (S ++ [l])
      (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl'))
      (stepR_inv haff acc S l (hls l (List.mem_cons_self ..)).1
        (hls l (List.mem_cons_self ..)).2 h)
    rw [List.append_assoc, List.singleton_append] at h'
    exact h'

/-- The lane-ordered runs of an affine access are good and cover every active lane. -/
theorem laneOrderedRuns_ok {addrs : Array Nat} {mask A : Nat} (haff : Affine addrs mask A) :
    (∀ r ∈ Lanes.laneOrderedRuns addrs mask 64 4, RunOk mask A r) ∧
      ∀ l, l < 64 → mask.testBit l = true →
        ∃ r ∈ Lanes.laneOrderedRuns addrs mask 64 4,
          r.firstLane ≤ l ∧ l < r.firstLane + r.size / 4 := by
  have h := foldl_inv haff (Lanes.lanesOf mask 64) ([], none) []
    (fun l hl => mem_lanesOf.1 hl) ⟨by simp [Runs], by simp⟩
  rw [laneOrderedRuns_eq]
  exact ⟨h.1, fun l hl hla => h.2 l (by rw [List.nil_append]; exact mem_lanesOf.2 ⟨hl, hla⟩)⟩

/-- The request of a lane-ordered run of dword lanes. -/
def runReq (r : Lanes.Run) : TReq := ⟨r.address, r.firstLane * 4, r.size, 0⟩

theorem reqOk_of_runOk {L : Layout} {k : AccessKind} {mask A : Nat} {r : Lanes.Run}
    (h : RunOk mask A r)
    (hd : ∀ l, l < 64 → mask.testBit l = true → ∀ i, i < 4 → DataOk L k (A + 4 * l + i)) :
    ReqOk L k A 256 (runReq r) := by
  obtain ⟨-, ha, hs4, hs0, hl⟩ := h
  refine ⟨?_, rfl, ?_, fun x h1 h2 => ?_⟩
  · show r.address = A + r.firstLane * 4
    rw [ha]; omega
  · show r.firstLane * 4 + r.size ≤ 256
    have := hl (r.firstLane + r.size / 4 - 1) (by omega) (by omega)
    omega
  · change A + r.firstLane * 4 ≤ x at h1
    change x < A + r.firstLane * 4 + r.size at h2
    have hx := hl ((x - A) / 4) (by omega) (by omega)
    have := hd ((x - A) / 4) hx.1 hx.2 ((x - A) % 4) (by omega)
    rwa [show A + 4 * ((x - A) / 4) + (x - A) % 4 = x by omega] at this

/-- The bytes the requests of good runs cover are the slots of the active lanes. -/
theorem covered_runs {mask A : Nat} (R : List Lanes.Run) (hR : ∀ r ∈ R, RunOk mask A r)
    (hc : ∀ l, l < 64 → mask.testBit l = true →
      ∃ r ∈ R, r.firstLane ≤ l ∧ l < r.firstLane + r.size / 4)
    (j : Nat) : covered (R.map runReq) j = (decide (j < 256) && mask.testBit (j / 4)) := by
  have key : covered (R.map runReq) j = true ↔
      ∃ r ∈ R, r.firstLane * 4 ≤ j ∧ j < r.firstLane * 4 + r.size := by
    simp [covered, runReq]
    constructor
    · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, hx, of_decide_eq_true h1, of_decide_eq_true h2⟩
    · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, hx, decide_eq_true h1, decide_eq_true h2⟩
  rw [Bool.eq_iff_iff, key]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    obtain ⟨-, -, hs4, hs0, hl⟩ := hR r hr
    have := hl (j / 4) (by omega) (by omega)
    exact ⟨by omega, this.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨r, hr, h3, h4⟩ := hc (j / 4) (by omega) h2
    obtain ⟨-, -, hs4, -, -⟩ := hR r hr
    exact ⟨r, hr, by omega, by omega⟩

/-- Appending lane-ordered runs appends their requests. -/
theorem foldl_add_req (f : Lanes.Run → TReq) {g : Progress → Lanes.Run → Progress}
    (hg : ∀ p r, r.laneOrdered = true → g p r = p.add (f r)) :
    ∀ {R : List Lanes.Run} {p : Progress}, (∀ r ∈ R, r.laneOrdered = true) →
      R.foldl g p = { p with requests := p.requests ++ (R.map f).toArray }
  | [], p, _ => by simp
  | r :: R, p, h => by
    rw [List.foldl_cons, hg p r (h r (List.mem_cons_self ..)),
      foldl_add_req f hg (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [Progress.add, List.map_cons]
    congr 1
    apply Array.toList_inj.1
    simp

/-! ## Fetches keep the script and the layout -/

/-- Script and layout of an address space are those of another. -/
def SameSL (v w : Vm) : Prop := v.script = w.script ∧ v.layout = w.layout

theorem SameSL.trans {u v w : Vm} (h1 : SameSL u v) (h2 : SameSL v w) : SameSL u w :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem sl_touch (v : Vm) (a n : Nat) : SameSL (v.touch a n) v :=
  ⟨(touch_inv v a n).2.2, (touch_inv v a n).2.1⟩

theorem sl_admit (v : Vm) (a n : Nat) : SameSL (v.admit a n).2.2 v := by
  unfold Vm.admit Vm.next
  by_cases h1 : v.layout.inBounds a n = true
  · by_cases h2 : (v.script v.index == .complete) = true
    · simp [h1, h2, SameSL]
    · simp [h1, h2, SameSL]
  · simp [h1, SameSL]

theorem sl_read (v : Vm) (a n : Nat) (k : AccessKind) : SameSL (v.read a n k).2.2 v := by
  unfold Vm.read
  split
  · exact ⟨rfl, rfl⟩
  · simp only [Vm.push]
    have h := sl_admit v a n
    generalize v.admit a n = r at h
    obtain ⟨o, inj, w⟩ := r
    split
    · exact (sl_touch w a n).trans h
    · exact h

theorem sl_write (v : Vm) (a : Nat) (bs : Array (BitVec 8)) : SameSL (v.write a bs).2 v := by
  unfold Vm.write
  simp only [Vm.push]
  have h := sl_admit v a bs.size
  generalize v.admit a bs.size = r at h
  obtain ⟨o, inj, w⟩ := r
  split
  · exact (sl_touch w a bs.size).trans h
  · exact h

theorem sl_report (v : Vm) (a : Nat) (k : AccessKind) (o : VmOutcome) :
    SameSL (v.report a k o) v := by
  unfold Vm.report
  split <;> exact ⟨rfl, rfl⟩

theorem sl_transferLoop (k : AccessKind) (addr total off : Nat) :
    ∀ (fuel done : Nat) (v : Vm) (buf : Array (BitVec 8)),
      SameSL (Vm.transferLoop fuel v k addr total off done buf).2.2.2 v
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | fuel + 1, done, v, buf => by
    unfold Vm.transferLoop
    split
    · exact ⟨rfl, rfl⟩
    · dsimp only
      split
      · exact sl_report _ _ _ _
      · rename_i _ contig _
        split
        · have h := sl_write v (addr + done)
            (buf.extract (off + done) (off + done + min (total - done) contig))
          generalize v.write (addr + done)
            (buf.extract (off + done) (off + done + min (total - done) contig)) = r at h
          obtain ⟨o, w⟩ := r
          dsimp only
          split
          · exact h
          · exact (sl_transferLoop k addr total off fuel _ w buf).trans h
        · have h := sl_read v (addr + done) (min (total - done) contig) k
          generalize v.read (addr + done) (min (total - done) contig) k = r at h
          obtain ⟨o, bs, w⟩ := r
          dsimp only
          split
          · exact h
          · exact (sl_transferLoop k addr total off fuel _ w _).trans h

theorem sl_transfer (v : Vm) (k : AccessKind) (addr total off done : Nat)
    (buf : Array (BitVec 8)) : SameSL (v.transfer k addr total off done buf).2.2.2 v := by
  unfold Vm.transfer
  split
  · exact sl_report _ _ _ _
  · exact sl_transferLoop _ _ _ _ _ _ _ _

theorem sl_fetchChunk {ic ic' : ICache} {vm vm' : Vm} {a n : Nat}
    (h : fetchChunk ic vm a n = .ok (ic', vm')) : SameSL vm' vm := by
  unfold fetchChunk at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · cases h; exact sl_transfer _ _ _ _ _ _ _
      · cases h
    · split at h
      · cases h
        exact (sl_transfer { vm with translationFaults := vm.translationFaults + 1 } _ _ _ _ _
          _).trans ⟨rfl, rfl⟩
      · cases h

theorem sl_foldChunks : ∀ (L : List (Nat × Nat)) {ic ic' : ICache} {vm vm' : Vm},
    L.foldlM (fun (acc : ICache × Vm) (ch : Nat × Nat) => fetchChunk acc.1 acc.2 ch.1 ch.2)
      (ic, vm) = .ok (ic', vm') → SameSL vm' vm
  | [], _, _, _, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact ⟨rfl, rfl⟩
  | x :: L, ic, ic', vm, vm', h => by
    simp only [List.foldlM_cons] at h
    cases hx : fetchChunk ic vm x.1 x.2 with
    | error e => rw [hx] at h; cases h
    | ok p =>
      rw [hx] at h
      obtain ⟨ic2, vm2⟩ := p
      exact (sl_foldChunks L h).trans (sl_fetchChunk hx)

/-- A fetch keeps the address space's script and layout. -/
theorem sl_fetch {ic ic' : ICache} {vm vm' : Vm} {pc : Nat} {w : Array (BitVec 32)}
    (h : fetch ic vm pc = .ok (w, ic', vm')) : SameSL vm' vm := by
  unfold fetch at h
  split at h
  · rename_i ic2 vm2 hf
    cases h
    exact sl_foldChunks _ hf
  · cases h

/-! ## The GLOBAL bodies on a gfx950 wave -/

local notation "cfg" => WaveConfig.gfx950Full

open RjIsa.Exec.Hand.Cdna4.Mem

theorem laneMask_cfg : WaveConfig.gfx950Full.laneMask = BitVec.allOnes 64 := by decide

theorem lanes_cfg : WaveConfig.gfx950Full.lanes = 64 := rfl

theorem family_cfg : WaveConfig.gfx950Full.family = .cdna4 := rfl

theorem execMaskP_cfg (s : WaveState cfg) : (execMaskP cfg).run (readLoc s) = s.exec := by
  have h : s.exec &&& WaveConfig.gfx950Full.laneMask = s.exec := by
    rw [laneMask_cfg, BitVec.and_allOnes]
  simpa [execMaskP, execRawP_run, WaveState.execRaw] using h

theorem readVgprLanesP_run {c : WaveConfig} (s : WaveState c) (reg : Nat) :
    ∀ (ls : List Nat) (k : Nat),
      (readVgprLanesP reg ls).run (readLoc s) k = if k ∈ ls then s.readCell (.vgpr reg k) else 0
  | [], k => by simp [readVgprLanesP]
  | l :: ls, k => by
    simp only [readVgprLanesP, Rd.run_bind, Rd.run_pure', getCell_run]
    rw [readVgprLanesP_run s reg ls k]
    by_cases h : k = l
    · subst h; simp
    · simp [h]

theorem regionLanesP_run (s : WaveState cfg) (reg : Nat) (E : BitVec 64)
    (ho : ownsVgpr cfg reg 1 = true) {l : Nat} (hl : l < 64) (hE : E.getLsbD l = true) :
    (regionLanesP cfg reg 1 E 0).run (readLoc s) l = s.readCell (.vgpr reg l) := by
  have hE0 : E ≠ 0 := by
    rintro rfl
    simp at hE
  have hlv : regionLive cfg reg 1 E = true := by
    simp only [regionLive, ho, Bool.true_and, bne_iff_ne, ne_eq]
    exact hE0
  simp only [regionLanesP, hlv, ↓reduceIte, Nat.add_zero]
  rw [readVgprLanesP_run]
  have : l ∈ List.range WaveConfig.gfx950Full.lanes := by
    rw [List.mem_range]; exact hl
  simp [this]

/-- SADDR of an SGPR pair the wave owns reads the pair. -/
theorem tryRead64_sgpr (s : WaveState cfg) (sa : Nat)
    (hres : RjIsa.Glue.Mem.resolveScalarStorageRange cfg sa 2 = some ⟨.sgpr, sa, 2⟩)
    (hos : ownsSgpr cfg sa 2 = true) :
    (RjIsa.Glue.Mem.tryReadScalarSelector64P cfg sa).run (readLoc s) =
      some (pack (s.readCell (.sgpr (sa + 1))) (s.readCell (.sgpr sa))) := by
  simp [RjIsa.Glue.Mem.tryReadScalarSelector64P, RjIsa.Glue.Mem.resolveScalarRegisterRangeP, hres,
    RjIsa.Glue.Mem.readScalarRegister64P, readSgpr64P, hos]

/-- The read phase of a GLOBAL access with SADDR: EXEC, the SGPR pair and the VADDR lanes. -/
theorem flatInputs_global (s : WaveState cfg) (F : FlatFields) (hseg : F.seg = 2)
    (hsa : F.saddr ≠ 0x7F)
    (hres : RjIsa.Glue.Mem.resolveScalarStorageRange cfg F.saddr 2 = some ⟨.sgpr, F.saddr, 2⟩)
    (hos : ownsSgpr cfg F.saddr 2 = true) :
    ((flatInputsP cfg F).run (readLoc s)).exec = s.exec ∧
      ((flatInputsP cfg F).run (readLoc s)).lanes = 64 ∧
      ((flatInputsP cfg F).run (readLoc s)).saddr =
        some (pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr))) ∧
      ((flatInputsP cfg F).run (readLoc s)).v0 =
        (regionLanesP cfg F.addr 1 s.exec 0).run (readLoc s) := by
  have h1 : (F.seg == 1) = false := by rw [hseg]; rfl
  have h2 : (F.seg == 2) = true := by rw [hseg]; rfl
  have h3 : (F.saddr != 0x7F) = true := by simpa using hsa
  have h4 : ((1 : Nat) == 2) = false := rfl
  have hS := tryRead64_sgpr s F.saddr hres hos
  simp only [flatInputsP, Rd.run_bind, Rd.run_pure', execMaskP_cfg, h1, h2, h3, h4, hS,
    Bool.false_eq_true, ↓reduceIte]
  all_goals (first | exact ⟨rfl, rfl, rfl, rfl⟩ | (refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial))

theorem foldl_const {α β : Type} (f : α → β → α) (hf : ∀ a b, f a b = a) :
    ∀ (L : List β) (a : α), L.foldl f a = a
  | [], _ => rfl
  | b :: L, a => by rw [List.foldl_cons, hf, foldl_const f hf L a]

theorem flatScratchLanes_global (F : FlatFields) (inp : FlatInputs) (S : BitVec 64)
    (hseg : F.seg = 2) : flatScratchLanes F inp S = 0 := by
  have h : ∀ l, (flatLaneAddress F inp S l).2 = false := by
    intro l
    have h1 : (F.seg == 1) = false := by rw [hseg]; rfl
    have h2 : (F.seg == 2) = true := by rw [hseg]; rfl
    simp [flatLaneAddress, h1, h2]
  unfold flatScratchLanes
  exact foldl_const _ (fun m l => by simp [h]) _ _

/-- The address phase of a GLOBAL access whose SADDR resolved: the masks, the wave size and the
EXEC lanes' addresses; no private lane. -/
theorem flatAddresses_seg2 (F : FlatFields) (inp : FlatInputs) (d : VectorReq) (S : BitVec 64)
    (hseg : F.seg = 2) (hs : inp.saddr = some S) :
    flatAddresses F inp d =
      { d with
        laneMask := inp.exec
        execMask := inp.exec
        wfSize := inp.lanes
        perLaneAddr := Vector.ofFn fun l =>
          if l.val < inp.lanes && inp.exec.getLsbD l then (flatLaneAddress F inp S l).1
          else d.perLaneAddr[l] } := by
  have h1 : (F.seg == 1) = false := by rw [hseg]; rfl
  unfold flatAddresses
  simp only [hs, h1, flatScratchLanes_global F inp S hseg, Bool.false_or, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]

theorem flatLaneAddress_seg2 (F : FlatFields) (inp : FlatInputs) (S : BitVec 64) (l : Nat)
    (hseg : F.seg = 2) (hsa : F.saddr ≠ 0x7F) :
    (flatLaneAddress F inp S l).1 = S + (inp.v0 l).setWidth 64 + flatOffset F := by
  have h1 : (F.seg == 1) = false := by rw [hseg]; rfl
  have h2 : (F.seg == 2) = true := by rw [hseg]; rfl
  have h3 : (F.saddr != 0x7F) = true := by simpa using hsa
  simp [flatLaneAddress, h1, h2, h3]

/-- Lane `l`'s address `S + zext(v) + offset` is `A + 4 l` when `v = o + 4 l` and the base
`S + o + offset` is `A`, with the 64 slots below `2^64`. -/
theorem lane_addr (S off : BitVec 64) (v : BitVec 32) (o l A : Nat) (hv : v.toNat = o + 4 * l)
    (hA : (S + BitVec.ofNat 64 o + off).toNat = A) (hfit : A + 256 ≤ 2 ^ 64) (hl : l < 64) :
    (S + v.setWidth 64 + off).toNat = A + 4 * l := by
  have h1 := S.isLt
  have h2 := off.isLt
  have h3 := v.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hA ⊢
  omega

theorem addrs_getD (D : VectorReq) {l : Nat} (hl : l < 64) :
    Lanes.addr D.addrs l = (D.perLaneAddr[l]'hl).toNat := by
  simp [Lanes.addr, VectorReq.addrs, hl]

/-- The request a one-dword GLOBAL load starts from. -/
def loadReq0 (vdst : Nat) : VectorReq :=
  { VectorReq.init .global with
    dstRegBase := some vdst
    elemSize := 4
    numElems := 1
    isLoad := true
    waitCounterType := .vmcnt }

/-- The request a one-dword GLOBAL store starts from. -/
def storeReq0 : VectorReq :=
  { VectorReq.init .global with
    elemSize := 4
    numElems := 1
    isLoad := false
    waitCounterType := .vmcnt }

/-- The load body (`flatLoad`, one dword): the request with its addresses; `vdst` is in range. -/
theorem flatLoad_run (s : WaveState cfg) (F : FlatFields) (hacc : F.acc = 0)
    (hown : ownsMemoryResultVgprs cfg F.vdst 1 = true) :
    (ExceptT.run (flatLoad cfg 1 F)).run (readLoc s) =
      .ok (vectorResult .global (flatAddresses F ((flatInputsP cfg F).run (readLoc s))
        (flatCache F (loadReq0 F.vdst)))) := by
  have hu : unifiedVgpr F.acc F.vdst = F.vdst := by simp [unifiedVgpr, hacc]
  have ha : WaveConfig.gfx950Full.unifiedVgprRangeIsAllocated F.vdst 1 = true := by
    simp only [ownsMemoryResultVgprs, family_cfg, bne_self_eq_false, Bool.false_or,
      Bool.and_eq_true] at hown
    exact hown.2
  have hr : memoryDestinationOutOfRange cfg [(F.vdst, 1)] = false := by
    simp [memoryDestinationOutOfRange, ha]
  unfold flatLoad emptyMaskIfOutOfRange
  rw [hu, hr]
  simp [flatFamilyGuard, flatCalculateAddressesP, family_cfg, loadReq0]

/-- The store body (`flatStore`, one dword): the request with its addresses and payload. -/
theorem flatStore_run (s : WaveState cfg) (F : FlatFields) (hacc : F.acc = 0) :
    (ExceptT.run (flatStore cfg 1 F)).run (readLoc s) =
      .ok (vectorResult .global
        { flatAddresses F ((flatInputsP cfg F).run (readLoc s)) (flatCache F storeReq0) with
          storeData := (storeDataP cfg F.data 1 s.exec).run (readLoc s) }) := by
  have hu : unifiedVgpr F.acc F.data = F.data := by simp [unifiedVgpr, hacc]
  unfold flatStore
  simp [flatFamilyGuard, flatCalculateAddressesP, family_cfg, hu, execMaskP_cfg, storeReq0]

theorem storeDataP_one (s : WaveState cfg) (reg : Nat) (E : BitVec 64) :
    (storeDataP cfg reg 1 E).run (readLoc s) =
      laneMajorBytes 64 1 E fun r l =>
        ([(regionLanesP cfg reg 1 E 0).run (readLoc s)].getD r fun _ => 0) l := by
  simp [storeDataP, List.range_one, List.forIn_cons, lanes_cfg]

/-! ## Payload and response bytes -/

theorem flatMap4 {α : Type} (g : Nat → List α) (hg : ∀ l, (g l).length = 4) :
    ∀ n, ((List.range n).flatMap g).length = 4 * n ∧
      ∀ j, ((List.range n).flatMap g)[j]? = if j < 4 * n then (g (j / 4))[j % 4]? else none
  | 0 => by simp
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := flatMap4 g hg n
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine ⟨by rw [List.length_append, ih1, hg]; omega, fun j => ?_⟩
    by_cases h : j < 4 * n
    · rw [List.getElem?_append_left (by rw [ih1]; exact h), ih2, ite_eq_left h,
        ite_eq_left (by omega)]
    · rw [List.getElem?_append_right (by rw [ih1]; omega), ih1]
      by_cases h2 : j < 4 * (n + 1)
      · rw [ite_eq_left h2]
        have e1 : j / 4 = n := by omega
        have e2 : j - 4 * n = j % 4 := by omega
        rw [e1, e2]
      · rw [ite_eq_right h2]
        apply List.getElem?_eq_none
        rw [hg]; omega

theorem le32_byte (w : BitVec 32) (k : Nat) (hk : k < 4) :
    ((le32 w)[k]?).getD 0 = BitVec.ofNat 8 (w.toNat >>> (8 * k)) := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals rfl

theorem zeros4_byte (k : Nat) (hk : k < 4) :
    (([0, 0, 0, 0] : List (BitVec 8))[k]?).getD 0 = 0 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals rfl

/-- Byte `j` of a one-register payload: byte `j % 4` of lane `j / 4`'s dword on an EXEC lane,
0 elsewhere. -/
theorem laneMajorBytes_getD (E : BitVec 64) (v : Nat → Nat → BitVec 32) (j : Nat) :
    (laneMajorBytes 64 1 E v).getD j 0 =
      if j < 256 ∧ E.getLsbD (j / 4) = true then
        BitVec.ofNat 8 ((v 0 (j / 4)).toNat >>> (8 * (j % 4)))
      else 0 := by
  have hg : ∀ l, ((List.range 1).flatMap fun r =>
      if E.getLsbD l then le32 (v r l) else [0, 0, 0, 0]).length = 4 := by
    intro l
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split <;> rfl
  obtain ⟨-, h2⟩ := flatMap4 _ hg 64
  unfold laneMajorBytes
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, h2]
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hk : j % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases h : j < 256
  · rw [ite_eq_left (by omega : j < 4 * 64)]
    by_cases he : E.getLsbD (j / 4) = true
    · rw [ite_eq_left he, le32_byte _ _ hk, ite_eq_left ⟨h, he⟩]
    · rw [ite_eq_right he, zeros4_byte _ hk, ite_eq_right (fun h' => he h'.2)]
  · rw [ite_eq_right (by omega : ¬ j < 4 * 64), ite_eq_right (fun h' => h h'.1)]
    rfl

theorem storeData_getD (s : WaveState cfg) (reg : Nat) (E : BitVec 64)
    (ho : ownsVgpr cfg reg 1 = true) (j : Nat) :
    ((storeDataP cfg reg 1 E).run (readLoc s)).getD j 0 =
      if j < 256 ∧ E.getLsbD (j / 4) = true then
        BitVec.ofNat 8 ((s.readCell (.vgpr reg (j / 4))).toNat >>> (8 * (j % 4)))
      else 0 := by
  rw [storeDataP_one, laneMajorBytes_getD]
  by_cases h : j < 256 ∧ E.getLsbD (j / 4) = true
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [List.getD_cons_zero]
    rw [regionLanesP_run s reg E ho (by omega) h.2]
  · rw [ite_eq_right h, ite_eq_right h]

theorem size_laneMajorBytes (E : BitVec 64) (v : Nat → Nat → BitVec 32) :
    (laneMajorBytes 64 1 E v).size = 256 := by
  have hg : ∀ l, ((List.range 1).flatMap fun r =>
      if E.getLsbD l then le32 (v r l) else [0, 0, 0, 0]).length = 4 := by
    intro l
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split <;> rfl
  unfold laneMajorBytes
  rw [List.size_toArray, (flatMap4 _ hg 64).1]

/-! ## The dword write-back -/

theorem foldl_write_other {c : WaveConfig} (b : Nat) (f : Nat → BitVec 32) (x : Cell) :
    ∀ (ls : List Nat) (s : WaveState c), (∀ l ∈ ls, x ≠ .vgpr b l) →
      (ls.foldl (fun s l => s.writeCell (.vgpr b l) (f l)) s).readCell x = s.readCell x
  | [], _, _ => rfl
  | l :: ls, s, h => by
    rw [List.foldl_cons, foldl_write_other b f x ls _ (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')),
      WaveState.readCell_writeCell_ne s (Ne.symm (h l (List.mem_cons_self ..)))]

theorem foldl_write_self {c : WaveConfig} (b : Nat) (f : Nat → BitVec 32) (hb : b < c.vgprBlock)
    (l : Nat) : ∀ (ls : List Nat) (s : WaveState c), ls.Nodup → l ∈ ls →
      (∀ l' ∈ ls, l' < c.vgprLanes) →
      (ls.foldl (fun s l => s.writeCell (.vgpr b l) (f l)) s).readCell (.vgpr b l) = f l
  | [], _, _, h, _ => absurd h (List.not_mem_nil)
  | l' :: ls, s, hnd, hl, hlt => by
    rw [List.foldl_cons]
    by_cases he : l = l'
    · subst he
      rw [foldl_write_other b f _ ls _ (fun l'' hl'' h => (List.nodup_cons.1 hnd).1 (by
        cases h; exact hl''))]
      exact WaveState.readCell_writeCell_self s (x := .vgpr b l)
        ⟨hb, hlt l (List.mem_cons_self ..)⟩ _
    · exact foldl_write_self b f hb l ls _ (List.nodup_cons.1 hnd).2
        ((List.mem_cons.1 hl).resolve_left he) (fun l'' h => hlt l'' (List.mem_cons_of_mem _ h))

theorem nodup_lanesOf (m : BitVec 64) (wf : Nat) : (lanesOf m wf).Nodup :=
  (List.nodup_range).filter _

theorem mem_lanesOf' {m : BitVec 64} {wf l : Nat} :
    l ∈ lanesOf m wf ↔ l < wf ∧ m.getLsbD l = true := by
  simp [lanesOf, Lanes.lanesOf, BitVec.testBit_toNat]

theorem slice_four (b : Array (BitVec 8)) (o : Nat) :
    slice b o 4 = #[b.getD (o + 0) 0, b.getD (o + 1) 0, b.getD (o + 2) 0, b.getD (o + 3) 0] := by
  simp [slice, Array.range, Array.ofFn, Array.ofFn.go]

/-! ## The pipeline on a one-dword request -/

/-- A one-dword request without element masks, swizzle, scratch, atomic, buffer format, LDS
destination, dual load or transpose, whose request and EXEC masks are `E` and whose `E` lanes
address consecutive dwords from `A`. -/
structure Shape (D : VectorReq) (E : BitVec 64) (A : Nat) : Prop where
  numElems : D.numElems = 1
  elemSize : D.elemSize = 4
  wfSize : D.wfSize = 64
  laneMask : D.laneMask = E
  execMask : D.execMask = E
  elems : D.elementLaneMasks = #[]
  swizzle : D.scratchSwizzle = false
  scratch : D.requiresScratchBacking = false
  atomic : D.atomicOp = .none
  buffer : D.bufferComponents = 0
  ldsDst : D.ldsDst = false
  ds2 : D.ds2Active = false
  transpose : D.transpose = 0
  addr : ∀ l, l < 64 → E.getLsbD l = true → Lanes.addr D.addrs l = A + 4 * l

theorem and_not_zero64 (x : BitVec 64) : x &&& ~~~(0 : BitVec 64) = x := by
  have h := BitVec.and_allOnes (x := x)
  rw [← BitVec.not_zero] at h
  exact h

theorem zero_and64 (x : BitVec 64) : (0 : BitVec 64) &&& x = 0 := BitVec.zero_and

theorem getLsbD_zero64 (l : Nat) : (0 : BitVec 64).getLsbD l = false := BitVec.getLsbD_zero

theorem zero_beq64 : ((0 : BitVec 64) == 0) = true := rfl

theorem zero_bne64 : ((0 : BitVec 64) != 0) = false := rfl

/-- The requests `texelAccess` builds for the lanes `E` of a plain request. -/
def reqsOf (D : VectorReq) (E : BitVec 64) : Progress :=
  if E != 0 then appendRequests D E false {} else {}

theorem lanesOf_zero (wf : Nat) : Lanes.lanesOf 0 wf = [] := by simp [Lanes.lanesOf]

theorem lanesOf_bv_zero (wf : Nat) : lanesOf (0 : BitVec 64) wf = [] := by
  simp [lanesOf, Lanes.lanesOf]

theorem affine_of_shape {D : VectorReq} {E : BitVec 64} {A : Nat} (h : Shape D E A) :
    Affine D.addrs E.toNat A :=
  fun l hl hb => h.addr l hl (by rwa [BitVec.testBit_toNat] at hb)

/-- The requests of a plain one-dword access: one per lane-ordered run. -/
theorem reqsOf_shape {D : VectorReq} {E : BitVec 64} {A : Nat} (h : Shape D E A)
    (hA : A + 256 ≤ 2 ^ 64) :
    (reqsOf D E).requests.toList = (Lanes.laneOrderedRuns D.addrs E.toNat 64 4).map runReq ∧
      (reqsOf D E).index = 0 ∧ (reqsOf D E).completed = 0 := by
  unfold reqsOf
  by_cases hE : E = 0
  · subst hE
    simp [laneOrderedRuns_eq, lanesOf_zero]
  · have hE' : (E != 0) = true := by simpa using hE
    rw [ite_eq_left hE']
    have hrun := (laneOrderedRuns_ok (affine_of_shape h)).1
    simp only [appendRequests, h.elems, h.numElems, h.elemSize, h.wfSize, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, Bool.not_true, Nat.one_mul]
    rw [coalescedRuns_affine hA (affine_of_shape h), foldl_add_req runReq ?hg ?hlo]
    case hg =>
      intro p r hr
      simp only [hr, ↓reduceIte]
      rfl
    case hlo => exact fun r hr => (hrun r hr).1
    simp

/-- The requests of a plain one-dword access are good and cover the bytes of the `E` lanes. -/
theorem reqsOf_ok {D : VectorReq} {E : BitVec 64} {A : Nat} {L : Layout} {k : AccessKind}
    (h : Shape D E A) (hA : A + 256 ≤ 2 ^ 64)
    (hd : ∀ l, l < 64 → E.getLsbD l = true → ∀ i, i < 4 → DataOk L k (A + 4 * l + i)) :
    (∀ r ∈ (reqsOf D E).requests.toList, ReqOk L k A 256 r) ∧
      ∀ j, covered ((reqsOf D E).requests.toList.drop (reqsOf D E).index) j =
        (decide (j < 256) && E.getLsbD (j / 4)) := by
  obtain ⟨h1, h2, -⟩ := reqsOf_shape h hA
  obtain ⟨hR, hc⟩ := laneOrderedRuns_ok (affine_of_shape h)
  have hd' : ∀ l, l < 64 → E.toNat.testBit l = true → ∀ i, i < 4 → DataOk L k (A + 4 * l + i) :=
    fun l hl hb => hd l hl (by rwa [BitVec.testBit_toNat] at hb)
  refine ⟨fun r hr => ?_, fun j => ?_⟩
  · rw [h1, List.mem_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact reqOk_of_runOk (hR q hq) hd'
  · rw [h2, List.drop_zero, h1, covered_runs _ hR hc, BitVec.testBit_toNat]

theorem getD_zeros (n j : Nat) : (zeros n).getD j 0 = 0 := by
  simp only [zeros, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- `texelAccess` on a plain load: the response is zeroed to its size, then the requests of the
lanes are built and transferred. -/
theorem texelAccess_load_eq {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys)
    (E : BitVec 64) (hsc : st.req.requiresScratchBacking = false)
    (hsw : st.req.scratchSwizzle = false) (hat : st.req.atomicOp = .none)
    (hl : st.req.isLoad = true) (hr : st.response = #[]) (hpr : st.progress = {})
    (hw : st.req.wfSize * st.req.numElems * st.req.elemSize = 256) :
    texelAccess s st m E =
      ((transferRequests ((reqsOf st.req E).requests.size + 1)
          { st with response := zeros 256, progress := reqsOf st.req E } m).1, none,
        (transferRequests ((reqsOf st.req E).requests.size + 1)
          { st with response := zeros 256, progress := reqsOf st.req E } m).2.1,
        (transferRequests ((reqsOf st.req E).requests.size + 1)
          { st with response := zeros 256, progress := reqsOf st.req E } m).2.2) := by
  unfold texelAccess
  simp only [hsc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsw, hat, bne_self_eq_false,
    hl, hr, Array.isEmpty_empty, Bool.true_and, hpr, hw, and_not_zero64, beq_self_eq_true]
  rfl

/-- `texelAccess` on a plain store: the requests of the lanes are built and transferred. -/
theorem texelAccess_store_eq {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys)
    (E : BitVec 64) (hsc : st.req.requiresScratchBacking = false)
    (hsw : st.req.scratchSwizzle = false) (hat : st.req.atomicOp = .none)
    (hl : st.req.isLoad = false) (hpr : st.progress = {}) :
    texelAccess s st m E =
      ((transferRequests ((reqsOf st.req E).requests.size + 1)
          { st with progress := reqsOf st.req E } m).1, none,
        (transferRequests ((reqsOf st.req E).requests.size + 1)
          { st with progress := reqsOf st.req E } m).2.1,
        (transferRequests ((reqsOf st.req E).requests.size + 1)
          { st with progress := reqsOf st.req E } m).2.2) := by
  unfold texelAccess
  simp only [hsc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsw, hat, bne_self_eq_false,
    hl, hpr, Array.isEmpty_empty, Bool.true_and, and_not_zero64, beq_self_eq_true]
  rfl

/-- `Issue.initiate` of a plain GLOBAL request without FLAT shared lanes is `texelAccess` on the
request's lanes. -/
theorem initiate_global {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys)
    (hpipe : st.pipe = .global) (hat : st.req.atomicOp = .none)
    (hsc : st.req.requiresScratchBacking = false) (hfl : st.flatLocal = 0) :
    Issue.initiate s (.vector st) m =
      ((texelAccess s st m st.req.laneMask).1, (texelAccess s st m st.req.laneMask).2.1,
        .vector (texelAccess s st m st.req.laneMask).2.2.1,
        (texelAccess s st m st.req.laneMask).2.2.2) := by
  have hp : (st.pipe == Pipeline.local) = false := by rw [hpipe]; rfl
  unfold Issue.initiate initiateGlobal rejectsAtomic rejectsPrivateAtomic
  simp only [hp, Bool.false_eq_true, ↓reduceIte, hat, bne_self_eq_false, Bool.false_and, hsc,
    hfl, zero_and64, zero_beq64, Bool.or_true, and_not_zero64]

/-- The VGPR completion of a plain load writes the response's dwords to the `E` lanes. -/
theorem completeVector_load {c : WaveConfig} (s : WaveState c) (st : VState)
    (lds : Array (BitVec 8)) (hb : st.req.bufferComponents = 0) (hl : st.req.isLoad = true)
    (hlds : st.req.ldsDst = false) (hds2 : st.req.ds2Active = false)
    (ht : st.req.transpose = 0) :
    completeVector s st lds = some (writeVgprResult s st.req st.response st.req.laneMask, lds) := by
  unfold completeVector
  simp only [hds2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ht, hl,
    Bool.not_true, hb, bne_self_eq_false, hlds]
  rfl

/-- The completion of a store writes nothing. -/
theorem completeVector_store {c : WaveConfig} (s : WaveState c) (st : VState)
    (lds : Array (BitVec 8)) (hl : st.req.isLoad = false) (hds2 : st.req.ds2Active = false)
    (ht : st.req.transpose = 0) :
    completeVector s st lds = some (s, lds) := by
  unfold completeVector
  simp only [hds2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ht, hl,
    Bool.not_false]
  rfl

/-- The routing of a GLOBAL (not FLAT) request: no lane is in the shared aperture, nothing moves
to the LDS, no routed issue info. -/
theorem routeVector_global {c : WaveConfig} (s : WaveState c) (vt : Option Variant)
    (d : VectorReq) (pc : BitVec 64) (hv : vt.map (·.addressing) = some .global) :
    routeVector s vt .global d pc = ({ req := d, pipe := .global, issuePc := pc }, false, 0, #[]) := by
  have hpa : (Vector.ofFn fun l : Fin 64 => d.perLaneAddr[l]) = d.perLaneAddr := by
    apply Vector.ext
    intro j hj
    simp
  unfold routeVector
  simp only [hv]
  simp (config := { decide := true }) only [↓reduceIte]
  simp
  exact foldl_const _ (fun _ _ => rfl) _ _

/-! ## Wait counters, the wave frame and the write-back -/

/-- Acquiring then releasing one VMCNT token restores a VMCNT below the maximum. -/
theorem wait_roundtrip (w : WaitCounters) (h : w.vmcnt.toNat < 63) :
    [WaitCounterType.vmcnt].foldl WaitCounters.decrement
      ([WaitCounterType.vmcnt].foldl WaitCounters.increment w) = w := by
  have hv : BitVec.ofNat 8 (min (w.vmcnt.toNat + 1) WaitCounters.vmcntMax) - 1 = w.vmcnt := by
    apply BitVec.eq_of_toNat_eq
    have := w.vmcnt.isLt
    have h1 : (1 : BitVec 8).toNat = 1 := rfl
    simp only [WaitCounters.vmcntMax, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    omega
  simp only [List.foldl_cons, List.foldl_nil, WaitCounters.increment, WaitCounters.decrement,
    WaitCounters.satInc, hv]

/-- A fold of VGPR-only updates is a VGPR-only update. -/
theorem foldl_vgprOnly {c : WaveConfig} {β : Type} (L : List β) (g : WaveState c → β → WaveState c)
    (hg : ∀ s b, ∃ v, g s b = { s with vgpr := v }) :
    ∀ s : WaveState c, ∃ v, L.foldl g s = { s with vgpr := v } := by
  induction L with
  | nil => intro s; exact ⟨s.vgpr, rfl⟩
  | cons b L ih =>
    intro s
    obtain ⟨v1, h1⟩ := hg s b
    obtain ⟨v2, h2⟩ := ih (g s b)
    rw [List.foldl_cons, h2, h1]
    exact ⟨v2, rfl⟩

theorem writeCell_vgprOnly {c : WaveConfig} (s : WaveState c) (r l : Nat) (x : BitVec 32) :
    ∃ v, s.writeCell (.vgpr r l) x = { s with vgpr := v } := ⟨_, rfl⟩

/-- A VGPR completion changes only the VGPRs. -/
theorem writeVgprResult_vgprOnly {c : WaveConfig} (s : WaveState c) (d : VectorReq)
    (resp : Array (BitVec 8)) (result : BitVec 64) :
    ∃ v, writeVgprResult s d resp result = { s with vgpr := v } := by
  unfold writeVgprResult
  dsimp only
  split
  · exact ⟨s.vgpr, rfl⟩
  · obtain ⟨v1, h1⟩ := foldl_vgprOnly _ _ (fun s l =>
      foldl_vgprOnly _ _ (fun s i => writeCell_vgprOnly s _ l _) s) s
    rw [h1]
    obtain ⟨v2, h2⟩ := foldl_vgprOnly _ _ (fun s l =>
      foldl_vgprOnly _ _ (fun s i => writeCell_vgprOnly s _ l _) s) { s with vgpr := v1 }
    rw [h2]
    exact ⟨v2, rfl⟩

/-- Lane `l` of the destination after a plain one-dword load completion: the lane's
little-endian response dword. -/
theorem writeVgprResult_lane (s : WaveState cfg) (D : VectorReq) (resp : Array (BitVec 8))
    (E : BitVec 64) {b l : Nat} (hD : D.dstRegBase = some b) (hne : D.numElems = 1)
    (hes : D.elemSize = 4) (hat : D.atomicOp = .none) (hbc : D.bufferComponents = 0)
    (hse : D.signExtend = false) (hh : D.d16Hi = false) (hlo : D.d16Lo = false)
    (hwf : D.wfSize = 64) (ho : ownsVgpr cfg b 1 = true) (hl : l < 64)
    (hE : E.getLsbD l = true) :
    (writeVgprResult s D resp E).readCell (.vgpr b l) =
      BitVec.ofNat 32 (leValue (slice resp (l * 4) 4)) := by
  have hb : b < WaveConfig.gfx950Full.vgprBlock := by
    simp only [ownsVgpr, RegAllocation.contains, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at ho
    omega
  have hcnt : destinationVgprCount D = 1 := by
    simp [destinationVgprCount, hbc, hat, hne, hes]
  unfold writeVgprResult
  simp only [hat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcnt, hD, Option.getD_some,
    ho, Bool.not_true, hwf, hne, hes, List.range_one, List.foldl_cons, List.foldl_nil,
    Nat.add_zero, Nat.zero_mul, Nat.one_mul, Nat.min_self, hse, Bool.false_and, hh, hlo,
    Bool.or_self, Bool.and_false]
  exact foldl_write_self b _ hb l (lanesOf E 64) _ (nodup_lanesOf E 64)
    (mem_lanesOf'.2 ⟨hl, hE⟩) (fun l' h' => (mem_lanesOf'.1 h').1)

/-! ## One attempt of a plain one-dword request -/

/-- What a completed plain one-dword load attempt leaves: the request, the response bytes of the
`E` lanes' dwords from `A` (0 elsewhere), and the memory system with its backing, layout, a
complete script and its LDS. -/
structure LoadDone (D : VectorReq) (E : BitVec 64) (A : Nat) (L : Layout) (m : MemSys)
    (st : VState) (m' : MemSys) : Prop where
  req : st.req = D
  resp : ∀ j, st.response.getD j 0 =
    if j < 256 ∧ E.getLsbD (j / 4) = true then m.vm.mem.get (A + j) else 0
  mem : m'.vm.mem = m.vm.mem
  layout : m'.vm.layout = L
  script : Scripted m'.vm
  lds : m'.lds = m.lds

/-- What a completed plain one-dword store attempt leaves: the request, the backing with the
payload's bytes on the `E` lanes' dwords from `A`, the layout, a complete script and the LDS. -/
structure StoreDone (D : VectorReq) (E : BitVec 64) (A : Nat) (L : Layout) (m : MemSys)
    (st : VState) (m' : MemSys) : Prop where
  req : st.req = D
  mem : ∀ x, m'.vm.mem.get x =
    if A ≤ x ∧ x - A < 256 ∧ E.getLsbD ((x - A) / 4) = true then D.storeData.getD (x - A) 0
    else m.vm.mem.get x
  layout : m'.vm.layout = L
  script : Scripted m'.vm
  lds : m'.lds = m.lds

theorem transfer_load {st : VState} {m : MemSys} {D : VectorReq} {E : BitVec 64} {A : Nat}
    {L : Layout} (h : Shape D E A) (hD : st.req = D) (hpr : st.progress = reqsOf D E)
    (hr : st.response = zeros 256) (hl : D.isLoad = true) (hA : A + 256 ≤ 2 ^ 64)
    (hp : 0 < L.pageBytes) (hL : m.vm.layout = L) (hs : Scripted m.vm)
    (hd : ∀ l, l < 64 → E.getLsbD l = true → ∀ i, i < 4 → DataOk L .read (A + 4 * l + i))
    (F : Nat) (hF : (reqsOf D E).requests.size < F) :
    (transferRequests F st m).1 = .complete ∧
      LoadDone D E A L m (transferRequests F st m).2.1 (transferRequests F st m).2.2 := by
  obtain ⟨hR, hcov⟩ := reqsOf_ok (k := .read) h hA hd
  obtain ⟨-, hi, hc⟩ := reqsOf_shape h hA
  obtain ⟨t1, t2, -, t4, t5, t6, t7, t8⟩ := transferRequests_load A 256 L hp hA F st m
    (by rw [hpr]; exact hR) (by rw [hpr]; exact hc) (by rw [hD]; exact hl)
    (by rw [hr]; simp [zeros]) (by rw [hpr, hi]; omega) hL hs
  refine ⟨t1, ⟨t2.trans hD, fun j => ?_, t5, t6, t7, t8⟩⟩
  rw [t4, hpr, hcov j, hr, getD_zeros]
  by_cases hj : j < 256 <;> by_cases he : E.getLsbD (j / 4) = true <;> simp [hj, he]

theorem transfer_store {st : VState} {m : MemSys} {D : VectorReq} {E : BitVec 64} {A : Nat}
    {L : Layout} (h : Shape D E A) (hD : st.req = D) (hpr : st.progress = reqsOf D E)
    (hl : D.isLoad = false) (hN : D.storeData.size = 256) (hA : A + 256 ≤ 2 ^ 64)
    (hp : 0 < L.pageBytes) (hL : m.vm.layout = L) (hs : Scripted m.vm)
    (hd : ∀ l, l < 64 → E.getLsbD l = true → ∀ i, i < 4 → DataOk L .write (A + 4 * l + i))
    (F : Nat) (hF : (reqsOf D E).requests.size < F) :
    (transferRequests F st m).1 = .complete ∧
      StoreDone D E A L m (transferRequests F st m).2.1 (transferRequests F st m).2.2 := by
  obtain ⟨hR, hcov⟩ := reqsOf_ok (k := .write) h hA hd
  obtain ⟨-, hi, hc⟩ := reqsOf_shape h hA
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := transferRequests_store A 256 L hp hA F st m
    (by rw [hpr]; exact hR) (by rw [hpr]; exact hc) (by rw [hD]; exact hl) (by rw [hD]; exact hN)
    (by rw [hpr, hi]; omega) hL hs
  refine ⟨t1, ⟨t2.trans hD, fun x => ?_, t4, t5, t6⟩⟩
  rw [t3, hpr, hcov, hD]
  by_cases h1 : A ≤ x <;> by_cases h2 : x - A < 256 <;>
    by_cases h3 : E.getLsbD ((x - A) / 4) = true <;> simp [h1, h2, h3]

/-- The first attempt of a plain GLOBAL load completes. -/
theorem initiate_load {c : WaveConfig} (s : WaveState c) (D : VectorReq) (pc : BitVec 64)
    (m : MemSys) {E : BitVec 64} {A : Nat} {L : Layout} (h : Shape D E A)
    (hl : D.isLoad = true) (hA : A + 256 ≤ 2 ^ 64) (hp : 0 < L.pageBytes)
    (hL : m.vm.layout = L) (hs : Scripted m.vm)
    (hd : ∀ l, l < 64 → E.getLsbD l = true → ∀ i, i < 4 → DataOk L .read (A + 4 * l + i)) :
    ∃ st' m', Issue.initiate s (.vector { req := D, pipe := .global, issuePc := pc }) m =
        (.complete, none, .vector st', m') ∧ LoadDone D E A L m st' m' := by
  have e1 := initiate_global s ({ req := D, pipe := .global, issuePc := pc } : VState) m rfl
    h.atomic h.scratch rfl
  have e2 := texelAccess_load_eq s ({ req := D, pipe := .global, issuePc := pc } : VState) m E
    h.scratch h.swizzle h.atomic hl rfl rfl
    (by show D.wfSize * D.numElems * D.elemSize = 256; rw [h.wfSize, h.numElems, h.elemSize])
  have e3 : ({ req := D, pipe := .global, issuePc := pc } : VState).req.laneMask = E := h.laneMask
  rw [e3, e2] at e1
  obtain ⟨t1, t2⟩ := transfer_load (m := m)
    (st := { req := D, pipe := .global, issuePc := pc, response := zeros 256,
             progress := reqsOf D E }) h rfl rfl rfl hl hA hp hL hs hd _ (Nat.lt_succ_self _)
  exact ⟨_, _, e1.trans (Prod.ext t1 (Prod.ext rfl (Prod.ext rfl rfl))), t2⟩

/-- The first attempt of a plain GLOBAL store completes. -/
theorem initiate_store {c : WaveConfig} (s : WaveState c) (D : VectorReq) (pc : BitVec 64)
    (m : MemSys) {E : BitVec 64} {A : Nat} {L : Layout} (h : Shape D E A)
    (hl : D.isLoad = false) (hN : D.storeData.size = 256) (hA : A + 256 ≤ 2 ^ 64)
    (hp : 0 < L.pageBytes) (hL : m.vm.layout = L) (hs : Scripted m.vm)
    (hd : ∀ l, l < 64 → E.getLsbD l = true → ∀ i, i < 4 → DataOk L .write (A + 4 * l + i)) :
    ∃ st' m', Issue.initiate s (.vector { req := D, pipe := .global, issuePc := pc }) m =
        (.complete, none, .vector st', m') ∧ StoreDone D E A L m st' m' := by
  have e1 := initiate_global s ({ req := D, pipe := .global, issuePc := pc } : VState) m rfl
    h.atomic h.scratch rfl
  have e2 := texelAccess_store_eq s ({ req := D, pipe := .global, issuePc := pc } : VState) m E
    h.scratch h.swizzle h.atomic hl rfl
  have e3 : ({ req := D, pipe := .global, issuePc := pc } : VState).req.laneMask = E := h.laneMask
  rw [e3, e2] at e1
  obtain ⟨t1, t2⟩ := transfer_store (m := m)
    (st := { req := D, pipe := .global, issuePc := pc, progress := reqsOf D E }) h rfl rfl hl hN
    hA hp hL hs hd _ (Nat.lt_succ_self _)
  exact ⟨_, _, e1.trans (Prod.ext t1 (Prod.ext rfl (Prod.ext rfl rfl))), t2⟩

theorem complete_load {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys)
    {D : VectorReq} {E : BitVec 64} {A : Nat} (h : Shape D E A) (hl : D.isLoad = true)
    (hD : st.req = D) :
    Issue.complete s (.vector st) m = some (writeVgprResult s D st.response E, m) := by
  show Option.map _ (completeVector s st m.lds) = _
  rw [completeVector_load s st m.lds (by rw [hD]; exact h.buffer) (by rw [hD]; exact hl)
    (by rw [hD]; exact h.ldsDst) (by rw [hD]; exact h.ds2) (by rw [hD]; exact h.transpose),
    hD, h.laneMask]
  rfl

theorem complete_store {c : WaveConfig} (s : WaveState c) (st : VState) (m : MemSys)
    {D : VectorReq} {E : BitVec 64} {A : Nat} (h : Shape D E A) (hl : D.isLoad = false)
    (hD : st.req = D) :
    Issue.complete s (.vector st) m = some (s, m) := by
  show Option.map _ (completeVector s st m.lds) = _
  rw [completeVector_store s st m.lds (by rw [hD]; exact hl) (by rw [hD]; exact h.ds2)
    (by rw [hD]; exact h.transpose)]
  rfl

/-! ## Issue of a GLOBAL dword -/

/-- The GLOBAL row (`seg` 2) of `flat_load_dword`'s metadata: VMCNT, one token. -/
theorem metaOf_load {i : Decode.DecodedInst} (hc : i.cls = 1448)
    (hs : Cdna4.fieldOf i "seg" = 2) :
    Issue.metaOf i = some ⟨616, .global, [⟨.vmcnt, .vmem, 1⟩], true⟩ := by
  unfold Issue.metaOf
  rw [hc, hs]
  rfl

/-- The GLOBAL row (`seg` 2) of `flat_store_dword`'s metadata: VMCNT, one token. -/
theorem metaOf_store {i : Decode.DecodedInst} (hc : i.cls = 1456)
    (hs : Cdna4.fieldOf i "seg" = 2) :
    Issue.metaOf i = some ⟨668, .global, [⟨.vmcnt, .vmem, 1⟩], true⟩ := by
  unfold Issue.metaOf
  rw [hc, hs]
  rfl

theorem memFlat_mem : ((Families.MemFlat.table, Families.MemFlat.classes) :
    (Nat → Option Cdna4.Form) × List Nat) ∈ Table.memFamilies := by
  unfold Table.memFamilies
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem forms_load {i : Decode.DecodedInst} (hc : i.cls = 1448) :
    ∃ f, Table.forms i.cls = some f ∧
      Step.lockedBody cfg f i =
        Step.lockedX cfg false false (dstOperandsMeta i) (flatLoad cfg 1 (flatFields i)) := by
  rw [hc, Table.forms_of_memFamily memFlat_mem (by decide)]
  refine ⟨_, rfl, ?_⟩
  simp only [Step.lockedBody, Cdna4.Form.callback, flatLoadDword]

theorem forms_store {i : Decode.DecodedInst} (hc : i.cls = 1456) :
    ∃ f, Table.forms i.cls = some f ∧
      Step.lockedBody cfg f i =
        Step.lockedX cfg false false (dstOperandsMeta i) (flatStore cfg 1 (flatFields i)) := by
  rw [hc, Table.forms_of_memFamily memFlat_mem (by decide)]
  exact ⟨_, rfl, rfl⟩

/-- `execute_instruction_locked` around a memory body: the error cleared, nothing discarded, no
SCC to preserve. -/
theorem lockedX_run (dsts : List Opnd) (body : Body) (g : Loc → BitVec 64) {r : Result}
    (h : (ExceptT.run body).run g = .ok r) :
    (ExceptT.run (Step.lockedX cfg false false dsts body)).run g =
      .ok { r with writes := .clearError :: r.writes ++ [] } := by
  have hp : (preserveSccP false dsts).run g = false := by
    unfold preserveSccP; split <;> simp
  have hdv : (discardsValuResultP cfg false dsts).run g = false := by
    simp [discardsValuResultP]
  simp only [Step.lockedX, run_bindX, run_liftRd, run_pureX, h, hp, hdv,
    Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem qualify_load {D : VectorReq} {E : BitVec 64} {A : Nat} (h : Shape D E A)
    (hl : D.isLoad = true) {v : Nat} (hD : D.dstRegBase = some v)
    (hown : ownsMemoryResultVgprs cfg v 1 = true) :
    qualifyMemRequest cfg (.vector .global D) = .global D := by
  have hcnt : destinationVgprCount D = 1 := by
    simp [destinationVgprCount, h.buffer, h.atomic, h.numElems, h.elemSize]
  show MemRequest.global (qualifyCdna4MemoryDestination cfg D) = .global D
  unfold qualifyCdna4MemoryDestination
  simp [family_cfg, hl, h.ldsDst, h.ds2, hcnt, hD, hown]

theorem qualify_store {D : VectorReq} (hl : D.isLoad = false) :
    qualifyMemRequest cfg (.vector .global D) = .global D := by
  show MemRequest.global (qualifyCdna4MemoryDestination cfg D) = .global D
  unfold qualifyCdna4MemoryDestination
  simp [hl]

theorem causes_off (x : BitVec 32) : ((((0 : BitVec 32) ||| 0) &&& x) != 0) = false := by
  have h1 : ((0 : BitVec 32) ||| 0) = 0 := rfl
  have h2 : (0 : BitVec 32) &&& x = 0 := BitVec.zero_and
  rw [h1, h2]
  rfl

/-- The wave a memory body runs on: the execution error and the pending ALU causes cleared. -/
abbrev bodyIn {c : WaveConfig} (s : WaveState c) : WaveState c :=
  { s.clearExecError with trap := { s.clearExecError.trap with pendingAluCauses := 0 } }

/-- `memIssue` on a decoded memory instruction whose body hands a request over: VSKIP clear, the
body under the cleared error and causes, then `issueRequest1` from the body's post-state. -/
theorem memIssue_eq {c : WaveConfig} {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} (s : WaveState c) (m : MemSys)
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (hvs : s.mode.getLsbD Step.vskipBit = false) {r : Result}
    (hr : (ExceptT.run (Step.lockedBody c f i)).run (readLoc (bodyIn s)) = .ok r)
    (hw : r.writes = [.clearError]) (hca : r.causes = 0) (hal : r.allow = [])
    {req : MemRequest} (hq : r.mem.map (qualifyMemRequest c) = some req) :
    memIssue c table w s m = (issueRequest1 i s.pc (BitVec.ofNat 64 (4 * n))
      (Step.raiseAluCauses (bodyIn s) 0) req m).map (MemStep.withAllow []) := by
  have hrun := runBody_ok_iff.2 ⟨hr, rfl⟩
  rw [hw] at hrun
  have hm : s.clearExecError.mode.getLsbD Step.vskipBit = false := hvs
  have hx : (Step.raiseAluCauses (applyWrites (bodyIn s) [.clearError]) 0).execError.isSome =
      false := rfl
  have hp : ((Step.raiseAluCauses (applyWrites (bodyIn s) [.clearError]) 0).trap.pendingAluCauses
      &&& (Step.raiseAluCauses (applyWrites (bodyIn s) [.clearError]) 0).aluExceptionTrapEnables
      != 0) = false := causes_off _
  unfold memIssue
  simp only [hd, hf, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hrun, hca, hx, hp, hq,
    hal]
  rfl

/-- The issue of a plain GLOBAL load: the counter acquired, the access completed in the step,
the result written, the counter released and the PC advanced. -/
theorem issueRequest1_load (i : Decode.DecodedInst) (pc size : BitVec 64) (s : WaveState cfg)
    (D : VectorReq) (m : MemSys) {E : BitVec 64} {A : Nat} {L : Layout}
    (hvt : Issue.metaOf i = some ⟨616, .global, [⟨.vmcnt, .vmem, 1⟩], true⟩)
    (h : Shape D E A) (hl : D.isLoad = true) (hA : A + 256 ≤ 2 ^ 64) (hp : 0 < L.pageBytes)
    (hL : m.vm.layout = L) (hs : Scripted m.vm)
    (hd : ∀ l, l < 64 → E.getLsbD l = true → ∀ i, i < 4 → DataOk L .read (A + 4 * l + i)) :
    ∃ d st' m', issueRequest1 i pc size s (.global D) m = .ok (.done d) ∧
      d.fx.cancelled = false ∧
      d.post = { Issue.release (writeVgprResult (Issue.acquire s [.vmcnt]) D st'.response E)
        [.vmcnt] with pc := pc + size } ∧
      d.mem = Issue.stamp d.post m' ∧ LoadDone D E A L m st' m' := by
  have hv : (Issue.metaOf i).map (·.addressing) = some .global := by rw [hvt]; rfl
  have hroute := routeVector_global s (Issue.metaOf i) D pc hv
  have htok : Issue.tokensOf (Issue.metaOf i)
      (.vector ({ req := D, pipe := .global, issuePc := pc } : VState)) = [.vmcnt] := by
    rw [hvt]; rfl
  obtain ⟨st', m', hini, hdone⟩ := initiate_load (Issue.acquire s [.vmcnt]) D pc
    (Issue.stamp (Issue.acquire s [.vmcnt]) m) h hl hA hp hL hs hd
  have hcomp := complete_load (Issue.acquire s [.vmcnt]) st' m' h hl hdone.req
  unfold issueRequest1
  simp (config := { decide := true }) only [MemRequest.tag, hroute, htok, hini, hcomp,
    ↓reduceIte]
  exact ⟨_, st', m', rfl, rfl, rfl, rfl,
    ⟨hdone.req, hdone.resp, hdone.mem, hdone.layout, hdone.script, hdone.lds⟩⟩

/-- The issue of a plain GLOBAL store: the counter acquired, the access completed in the step,
nothing written back, the counter released and the PC advanced. -/
theorem issueRequest1_store (i : Decode.DecodedInst) (pc size : BitVec 64) (s : WaveState cfg)
    (D : VectorReq) (m : MemSys) {E : BitVec 64} {A : Nat} {L : Layout}
    (hvt : Issue.metaOf i = some ⟨668, .global, [⟨.vmcnt, .vmem, 1⟩], true⟩)
    (h : Shape D E A) (hl : D.isLoad = false) (hN : D.storeData.size = 256)
    (hA : A + 256 ≤ 2 ^ 64) (hp : 0 < L.pageBytes) (hL : m.vm.layout = L) (hs : Scripted m.vm)
    (hd : ∀ l, l < 64 → E.getLsbD l = true → ∀ i, i < 4 → DataOk L .write (A + 4 * l + i)) :
    ∃ d st' m', issueRequest1 i pc size s (.global D) m = .ok (.done d) ∧
      d.fx.cancelled = false ∧
      d.post = { Issue.release (Issue.acquire s [.vmcnt]) [.vmcnt] with pc := pc + size } ∧
      d.mem = Issue.stamp d.post m' ∧ StoreDone D E A L m st' m' := by
  have hv : (Issue.metaOf i).map (·.addressing) = some .global := by rw [hvt]; rfl
  have hroute := routeVector_global s (Issue.metaOf i) D pc hv
  have htok : Issue.tokensOf (Issue.metaOf i)
      (.vector ({ req := D, pipe := .global, issuePc := pc } : VState)) = [.vmcnt] := by
    rw [hvt]; rfl
  obtain ⟨st', m', hini, hdone⟩ := initiate_store (Issue.acquire s [.vmcnt]) D pc
    (Issue.stamp (Issue.acquire s [.vmcnt]) m) h hl hN hA hp hL hs hd
  have hcomp := complete_store (Issue.acquire s [.vmcnt]) st' m' h hl hdone.req
  unfold issueRequest1
  simp (config := { decide := true }) only [MemRequest.tag, hroute, htok, hini, hcomp,
    ↓reduceIte]
  exact ⟨_, st', m', rfl, rfl, rfl, rfl,
    ⟨hdone.req, hdone.mem, hdone.layout, hdone.script, hdone.lds⟩⟩

/-- The request a GLOBAL dword body builds from its inputs is plain, on the EXEC lanes, with
the affine lanes' dwords from `A`. -/
theorem shape_global {F : FlatFields} {inp : FlatInputs} {d0 : VectorReq} {S : BitVec 64}
    {o A : Nat} (hseg : F.seg = 2) (hsa : F.saddr ≠ 0x7F) (hs : inp.saddr = some S)
    (hl : inp.lanes = 64) (h1 : d0.numElems = 1) (h2 : d0.elemSize = 4)
    (h3 : d0.elementLaneMasks = #[]) (h4 : d0.scratchSwizzle = false)
    (h5 : d0.requiresScratchBacking = false) (h6 : d0.atomicOp = .none)
    (h7 : d0.bufferComponents = 0) (h8 : d0.ldsDst = false) (h9 : d0.ds2Active = false)
    (h10 : d0.transpose = 0)
    (hv : ∀ l, l < 64 → inp.exec.getLsbD l = true → (inp.v0 l).toNat = o + 4 * l)
    (hA : (S + BitVec.ofNat 64 o + flatOffset F).toNat = A) (hfit : A + 256 ≤ 2 ^ 64) :
    Shape (flatAddresses F inp d0) inp.exec A := by
  rw [flatAddresses_seg2 F inp d0 S hseg hs]
  refine ⟨h1, h2, hl, rfl, rfl, h3, h4, h5, h6, h7, h8, h9, h10, fun l hl' hE => ?_⟩
  rw [addrs_getD _ hl', Vector.getElem_ofFn]
  have hc : (decide (l < inp.lanes) && inp.exec.getLsbD l) = true := by simp [hl, hl', hE]
  simp only [hc, ↓reduceIte]
  rw [flatLaneAddress_seg2 F inp S l hseg hsa]
  exact lane_addr S (flatOffset F) (inp.v0 l) o l A (hv l hl' hE) hA hfit hl'

theorem shape_storeData {D : VectorReq} {E : BitVec 64} {A : Nat} (h : Shape D E A)
    (x : Array (BitVec 8)) : Shape { D with storeData := x } E A :=
  ⟨h.numElems, h.elemSize, h.wfSize, h.laneMask, h.execMask, h.elems, h.swizzle, h.scratch,
    h.atomic, h.buffer, h.ldsDst, h.ds2, h.transpose, h.addr⟩

/-- A memory issue that finishes in the step: a machine `next` with the issue's wave and memory,
no retained request and the clock cursor kept. -/
theorem machine_step_mem_done {inp : Inputs} {st : State cfg} {b : BitVec 64}
    {w : Array (BitVec 32)} {ic : ICache} {vm : Vm} {i : Decode.DecodedInst} {n : Nat}
    {d : Issue.Done cfg}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = true)
    (hi : memIssue cfg Table.forms w st.slot.wave { st.cu.mem with vm } = .ok (.done d))
    (hc : d.fx.cancelled = false) (hr : Step.runnable d.post = true) :
    ∃ u, (RjIsa.Logic.MachineWave.machine cfg Table.forms inp).step b () st = .next u ∧
      u.slot.wave = d.post ∧ u.cu.mem = d.mem ∧ u.slot.retained = none ∧
      u.cu.cursor = st.cu.cursor := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := step_mem_done hh hrel hret hrun hp hsl hf hd hm hi hc
  refine ⟨(RjIsa.Machine.step Table.forms inp st).1, ?_, h1, h4, h3, ?_⟩
  · rw [RjIsa.Logic.MachineWave.machine_step, RjIsa.Logic.MachineWave.toLogic_of_snd h2]
    exact RjIsa.Logic.MachineWave.toLogic_live h5 (by rw [h1]; exact hr)
  · rw [step_issue hh hrel hret hrun hp hsl]
    simp only [issue, hf, hd, hm, ↓reduceIte, hi]

/-! ## The GLOBAL dword bodies, packaged -/

/-- The load body on a wave with SADDR, affine `vaddr` lanes and an owned destination: a plain
one-dword request on EXEC with the lanes' dwords from `A`, into `vdst`. -/
theorem body_load (s : WaveState cfg) (F : FlatFields) {o A : Nat} (hseg : F.seg = 2)
    (hacc : F.acc = 0) (hsa : F.saddr ≠ 0x7F)
    (hres : RjIsa.Glue.Mem.resolveScalarStorageRange cfg F.saddr 2 = some ⟨.sgpr, F.saddr, 2⟩)
    (hos : ownsSgpr cfg F.saddr 2 = true) (hova : ownsVgpr cfg F.addr 1 = true)
    (hown : ownsMemoryResultVgprs cfg F.vdst 1 = true)
    (haff : ∀ l, l < 64 → s.exec.getLsbD l = true →
      (s.readCell (.vgpr F.addr l)).toNat = o + 4 * l)
    (hA : (pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr)) +
      BitVec.ofNat 64 o + flatOffset F).toNat = A)
    (hfit : A + 256 ≤ 2 ^ 64) :
    ∃ D, (ExceptT.run (flatLoad cfg 1 F)).run (readLoc s) = .ok (vectorResult .global D) ∧
      Shape D s.exec A ∧ D.isLoad = true ∧ D.dstRegBase = some F.vdst ∧
      D.signExtend = false ∧ D.d16Hi = false ∧ D.d16Lo = false := by
  obtain ⟨he, hln, hS, hv0⟩ := flatInputs_global s F hseg hsa hres hos
  have hsh := shape_global (o := o) (A := A) (d0 := flatCache F (loadReq0 F.vdst)) hseg hsa hS
    hln rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun l hl hE => by
      rw [he] at hE
      rw [hv0, regionLanesP_run s F.addr s.exec hova hl hE]
      exact haff l hl hE) hA hfit
  rw [he] at hsh
  have hD0 := flatAddresses_seg2 F ((flatInputsP cfg F).run (readLoc s))
    (flatCache F (loadReq0 F.vdst)) _ hseg hS
  refine ⟨_, flatLoad_run s F hacc hown, hsh, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hD0] <;> rfl

/-- The store body on a wave with SADDR, affine `vaddr` lanes and an owned data register: a plain
one-dword request on EXEC with the lanes' dwords from `A`, whose payload is the data VGPR's
EXEC lanes, little-endian. -/
theorem body_store (s : WaveState cfg) (F : FlatFields) {o A : Nat} (hseg : F.seg = 2)
    (hacc : F.acc = 0) (hsa : F.saddr ≠ 0x7F)
    (hres : RjIsa.Glue.Mem.resolveScalarStorageRange cfg F.saddr 2 = some ⟨.sgpr, F.saddr, 2⟩)
    (hos : ownsSgpr cfg F.saddr 2 = true) (hova : ownsVgpr cfg F.addr 1 = true)
    (hodt : ownsVgpr cfg F.data 1 = true)
    (haff : ∀ l, l < 64 → s.exec.getLsbD l = true →
      (s.readCell (.vgpr F.addr l)).toNat = o + 4 * l)
    (hA : (pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr)) +
      BitVec.ofNat 64 o + flatOffset F).toNat = A)
    (hfit : A + 256 ≤ 2 ^ 64) :
    ∃ D, (ExceptT.run (flatStore cfg 1 F)).run (readLoc s) = .ok (vectorResult .global D) ∧
      Shape D s.exec A ∧ D.isLoad = false ∧ D.storeData.size = 256 ∧
      ∀ j, D.storeData.getD j 0 =
        if j < 256 ∧ s.exec.getLsbD (j / 4) = true then
          BitVec.ofNat 8 ((s.readCell (.vgpr F.data (j / 4))).toNat >>> (8 * (j % 4)))
        else 0 := by
  obtain ⟨he, hln, hS, hv0⟩ := flatInputs_global s F hseg hsa hres hos
  have hsh := shape_global (o := o) (A := A) (d0 := flatCache F storeReq0) hseg hsa hS
    hln rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun l hl hE => by
      rw [he] at hE
      rw [hv0, regionLanesP_run s F.addr s.exec hova hl hE]
      exact haff l hl hE) hA hfit
  rw [he] at hsh
  have hD0 := flatAddresses_seg2 F ((flatInputsP cfg F).run (readLoc s))
    (flatCache F storeReq0) _ hseg hS
  have hsz : ((storeDataP cfg F.data 1 s.exec).run (readLoc s)).size = 256 := by
    rw [storeDataP_one, size_laneMajorBytes]
  refine ⟨_, flatStore_run s F hacc, shape_storeData hsh _, ?_, hsz,
    fun j => storeData_getD s F.data s.exec hodt j⟩
  rw [hD0]
  rfl

/-! ## Frames -/

theorem readCell_post {c : WaveConfig} (R : WaveState c) (toks : List WaitCounterType)
    (P : BitVec 64) (x : Cell) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    ({ Issue.release R toks with pc := P } : WaveState c).readCell x = R.readCell x := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem readCell_issueIn {c : WaveConfig} (s : WaveState c) (x : Cell) :
    (Issue.acquire (Step.raiseAluCauses (bodyIn s) 0) [.vmcnt]).readCell x = s.readCell x := by
  cases x <;> rfl

theorem wordAt_congr {m m' : Backing} {a : Nat}
    (h : ∀ i, i < 4 → m'.get (a + i) = m.get (a + i)) :
    RjIsa.Logic.MachineLift.wordAt m' a = RjIsa.Logic.MachineLift.wordAt m a := by
  unfold RjIsa.Logic.MachineLift.wordAt
  rw [RjIsa.Logic.MachineLift.getN_four, RjIsa.Logic.MachineLift.getN_four, h 0 (by decide),
    h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem issuable_parts {s : WaveState cfg} (h : Step.issuable s = true) :
    s.run = .running ∧ s.debugPaused = false ∧ s.isHalted = false := by
  refine ⟨?_, ?_, RjIsa.Logic.WavePilot.isHalted_of_issuable h⟩
  · simp only [Step.issuable, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  · simp only [Step.issuable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    exact h.2

theorem runnable_of_issuable {s : WaveState cfg} (h : Step.issuable s = true) :
    Step.runnable s = true := by
  obtain ⟨-, h2, h3⟩ := issuable_parts h
  simp [Step.runnable, h2, h3]

/-- The fetch at a word of loaded code keeps the backing, the layout and the script. -/
theorem fetch_facts {st : State cfg} {b : BitVec 64} {code : Array (BitVec 32)} {k : Nat}
    {w : Array (BitVec 32)} {ic : ICache} {vm : Vm}
    (hl : RjIsa.Logic.MachineLift.Loaded b code st) (hk : k < code.size)
    (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm)) :
    vm.layout = st.cu.mem.vm.layout ∧ vm.mem = st.cu.mem.vm.mem ∧
      vm.script = st.cu.mem.vm.script := by
  obtain ⟨ic', vm', hf', hlay, hmem⟩ := RjIsa.Logic.MachineLift.fetch_loaded hl hk
  rw [← hpc, hf] at hf'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hf'
  obtain ⟨-, -, rfl⟩ := hf'
  exact ⟨hlay, hmem, (sl_fetch hf).1⟩

theorem fieldOf_seg (i : Decode.DecodedInst) : Cdna4.fieldOf i "seg" = (flatFields i).seg := by
  simp only [Cdna4.fieldOf, flatFields, fld]

/-- The wave fields a GLOBAL dword step keeps: all the issue and READY control. -/
structure Keeps {c : WaveConfig} (t s : WaveState c) : Prop where
  exec : t.exec = s.exec
  mode : t.mode = s.mode
  gprIdxEn : t.gprIdxEn = s.gprIdxEn
  wmask : t.vgprWriteMask = s.vgprWriteMask
  run : t.run = s.run
  status : t.status = s.status
  inTrap : t.trap.inTrapHandler = s.trap.inTrapHandler
  dHalt : t.trap.debugHalted = s.trap.debugHalted
  dSusp : t.trap.debugSuspended = s.trap.debugSuspended
  rSusp : t.trap.runtimeSuspended = s.trap.runtimeSuspended
  sleep : t.sleep = s.sleep

theorem debugPaused_keeps {c : WaveConfig} {t s : WaveState c} (h : Keeps t s) :
    t.debugPaused = s.debugPaused := by
  unfold WaveState.debugPaused WaveState.debugStopped
  rw [h.status, h.inTrap, h.dHalt, h.dSusp, h.rSusp]

theorem issuable_keeps {c : WaveConfig} {t s : WaveState c} (h : Keeps t s) :
    Step.issuable t = Step.issuable s := by
  simp only [Step.issuable, debugPaused_keeps h, h.run]

theorem runnable_keeps {c : WaveConfig} {t s : WaveState c} (h : Keeps t s) :
    Step.runnable t = Step.runnable s := by
  simp only [Step.runnable, WaveState.isHalted, debugPaused_keeps h, h.run]

/-- The post-state of the load: the VGPRs replaced, the counters round-tripped, the PC moved. -/
theorem post_load {t : WaveState cfg} (s : WaveState cfg)
    (vv : Vector (RjArith.Vgpr WaveConfig.gfx950Full.vgprLanes) WaveConfig.gfx950Full.vgprBlock)
    (P : BitVec 64)
    (h : t = { Issue.release
      { Issue.acquire (Step.raiseAluCauses (bodyIn s) 0) [.vmcnt] with vgpr := vv } [.vmcnt] with
      pc := P }) :
    Keeps t s ∧ t.pc = P ∧
      t.wait = [.vmcnt].foldl WaitCounters.decrement ([.vmcnt].foldl WaitCounters.increment s.wait) := by
  subst h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The post-state of the store: the counters round-tripped, the PC moved. -/
theorem post_store {t : WaveState cfg} (s : WaveState cfg) (P : BitVec 64)
    (h : t = { Issue.release (Issue.acquire (Step.raiseAluCauses (bodyIn s) 0) [.vmcnt])
      [.vmcnt] with pc := P }) :
    Keeps t s ∧ t.pc = P ∧
      t.wait = [.vmcnt].foldl WaitCounters.decrement ([.vmcnt].foldl WaitCounters.increment s.wait) := by
  subst h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem pc_add8 (p : BitVec 64) : p + BitVec.ofNat 64 (4 * 2) = p + 8 := rfl

theorem cell_vgpr_ne_lo (r l : Nat) : Cell.vgpr r l ≠ .pcLo := fun h => Cell.noConfusion h

theorem cell_vgpr_ne_hi (r l : Nat) : Cell.vgpr r l ≠ .pcHi := fun h => Cell.noConfusion h

/-! ## One machine step of a GLOBAL dword -/

open RjIsa.Logic.MachineLift (Idle Loaded wordAt lineOf)

/-- **`global_load_dword` with SADDR (class 1448, `seg` 2), one machine step** (module docstring).
On the EXEC lanes, `vdst` lane `l` gets the little-endian dword at `A + 4 l`; nothing else but the
PC changes, the counters are back, the memory system keeps its backing, layout and LDS. -/
theorem machine_step_global_load_dword {inp : Inputs} {st : State cfg} {b : BitVec 64}
    {code : Array (BitVec 32)} {k : Nat} {w : Array (BitVec 32)} {ic : ICache} {vm : Vm}
    {i : Decode.DecodedInst} {d va sa o A : Nat}
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hk : k < code.size) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hvs : st.slot.wave.mode.getLsbD Step.vskipBit = false)
    (hgi : st.slot.wave.gprIdxEn = false) (hiss : Step.issuable st.slot.wave = true)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, 2)) (hc : i.cls = 1448)
    (hseg : (flatFields i).seg = 2) (hacc : (flatFields i).acc = 0)
    (hdst : (flatFields i).vdst = d) (hva : (flatFields i).addr = va)
    (hsa : (flatFields i).saddr = sa) (hsa7 : sa ≠ 0x7F)
    (hod : ownsMemoryResultVgprs cfg d 1 = true) (hova : ownsVgpr cfg va 1 = true)
    (hres : RjIsa.Glue.Mem.resolveScalarStorageRange cfg sa 2 = some ⟨.sgpr, sa, 2⟩)
    (hos : ownsSgpr cfg sa 2 = true)
    (haff : ∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true →
      (st.slot.wave.readCell (.vgpr va l)).toNat = o + 4 * l)
    (hA : (pack (st.slot.wave.readCell (.sgpr (sa + 1))) (st.slot.wave.readCell (.sgpr sa)) +
      BitVec.ofNat 64 o + flatOffset (flatFields i)).toNat = A)
    (hfit : A + 256 ≤ 2 ^ 64)
    (hdata : ∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true → ∀ j, j < 4 →
      DataOk st.cu.mem.vm.layout .read (A + 4 * l + j))
    (hscr : Scripted st.cu.mem.vm) (hvm : st.slot.wave.wait.vmcnt.toNat < 63) :
    ∃ u, (RjIsa.Logic.MachineWave.machine cfg Table.forms inp).step b () st = .next u ∧
      Idle u ∧ Loaded b code u ∧ u.cu.cursor = st.cu.cursor ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      Scripted u.cu.mem.vm ∧ u.cu.mem.lds = st.cu.mem.lds ∧
      u.slot.wave.pc = st.slot.wave.pc + 8 ∧ u.slot.wave.wait = st.slot.wave.wait ∧
      u.slot.wave.exec = st.slot.wave.exec ∧
      u.slot.wave.vgprWriteMask = st.slot.wave.vgprWriteMask ∧
      u.slot.wave.mode.getLsbD Step.vskipBit = false ∧ u.slot.wave.gprIdxEn = false ∧
      Step.issuable u.slot.wave = true ∧
      (∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true →
        u.slot.wave.readCell (.vgpr d l) = wordAt st.cu.mem.vm.mem (A + 4 * l)) ∧
      (∀ x, x ≠ .pcLo → x ≠ .pcHi →
        (∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true → x ≠ .vgpr d l) →
        u.slot.wave.readCell x = st.slot.wave.readCell x) := by
  obtain ⟨hrun, hpz, hh⟩ := issuable_parts hiss
  obtain ⟨hlay, hmem, hscript⟩ := fetch_facts hl hk hpc hf
  have hscr' : Scripted vm := fun j => by rw [hscript]; exact hscr j
  have hpb : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  have hov : ownsVgpr cfg d 1 = true := by
    have h := hod
    simp only [ownsMemoryResultVgprs, Bool.and_eq_true] at h
    exact h.1
  -- the body
  obtain ⟨D, hbody, hsh, hisl, hdr, hse, hdh, hdl⟩ := body_load (bodyIn st.slot.wave)
    (flatFields i) (o := o) (A := A) hseg hacc (by rw [hsa]; exact hsa7)
    (by rw [hsa]; exact hres) (by rw [hsa]; exact hos) (by rw [hva]; exact hova)
    (by rw [hdst]; exact hod) (fun l hl' hE => by rw [hva]; exact haff l hl' hE)
    (by rw [hsa]; exact hA) hfit
  have hsh' : Shape D st.slot.wave.exec A := hsh
  obtain ⟨f, hT, hlb⟩ := forms_load hc
  have hr := lockedX_run (dstOperandsMeta i) _ _ hbody
  rw [← hlb] at hr
  -- the issue
  have hmi := memIssue_eq (table := Table.forms) st.slot.wave { st.cu.mem with vm } hd hT hvs hr
    rfl rfl rfl (congrArg some (qualify_load hsh' hisl hdr (by rw [hdst]; exact hod)))
  obtain ⟨dd, st', m', hI, hcan, hpost, hmemd, hdone⟩ := issueRequest1_load i st.slot.wave.pc
    (BitVec.ofNat 64 (4 * 2)) (Step.raiseAluCauses (bodyIn st.slot.wave) 0) D
    { st.cu.mem with vm } (metaOf_load hc ((fieldOf_seg i).trans hseg)) hsh' hisl hfit hpb hlay
    hscr' hdata
  have hmi' : memIssue cfg Table.forms w st.slot.wave { st.cu.mem with vm } =
      .ok (.done { dd with allow := [] ++ dd.allow }) := by
    rw [hmi, hI]
    rfl
  have hpost0 := hpost
  obtain ⟨vv, hvv⟩ := writeVgprResult_vgprOnly
    (Issue.acquire (Step.raiseAluCauses (bodyIn st.slot.wave) 0) [.vmcnt]) D st'.response
    st.slot.wave.exec
  rw [hvv] at hpost
  obtain ⟨hK, hP, hW⟩ := post_load st.slot.wave vv _ hpost
  have hrP : Step.runnable dd.post = true :=
    (runnable_keeps hK).trans (runnable_of_issuable hiss)
  -- the machine step
  obtain ⟨u, hstep, hu1, hu2, hu3, hu4⟩ := machine_step_mem_done (b := b)
    (d := { dd with allow := [] ++ dd.allow }) hh hrel hidle.ret hrun hpz hidle.sleep hf hd
    (by rw [hc]; rfl) hmi' hcan hrP
  have hw : u.slot.wave = dd.post := hu1
  rw [← hw] at hK hP hW
  have hdm : u.cu.mem = Issue.stamp dd.post m' := hu2.trans hmemd
  have hum : u.cu.mem.vm.mem = st.cu.mem.vm.mem := by rw [hdm]; exact hdone.mem.trans hmem
  have hul : u.cu.mem.vm.layout = st.cu.mem.vm.layout := by rw [hdm]; exact hdone.layout
  refine ⟨u, hstep, ⟨hu3, by rw [hK.sleep]; exact hidle.sleep⟩,
    RjIsa.Logic.MachineLift.Loaded.of_vm hl hul hum, hu4, hul, hum,
    by rw [hdm]; exact hdone.script, by rw [hdm]; exact hdone.lds,
    hP.trans (pc_add8 _), hW.trans (wait_roundtrip _ hvm), hK.exec, hK.wmask,
    by rw [hK.mode]; exact hvs, hK.gprIdxEn.trans hgi, (issuable_keeps hK).trans hiss,
    fun l hl' hE => ?_, fun x hx1 hx2 hx3 => ?_⟩
  · rw [hw, hpost0, readCell_post _ _ _ _ (cell_vgpr_ne_lo d l) (cell_vgpr_ne_hi d l)]
    refine (writeVgprResult_lane _ D st'.response st.slot.wave.exec (b := d)
      (by rw [hdr, hdst]) hsh'.numElems hsh'.elemSize hsh'.atomic hsh'.buffer hse hdh hdl
      hsh'.wfSize hov hl' hE).trans ?_
    rw [slice_four, wordAt, RjIsa.Logic.MachineLift.getN_four]
    have hb : ∀ k, k < 4 →
        st'.response.getD (l * 4 + k) 0 = st.cu.mem.vm.mem.get (A + 4 * l + k) := by
      intro k hk
      rw [hdone.resp, ite_eq_left (show l * 4 + k < 256 ∧
          st.slot.wave.exec.getLsbD ((l * 4 + k) / 4) = true from
          ⟨by omega, by rw [show (l * 4 + k) / 4 = l by omega]; exact hE⟩),
        show A + (l * 4 + k) = A + 4 * l + k by omega]
      exact congrArg (fun m : Backing => m.get (A + 4 * l + k)) hmem
    rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  · rw [hw, hpost0, readCell_post _ _ _ x hx1 hx2]
    refine (MemSys.writeVgprResult_readCell _ _ _ _ x ?_).trans (readCell_issueIn st.slot.wave x)
    intro i' l hi' hl' hE
    have hcnt : destinationVgprCount D = 1 := by
      simp [destinationVgprCount, hsh'.buffer, hsh'.atomic, hsh'.numElems, hsh'.elemSize]
    rw [hcnt] at hi'
    rw [hsh'.wfSize] at hl'
    rw [hsh'.execMask, BitVec.or_self] at hE
    rw [hdr, hdst, Option.getD_some, show i' = 0 by omega, Nat.add_zero]
    exact hx3 l hl' hE

/-- **`global_store_dword` with SADDR (class 1456, `seg` 2), one machine step** (module
docstring). The EXEC lanes' dwords from `A` get the `data` VGPR's lanes, little-endian; every other
byte, the code in particular, is kept; the wave's cells but the PC are kept, the counters are
back, the memory system keeps its layout and LDS. -/
theorem machine_step_global_store_dword {inp : Inputs} {st : State cfg} {b : BitVec 64}
    {code : Array (BitVec 32)} {k : Nat} {w : Array (BitVec 32)} {ic : ICache} {vm : Vm}
    {i : Decode.DecodedInst} {dt va sa o A : Nat}
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hk : k < code.size) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hvs : st.slot.wave.mode.getLsbD Step.vskipBit = false)
    (hgi : st.slot.wave.gprIdxEn = false) (hiss : Step.issuable st.slot.wave = true)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, 2)) (hc : i.cls = 1456)
    (hseg : (flatFields i).seg = 2) (hacc : (flatFields i).acc = 0)
    (hdt : (flatFields i).data = dt) (hva : (flatFields i).addr = va)
    (hsa : (flatFields i).saddr = sa) (hsa7 : sa ≠ 0x7F)
    (hodt : ownsVgpr cfg dt 1 = true) (hova : ownsVgpr cfg va 1 = true)
    (hres : RjIsa.Glue.Mem.resolveScalarStorageRange cfg sa 2 = some ⟨.sgpr, sa, 2⟩)
    (hos : ownsSgpr cfg sa 2 = true)
    (haff : ∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true →
      (st.slot.wave.readCell (.vgpr va l)).toNat = o + 4 * l)
    (hA : (pack (st.slot.wave.readCell (.sgpr (sa + 1))) (st.slot.wave.readCell (.sgpr sa)) +
      BitVec.ofNat 64 o + flatOffset (flatFields i)).toNat = A)
    (hfit : A + 256 ≤ 2 ^ 64)
    (hdata : ∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true → ∀ j, j < 4 →
      DataOk st.cu.mem.vm.layout .write (A + 4 * l + j))
    (hscr : Scripted st.cu.mem.vm) (hvm : st.slot.wave.wait.vmcnt.toNat < 63) :
    ∃ u, (RjIsa.Logic.MachineWave.machine cfg Table.forms inp).step b () st = .next u ∧
      Idle u ∧ Loaded b code u ∧ u.cu.cursor = st.cu.cursor ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted u.cu.mem.vm ∧
      u.cu.mem.lds = st.cu.mem.lds ∧
      u.slot.wave.pc = st.slot.wave.pc + 8 ∧ u.slot.wave.wait = st.slot.wave.wait ∧
      u.slot.wave.exec = st.slot.wave.exec ∧
      u.slot.wave.vgprWriteMask = st.slot.wave.vgprWriteMask ∧
      u.slot.wave.mode.getLsbD Step.vskipBit = false ∧ u.slot.wave.gprIdxEn = false ∧
      Step.issuable u.slot.wave = true ∧
      (∀ x, x ≠ .pcLo → x ≠ .pcHi → u.slot.wave.readCell x = st.slot.wave.readCell x) ∧
      (∀ x, u.cu.mem.vm.mem.get x =
        if A ≤ x ∧ x - A < 256 ∧ st.slot.wave.exec.getLsbD ((x - A) / 4) = true then
          BitVec.ofNat 8 ((st.slot.wave.readCell (.vgpr dt ((x - A) / 4))).toNat >>>
            (8 * ((x - A) % 4)))
        else st.cu.mem.vm.mem.get x) ∧
      (∀ l, l < 64 → st.slot.wave.exec.getLsbD l = true →
        wordAt u.cu.mem.vm.mem (A + 4 * l) = st.slot.wave.readCell (.vgpr dt l)) := by
  obtain ⟨hrun, hpz, hh⟩ := issuable_parts hiss
  obtain ⟨hlay, hmem, hscript⟩ := fetch_facts hl hk hpc hf
  have hscr' : Scripted vm := fun j => by rw [hscript]; exact hscr j
  have hpb : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  -- the body
  obtain ⟨D, hbody, hsh, hisl, hN, hsd⟩ := body_store (bodyIn st.slot.wave)
    (flatFields i) (o := o) (A := A) hseg hacc (by rw [hsa]; exact hsa7)
    (by rw [hsa]; exact hres) (by rw [hsa]; exact hos) (by rw [hva]; exact hova)
    (by rw [hdt]; exact hodt) (fun l hl' hE => by rw [hva]; exact haff l hl' hE)
    (by rw [hsa]; exact hA) hfit
  have hsh' : Shape D st.slot.wave.exec A := hsh
  have hsd' : ∀ j, D.storeData.getD j 0 =
      if j < 256 ∧ st.slot.wave.exec.getLsbD (j / 4) = true then
        BitVec.ofNat 8 ((st.slot.wave.readCell (.vgpr dt (j / 4))).toNat >>> (8 * (j % 4)))
      else 0 := by
    intro j
    rw [← hdt]
    exact hsd j
  obtain ⟨f, hT, hlb⟩ := forms_store hc
  have hr := lockedX_run (dstOperandsMeta i) _ _ hbody
  rw [← hlb] at hr
  -- the issue
  have hmi := memIssue_eq (table := Table.forms) st.slot.wave { st.cu.mem with vm } hd hT hvs hr
    rfl rfl rfl (congrArg some (qualify_store hisl))
  obtain ⟨dd, st', m', hI, hcan, hpost, hmemd, hdone⟩ := issueRequest1_store i st.slot.wave.pc
    (BitVec.ofNat 64 (4 * 2)) (Step.raiseAluCauses (bodyIn st.slot.wave) 0) D
    { st.cu.mem with vm } (metaOf_store hc ((fieldOf_seg i).trans hseg)) hsh' hisl hN hfit hpb
    hlay hscr' hdata
  have hmi' : memIssue cfg Table.forms w st.slot.wave { st.cu.mem with vm } =
      .ok (.done { dd with allow := [] ++ dd.allow }) := by
    rw [hmi, hI]
    rfl
  obtain ⟨hK, hP, hW⟩ := post_store st.slot.wave _ hpost
  have hrP : Step.runnable dd.post = true :=
    (runnable_keeps hK).trans (runnable_of_issuable hiss)
  -- the machine step
  obtain ⟨u, hstep, hu1, hu2, hu3, hu4⟩ := machine_step_mem_done (b := b)
    (d := { dd with allow := [] ++ dd.allow }) hh hrel hidle.ret hrun hpz hidle.sleep hf hd
    (by rw [hc]; rfl) hmi' hcan hrP
  have hw : u.slot.wave = dd.post := hu1
  rw [← hw] at hK hP hW
  have hdm : u.cu.mem = Issue.stamp dd.post m' := hu2.trans hmemd
  have hul : u.cu.mem.vm.layout = st.cu.mem.vm.layout := by rw [hdm]; exact hdone.layout
  -- the bytes
  have hbyte : ∀ x, u.cu.mem.vm.mem.get x =
      if A ≤ x ∧ x - A < 256 ∧ st.slot.wave.exec.getLsbD ((x - A) / 4) = true then
        BitVec.ofNat 8 ((st.slot.wave.readCell (.vgpr dt ((x - A) / 4))).toNat >>>
          (8 * ((x - A) % 4)))
      else st.cu.mem.vm.mem.get x := by
    intro x
    rw [hdm]
    refine (hdone.mem x).trans ?_
    by_cases hx : A ≤ x ∧ x - A < 256 ∧ st.slot.wave.exec.getLsbD ((x - A) / 4) = true
    · rw [ite_eq_left hx, ite_eq_left hx, hsd' (x - A),
        ite_eq_left (show x - A < 256 ∧ st.slot.wave.exec.getLsbD ((x - A) / 4) = true from
          ⟨hx.2.1, hx.2.2⟩)]
    · rw [ite_eq_right hx, ite_eq_right hx]
      exact congrArg (fun m : Backing => m.get x) hmem
  have hcode : ∀ x, lineOf b.toNat ≤ x → x < lineOf (b.toNat + 4 * code.size + 11) + 64 →
      u.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x := by
    intro x h1 h2
    rw [hbyte x]
    have hcx := (hl.lines.2 x h1 h2).2
    refine ite_eq_right (fun hx => ?_)
    obtain ⟨hx1, hx2, hx3⟩ := hx
    have hdk := (hdata ((x - A) / 4) (by omega) hx3 ((x - A) % 4) (by omega)).2
    rw [show A + 4 * ((x - A) / 4) + (x - A) % 4 = x by omega, hcx] at hdk
    exact absurd hdk (by decide)
  have hloaded : Loaded b code u := by
    refine ⟨hl.fit, fun k' hk' => ?_, by rw [hul]; exact hl.lines⟩
    rw [← hl.words k' hk']
    apply wordAt_congr
    intro j hj
    have := hl.fit
    apply hcode <;> simp only [lineOf] <;> omega
  refine ⟨u, hstep, ⟨hu3, by rw [hK.sleep]; exact hidle.sleep⟩, hloaded, hu4, hul,
    by rw [hdm]; exact hdone.script, by rw [hdm]; exact hdone.lds,
    hP.trans (pc_add8 _), hW.trans (wait_roundtrip _ hvm), hK.exec, hK.wmask,
    by rw [hK.mode]; exact hvs, hK.gprIdxEn.trans hgi, (issuable_keeps hK).trans hiss,
    fun x hx1 hx2 => ?_, hbyte, fun l hl' hE => ?_⟩
  · rw [hw, hpost, readCell_post _ _ _ x hx1 hx2]
    exact readCell_issueIn st.slot.wave x
  · apply RjIsa.Logic.MachineLift.wordAt_of_bytes
    intro j hj
    rw [hbyte, show A + 4 * l + j - A = 4 * l + j by omega, show (4 * l + j) / 4 = l by omega,
      show (4 * l + j) % 4 = j by omega,
      ite_eq_left (show A ≤ A + 4 * l + j ∧ 4 * l + j < 256 ∧
        st.slot.wave.exec.getLsbD l = true from ⟨by omega, by omega, hE⟩)]

end RjIsa.Verify.MachineMem
