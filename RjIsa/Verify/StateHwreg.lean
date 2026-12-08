-- SPDX-License-Identifier: MIT
import RjIsa.State.Hwreg
import RjIsa.Verify.State

/-!
# Lemmas about the HWREG layer

* failure outcomes: a failed field read yields 0 and a failed field write leaves the wave
  unchanged, which is exactly what `S_GETREG_B32` and `S_SETREG*` then commit;
* policy outcomes: read-only, privileged and unknown registers;
* a successful write changes only MODE, STATUS, TRAPSTS or the self-halt latch, and preserves
  `WaveState.Valid`;
* MODE on gfx942/gfx950: `S_SETREG` then `S_GETREG` of the same field returns the written bits.
-/

namespace RjIsa

namespace Hwreg

variable {c : WaveConfig}

theorem readField_eq_none_iff (cu : CuView) (s : WaveState c) (h : BitVec 16) :
    readField cu s h = none ↔ table c.family = none := by
  unfold readField; cases table c.family <;> simp

theorem writeField_eq_none_iff (cu : CuView) (s : WaveState c) (h : BitVec 16) (src : BitVec 32)
    (k : HwregWriteKind) : writeField cu s h src k = none ↔ table c.family = none := by
  unfold writeField; cases table c.family <;> simp

/-- A failed read yields 0 (the value `S_GETREG_B32` then writes). -/
theorem readField_value_of_ne_success {cu : CuView} {s : WaveState c} {h : BitVec 16}
    {r : HwregResult} {v : BitVec 32} (hr : readField cu s h = some (r, v))
    (hne : r ≠ .success) : v = 0 := by
  unfold readField at hr
  cases ht : table c.family with
  | none => simp [ht] at hr
  | some tbl =>
    simp only [ht, Option.map, Option.some.injEq] at hr
    repeat' split at hr
    all_goals
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      first | rfl | exact absurd rfl hne

/-- Every outcome of a field write: the state is unchanged unless the write succeeded, and a
successful write is one of the three backed register writes. -/
theorem writeField_cases {cu : CuView} {s : WaveState c} {h : BitVec 16} {src : BitVec 32}
    {k : HwregWriteKind} {r : HwregResult} {t : WaveState c}
    (hw : writeField cu s h src k = some (r, t)) :
    (r ≠ .success ∧ t = s) ∨
    (r = .success ∧ ((∃ v, t = s.setModeRaw v) ∨ (∃ v, t = s.setTrapsts v) ∨
      (∃ v, t = { s.setStatusRaw v with trap := { s.trap with selfHalted := false } }))) := by
  unfold writeField writeRaw at hw
  cases ht : table c.family with
  | none => simp [ht] at hw
  | some tbl =>
    simp only [ht, Option.map, Option.some.injEq] at hw
    repeat' split at hw
    all_goals
      simp only [Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
    all_goals first
      | exact Or.inl ⟨by decide, rfl⟩
      | exact Or.inr ⟨rfl, Or.inl ⟨_, rfl⟩⟩
      | exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨_, rfl⟩)⟩
      | exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩

/-- A failed write (`Unsupported`, `ReadOnly`, `Privileged`) leaves the wave unchanged. -/
theorem writeField_state_of_ne_success {cu : CuView} {s : WaveState c} {h : BitVec 16}
    {src : BitVec 32} {k : HwregWriteKind} {r : HwregResult} {t : WaveState c}
    (hw : writeField cu s h src k = some (r, t)) (hne : r ≠ .success) : t = s := by
  rcases writeField_cases hw with ⟨_, rfl⟩ | ⟨hr, _⟩
  · rfl
  · exact absurd hr hne

/-- A field write never touches the register files, EXEC, VCC, M0, PC or the TTMPs. -/
theorem writeField_frame {cu : CuView} {s : WaveState c} {h : BitVec 16} {src : BitVec 32}
    {k : HwregWriteKind} {r : HwregResult} {t : WaveState c}
    (hw : writeField cu s h src k = some (r, t)) :
    t.sgpr = s.sgpr ∧ t.vgpr = s.vgpr ∧ t.exec = s.exec ∧ t.vcc = s.vcc ∧ t.m0 = s.m0 ∧
      t.pc = s.pc ∧ t.ttmp = s.ttmp ∧ t.scratch = s.scratch := by
  rcases writeField_cases hw with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writeField_valid {cu : CuView} {s : WaveState c} {h : BitVec 16} {src : BitVec 32}
    {k : HwregWriteKind} {r : HwregResult} {t : WaveState c} (hs : s.Valid)
    (hw : writeField cu s h src k = some (r, t)) : t.Valid := by
  rcases writeField_cases hw with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact hs
  all_goals exact hs.of_eq rfl rfl rfl rfl

theorem writeField_unknown {cu : CuView} {s : WaveState c} {h : BitVec 16}
    {tbl : List HwregDescriptor} (ht : table c.family = some tbl)
    (hd : find tbl (decode h).id = none) (src : BitVec 32) (k : HwregWriteKind) :
    writeField cu s h src k = some (.unsupported, s) := by
  simp [writeField, ht, hd]

theorem readField_unknown {cu : CuView} {s : WaveState c} {h : BitVec 16}
    {tbl : List HwregDescriptor} (ht : table c.family = some tbl)
    (hd : find tbl (decode h).id = none) : readField cu s h = some (.unsupported, 0) := by
  simp [readField, ht, hd]

theorem writeField_readOnly {cu : CuView} {s : WaveState c} {h : BitVec 16}
    {tbl : List HwregDescriptor} {desc : HwregDescriptor} (ht : table c.family = some tbl)
    (hd : find tbl (decode h).id = some desc) (hp : desc.writePolicy = .readOnly)
    (src : BitVec 32) (k : HwregWriteKind) :
    writeField cu s h src k = some (.readOnly, s) := by
  simp [writeField, ht, hd, hp]

theorem writeField_privileged {cu : CuView} {s : WaveState c} {h : BitVec 16}
    {tbl : List HwregDescriptor} {desc : HwregDescriptor} (ht : table c.family = some tbl)
    (hd : find tbl (decode h).id = some desc) (hp : desc.writePolicy = .privileged)
    (htr : s.trap.inTrapHandler = false) (src : BitVec 32) (k : HwregWriteKind) :
    writeField cu s h src k = some (.privileged, s) := by
  simp [writeField, ht, hd, hp, htr]

/-! ## Operand decoding -/

theorem decode_offset_le (h : BitVec 16) : (decode h).offset ≤ 31 := by
  simp only [decode]
  have := Nat.and_le_right (n := (h >>> 6).toNat) (m := 31)
  simpa [BitVec.toNat_and] using this

theorem decode_offset_add_size (h : BitVec 16) : (decode h).offset + (decode h).size ≤ 32 := by
  have := decode_offset_le h
  simp only [decode] at this ⊢
  split <;> omega

theorem decode_size_pos (h : BitVec 16) : 0 < (decode h).size := by
  have := decode_offset_le h
  simp only [decode] at this ⊢
  split <;> omega

theorem mask_eq_allOnes_shift : ∀ n, n < 33 →
    (if n = 32 then BitVec.allOnes 32 else (1#32 <<< n) - 1) = BitVec.allOnes 32 >>> (32 - n) := by
  decide

/-- `decode_hwreg`'s mask is `size` ones. -/
theorem decode_mask (h : BitVec 16) :
    (decode h).mask = BitVec.allOnes 32 >>> (32 - (decode h).size) := by
  have h1 := decode_offset_add_size h
  have := mask_eq_allOnes_shift (decode h).size (by omega)
  simpa [decode] using this

/-- Reading back an inserted field returns the inserted bits. -/
theorem insertField_extract (raw src : BitVec 32) (d : Decoded) (hd : d.offset + d.size ≤ 32)
    (hm : d.mask = BitVec.allOnes 32 >>> (32 - d.size)) :
    ((insertField raw src d) >>> d.offset) &&& d.mask = src &&& d.mask := by
  unfold insertField
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h1 : i < d.size
  · have e1 : d.offset + i < 32 := by omega
    have e2 : 32 - d.size + i < 32 := by omega
    have e3 : ¬ d.offset + i < d.offset := by omega
    simp [e1, e2, e3]
  · have e2 : ¬ 32 - d.size + i < 32 := by omega
    simp [e2]

/-! ## MODE on gfx942 and gfx950 -/

theorem table_cdna34 (hf : c.family = .cdna3 ∨ c.family = .cdna4) :
    table c.family = some cdna34Table := by
  rcases hf with hf | hf <;> simp [hf, table]

theorem writeField_mode {cu : CuView} {s : WaveState c} (hf : c.family = .cdna3 ∨ c.family = .cdna4)
    {h : BitVec 16} (hid : (decode h).id = 1) (src : BitVec 32) (k : HwregWriteKind) :
    writeField cu s h src k = some (.success, s.setModeRaw (insertField s.mode src (decode h))) := by
  simp [writeField, table_cdna34 hf, hid, find, cdna34Table, readRaw, writeRaw]

theorem readField_mode {cu : CuView} {s : WaveState c} (hf : c.family = .cdna3 ∨ c.family = .cdna4)
    {h : BitVec 16} (hid : (decode h).id = 1) :
    readField cu s h = some (.success, (s.mode >>> (decode h).offset) &&& (decode h).mask) := by
  simp [readField, table_cdna34 hf, hid, find, cdna34Table, readRaw]

/-- `S_SETREG_B32` of a MODE field followed by `S_GETREG_B32` of the same field returns the
written bits. -/
theorem getreg_setreg_mode {cu : CuView} {s : WaveState c}
    (hf : c.family = .cdna3 ∨ c.family = .cdna4) {h : BitVec 16} (hid : (decode h).id = 1)
    (src : BitVec 32) :
    ∃ t, setreg cu s h src = some (.success, t) ∧
      getreg cu t h = some (.success, src &&& (decode h).mask) := by
  refine ⟨_, writeField_mode hf hid src .generic, ?_⟩
  unfold getreg
  rw [readField_mode hf hid]
  simp only [WaveState.setModeRaw, WaveState.writeCell]
  rw [insertField_extract _ _ _ (decode_offset_add_size h) (decode_mask h)]

/-- HW_ID, GPR_ALLOC, LDS_ALLOC, IB_STS, TBA/TMA, XCC_ID and the unbacked registers 8-13 and
21-24 are read-only on gfx942/gfx950. -/
theorem setreg_readOnly_cdna34 {cu : CuView} {s : WaveState c}
    (hf : c.family = .cdna3 ∨ c.family = .cdna4) {h : BitVec 16}
    (hid : (decode h).id ∈ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24])
    (src : BitVec 32) : setreg cu s h src = some (.readOnly, s) := by
  unfold setreg writeField
  rw [table_cdna34 hf]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with hid | hid | hid | hid | hid | hid | hid | hid | hid | hid | hid | hid | hid |
    hid | hid | hid | hid | hid | hid <;> simp [hid, find, cdna34Table]

/-- STATUS is writable only inside the trap handler on gfx942/gfx950. -/
theorem setreg_status_privileged {cu : CuView} {s : WaveState c}
    (hf : c.family = .cdna3 ∨ c.family = .cdna4) {h : BitVec 16} (hid : (decode h).id = 2)
    (htr : s.trap.inTrapHandler = false) (src : BitVec 32) :
    setreg cu s h src = some (.privileged, s) := by
  simp [setreg, writeField, table_cdna34 hf, hid, find, cdna34Table, htr]

end Hwreg

end RjIsa
