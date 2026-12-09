-- SPDX-License-Identifier: MIT
import RjIsa.Mem.BufFmt

/-!
# Buffer-format laws

Laws of `RjIsa.Mem.BufFmt` (docs/buffmt.md, "Lemmas"):

* integer round trips, channel level: storing the value an integer (UINT, SINT) or FLOAT32
  channel loads gives back the memory bits (`pack_unpack_uint`, `pack_unpack_sint`,
  `pack_unpack_float32`); loading what a store wrote gives back the register's low `width` bits,
  zero- or sign-extended (`unpack_pack_uint`, `unpack_pack_sint`), or the register itself for
  FLOAT32 (`unpack_pack_float32`). The integer laws exclude the GFX11 numbering, whose stores
  saturate; cdna4 uses GFX9 (`cdna4_not_gfx11`);
* texel sizes: every decoded format's channel widths sum to a whole number of bytes, at most 16,
  so the request's element size is the texel size (`decode_bits`, `prepareState_elemSize`);
* the invalid formats are exactly the rejected set: `decode` fails exactly on the closed-form
  sets `rejected` (`decode_eq_none_iff`), and for cdna4 `prepare` fails exactly on those formats
  (plus, for untyped stores, the descriptor selectors `resolveStoreSelectors` refuses):
  `prepare_typed_failure_iff`, `prepare_untyped_load_failure_iff`,
  `prepare_untyped_store_failure_iff`.
-/

namespace RjIsa.Mem.BufFmt

/-! ## Integer and FLOAT32 round trips -/

theorem cdna4_not_gfx11 : cdna4Encoding ≠ .gfx11 := by decide

theorem and_mask (x w : Nat) : x &&& mask w = x % 2 ^ w := by
  rw [mask, Nat.and_two_pow_sub_one_eq_mod]

/-- A UINT channel's memory bits survive a load and a store. -/
theorem pack_unpack_uint {x w : Nat} (enc : Encoding) (hw : w ≤ 32) (hx : x < 2 ^ w) :
    pack (unpackComponent x w .uint) w .uint enc = x := by
  have h32 : x < 2 ^ 32 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hw)
  have hmin : min x (mask w) = x := Nat.min_eq_left (by simp only [mask]; omega)
  simp [pack, unpackComponent, Number.isInteger, and_mask, Nat.mod_eq_of_lt h32,
    Nat.mod_eq_of_lt hx, hmin]

/-- The low `w` bits of the sign extension of `w`-bit `x` are `x`. -/
theorem signExtend_low {x w : Nat} (hw1 : 1 ≤ w) (hw : w ≤ 32) (hx : x < 2 ^ w) :
    (BitVec.ofInt 32 (signExtend x w)).toNat % 2 ^ w = x := by
  simp only [signExtend, BitVec.ofInt_toInt]
  have hs : (((BitVec.ofNat 32 x <<< (32 - w)).sshiftRight (32 - w)).setWidth w) =
      BitVec.ofNat w x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat]
    have h1 : ¬ 32 ≤ i := by omega
    have h2 : 32 - w + i < 32 := by omega
    have h3 : ¬ 32 - w + i < 32 - w := by omega
    simp [hi, h1, h2, h3, show i < 32 by omega, show 32 - w + i - (32 - w) = i by omega]
  have := congrArg BitVec.toNat hs
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact this

/-- A SINT channel's memory bits survive a load and a store (not GFX11, whose stores
saturate). -/
theorem pack_unpack_sint {x w : Nat} (enc : Encoding) (he : enc ≠ .gfx11) (hw1 : 1 ≤ w)
    (hw : w ≤ 32) (hx : x < 2 ^ w) :
    pack (unpackComponent x w .sint) w .sint enc = x := by
  simp only [pack, unpackComponent, Number.isInteger, he, false_and, ite_false]
  simp only [and_mask, beq_self_eq_true, Bool.or_true, true_or, ite_true]
  exact signExtend_low hw1 hw hx

/-- A FLOAT32 channel's memory bits survive a load and a store. -/
theorem pack_unpack_float32 {x : Nat} (enc : Encoding) (hx : x < 2 ^ 32) :
    pack (unpackComponent x 32 .float) 32 .float enc = x := by
  simp [pack, unpackComponent, Number.isInteger, and_mask, Nat.mod_eq_of_lt hx]

/-- A UINT store keeps the register's low `w` bits, and the load zero-extends them (not GFX11,
whose stores saturate). -/
theorem unpack_pack_uint (v : BitVec 32) (enc : Encoding) (he : enc ≠ .gfx11) (w : Nat) :
    unpackComponent (pack v w .uint enc) w .uint = BitVec.ofNat 32 (v.toNat % 2 ^ w) := by
  simp [pack, unpackComponent, Number.isInteger, he, and_mask]

/-- A SINT store keeps the register's low `w` bits, and the load sign-extends them (not GFX11). -/
theorem unpack_pack_sint (v : BitVec 32) (enc : Encoding) (he : enc ≠ .gfx11) (w : Nat)
    (hw1 : 1 ≤ w) (hw : w ≤ 32) :
    unpackComponent (pack v w .sint enc) w .sint = (v.setWidth w).signExtend 32 := by
  simp only [pack, unpackComponent, Number.isInteger, he, false_and, ite_false]
  simp only [and_mask, beq_self_eq_true, Bool.or_true, true_or, ite_true]
  simp only [signExtend, BitVec.ofInt_toInt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last,
    Nat.testBit_mod_two_pow]
  by_cases hiw : i < w
  · have h2 : 32 - w + i < 32 := by omega
    simp [hi, hiw, h2, show ¬ 32 ≤ i by omega, show ¬ 32 - w + i < 32 - w by omega,
      show 32 - w + i - (32 - w) = i by omega, BitVec.testBit_toNat]
  · have h2 : ¬ 32 - w + i < 32 := by omega
    simp [hi, hiw, h2, show ¬ 32 ≤ i by omega, show ¬ (31 < 32 - w) by omega,
      show 31 - (32 - w) = w - 1 by omega, show w - 1 < w by omega, show w - 1 < 32 by omega,
      BitVec.testBit_toNat]

/-- A FLOAT32 store and load give back the register in every numbering. -/
theorem unpack_pack_float32 (v : BitVec 32) (enc : Encoding) :
    unpackComponent (pack v 32 .float enc) 32 .float = v := by
  have hv : v.toNat % 4294967296 = v.toNat := Nat.mod_eq_of_lt (by simpa using v.isLt)
  simp [pack, unpackComponent, Number.isInteger, and_mask, hv]

/-! ## Texel sizes -/

/-- The decoded formats of the first `n` ids of a numbering have whole-byte texels of at most
16 bytes. -/
def bytesOk (enc : Encoding) (n : Nat) : Bool :=
  (List.range n).all fun id => match decode id enc with
    | some f => f.bits % 8 == 0 && f.bits ≤ 128
    | none => true

theorem bytesOk_gfx9 : bytesOk .gfx9 128 = true := by decide
theorem bytesOk_rdna1 : bytesOk .rdna1 78 = true := by decide
theorem bytesOk_rdna2 : bytesOk .rdna2 78 = true := by decide
theorem bytesOk_gfx11 : bytesOk .gfx11 64 = true := by decide

theorem decodeUnified_large {id : Nat} (h : 63 < id) : decodeUnified id = none := by
  simp only [decodeUnified]
  repeat rw [ite_eq_right (by omega)]

theorem decodeRdna_large {id : Nat} (rdna2 : Bool) (h : 77 < id) : decodeRdna rdna2 id = none := by
  simp only [decodeRdna]
  rw [ite_eq_left (Or.inl h)]

/-- GFX9 ids of 128 and above have `nfmt > 7`: only `dfmt = 0` (the empty format) decodes. -/
theorem decodeGfx9_large {id : Nat} (h : 128 ≤ id) :
    decodeGfx9 id = if id % 16 = 0 then some {} else none := by
  simp only [decodeGfx9]
  by_cases h0 : id % 16 = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left (Or.inr (Or.inl (by omega)))]

theorem decode_below {id : Nat} (enc : Encoding) {f : Format} (h : decode id enc = some f) :
    (match enc with | .gfx9 => id < 128 | .rdna1 | .rdna2 => id < 78 | .gfx11 => id < 64) ∨
      f = {} := by
  cases enc with
  | gfx9 =>
    by_cases hl : id < 128
    · exact Or.inl hl
    · right
      simp only [decode, decodeGfx9_large (by omega : 128 ≤ id)] at h
      split at h <;> simp_all
  | rdna1 =>
    by_cases hl : id < 78
    · exact Or.inl hl
    · simp [decode, decodeRdna_large false (by omega : 77 < id)] at h
  | rdna2 =>
    by_cases hl : id < 78
    · exact Or.inl hl
    · simp [decode, decodeRdna_large true (by omega : 77 < id)] at h
  | gfx11 =>
    by_cases hl : id < 64
    · exact Or.inl hl
    · simp [decode, decodeUnified_large (by omega : 63 < id)] at h

theorem bytesOk_spec {enc : Encoding} {n id : Nat} (hok : bytesOk enc n = true) (hid : id < n)
    {f : Format} (h : decode id enc = some f) : f.bits % 8 = 0 ∧ f.bits ≤ 128 := by
  simp only [bytesOk, List.all_eq_true, List.mem_range] at hok
  have := hok id hid
  rw [h] at this
  simpa using this

/-- Every decoded format's widths sum to whole bytes, at most 16; `byteSize` is the texel size. -/
theorem decode_bits {id : Nat} {enc : Encoding} {f : Format} (h : decode id enc = some f) :
    f.bits % 8 = 0 ∧ f.byteSize * 8 = f.bits ∧ f.byteSize ≤ 16 := by
  have hb : f.bits % 8 = 0 ∧ f.bits ≤ 128 := by
    rcases decode_below enc h with hl | he
    · cases enc with
      | gfx9 => exact bytesOk_spec bytesOk_gfx9 hl h
      | rdna1 => exact bytesOk_spec bytesOk_rdna1 hl h
      | rdna2 => exact bytesOk_spec bytesOk_rdna2 hl h
      | gfx11 => exact bytesOk_spec bytesOk_gfx11 hl h
    · subst he; decide
  refine ⟨hb.1, ?_, ?_⟩ <;> simp only [Format.byteSize] <;> omega

/-- `prepare`'s element size of a ready request is the decoded texel size, `bits / 8` exactly. -/
theorem prepareState_elemSize (p : Prep) (h : (prepareState p).result = .ready) :
    (prepareState p).elemSize * 8 = (prepareState p).decoded.bits := by
  unfold prepareState at h ⊢
  by_cases hn : decode p.bufferFormat p.encoding = none
  · simp [hn] at h
  · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hn
    have := (decode_bits hf).2.1
    simp only [Format.byteSize] at this
    by_cases hb : f.bits = 0 <;> simp_all

/-! ## Invalid formats are exactly the rejected set -/

/-- The rejected ids of a numbering, in closed form: GFX9 `dfmt ≠ 0` with `dfmt = 15`, `nfmt > 7`,
`nfmt = 6`, or FLOAT with an 8-bit or 2-bit channel (`dfmt` 1, 3, 8, 9, 10); RDNA1 ids above 77;
RDNA2 also 30-35, 37-42, 46 and 47; GFX11 ids above 63. -/
def rejected : Encoding → Nat → Bool
  | .gfx9, id =>
    let dfmt := id % 16
    let nfmt := id / 16
    dfmt != 0 && (dfmt == 15 || nfmt > 7 || nfmt == 6 ||
      (nfmt == 7 && [1, 3, 8, 9, 10].contains dfmt))
  | .rdna1, id => id > 77
  | .rdna2, id => id > 77 || (30 ≤ id && id ≤ 35) || (37 ≤ id && id ≤ 42) || id == 46 || id == 47
  | .gfx11, id => id > 63

def rejectedOk (enc : Encoding) (n : Nat) : Bool :=
  (List.range n).all fun id => (decode id enc).isNone == rejected enc id

theorem rejectedOk_gfx9 : rejectedOk .gfx9 128 = true := by decide
theorem rejectedOk_rdna1 : rejectedOk .rdna1 78 = true := by decide
theorem rejectedOk_rdna2 : rejectedOk .rdna2 78 = true := by decide
theorem rejectedOk_gfx11 : rejectedOk .gfx11 64 = true := by decide

theorem rejectedOk_spec {enc : Encoding} {n id : Nat} (hok : rejectedOk enc n = true)
    (hid : id < n) : decode id enc = none ↔ rejected enc id = true := by
  simp only [rejectedOk, List.all_eq_true, List.mem_range] at hok
  have := hok id hid
  cases h : decode id enc <;> rw [h] at this <;> simp_all

/-- `decode` fails exactly on the rejected set. -/
theorem decode_eq_none_iff (id : Nat) (enc : Encoding) :
    decode id enc = none ↔ rejected enc id = true := by
  cases enc with
  | gfx9 =>
    by_cases hl : id < 128
    · exact rejectedOk_spec rejectedOk_gfx9 hl
    · simp only [decode, decodeGfx9_large (by omega : 128 ≤ id), rejected]
      by_cases h0 : id % 16 = 0 <;> simp [h0] <;> omega
  | rdna1 =>
    by_cases hl : id < 78
    · exact rejectedOk_spec rejectedOk_rdna1 hl
    · simp [decode, decodeRdna_large false (by omega : 77 < id), rejected]; omega
  | rdna2 =>
    by_cases hl : id < 78
    · exact rejectedOk_spec rejectedOk_rdna2 hl
    · simp [decode, decodeRdna_large true (by omega : 77 < id), rejected]; omega
  | gfx11 =>
    by_cases hl : id < 64
    · exact rejectedOk_spec rejectedOk_gfx11 hl
    · simp [decode, decodeUnified_large (by omega : 63 < id), rejected]; omega

/-- A cdna4 typed (MTBUF) access with a backed descriptor whose DATA_FORMAT is not INVALID fails
exactly when its format is rejected. -/
theorem prepare_typed_failure_iff (word3 : BitVec 32) (id comps : Nat) (isLoad : Bool)
    (exec : BitVec 64) (hr : (word3.toNat >>> 15) &&& 15 ≠ 0) :
    (prepare { word3, format := some id, components := comps, isLoad, exec }).result = .failure ↔
      rejected .gfx9 id = true := by
  rw [← decode_eq_none_iff]
  simp only [prepare, prepareState, cdna4Encoding]
  by_cases hn : decode id .gfx9 = none
  · simp [hr, hn]
  · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hn
    by_cases hb : f.bits = 0 <;> cases isLoad <;> simp [hr, hf, hb]

/-- The GFX9 id a descriptor's word 3 names (`DATA_FORMAT | NUM_FORMAT << 4`). -/
def descriptorFormat (word3 : BitVec 32) : Nat :=
  ((word3.toNat >>> 15) &&& 15) ||| (((word3.toNat >>> 12) &&& 7) <<< 4)

/-- A cdna4 untyped (MUBUF) load with a backed descriptor whose DATA_FORMAT is not INVALID fails
exactly when the descriptor's format is rejected. -/
theorem prepare_untyped_load_failure_iff (word3 : BitVec 32) (comps : Nat) (exec : BitVec 64)
    (hr : (word3.toNat >>> 15) &&& 15 ≠ 0) :
    (prepare { word3, format := none, components := comps, isLoad := true, exec }).result =
        .failure ↔ rejected .gfx9 (descriptorFormat word3) = true := by
  rw [← decode_eq_none_iff]
  simp only [prepare, prepareState, cdna4Encoding, descriptorFormat]
  by_cases hn : decode (((word3.toNat >>> 15) &&& 15) ||| (((word3.toNat >>> 12) &&& 7) <<< 4))
    .gfx9 = none
  · simp [hr, hn]
  · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hn
    by_cases hb : f.bits = 0 <;> simp [hr, hf, hb]

/-- A cdna4 untyped (MUBUF) store with a backed descriptor whose DATA_FORMAT is not INVALID fails
exactly when the descriptor's format is rejected or its non-empty format refuses the descriptor's
selectors. -/
theorem prepare_untyped_store_failure_iff (word3 : BitVec 32) (comps : Nat) (exec : BitVec 64)
    (hr : (word3.toNat >>> 15) &&& 15 ≠ 0) :
    (prepare { word3, format := none, components := comps, isLoad := false, exec }).result =
        .failure ↔
      rejected .gfx9 (descriptorFormat word3) = true ∨
      ∃ f, decode (descriptorFormat word3) .gfx9 = some f ∧ f.bits ≠ 0 ∧
        resolveStoreSelectors f (word3.toNat &&& 0xfff) .gfx9 = none := by
  rw [← decode_eq_none_iff]
  simp only [prepare, prepareState, cdna4Encoding, descriptorFormat]
  by_cases hn : decode (((word3.toNat >>> 15) &&& 15) ||| (((word3.toNat >>> 12) &&& 7) <<< 4))
    .gfx9 = none
  · simp [hr, hn]
  · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hn
    by_cases hb : f.bits = 0
    · simp [hr, hf, hb]
    · by_cases hs : resolveStoreSelectors f (word3.toNat &&& 0xfff) .gfx9 = none
      · simp [hr, hf, hb, hs]
      · obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.mp hs
        simp [hr, hf, hb, hs']

end RjIsa.Mem.BufFmt
