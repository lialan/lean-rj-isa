-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core

/-!
# V2: decoder and encoder laws (gfx950)

Laws of `decode`/`encode` (`RjIsa.Decode.Core`) over word streams:

* `decode_consumed`: a successful decode consumes `0 < n ≤ maxWords` words, all present in the
  input, and the instruction's encoding is exactly that prefix (the reverse law);
* `decode_congr`, `decode_append`: the result depends only on the consumed prefix (suffix
  independence);
* `decode_encode`, `decode_encode_append`: every decoded (canonical) instruction decodes back
  from its own encoding, alone or followed by any words; `encode_injective` follows;
* `decode_short`, `decode_take`: every proper prefix of a consumed encoding fails to decode.

The decode-table facts the proofs need (the VOP3PX2 prefix slot, the sizes of the classes whose
classification reads words after word 0) are checked by `rfl` against the generated tables.
-/

namespace RjIsa.Decode
open Gen.Cdna4

set_option maxRecDepth 100000

/-! ## Decode-table facts -/

/-- Primary slot 423 (`encoding` = VOP3P) dispatches to sub table 7. -/
theorem primary_423 : primary.getD 423 .inv = .sub 7 := by rfl
/-- Sub table 7 (VOP3P) is indexed by bits 22:16. -/
theorem subTable7_off : (subTables.getD 7 default).off = 16 := by rfl
/-- Sub table 7 (VOP3P) is indexed by bits 22:16. -/
theorem subTable7_width : (subTables.getD 7 default).width = 7 := by rfl
/-- VOP3P opcode 44 is the VOP3PX2 prefix. -/
theorem subTable7_44 : (subTables.getD 7 default).ents.getD 44 .inv = .x2prefix := by rfl

theorem clsWords_x2_16 (w : Nat) : clsWords cls_x2_16 w = 4 := by rfl
theorem clsWords_x2_32 (w : Nat) : clsWords cls_x2_32 w = 4 := by rfl
theorem clsWords_f8_16 (w : Nat) : clsWords cls_f8_16 w = 2 := by rfl
theorem clsWords_f8_32 (w : Nat) : clsWords cls_f8_32 w = 2 := by rfl

/-! ## Classification reads past word 0 only for the VOP3PX2 pair and dense F8F6F4 MFMA -/

theorem tableEntry_of_isX2 {w0 w2 : Nat} (h : isX2 w0 w2 = true) :
    tableEntry w0 = .x2prefix := by
  simp only [isX2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩ := h
  unfold tableEntry
  rw [h1, primary_423]
  show (subTables.getD 7 default).ents.getD
    (field w0 (subTables.getD 7 default).off (subTables.getD 7 default).width) .inv = .x2prefix
  rw [subTable7_off, subTable7_width, h2, subTable7_44]

theorem isX2_eq_false {w0 : Nat} (h : tableEntry w0 ≠ .x2prefix) (w2 : Nat) :
    isX2 w0 w2 = false := by
  cases hx : isX2 w0 w2
  · rfl
  · exact absurd (tableEntry_of_isX2 hx) h

theorem f8Suffix_ok {w0 w1 k : Nat} (h : f8Suffix w0 w1 = .ok k) :
    k = cls_f8_16 ∨ k = cls_f8_32 := by
  unfold f8Suffix at h
  repeat' split at h
  all_goals (cases h <;> simp)

theorem classifyX2_ok {w0 w1 w2 w3 k : Nat} (h : classifyX2 w0 w1 w2 w3 = .ok k) :
    k = cls_x2_16 ∨ k = cls_x2_32 := by
  unfold classifyX2 at h
  repeat' split at h
  all_goals (cases h <;> simp)

theorem classify_x2prefix {w0 w1 w2 w3 k : Nat} (he : tableEntry w0 = .x2prefix)
    (h : classify w0 w1 w2 w3 = .ok k) : k = cls_x2_16 ∨ k = cls_x2_32 := by
  unfold classify at h
  split at h
  · exact classifyX2_ok h
  · rw [he] at h
    cases h

theorem classify_f8suffix {w0 : Nat} (he : tableEntry w0 = .f8suffix) (w1 w2 w3 : Nat) :
    classify w0 w1 w2 w3 = f8Suffix w0 w1 := by
  simp [classify, isX2_eq_false (by rw [he]; simp) w2, he, entryResult]

theorem classify_other {w0 : Nat} (hx : tableEntry w0 ≠ .x2prefix)
    (hf : tableEntry w0 ≠ .f8suffix) (w1 w2 w3 w1' w2' w3' : Nat) :
    classify w0 w1 w2 w3 = classify w0 w1' w2' w3' := by
  simp only [classify, isX2_eq_false hx, Bool.false_eq_true, ite_false]
  generalize tableEntry w0 = e at hf
  cases e <;> first | rfl | exact absurd rfl hf

/-- The size of a class found from word 0 and words after it: when the classification read
word `j > 0`, the instruction has more than `j` words. -/
theorem classify_size {w0 w1 w2 w3 k : Nat} (h : classify w0 w1 w2 w3 = .ok k) :
    (tableEntry w0 = .x2prefix ∧ clsWords k w0 = 4) ∨
    (tableEntry w0 = .f8suffix ∧ clsWords k w0 = 2) ∨
    (tableEntry w0 ≠ .x2prefix ∧ tableEntry w0 ≠ .f8suffix) := by
  by_cases hx : tableEntry w0 = .x2prefix
  · rcases classify_x2prefix hx h with rfl | rfl
    · exact .inl ⟨hx, clsWords_x2_16 w0⟩
    · exact .inl ⟨hx, clsWords_x2_32 w0⟩
  · by_cases hf : tableEntry w0 = .f8suffix
    · rw [classify_f8suffix hf] at h
      rcases f8Suffix_ok h with rfl | rfl
      · exact .inr (.inl ⟨hf, clsWords_f8_16 w0⟩)
      · exact .inr (.inl ⟨hf, clsWords_f8_32 w0⟩)
    · exact .inr (.inr ⟨hx, hf⟩)

/-! ## Windows -/

theorem wordAt_congr {ws ws' : Array (BitVec 32)} {n j : Nat}
    (h : ws'.toList.take n = ws.toList.take n) (hj : j < n) : wordAt ws' j = wordAt ws j := by
  have := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_take, hj, ite_true, Array.getElem?_toList] at this
  simp only [wordAt, Array.getD_eq_getD_getElem?, this]

theorem size_of_take {ws ws' : Array (BitVec 32)} {n : Nat}
    (h : ws'.toList.take n = ws.toList.take n) (hn : n ≤ ws.size) : n ≤ ws'.size := by
  have := congrArg List.length h
  simp only [List.length_take, Array.length_toList] at this
  omega

/-- A successful window decode: the class from `classify`, its size, a successful build on the
instruction's own words, and the size checks. -/
theorem decodeWindow_ok {ws : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decodeWindow ws = .ok (i, n)) :
    ∃ k st, classify (wordAt ws 0) (wordAt ws 1) (wordAt ws 2) (wordAt ws 3) = .ok k ∧
      n = clsWords k (wordAt ws 0) ∧ build k (ofWords (ws.toList.take n)) = .ok st ∧
      0 < n ∧ n ≤ maxWords ∧ n ≤ ws.size ∧
      i = { cls := k, words := (ws.toList.take n).toArray } := by
  unfold decodeWindow at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i k hk
  dsimp only at h
  split at h
  · cases h
  rename_i st hb
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2
  cases h
  exact ⟨k, st, hk, rfl, hb, by omega, by omega, by omega, rfl⟩

theorem decodeWindow_of {ws : Array (BitVec 32)} {k : Nat} {st : St}
    (hk : classify (wordAt ws 0) (wordAt ws 1) (wordAt ws 2) (wordAt ws 3) = .ok k)
    (hb : build k (ofWords (ws.toList.take (clsWords k (wordAt ws 0)))) = .ok st)
    (h0 : 0 < clsWords k (wordAt ws 0)) (h4 : clsWords k (wordAt ws 0) ≤ maxWords)
    (hs : clsWords k (wordAt ws 0) ≤ ws.size) :
    decodeWindow ws = .ok ({ cls := k, words := (ws.toList.take (clsWords k (wordAt ws 0))).toArray },
      clsWords k (wordAt ws 0)) := by
  have hn : ¬ ws.size = 0 := by omega
  have hc : ¬ (clsWords k (wordAt ws 0) = 0 ∨ maxWords < clsWords k (wordAt ws 0)) := by omega
  have ht : ¬ ws.size < clsWords k (wordAt ws 0) := by omega
  simp only [decodeWindow, hn, hk, hb, hc, ht, ite_false]

/-- Window decoding depends only on the consumed words. -/
theorem decodeWindow_congr {ws ws' : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decodeWindow ws = .ok (i, n)) (h' : ws'.toList.take n = ws.toList.take n) :
    decodeWindow ws' = .ok (i, n) := by
  obtain ⟨k, st, hk, rfl, hb, h0, h4, hs, rfl⟩ := decodeWindow_ok h
  have w0 : wordAt ws' 0 = wordAt ws 0 := wordAt_congr h' h0
  have hk' : classify (wordAt ws' 0) (wordAt ws' 1) (wordAt ws' 2) (wordAt ws' 3) = .ok k := by
    rw [w0]
    rcases classify_size hk with ⟨_, h4'⟩ | ⟨hf, h2'⟩ | ⟨hx, hf⟩
    · rw [wordAt_congr h' (by omega : 1 < _), wordAt_congr h' (by omega : 2 < _),
        wordAt_congr h' (by omega : 3 < _)]
      exact hk
    · rw [classify_f8suffix hf] at hk ⊢
      rw [wordAt_congr h' (by omega : 1 < _)]
      exact hk
    · rw [classify_other hx hf _ _ _ (wordAt ws 1) (wordAt ws 2) (wordAt ws 3)]
      exact hk
  have := decodeWindow_of (st := st) hk' (by rw [w0, h']; exact hb) (by rw [w0]; omega)
    (by rw [w0]; omega) (by rw [w0]; exact size_of_take h' hs)
  rw [w0, h'] at this
  exact this

/-! ## V2 laws of `decode` and `encode` -/

theorem decode_eq_some {ws : Array (BitVec 32)} {r : DecodedInst × Nat} :
    decode ws = some r ↔ decodeWindow ws = .ok r := by
  unfold decode
  cases decodeWindow ws <;> simp

/-- Consumed length and the reverse law: a successful decode consumes `0 < n ≤ maxWords` words,
all present in the input, and the instruction's encoding is exactly that prefix. -/
theorem decode_consumed {ws : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode ws = some (i, n)) :
    0 < n ∧ n ≤ maxWords ∧ n ≤ ws.size ∧ i.words.size = n ∧
      (encode i).toList = ws.toList.take n := by
  obtain ⟨k, st, _, _, _, h0, h4, hs, rfl⟩ := decodeWindow_ok (decode_eq_some.mp h)
  refine ⟨h0, h4, hs, ?_, ?_⟩
  · simp only [List.size_toArray, List.length_take, Array.length_toList]
    omega
  · simp [encode]

/-- The instruction size is `clsWords` of its class and word 0. -/
theorem decode_size {ws : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode ws = some (i, n)) : n = clsWords i.cls (wordAt ws 0) := by
  obtain ⟨k, st, _, hn, _, _, _, _, rfl⟩ := decodeWindow_ok (decode_eq_some.mp h)
  exact hn

/-- Suffix independence: any input with the same first `n` words decodes the same. -/
theorem decode_congr {ws ws' : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode ws = some (i, n)) (h' : ws'.toList.take n = ws.toList.take n) :
    decode ws' = some (i, n) :=
  decode_eq_some.mpr (decodeWindow_congr (decode_eq_some.mp h) h')

/-- Suffix independence: appending words after a decoded input does not change the result. -/
theorem decode_append {ws : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode ws = some (i, n)) (rest : Array (BitVec 32)) :
    decode (ws ++ rest) = some (i, n) := by
  have hs := (decode_consumed h).2.2.1
  refine decode_congr h ?_
  rw [Array.toList_append, List.take_append_of_le_length (by simpa using hs)]

/-- An instruction is valid (canonical) when some input decodes to it. -/
def DecodedInst.Valid (i : DecodedInst) : Prop := ∃ ws n, decode ws = some (i, n)

/-- Round trip: a valid instruction decodes back from its own encoding. -/
theorem decode_encode {i : DecodedInst} (hv : i.Valid) :
    decode (encode i) = some (i, i.words.size) := by
  obtain ⟨ws, n, h⟩ := hv
  obtain ⟨_, _, _, hsz, henc⟩ := decode_consumed h
  rw [hsz]
  refine decode_congr h ?_
  rw [henc, List.take_take, Nat.min_self]

/-- Round trip with trailing words. -/
theorem decode_encode_append {i : DecodedInst} (hv : i.Valid) (rest : Array (BitVec 32)) :
    decode (encode i ++ rest) = some (i, i.words.size) :=
  decode_append (decode_encode hv) rest

/-- The encoder is injective on valid instructions. -/
theorem encode_injective {i j : DecodedInst} (hi : i.Valid) (hj : j.Valid)
    (h : encode i = encode j) : i = j := by
  have a := decode_encode hi
  have b := decode_encode hj
  rw [h, b] at a
  exact (Prod.mk.inj (Option.some.inj a)).1.symm

/-- Short-input failure: an input that agrees with a decoded input on fewer words than the
instruction consumed does not decode. -/
theorem decode_short {ws ws' : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode ws = some (i, n)) (hm : ws'.size < n)
    (hp : ws'.toList = ws.toList.take ws'.size) : decode ws' = none := by
  cases hd : decode ws' with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨i', n'⟩ := r
    obtain ⟨k, st, hk, rfl, -, h0, -, hs, -⟩ := decodeWindow_ok (decode_eq_some.mp h)
    obtain ⟨k', st', hk', rfl, -, h0', -, hs', -⟩ := decodeWindow_ok (decode_eq_some.mp hd)
    have ht : ws'.toList.take ws'.size = ws.toList.take ws'.size := by
      rw [hp, List.take_take, Nat.min_self]
    have w0 : wordAt ws' 0 = wordAt ws 0 := wordAt_congr ht (by omega)
    rw [w0] at hk' hs'
    rcases classify_size hk with ⟨hx, h4⟩ | ⟨hf, h2⟩ | ⟨hx, hf⟩
    · rcases classify_size hk' with ⟨_, h4'⟩ | ⟨hf', _⟩ | ⟨hx', _⟩
      · omega
      · rw [hx] at hf'; cases hf'
      · exact hx' hx
    · rcases classify_size hk' with ⟨hx', _⟩ | ⟨_, h2'⟩ | ⟨_, hf'⟩
      · rw [hf] at hx'; cases hx'
      · omega
      · exact hf' hf
    · rw [classify_other hx hf _ _ _ (wordAt ws 1) (wordAt ws 2) (wordAt ws 3), hk] at hk'
      cases hk'
      omega

/-- Short-input failure: every proper prefix of a decoded input fails to decode. -/
theorem decode_take {ws : Array (BitVec 32)} {i : DecodedInst} {n m : Nat}
    (h : decode ws = some (i, n)) (hm : m < n) : decode (ws.extract 0 m) = none := by
  have hs := (decode_consumed h).2.2.1
  refine decode_short h (by simp; omega) ?_
  simp

end RjIsa.Decode
