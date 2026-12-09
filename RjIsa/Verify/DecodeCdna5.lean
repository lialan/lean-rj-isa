-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Decode
import RjIsa.Decode.Cdna5.Core

/-!
# V2: decoder and encoder laws (gfx1250 / gfx1251)

The gfx950 V2 laws (`RjIsa/Verify/Decode.lean`) for the cdna5 decoder
(`RjIsa.Decode.Cdna5.decode feats`), for every target feature mask `feats`:

* `decode_consumed`: a successful decode consumes `0 < n ≤ maxWords` words, all present in the
  input, and the instruction's encoding is exactly that prefix (the reverse law);
* `decode_congr`, `decode_append`: the result depends only on the consumed prefix (suffix
  independence);
* `decode_encode`, `decode_encode_append`: every decoded (canonical) instruction decodes back
  from its own encoding, alone or followed by any words; `encode_injective` follows;
* `decode_short`, `decode_take`: every proper prefix of a consumed encoding fails to decode.

The cdna5 size rule reads the encoding struct (`baseWords` words, at most the instruction's
size, `baseWords_le_clsWords`); classification reads words after word 0 only for the WMMA-scale
prefix, whose class is the 4-word pair (`classify_size`, checked by `rfl` against the generated
tables).
-/

namespace RjIsa.Decode.Cdna5
open RjIsa.Decode.Cdna5.Gen

set_option maxRecDepth 100000

/-! ## Decode-table facts -/

/-- The WMMA-scale pair is the hand-ported 16-byte class. -/
theorem clsOf_wmma_special : (clsOf cls_wmma).special = 2 := by rfl

theorem clsWords_wmma (w : Nat) : clsWords cls_wmma w = 4 := by
  unfold clsWords
  rw [clsOf_wmma_special]
  rfl

/-! ## Classification reads past word 0 only for the WMMA-scale pair -/

theorem wmmaClassify_ok {w0 w1 w2 w3 k : Nat} (h : wmmaClassify w0 w1 w2 w3 = .ok k) :
    k = cls_wmma := by
  unfold wmmaClassify at h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem classify_wmma {w0 w1 w2 w3 k : Nat} (he : tableEntry w0 = .wmma)
    (h : classify w0 w1 w2 w3 = .ok k) : k = cls_wmma := by
  unfold classify at h
  rw [he] at h
  exact wmmaClassify_ok h

theorem classify_other {w0 : Nat} (hw : tableEntry w0 ≠ .wmma) (w1 w2 w3 w1' w2' w3' : Nat) :
    classify w0 w1 w2 w3 = classify w0 w1' w2' w3' := by
  unfold classify
  generalize tableEntry w0 = e at hw
  cases e <;> first | rfl | exact absurd rfl hw

/-- Classification reads words after word 0 only for the WMMA-scale prefix, whose class is the
4-word pair. -/
theorem classify_size {w0 w1 w2 w3 k : Nat} (h : classify w0 w1 w2 w3 = .ok k) :
    (tableEntry w0 = .wmma ∧ k = cls_wmma) ∨ tableEntry w0 ≠ .wmma := by
  by_cases hw : tableEntry w0 = .wmma
  · exact .inl ⟨hw, classify_wmma hw h⟩
  · exact .inr hw

/-! ## Windows -/

theorem take_of_take {l l' : List (BitVec 32)} {b n : Nat} (h : l'.take n = l.take n)
    (hb : b ≤ n) : l'.take b = l.take b := by
  have := congrArg (List.take b) h
  rwa [List.take_take, List.take_take, Nat.min_eq_left hb] at this

/-- A successful window decode: the class from `classify`, its size from the encoding struct's
words, a successful build on the instruction's own words, and the size checks. -/
theorem decodeWindow_ok {feats : Nat} {ws : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decodeWindow feats ws = .ok (i, n)) :
    ∃ k st, classify (wordAt ws 0) (wordAt ws 1) (wordAt ws 2) (wordAt ws 3) = .ok k ∧
      n = clsWords k (ofWords (ws.toList.take (baseWords k))) ∧
      build feats k (ofWords (ws.toList.take n)) = .ok st ∧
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

theorem decodeWindow_of {feats : Nat} {ws : Array (BitVec 32)} {k n : Nat} {st : St}
    (hk : classify (wordAt ws 0) (wordAt ws 1) (wordAt ws 2) (wordAt ws 3) = .ok k)
    (hn : clsWords k (ofWords (ws.toList.take (baseWords k))) = n)
    (hb : build feats k (ofWords (ws.toList.take n)) = .ok st)
    (h0 : 0 < n) (h4 : n ≤ maxWords) (hs : n ≤ ws.size) :
    decodeWindow feats ws = .ok ({ cls := k, words := (ws.toList.take n).toArray }, n) := by
  subst hn
  have hne : ¬ ws.size = 0 := by omega
  have hc : ¬ (clsWords k (ofWords (ws.toList.take (baseWords k))) = 0 ∨
      maxWords < clsWords k (ofWords (ws.toList.take (baseWords k)))) := by omega
  have ht : ¬ ws.size < clsWords k (ofWords (ws.toList.take (baseWords k))) := by omega
  simp only [decodeWindow, hne, hk, hb, hc, ht, ite_false]

/-- Window decoding depends only on the consumed words. -/
theorem decodeWindow_congr {feats : Nat} {ws ws' : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decodeWindow feats ws = .ok (i, n)) (h' : ws'.toList.take n = ws.toList.take n) :
    decodeWindow feats ws' = .ok (i, n) := by
  obtain ⟨k, st, hk, hn, hb, h0, h4, hs, rfl⟩ := decodeWindow_ok h
  have w0 : wordAt ws' 0 = wordAt ws 0 := wordAt_congr h' h0
  have hk' : classify (wordAt ws' 0) (wordAt ws' 1) (wordAt ws' 2) (wordAt ws' 3) = .ok k := by
    rw [w0]
    rcases classify_size hk with ⟨_, rfl⟩ | hw
    · have h4' : n = 4 := by rw [hn, clsWords_wmma]
      rw [wordAt_congr h' (by omega : 1 < n), wordAt_congr h' (by omega : 2 < n),
        wordAt_congr h' (by omega : 3 < n)]
      exact hk
    · rw [classify_other hw _ _ _ (wordAt ws 1) (wordAt ws 2) (wordAt ws 3)]
      exact hk
  have hbase : ws'.toList.take (baseWords k) = ws.toList.take (baseWords k) :=
    take_of_take h' (by rw [hn]; exact baseWords_le_clsWords _ _)
  have := decodeWindow_of hk' (by rw [hbase]; exact hn.symm) (by rw [h']; exact hb) h0 h4
    (size_of_take h' hs)
  rw [h'] at this
  exact this

/-! ## V2 laws of `decode` and `encode` -/

theorem decode_eq_some {feats : Nat} {ws : Array (BitVec 32)} {r : DecodedInst × Nat} :
    decode feats ws = some r ↔ decodeWindow feats ws = .ok r := by
  unfold decode
  cases decodeWindow feats ws <;> simp

/-- Consumed length and the reverse law: a successful decode consumes `0 < n ≤ maxWords` words,
all present in the input, and the instruction's encoding is exactly that prefix. -/
theorem decode_consumed {feats : Nat} {ws : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode feats ws = some (i, n)) :
    0 < n ∧ n ≤ maxWords ∧ n ≤ ws.size ∧ i.words.size = n ∧
      (encode i).toList = ws.toList.take n := by
  obtain ⟨k, st, _, _, _, h0, h4, hs, rfl⟩ := decodeWindow_ok (decode_eq_some.mp h)
  refine ⟨h0, h4, hs, ?_, ?_⟩
  · simp only [List.size_toArray, List.length_take, Array.length_toList]
    omega
  · simp [encode]

/-- The instruction size is `clsWords` of its class on the encoding struct's words. -/
theorem decode_size {feats : Nat} {ws : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode feats ws = some (i, n)) :
    n = clsWords i.cls (ofWords (ws.toList.take (baseWords i.cls))) := by
  obtain ⟨k, st, _, hn, _, _, _, _, rfl⟩ := decodeWindow_ok (decode_eq_some.mp h)
  exact hn

/-- Suffix independence: any input with the same first `n` words decodes the same. -/
theorem decode_congr {feats : Nat} {ws ws' : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode feats ws = some (i, n)) (h' : ws'.toList.take n = ws.toList.take n) :
    decode feats ws' = some (i, n) :=
  decode_eq_some.mpr (decodeWindow_congr (decode_eq_some.mp h) h')

/-- Suffix independence: appending words after a decoded input does not change the result. -/
theorem decode_append {feats : Nat} {ws : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode feats ws = some (i, n)) (rest : Array (BitVec 32)) :
    decode feats (ws ++ rest) = some (i, n) := by
  have hs := (decode_consumed h).2.2.1
  refine decode_congr h ?_
  rw [Array.toList_append, List.take_append_of_le_length (by simpa using hs)]

/-- An instruction is valid (canonical) for a feature mask when some input decodes to it. -/
def DecodedInst.Valid (feats : Nat) (i : DecodedInst) : Prop :=
  ∃ ws n, decode feats ws = some (i, n)

/-- Round trip: a valid instruction decodes back from its own encoding. -/
theorem decode_encode {feats : Nat} {i : DecodedInst} (hv : i.Valid feats) :
    decode feats (encode i) = some (i, i.words.size) := by
  obtain ⟨ws, n, h⟩ := hv
  obtain ⟨_, _, _, hsz, henc⟩ := decode_consumed h
  rw [hsz]
  refine decode_congr h ?_
  rw [henc, List.take_take, Nat.min_self]

/-- Round trip with trailing words. -/
theorem decode_encode_append {feats : Nat} {i : DecodedInst} (hv : i.Valid feats)
    (rest : Array (BitVec 32)) : decode feats (encode i ++ rest) = some (i, i.words.size) :=
  decode_append (decode_encode hv) rest

/-- The encoder is injective on valid instructions. -/
theorem encode_injective {feats : Nat} {i j : DecodedInst} (hi : i.Valid feats)
    (hj : j.Valid feats) (h : encode i = encode j) : i = j := by
  have a := decode_encode hi
  have b := decode_encode hj
  rw [h, b] at a
  exact (Prod.mk.inj (Option.some.inj a)).1.symm

/-- Short-input failure: an input that agrees with a decoded input on fewer words than the
instruction consumed does not decode. -/
theorem decode_short {feats : Nat} {ws ws' : Array (BitVec 32)} {i : DecodedInst} {n : Nat}
    (h : decode feats ws = some (i, n)) (hm : ws'.size < n)
    (hp : ws'.toList = ws.toList.take ws'.size) : decode feats ws' = none := by
  cases hd : decode feats ws' with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨i', n'⟩ := r
    obtain ⟨k, st, hk, hn, -, h0, -, hs, -⟩ := decodeWindow_ok (decode_eq_some.mp h)
    obtain ⟨k', st', hk', hn', -, h0', -, hs', -⟩ := decodeWindow_ok (decode_eq_some.mp hd)
    have ht : ws'.toList.take ws'.size = ws.toList.take ws'.size := by
      rw [hp, List.take_take, Nat.min_self]
    have w0 : wordAt ws' 0 = wordAt ws 0 := wordAt_congr ht (by omega)
    rw [w0] at hk'
    rcases classify_size hk with ⟨hw, rfl⟩ | hw
    · rcases classify_size hk' with ⟨_, rfl⟩ | hw'
      · rw [clsWords_wmma] at hn hn'
        omega
      · exact hw' hw
    · rw [classify_other hw _ _ _ (wordAt ws 1) (wordAt ws 2) (wordAt ws 3), hk] at hk'
      obtain rfl : k = k' := Except.ok.inj hk'
      by_cases hb : baseWords k ≤ ws'.size
      · rw [take_of_take ht hb, ← hn] at hn'
        omega
      · have := baseWords_le_clsWords k (ofWords (ws'.toList.take (baseWords k)))
        omega

/-- Short-input failure: every proper prefix of a decoded input fails to decode. -/
theorem decode_take {feats : Nat} {ws : Array (BitVec 32)} {i : DecodedInst} {n m : Nat}
    (h : decode feats ws = some (i, n)) (hm : m < n) : decode feats (ws.extract 0 m) = none := by
  have hs := (decode_consumed h).2.2.1
  refine decode_short h (by simp; omega) ?_
  simp

end RjIsa.Decode.Cdna5
