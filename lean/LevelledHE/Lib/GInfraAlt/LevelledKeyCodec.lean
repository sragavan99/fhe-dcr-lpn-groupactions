module

public import LevelledHE.Defs.G.LevelledKeys
import LevelledHE.Lib.GCycle.Codec
import LevelledHE.Sanity.P2.LevelledCodecs

/-! # Round trips for the fixed-width evaluation key -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G Cslib Cslib.Encoding

private theorem natOfBits_encNat (n : ℕ) : natOfBits (encNat n) = n := by
  have same (word : List Bool) : Turing.MultiTapeTM.ofBits word = natOfBits word := by
    have h := Turing.MultiTapeTM.ofBits_ofFn (fun i : Fin word.length => word[i.val])
    rw [List.ofFn_getElem, BitString.val_equivFin_eq_ofBits] at h
    exact h
  rw [← same, Turing.MultiTapeTM.ofBits_encNat]

private theorem pointBits_pos {b : ℕ} (D : GroupAction b) : 0 < D.pointBits := by
  have hinj : Function.Injective (fun a : D.Group => D.pointEncoding (D.act a D.basePoint)) :=
    D.pointEncoding.injective.comp (D.act_bijective D.basePoint).1
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  by_contra! h
  have hz : D.pointBits = 0 := by omega
  rw [hz, pow_zero] at hcard
  exact (not_lt_of_ge hcard) D.orderPrime.one_lt

private theorem length_blocks {n width : ℕ} (words : Fin n → List Bool)
    (hlen : ∀ i, (words i).length = width) :
    ((List.finRange n).flatMap words).length = n * width := by
  have h (indices : List (Fin n)) : (indices.flatMap words).length = indices.length * width := by
    induction indices with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, hlen, ih, List.length_cons, Nat.succ_mul]
      exact Nat.add_comm _ _
  simpa only [List.length_finRange] using h (List.finRange n)

private theorem block_bit {n width : ℕ} (words : Fin n → List Bool)
    (hlen : ∀ i, (words i).length = width) (i : Fin n) {k : ℕ} (hk : k < width) :
    ((List.finRange n).flatMap words)[i.val * width + k]? = (words i)[k]? := by
  rw [List.getElem?_flatMap_mul_add _ _ width (fun j _ => hlen j) (by simp) hk,
    List.getElem_finRange]
  rfl

private theorem within_block {i n k width : ℕ} (hi : i < n) (hk : k < width) :
    i * width + k < n * width := by
  calc
    _ < (i + 1) * width := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right width hi

private theorem readPair_eq {width start : ℕ} (payload first second : List Bool)
    (hfirst : first.length = width)
    (h : ∀ k < 2 * width, payload[start + k]? = (first ++ second)[k]?) :
    ((fun k : Fin width => payload[start + k.val]?.getD false),
      (fun k : Fin width => payload[start + width + k.val]?.getD false)) =
    ((fun k : Fin width => first[k.val]?.getD false),
      (fun k : Fin width => second[k.val]?.getD false)) := by
  congr 1
  · funext k
    rw [h k.val (by have := k.isLt; omega), List.getElem?_append_left (hfirst ▸ k.isLt)]
  · funext k
    rw [Nat.add_assoc, h (width + k.val) (by have := k.isLt; omega),
      List.getElem?_append_right (by omega), hfirst, Nat.add_sub_cancel_left]

/-- A key whose point words have the public width decodes to the corresponding registers.
This also applies to keys carrying arbitrary raw point words of that width. -/
theorem readLevelledEvalKey_of_lengths {b L J : ℕ} {X : Type} (D : GroupAction b)
    (encode : X → List Bool) (key : LevelledKeyData L J X)
    (hlevels : ∀ i, (encode (key.levels i).1).length = D.pointBits ∧
      (encode (key.levels i).2).length = D.pointBits)
    (hpairs : ∀ i j, (encode (key.pairs i j).1).length = D.pointBits ∧
      (encode (key.pairs i j).2).length = D.pointBits) :
    let read := fun (x : X) (k : Fin D.pointBits) => (encode x)[k.val]?.getD false
    readLevelledEvalKey b J (levelledEvalKeyWord D.pp encode key) =
      some ⟨D.pp, ⟨D.order, D.pointBits, D.pointWord D.basePoint⟩, L,
        ⟨fun i => (read (key.levels i).1, read (key.levels i).2),
          fun i j => (read (key.pairs i j).1, read (key.pairs i j).2)⟩⟩ := by
  let width := D.pointBits
  let levels := fun i => encode (key.levels i).1 ++ encode (key.levels i).2
  let pairs := fun i j => encode (key.pairs i j).1 ++ encode (key.pairs i j).2
  let rows := fun i => (List.finRange J).flatMap (pairs i)
  let levelWords := (List.finRange (L + 1)).flatMap levels
  let pairWords := (List.finRange L).flatMap rows
  let payload := levelWords ++ pairWords
  have hl (i : Fin (L + 1)) : (levels i).length = 2 * width := by
    simp only [levels, List.length_append, (hlevels i).1, (hlevels i).2, width, two_mul]
  have hp (i : Fin L) (j : Fin J) : (pairs i j).length = 2 * width := by
    simp only [pairs, List.length_append, (hpairs i j).1, (hpairs i j).2, width, two_mul]
  have hr (i : Fin L) : (rows i).length = J * (2 * width) := length_blocks (pairs i) (hp i)
  have hls : levelWords.length = (L + 1) * (2 * width) := length_blocks levels hl
  have hps : pairWords.length = L * (J * (2 * width)) := length_blocks rows hr
  have hlen : payload.length = 2 * width * (L + 1 + L * J) := by
    simp only [payload, List.length_append, hls, hps]
    ring
  have hlevelBit (i : Fin (L + 1)) (k : ℕ) (hk : k < 2 * width) :
      payload[2 * width * i.val + k]? = (levels i)[k]? := by
    rw [show 2 * width * i.val = i.val * (2 * width) by ac_rfl]
    have hb : i.val * (2 * width) + k < levelWords.length :=
      hls ▸ within_block i.isLt hk
    dsimp only [payload]
    rw [List.getElem?_append_left hb]
    exact block_bit levels hl i hk
  have hpairBit (i : Fin L) (j : Fin J) (k : ℕ) (hk : k < 2 * width) :
      payload[2 * width * (L + 1 + i.val * J + j.val) + k]? = (pairs i j)[k]? := by
    rw [show 2 * width * (L + 1 + i.val * J + j.val) + k =
      (L + 1) * (2 * width) + (i.val * (J * (2 * width)) + (j.val * (2 * width) + k)) by ring]
    dsimp only [payload]
    rw [List.getElem?_append_right (by rw [hls]; omega), hls, Nat.add_sub_cancel_left]
    rw [block_bit rows hr i (within_block j.isLt hk)]
    exact block_bit (pairs i) (hp i) j hk
  have hword : levelledEvalKeyWord D.pp encode key = delimit D.pp ++ delimit (encNat L) ++ payload := by
    simp only [levelledEvalKeyWord, payload, levelWords, pairWords, rows, levels, pairs, List.append_assoc]
  rw [hword]
  simp only [List.append_assoc, readLevelledEvalKey, GCycle.readFrame_delimit_append,
    Bind.bind, Option.bind, Sanity.P2.LevelledCodecs.decodeActionDescription_pp,
    natOfBits_encNat, true_and, pointBits_pos D, hlen, width, ite_true]
  rw [natOfBits_encNat]
  apply congrArg some
  apply congrArg (RawLevelledKey.mk D.pp ⟨D.order, D.pointBits, D.pointWord D.basePoint⟩ L)
  rw [LevelledKeyData.mk.injEq]
  constructor
  · funext i
    exact readPair_eq payload _ _ (hlevels i).1 (hlevelBit i)
  · funext i j
    exact readPair_eq payload _ _ (hpairs i j).1 (hpairBit i j)

/-- The depth frame records the encoded depth for any key with the prescribed widths. -/
theorem readLevelledEvalKey_depth_of_lengths {b L J : ℕ} {X : Type} (D : GroupAction b)
    (encode : X → List Bool) (key : LevelledKeyData L J X)
    (hlevels : ∀ i, (encode (key.levels i).1).length = D.pointBits ∧
      (encode (key.levels i).2).length = D.pointBits)
    (hpairs : ∀ i j, (encode (key.pairs i j).1).length = D.pointBits ∧
      (encode (key.pairs i j).2).length = D.pointBits) :
    (readLevelledEvalKey b J (levelledEvalKeyWord D.pp encode key)).map RawLevelledKey.depth =
      some L := by
  rw [readLevelledEvalKey_of_lengths D encode key hlevels hpairs]
  rfl

/-- The evaluator's key parser recovers the canonical registers of a well-formed key. -/
theorem readLevelledEvalKey_words {p : Params} {L : ℕ} {D : GroupAction p.b}
    (key : WellFormedLevelledKey p L D) :
    readLevelledEvalKey p.b p.dictionaryList.length key.words.evalKey =
      some ⟨D.pp, ⟨D.order, D.pointBits, D.pointWord D.basePoint⟩, L,
        ⟨fun i => encodePointPair D (key.data.levels i),
          fun i j => encodePointPair D (key.data.pairs i j)⟩⟩ := by
  change readLevelledEvalKey _ _ (levelledEvalKeyWord D.pp D.pointWord key.data) = _
  rw [readLevelledEvalKey_of_lengths D D.pointWord key.data
    (fun _ => ⟨List.length_ofFn, List.length_ofFn⟩)
    (fun _ _ => ⟨List.length_ofFn, List.length_ofFn⟩)]
  simp only [P2.GroupAction.pointWord, P2.encodePointPair, List.getElem?_ofFn, Fin.isLt, dite_true,
    Option.getD_some, Fin.eta]

end LevelledHE.Lib.GInfraAlt
end
