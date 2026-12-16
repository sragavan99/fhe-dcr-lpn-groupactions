module

public import LevelledHE.Defs.G.Gate
import LevelledHE.Lib.GRead.Dictionary
import LevelledHE.Lib.GRead.MultilinearEval
import Mathlib.Combinatorics.Colex

/-! # Dictionary masks for bounded sparse polynomials -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std

private theorem monomialMask_eq_sum {b : ℕ} (s : Finset (Fin b)) :
    monomialMask s = ∑ i ∈ s, 2 ^ i.val := by
  rw [monomialMask, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

private theorem mask_bitIndices {b : ℕ} (s : Finset (Fin b)) :
    (monomialMask s).bitIndices.toFinset = s.map Fin.valEmbedding := by
  have h := Finset.sum_map s Fin.valEmbedding (fun i => (2 : ℕ) ^ i)
  change (∑ i ∈ s.map Fin.valEmbedding, 2 ^ i) = ∑ i ∈ s, 2 ^ i.val at h
  rw [monomialMask_eq_sum, ← h, Finset.toFinset_bitIndices_sum_two_pow]

private theorem monomialMask_injective (b : ℕ) :
    Function.Injective (monomialMask (b := b)) := by
  intro s t h
  have h' := congrArg (fun n => n.bitIndices.toFinset) h
  simp only [mask_bitIndices] at h'
  exact Finset.map_injective _ h'

private def maskMonomial (b m : ℕ) : Finset (Fin b) :=
  Finset.univ.filter (fun i => m.testBit i.val)

private theorem bitIndices_maskMonomial {b m : ℕ} (hm : m < 2 ^ b) :
    (maskMonomial b m).map Fin.valEmbedding = m.bitIndices.toFinset := by
  ext k
  simp only [Finset.mem_map, Fin.valEmbedding_apply, maskMonomial, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hk
    have hkb : k < b := by
      by_contra! h
      have hl : m < 2 ^ k := hm.trans_le (Nat.pow_le_pow_right (by decide) h)
      simp only [Nat.testBit_lt_two_pow hl, Bool.false_eq_true] at hk
    exact ⟨⟨k, hkb⟩, hk, rfl⟩

private theorem monomialMask_maskMonomial {b m : ℕ} (hm : m < 2 ^ b) :
    monomialMask (maskMonomial b m) = m := by
  have h := Finset.sum_map (maskMonomial b m) Fin.valEmbedding (fun i => (2 : ℕ) ^ i)
  change (∑ i ∈ (maskMonomial b m).map Fin.valEmbedding, 2 ^ i) =
    ∑ i ∈ maskMonomial b m, 2 ^ i.val at h
  rw [monomialMask_eq_sum, ← h, bitIndices_maskMonomial hm, Finset.sum_toFinset_bitIndices_two_pow]

private theorem keys_subset_dictionary {R : Type} {b d : ℕ} (P : MultilinearPolynomial R)
    (hP : P.Bounded b d) :
    P.keys.toFinset ⊆ (P2.monomialDictionary b d).image monomialMask := by
  intro m hm
  obtain ⟨hb, hd⟩ := bounded_iff.mp hP m (TreeMap.mem_keys.mp (List.mem_toFinset.mp hm))
  refine Finset.mem_image.mpr ⟨maskMonomial b m, mem_monomialDictionary.mpr ?_,
    monomialMask_maskMonomial hb⟩
  rw [← Finset.card_map (f := Fin.valEmbedding), bitIndices_maskMonomial hb]
  exact hd

private theorem dictionary_card_upper (b d : ℕ) : (P2.monomialDictionary b d).card ≤ (b + 1) ^ d := by
  let encode : P2.monomialDictionary b d → Fin d → Option (Fin b) :=
    fun m i => (m.val.sort)[i.val]?
  have hinj : Function.Injective encode := by
    intro m n he
    apply Subtype.ext
    have hs : m.val.sort = n.val.sort := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < d
      · exact congrFun he ⟨i, hi⟩
      · have hm : m.val.card ≤ d := mem_monomialDictionary.mp m.property
        have hn : n.val.card ≤ d := mem_monomialDictionary.mp n.property
        rw [List.getElem?_eq_none (by simpa using (show m.val.card ≤ i by omega)),
          List.getElem?_eq_none (by simpa using (show n.val.card ≤ i by omega))]
    simpa using congrArg List.toFinset hs
  simpa using Fintype.card_le_of_injective encode hinj

/-- Encode every sparse key as a padded list of at most `degree` variable indices. -/
theorem bounded_size_upper {R : Type} {b degree : ℕ} (P : MultilinearPolynomial R)
    (hP : P.Bounded b degree) : P.size ≤ (b + 1) ^ degree := by
  rw [← TreeMap.length_keys, ← List.toFinset_card_of_nodup P.nodup_keys]
  exact (Finset.card_le_card (keys_subset_dictionary P hP)).trans
    (Finset.card_image_le.trans (dictionary_card_upper b degree))

/-- Every polynomial supported on the grid's public dictionary has at most `J` entries. -/
theorem bounded_size_le_J {R : Type} (p : Grid) (P : MultilinearPolynomial R)
    (hP : P.Bounded p.b p.g) : P.size ≤ p.J := by
  rw [← TreeMap.length_keys, ← List.toFinset_card_of_nodup P.nodup_keys, Grid.J,
    ← card_monomialDictionary]
  exact (Finset.card_le_card (keys_subset_dictionary P hP)).trans Finset.card_image_le

/-- Evaluating a bounded sparse polynomial agrees with reading its coefficients in dictionary order. -/
theorem dictionaryValue_eq_eval (p : Grid) (P : MultilinearPolynomial ℚ)
    (hP : P.Bounded p.b p.g) (actor : ℕ) :
    dictionaryValue p (fun i => P.getD (monomialMask (p.dictionaryList.get i)) 0) actor =
      P.eval actor := by
  rw [eval_eq_sum_of_subset P actor (keys_subset_dictionary P hP),
    Finset.sum_image (monomialMask_injective p.b).injOn]
  let evaluate := fun I : Finset (Fin p.b) =>
    if monomialMask I &&& actor = monomialMask I then P.getD (monomialMask I) 0 else 0
  change (List.ofFn fun i => evaluate (p.dictionaryList.get i)).sum =
    ∑ i ∈ P2.monomialDictionary p.b p.g, evaluate i
  rw [show (List.ofFn fun i => evaluate (p.dictionaryList.get i)) =
    p.dictionaryList.map evaluate by
      change List.ofFn (evaluate ∘ p.dictionaryList.get) = _
      rw [← List.map_ofFn, List.ofFn_get]]
  rw [Grid.dictionaryList, P2.monomialDictionaryList,
    ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

end LevelledHE.Lib.GInfraAlt
end
