module

public import LevelledHE.Defs.G.Params
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace LevelledHE.Lib.GRead

open G

theorem mem_monomialDictionary {b d : ℕ} {m : Finset (Fin b)} :
    m ∈ P2.monomialDictionary b d ↔ m.card ≤ d := by
  rw [P2.monomialDictionary, Finset.mem_biUnion]
  simp only [Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (Nat.lt_succ_iff.mp hi).trans (min_le_left _ _)
  · intro hm
    refine ⟨m.card, Nat.lt_succ_iff.mpr (le_min hm ?_), rfl⟩
    simpa using (Finset.card_le_univ m)

theorem card_monomialDictionary (b d : ℕ) :
    (P2.monomialDictionary b d).card =
      ∑ i ∈ Finset.range (min b d + 1), b.choose i := by
  rw [P2.monomialDictionary, Nat.min_comm d b, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun m hi hj => hne
      ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

theorem dictionaryList_length (p : Grid) : p.dictionaryList.length = p.J := by
  exact (Finset.length_sort _).trans (card_monomialDictionary p.b p.g)

private theorem card_monomialDictionary_le (b d : ℕ) :
    (P2.monomialDictionary b d).card ≤ (b + 1) ^ d := by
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

theorem dictionaryCard_le (p : Grid) : p.J ≤ (p.b + 1) ^ p.g := by
  rw [Grid.J, ← card_monomialDictionary]
  exact card_monomialDictionary_le _ _

theorem dictionaryCard_pos (p : Grid) : 0 < p.J := by
  rw [Grid.J, ← card_monomialDictionary]
  exact Finset.card_pos.mpr ⟨∅, mem_monomialDictionary.mpr (by simp)⟩

theorem dictionary_le_two_pow (p : Grid) : p.J ≤ 2 ^ (p.j * p.g) := by
  calc
    p.J ≤ (p.b + 1) ^ p.g := dictionaryCard_le p
    _ ≤ (2 ^ p.j) ^ p.g := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := (pow_mul _ _ _).symm

theorem log_dictionary_le (p : Grid) : Real.logb 2 p.J ≤ (p.j * p.g : ℕ) := by
  have pos : (0 : ℝ) < p.J := by exact_mod_cast dictionaryCard_pos p
  have cmp : (p.J : ℝ) ≤ (2 : ℝ) ^ (p.j * p.g) := by
    exact_mod_cast dictionary_le_two_pow p
  calc
    Real.logb 2 p.J ≤ Real.logb 2 ((2 : ℝ) ^ (p.j * p.g)) :=
      Real.logb_le_logb_of_le (by norm_num) pos cmp
    _ = (p.j * p.g : ℕ) := by simp [Real.logb_pow]

theorem degree_closed_form (p : Grid) (i : ℕ) :
    p.j * p.degree i + (p.E + 1) =
      (p.E + 1) * (1 + 2 * p.lastPrime * p.j) ^ i := by
  induction i with
  | zero => simp [Grid.degree]
  | succ i ih =>
    rw [Grid.degree, pow_succ, ← mul_assoc, ← ih]
    ring

theorem kappa_closed_form (p : Grid) (i : ℕ) :
    p.kappa (i + 1) = (p.E + 1) * (1 + 2 * p.lastPrime * p.j) ^ i := by
  rw [Grid.kappa, Nat.add_sub_cancel]
  simpa only [Nat.mul_comm (p.degree i), Nat.add_comm (p.E + 1)] using degree_closed_form p i

theorem degree_closed_form_sub (p : Grid) (i : ℕ) :
    p.j * p.degree i = (p.E + 1) * ((1 + 2 * p.lastPrime * p.j) ^ i - 1) := by
  rw [Nat.mul_sub_left_distrib, mul_one, ← degree_closed_form, Nat.add_sub_cancel]

end LevelledHE.Lib.GRead

end
