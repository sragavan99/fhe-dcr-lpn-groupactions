module

public import LevelledHE.Defs.SE.LevelledHybrids
public import LevelledHE.Lib.GRead.Dictionary

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open LevelledHE.SE

theorem length_chainPositions (J M : ℕ) :
    (chainPositions J M).length = 1 + (M - 1) * J := by
  have h (ks : List ℕ) :
      (ks.flatMap fun k => (List.range J).map (.table k : ℕ → ChainPosition)).length =
        ks.length * J := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
  simp [chainPositions, h, Nat.add_comm]

theorem table_mem_chainPositions (J M k i : ℕ) :
    ChainPosition.table k i ∈ chainPositions J M ↔ k + 1 < M ∧ i < J := by
  simp only [chainPositions, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap,
    List.mem_range, List.mem_map, ChainPosition.table.injEq]
  constructor
  · rintro ⟨k', hk', i', hi', rfl, rfl⟩
    omega
  · rintro ⟨hk, hi⟩
    exact ⟨k, by omega, i, hi, rfl, rfl⟩

theorem keyIndex_lt_of_mem_chainPositions {J M : ℕ} (hM : 0 < M) {s : ChainPosition}
    (hs : s ∈ chainPositions J M) : s.keyIndex < M := by
  cases s with
  | challenge => exact hM
  | table k i => exact ((table_mem_chainPositions J M k i).mp hs).1

theorem length_dictionaryList (π : SE.TransitionParams) :
    (SE.dictionaryList π).length = SE.numMonomials π := by
  unfold SE.dictionaryList P2.monomialDictionaryList SE.numMonomials
  rw [Finset.length_sort, GRead.card_monomialDictionary]

/-- The rows of the evaluation key retain their original grouping after the
challenge has been prepended to the flattened list. -/
theorem assembleChainView_cons_flatten (p : SE.SchemeParams) (L N g : ℕ)
    (powers : List ℕ) (c : SE.Pair) (rows : List (List SE.Pair))
    (hrows : rows.length = p.M L - 1) (hwidth : ∀ row ∈ rows, row.length = p.J) :
    assembleChainView p L N g powers (c :: rows.flatten) =
      (publicKeyWord p.t ⟨N, g, powers.headD 0⟩,
        evalKeyWord p.t ⟨L, N, g, powers, rows⟩, pairWord p.t c) := by
  have hrow (j : ℕ) (rs : List (List SE.Pair)) (hj : j < rs.length)
      (hw : ∀ row ∈ rs, row.length = p.J) :
      (rs.flatten.drop (j * p.J)).take p.J = rs[j] := by
    induction j generalizing rs with
    | zero =>
      cases rs with
      | nil => simp at hj
      | cons r rs =>
        have h := hw r (by simp)
        simpa only [List.flatten_cons, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero, ← h]
          using (List.take_left (l₁ := r) (l₂ := rs.flatten))
    | succ j ih =>
      cases rs with
      | nil => simp at hj
      | cons r rs =>
        have h := hw r (by simp)
        rw [List.getElem_cons_succ, List.flatten_cons, Nat.succ_mul, Nat.add_comm (j * p.J),
          ← List.drop_drop, List.drop_left' h]
        exact ih rs (by simpa using hj) (fun row hr => hw row (by simp [hr]))
  have hmap : ((List.range (p.M L - 1)).map fun k =>
      (rows.flatten.drop (k * p.J)).take p.J) = rows := by
    apply List.ext_getElem
    · simpa using hrows.symm
    · intro i hi hi'
      rw [List.getElem_map, List.getElem_range]
      exact hrow i rows hi' hwidth
  simp only [assembleChainView, Nat.add_comm 1, List.drop_succ_cons, List.headD_cons, hmap]

end LevelledHE.Lib.SESecurity

end
