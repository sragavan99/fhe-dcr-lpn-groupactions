module

public import LevelledHE.Sanity.G.PrimeGrid

/-! Small arithmetic checks for the two grids, recurrence, dictionary and lane counts. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Params

open LevelledHE.G

/-- Ceilings differ from floor square roots away from squares. -/
theorem square_ceiling : ceilSqrt 0 = 0 ∧ ceilSqrt 16 = 4 ∧ ceilSqrt 17 = 5 := by
  have hs16 : Nat.sqrt 16 = 4 := (Nat.eq_sqrt.mpr (by decide : 4 * 4 ≤ 16 ∧ 16 < (4 + 1) * (4 + 1))).symm
  have hs17 : Nat.sqrt 17 = 4 := (Nat.eq_sqrt.mpr (by decide : 4 * 4 ≤ 17 ∧ 17 < (4 + 1) * (4 + 1))).symm
  norm_num [ceilSqrt, hs16, hs17]

def grid : Grid := ⟨1⟩

private theorem grid_primes : grid.primes = [2, 3, 5, 7, 11, 13] := primes_one

/-- The first-grid primes are ordered, and the coefficient for 13 is the inverse of 2310. -/
theorem first_grid :
    grid.primes = [2, 3, 5, 7, 11, 13] ∧ grid.r = 6 ∧ grid.Q = 30030 ∧
    (∃ k : Fin grid.r, k.val = 5 ∧ grid.prime k = 13 ∧ grid.crtWeight k = 3) ∧
    grid.lastPrime = 13 := by
  have r : grid.r = 6 := congrArg List.length grid_primes
  have q : grid.Q = 30030 := congrArg List.prod grid_primes
  let k : Fin grid.r := ⟨5, r.symm ▸ (by decide : 5 < 6)⟩
  have hk : grid.prime k = 13 := (List.getElem_of_eq grid_primes k.isLt).trans rfl
  have hc : grid.crtWeight k = 3 := by
    simp only [Grid.crtWeight, hk, q]
    rfl
  have last : grid.lastPrime = 13 := congrArg (fun primes => primes.getLastD 0) grid_primes
  exact ⟨grid_primes, r, q, ⟨k, rfl, hk, hc⟩, last⟩

/-- For six primes the least square-covering power of two is 16384. The precision includes
both the ceiling of the logarithm of the term count plus one and the additive 20. -/
theorem second_grid :
    grid.uBits = 14 ∧ grid.U = 16384 ∧ 2 ^ 24 * grid.r > (grid.U / 2) ^ 2 ∧
      grid.c = 201 ∧ grid.W = 33768 ∧ grid.E = 33810 ∧ grid.j = 1 := by
  simp only [Grid.U, Grid.uBits, Grid.W, Grid.c, Grid.E, Grid.j, grid]
  decide

/-- The first step charges `2 p_r κ_1`, and the second also carries the previous degree. -/
theorem degree_recurrence :
    grid.degree 0 = 0 ∧ grid.kappa 1 = 33811 ∧ grid.degree 1 = 879086 ∧
      grid.kappa 2 = 912897 ∧ grid.degree 2 = 24614408 := by
  simp only [Grid.kappa, Grid.degree, first_grid.2.2.2.2,
    second_grid.2.2.2.2.2.1, second_grid.2.2.2.2.2.2]
  decide

/-- At zero variables the empty monomial is the unique list entry, even at degree zero. -/
theorem empty_dictionary : (Grid.mk 0).g = 0 ∧
    (Grid.mk 0).dictionary = {∅} ∧ (Grid.mk 0).dictionaryList = [∅] ∧ (Grid.mk 0).J = 1 := by
  have zero_degree (i : ℕ) : (Grid.mk 0).degree i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [Grid.degree, Grid.lastPrime, Grid.primes, crtPrimes, crtPrimes.go, ih]
  simp [Grid.g, zero_degree, Grid.dictionary, Grid.dictionaryList, Grid.J,
    P2.monomialDictionary, P2.monomialDictionaryList]

private theorem positive_degree : 1 ≤ grid.g := by
  have nonzero_degree (p : Grid) (last : 0 < p.lastPrime) : 1 ≤ p.g := by
    have count : 0 < p.c * p.U := Nat.mul_pos (Nat.succ_pos 200) (Nat.pow_pos (Nat.succ_pos 1))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt count)
    rw [Grid.g, hn, Grid.degree]
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) last)
      (Nat.add_pos_left (Nat.succ_pos _) _))
  exact nonzero_degree grid (first_grid.2.2.2.2.symm ▸ (by decide : 0 < 13))

/-- A positive degree at one variable saturates the dictionary cap. Keeping the degree
symbolic lets the check evaluate the dictionary without computing the full recurrence. -/
private theorem ordered_at_degree (degree : ℕ) (hg : grid.g = degree) (positive : 1 ≤ degree) :
    let entries : List (Finset (Fin grid.b)) := [∅, {⟨0, by decide⟩}]
    grid.dictionary = entries.toFinset ∧ grid.dictionaryList = entries ∧ grid.J = 2 := by
  let entries : List (Finset (Fin grid.b)) := [∅, {⟨0, by decide⟩}]
  change grid.dictionary = entries.toFinset ∧ grid.dictionaryList = entries ∧ grid.J = 2
  simp only [Grid.dictionary, Grid.dictionaryList, Grid.J, hg]
  have dictionary : P2.monomialDictionary grid.b degree = P2.monomialDictionary grid.b 1 := by
    change P2.monomialDictionary 1 degree = P2.monomialDictionary 1 1
    simp only [P2.monomialDictionary, min_eq_right positive, min_self]
  have hset : P2.monomialDictionary grid.b 1 = entries.toFinset := by decide +kernel
  have nodup : entries.Nodup := by decide +kernel
  refine ⟨dictionary.trans hset, ?_, ?_⟩
  · unfold P2.monomialDictionaryList
    rw [dictionary, hset]
    apply (List.toFinset_sort _ nodup).2
    change List.Pairwise (fun I K : Finset (Fin grid.b) =>
      (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin grid.b)) ≤ toLex (K.card, K.sort)) entries
    simp [entries, List.pairwise_cons, Prod.Lex.toLex_le_toLex]
  · change (∑ i ∈ Finset.range (min 1 degree + 1), Nat.choose 1 i) = 2
    simpa only [min_eq_left positive] using
      (show (∑ i ∈ Finset.range 2, Nat.choose 1 i) = 2 by decide +kernel)

/-- With one variable the empty monomial precedes the singleton and the count is two. -/
theorem ordered_dictionary :
    let entries : List (Finset (Fin grid.b)) := [∅, {⟨0, by decide⟩}]
    grid.dictionary = entries.toFinset ∧ grid.dictionaryList = entries ∧ grid.J = 2 :=
  ordered_at_degree grid.g rfl positive_degree

/-- The bit length grows at the correct nested-log boundaries. Internal lanes charge a
circuit-size logarithm, including for zero nodes. -/
theorem bit_and_lane_counts :
    (G.params 0).lam = 0 ∧ (G.params 0).v = 1 ∧ (G.params 0).e = 0 ∧ (G.params 0).b = 9 ∧
    (G.params 1).v = 2 ∧ (G.params 1).e = 1 ∧ (G.params 1).b = 24 ∧ (G.params 3).b = 264 ∧
    ((G.params 1).grid).b = 24 ∧ (G.params 0).nu = 131072 ∧ (G.params 0).nuIn 0 = 262144 ∧
    (G.params 0).nuIn 7 = 524288 := by
  have e0 : (G.params 0).e = 0 := by decide
  have e1 : (G.params 1).e = 1 := by decide
  have e3 : (G.params 3).e = 2 := by decide
  simp only [G.Params.b, e0, e1, e3, ceilSqrt, Nat.sqrt_zero, Nat.sqrt_one, Nat.sqrt_two]
  decide

end LevelledHE.Sanity.G.Params
