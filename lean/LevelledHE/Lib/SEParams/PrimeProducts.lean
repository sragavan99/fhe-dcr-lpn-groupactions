module

public import LevelledHE.Lib.SEParams.Canonical
public import LevelledHE.Lib.Params.PrimeSearch
public import LevelledHE.Proofs.lem_se_prime_density

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE Finset

/-- Specialization of Part I's prefix-product search theorem to the full sorted candidate list. -/
private theorem threshold_lt_prefix_prod {xs : List ℕ} {B : ℕ}
    (hxs : xs.Pairwise (· < ·)) (h : B < xs.prod) :
    B < (takeUntilProductExceeds B xs).prod := by
  have hh : xs.filter (· ≤ xs.sum) = xs := List.filter_eq_self.mpr fun x hx =>
    decide_eq_true_eq.mpr (List.le_sum_of_mem hx)
  exact (Lib.Params.takeUntilProductExceeds_spec hxs (k := xs.sum) (by rwa [hh])).1

/-- The CRT prime density bound ensures the canonical search reaches its threshold
once the target exponent is at most half the lower interval endpoint. -/
theorem crt_prime_product_atV (v : ℕ) (hy : 2 ^ 16 ≤ (paramsAtV v).y)
    (hB : (paramsAtV v).B ≤ (paramsAtV v).y / 2) :
    2 ^ (paramsAtV v).B < (paramsAtV v).Plist.prod := by
  let p := paramsAtV v
  let xs := (List.range' p.y p.y).filter Nat.Prime
  have hsorted : xs.Pairwise (· < ·) := (List.pairwise_lt_range' (s := p.y) (n := p.y)).filter _
  have hfinset : xs.toFinset = (Ico p.y (2 * p.y)).filter Nat.Prime := by
    ext x
    simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_range'_1,
      Finset.mem_filter, Finset.mem_Ico, two_mul]
  have hb : ∃ k, p.y = 2 ^ k := ⟨_, rfl⟩
  have hpro := (lem_se_prime_density p.y hb hy).2
  rw [← hfinset, List.prod_toFinset _ (hsorted.imp ne_of_lt), List.map_id'] at hpro
  exact threshold_lt_prefix_prod hsorted
    ((Nat.pow_le_pow_right (by decide) hB).trans_lt hpro)

/-- The second canonical search reaches its threshold for every scale, since its candidate
list contains the dyadic interval with lower endpoint `y'`. -/
theorem small_prime_product_atV (v : ℕ) :
    (paramsAtV v).T < (paramsAtV v).Rlist.prod := by
  let p := paramsAtV v
  let y := p.y'
  let xs := (List.range' 3 (y - 1) 2).filter Nat.Prime
  have hy : max (2 ^ 16) (2 * Nat.clog 2 (p.T + 1)) ≤ y := by
    change max (2 ^ 16) (2 * Nat.clog 2 (p.T + 1)) ≤
      2 ^ Nat.clog 2 (max (2 ^ 16) (2 * Nat.clog 2 (p.T + 1)))
    exact Nat.le_pow_clog (by decide) _
  have hy16 : 2 ^ 16 ≤ y := (le_max_left _ _).trans hy
  have hyl : 2 * Nat.clog 2 (p.T + 1) ≤ y := (le_max_right _ _).trans hy
  have hpow : ∃ k, y = 2 ^ k := ⟨_, rfl⟩
  let S := (Ico y (2 * y)).filter Nat.Prime
  have hpro : 2 ^ (y / 2) < ∏ r ∈ S, r := (lem_se_prime_density y hpow hy16).2
  have hS : S ⊆ xs.toFinset := by
    intro r hr
    obtain ⟨hrI, hrprime⟩ := Finset.mem_filter.mp hr
    have ⟨hrlo, hrhi⟩ := Finset.mem_Ico.mp hrI
    have hodd := hrprime.odd_of_ne_two (by omega)
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'.mpr ⟨(r - 3) / 2, by omega, ?_⟩, decide_eq_true_eq.mpr hrprime⟩
    obtain ⟨k, hk⟩ := hodd
    omega
  have hsorted : xs.Pairwise (· < ·) := (List.pairwise_lt_range' 2).filter _
  have hle : (∏ r ∈ S, r) ≤ xs.prod := by
    have he := List.prod_toFinset (fun x : ℕ => x) (hsorted.imp ne_of_lt)
    rw [List.map_id'] at he
    rw [← he]
    exact Finset.prod_le_prod_of_subset_of_one_le hS fun r hr _ =>
      (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hr)).2 :
        Nat.Prime r).pos
  have ht : p.T + 1 ≤ 2 ^ (y / 2) := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hp := threshold_lt_prefix_prod hsorted ((Nat.lt_succ_self _).trans_le
    ((ht.trans hpro.le).trans hle))
  exact hp

/-- The small-prime prefix length is bounded by the number of odd candidates. -/
theorem Rlist_length_lt_y'_atV (v : ℕ) :
    (paramsAtV v).Rlist.length < (paramsAtV v).y' := by
  let p := paramsAtV v
  have hl : p.Rlist.length ≤ p.y' - 1 := by
    change (takeUntilProductExceeds p.T ((List.range' 3 (p.y' - 1) 2).filter
      Nat.Prime)).length ≤ p.y' - 1
    exact (Sanity.Params.takeUntilProductExceeds_prefix _ _).length_le.trans
      ((List.length_filter_le _ _).trans_eq List.length_range')
  have hy : 0 < p.y' := Nat.pow_pos (by decide)
  change p.Rlist.length < p.y'
  omega

end LevelledHE.Lib.SEParams

end
