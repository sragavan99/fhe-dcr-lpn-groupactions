module

public import LevelledHE.Lib.SEParams.Scale
public import LevelledHE.Sanity.Params

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE Finset

/-- The ceiling-log power stays below twice its argument, as in Part I's
`pow_clog_lt_twice` in the proof of `lem_admissible`. -/
theorem pow_clog_two_lt {n : ℕ} (hn : 1 < n) :
    2 ^ Nat.clog 2 n < 2 * n := by
  have hc := Nat.clog_pos (by decide : 1 < 2) hn
  have he : Nat.clog 2 n = Nat.clog 2 n - 1 + 1 := by omega
  conv_lhs => rw [he, pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self 2 hn) (by decide)

/-- Positive security parameters have canonical scale at least two. -/
theorem two_le_logLam {lam : ℕ} (h : 1 ≤ lam) : 2 ≤ logLam lam := by
  change 1 < Nat.clog 2 (lam + 2)
  exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)

/-- The canonical exponent length is positive and its share fits the read width. -/
theorem ell_pos_arity_atV {v : ℕ} (hv : 1 ≤ v) :
    1 ≤ (paramsAtV v).ell ∧ (paramsAtV v).ell + 1 ≤ 4 * (paramsAtV v).t := by
  have h := ell_real_bounds v
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hp : (1 : ℝ) ≤ (v : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow hvR (by norm_num)
  have ht : (v : ℝ) ^ (3 / 2 : ℝ) ≤ (v : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hvR (by norm_num)
  constructor
  · exact_mod_cast hp.trans h.1
  · change (paramsAtV v).ell + 1 ≤ 4 * v ^ 4
    exact_mod_cast (show ((paramsAtV v).ell : ℝ) + 1 ≤ 4 * (v : ℝ) ^ (4 : ℕ) by linarith)

/-- The canonical CRT prime search covers a dyadic interval. -/
theorem prime_mem_P_atV (v : ℕ) {P : ℕ} (hP : P ∈ (paramsAtV v).toTransitionParams.P) :
    P.Prime ∧ (paramsAtV v).y ≤ P ∧ P < (paramsAtV v).Kstar := by
  let p := paramsAtV v
  change P ∈ p.Plist.toFinset at hP
  have h : P ∈ takeUntilProductExceeds (2 ^ p.B) ((List.range' p.y p.y).filter Nat.Prime) :=
    List.mem_toFinset.mp hP
  have hm := List.mem_filter.mp ((Sanity.Params.takeUntilProductExceeds_prefix _ _).subset h)
  exact ⟨of_decide_eq_true hm.2, (List.mem_range'_1.mp hm.1).1,
    (List.mem_range'_1.mp hm.1).2.trans_le (by change p.y + p.y ≤ 2 * p.y; omega)⟩

/-- The small-prime search consists of odd primes of size at least three. -/
theorem prime_mem_R_atV (v : ℕ) {r : ℕ} (hr : r ∈ (paramsAtV v).toTransitionParams.R) :
    r.Prime ∧ 3 ≤ r ∧ r < 2 * (paramsAtV v).y' := by
  let p := paramsAtV v
  change r ∈ p.Rlist.toFinset at hr
  have h : r ∈ takeUntilProductExceeds p.T ((List.range' 3 (p.y' - 1) 2).filter Nat.Prime) :=
    List.mem_toFinset.mp hr
  have hm := List.mem_filter.mp ((Sanity.Params.takeUntilProductExceeds_prefix _ _).subset h)
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hm.1
  exact ⟨of_decide_eq_true hm.2, by omega, by change 3 + 2 * i < 2 * p.y'; omega⟩

/-- Both canonical prime searches preserve strict order, as in Part I's
`LevelledHE.Sanity.Params.lists_sorted`. -/
theorem canonical_lists_sorted (v : ℕ) :
    (paramsAtV v).Plist.Pairwise (· < ·) ∧ (paramsAtV v).Rlist.Pairwise (· < ·) := by
  let p := paramsAtV v
  change (takeUntilProductExceeds (2 ^ p.B) ((List.range' p.y p.y).filter Nat.Prime)).Pairwise
    (· < ·) ∧
    (takeUntilProductExceeds p.T ((List.range' 3 (p.y' - 1) 2).filter Nat.Prime)).Pairwise (· < ·)
  exact ⟨((List.pairwise_lt_range' (s := p.y) (n := p.y)).filter _).sublist
      (Sanity.Params.takeUntilProductExceeds_prefix _ _).sublist,
    ((List.pairwise_lt_range' (s := 3) (n := p.y' - 1) 2).filter _).sublist
      (Sanity.Params.takeUntilProductExceeds_prefix _ _).sublist⟩

/-- The two canonical prefix products and the cardinalities agree with their list versions. -/
theorem canonical_list_data (v : ℕ) :
    let p := paramsAtV v
    p.Q = p.Plist.prod ∧ p.K = p.Plist.length ∧
      (∏ r ∈ p.toTransitionParams.R, r) = p.Rlist.prod ∧
      p.toTransitionParams.R.card = p.Rlist.length := by
  let p := paramsAtV v
  obtain ⟨hP, hR⟩ := canonical_lists_sorted v
  have hPN := hP.imp ne_of_lt
  have hRN := hR.imp ne_of_lt
  change (∏ P ∈ p.Plist.toFinset, P) = p.Plist.prod ∧ p.Plist.toFinset.card = p.Plist.length ∧
    (∏ r ∈ p.Rlist.toFinset, r) = p.Rlist.prod ∧ p.Rlist.toFinset.card = p.Rlist.length
  refine ⟨?_, List.toFinset_card_of_nodup hPN, ?_, List.toFinset_card_of_nodup hRN⟩
  · rw [List.prod_toFinset _ hPN, List.map_id']
  · rw [List.prod_toFinset _ hRN, List.map_id']

/-- For canonical parameters the lower endpoint of the CRT prime interval exceeds its prime count.
The bound follows Part I's `lem_admissible` via the missing composite endpoint. -/
theorem K_lt_y_atV {v : ℕ} (hv : 1 ≤ v) : (paramsAtV v).K < (paramsAtV v).y := by
  let p := paramsAtV v
  have ht : 1 ≤ p.t := Nat.pow_pos (by omega)
  have hy_ge : 64 ≤ p.y := by
    change 64 ≤ 2 ^ Nat.clog 2 (64 * p.ell * p.t)
    have hell := (ell_pos_arity_atV hv).1
    exact (by linarith [Nat.mul_le_mul (Nat.mul_le_mul_left 64 hell) ht] :
      64 ≤ 64 * p.ell * p.t).trans (Nat.le_pow_clog (by decide) _)
  have hy_comp : ¬p.y.Prime := by
    let e := Nat.clog 2 (64 * p.ell * p.t)
    have he : 2 ≤ e := by
      by_contra! h
      have hy : p.y ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (show e ≤ 1 by omega)
      omega
    exact Nat.Prime.not_prime_pow he
  let S := Finset.Ico p.y (2 * p.y)
  have hsub : p.toTransitionParams.P ⊆ S := by
    intro P hP
    exact Finset.mem_Ico.mpr (prime_mem_P_atV v hP).2
  calc
    p.K < S.card := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨p.y, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
          fun h => hy_comp (prime_mem_P_atV v h).1⟩)
    _ = p.y := by rw [Nat.card_Ico]; omega

end LevelledHE.Lib.SEParams

end
