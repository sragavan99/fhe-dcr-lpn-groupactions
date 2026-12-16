module

public import LevelledHE.Statements.lem_admissible
public import LevelledHE.Proofs.lem_dictionary_count
public import LevelledHE.Sanity.Params
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LevelledHE

open Finset Sanity.Params

private theorem capped_choose_sum_le {g M : ℕ} (h : g ≤ M) :
    (∑ j ∈ range (g + 1), M.choose j) ≤ 2 ^ (g * Nat.clog 2 ((3 * M) ⌈/⌉ g)) := by
  obtain rfl | hg := g.eq_zero_or_pos
  · simp
  let A := (3 * M) ⌈/⌉ g
  have hA : 3 * M ≤ g * A := (ceilDiv_le_iff_le_mul hg).mp le_rfl
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hAr : (3 * M : ℝ) / g ≤ A := by
    apply (div_le_iff₀ hgR).mpr
    rw [mul_comm (A : ℝ) (g : ℝ)]
    exact_mod_cast hA
  have hclog : (A : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 A := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) A
  have hbase : Real.exp 1 / (g : ℝ) * M ≤ (2 : ℝ) ^ Nat.clog 2 A := calc
    _ ≤ 3 / (g : ℝ) * M := by gcongr; exact Real.exp_one_lt_three.le
    _ = (3 * M : ℝ) / g := by ring
    _ ≤ A := hAr
    _ ≤ _ := hclog
  have hpow := (Real.sum_choose_le_exp_pow h).trans
    (pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp 1 / (g : ℝ) * M) hbase g)
  rw [← pow_mul, mul_comm (Nat.clog 2 A) g] at hpow
  exact_mod_cast hpow

private theorem param_mem_P {α θ δ' : ℚ} {lam P : ℕ}
    (hP : P ∈ (params α θ δ' lam).toTransitionParams.P) :
    P ∈ (List.range' (params α θ δ' lam).y (params α θ δ' lam).y).filter Nat.Prime := by
  let p := params α θ δ' lam
  change P ∈ p.Plist.toFinset at hP
  have h := List.mem_toFinset.mp hP
  rw [Plist_eq] at h
  exact (takeUntilProductExceeds_prefix _ _).sublist.subset h

private theorem param_mem_R {α θ δ' : ℚ} {lam r : ℕ}
    (hr : r ∈ (params α θ δ' lam).toTransitionParams.R) : 3 ≤ r ∧ r.Prime ∧ r ≠ 2 := by
  let p := params α θ δ' lam
  change r ∈ p.Rlist.toFinset at hr
  have h := List.mem_toFinset.mp hr
  rw [Rlist_eq] at h
  have hm := List.mem_filter.mp ((takeUntilProductExceeds_prefix _ _).sublist.subset h)
  exact ⟨(List.mem_range'_1.mp hm.1).1, of_decide_eq_true hm.2⟩

private theorem pow_clog_lt_twice {n : ℕ} (hn : 1 < n) :
    2 ^ Nat.clog 2 n < 2 * n := by
  have hc := Nat.clog_pos (by decide : 1 < 2) hn
  have he : Nat.clog 2 n = Nat.clog 2 n - 1 + 1 := by omega
  conv_lhs => rw [he, pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self 2 hn) (by decide)

theorem lem_admissible : Statements.lem_admissible := by
  intro α θ δ' lam
  let p := params α θ δ' lam
  let π := p.toTransitionParams
  have hJ : numMonomials π ≤ 2 ^ p.dictionaryLogBound := by
    rw [lem_dictionary_count, SchemeParams.dictionaryLogBound, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro r hr
    have hr3 := (param_mem_R hr).1
    change (∑ j ∈ range (p.g r + 1), (p.d r).choose j * (r - 1) ^ j) ≤ _
    have hd : p.g r ≤ p.d r := (min_le_right _ _).trans (min_le_right _ _)
    have hM : p.d r ≤ p.d r * (r - 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact (Lib.Params.dictionary_field_count_le _ _ _).trans
      (by simpa only [mul_assoc] using capped_choose_sum_le (hd.trans hM))
  refine ⟨hJ, fun hs => ?_⟩
  have ht : 64 ≤ p.t := hs.t_ge
  have ht2 : 0 < p.t ^ 2 := Nat.pow_pos (by omega)
  have hy_eq : p.y = 2 ^ Nat.clog 2 (4096 * p.t ^ 2) := y_eq α θ δ' lam
  have hy0 : 4096 ≤ p.y := by
    rw [hy_eq]
    exact (Nat.le_mul_of_pos_right _ ht2).trans (Nat.le_pow_clog (by decide) _)
  have hy : p.y < 8192 * p.t ^ 2 := by
    rw [hy_eq]
    have h := pow_clog_lt_twice (by omega : 1 < 4096 * p.t ^ 2)
    omega
  have hPmem (P : ℕ) (hP : P ∈ π.P) : P ∈ Ico p.y (2 * p.y) := by
    have h := (List.mem_range'_1.mp (List.mem_filter.mp (param_mem_P hP)).1)
    change p.y ≤ P ∧ P < p.y + p.y at h
    exact mem_Ico.mpr ⟨h.1, by omega⟩
  have hPprime (P : ℕ) (hP : P ∈ π.P) : P.Prime := of_decide_eq_true (List.mem_filter.mp
    (param_mem_P hP)).2
  have hP_lt (P : ℕ) (hP : P ∈ π.P) : P < p.Kstar := by
    rw [show p.Kstar = 2 ^ 14 * p.t ^ 2 from Kstar_eq α θ δ' lam]
    have h := (mem_Ico.mp (hPmem P hP)).2
    omega
  have hy_composite : ¬p.y.Prime := by
    rw [hy_eq]
    apply Nat.Prime.not_prime_pow
    by_contra! h
    have hy' : p.y ≤ 2 ^ (1 : ℕ) := by
      rw [hy_eq]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk : π.K < p.y := calc
    π.K < (Ico p.y (2 * p.y)).card := card_lt_card
      ((ssubset_iff_of_subset hPmem).mpr ⟨p.y, mem_Ico.mpr ⟨le_rfl, by omega⟩,
        fun h => hy_composite (hPprime _ h)⟩)
    _ = p.y := by rw [Nat.card_Ico]; omega
  obtain ⟨hPs, hRs⟩ := lists_sorted α θ δ' lam
  have hPN : p.Plist.Nodup := hPs.imp ne_of_lt
  have hRN : p.Rlist.Nodup := hRs.imp ne_of_lt
  have hQ : TransitionParams.crtProductBound π.t π.Kstar < π.Q := by
    change TransitionParams.crtProductBound p.t p.Kstar < ∏ P ∈ p.Plist.toFinset, P
    rw [List.prod_toFinset (fun x : ℕ => x) hPN, List.map_id']
    exact hs.P_prod
  refine ⟨?_, hP_lt, hJ.trans (Nat.pow_le_pow_right (by decide) hs.dictionary_budget),
    pow_clog_lt_twice (by omega)⟩
  refine ⟨?_, hPprime, fun _ hr => (param_mem_R hr).2, ht,
    fun P hP => hk.trans_le (mem_Ico.mp (hPmem P hP)).1, fun P hP => (hP_lt P hP).le,
    hs.Kstar_lt, hQ, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    change π.P = ∅ at h
    simp only [TransitionParams.Q, h, prod_empty] at hQ
    exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) hQ
  · intro P hP
    have h := (mem_Ico.mp (hPmem P hP)).2
    rw [show π.T = 4 * p.t * (2 * p.y - 2) from T_eq α θ δ' lam]
    exact Nat.mul_le_mul_left _ (by omega)
  · change p.T < ∏ r ∈ p.Rlist.toFinset, r
    rw [List.prod_toFinset (fun x : ℕ => x) hRN, List.map_id']
    exact hs.R_prod
  · intro r _
    change 1 ≤ 4 * p.n r + 1
    omega
  · intro r _
    change (r - 1) / 2 ≤ p.W r
    rw [show p.W r = _ from W_eq α θ δ' lam r]
    exact Nat.le_add_right _ _
  · intro r hr
    change 1 ≤ p.w r
    rw [show p.w r = _ from w_eq α θ δ' lam r]
    have hrR : (1 : ℝ) < r := by exact_mod_cast (show 1 < r from by have := (param_mem_R hr).1; omega)
    have hrate : 0 < p.tau r := by
      rw [show p.tau r = _ from tau_eq α θ δ' lam r]
      positivity
    have hden : 0 < 1 - (1 : ℝ) / r := sub_pos.mpr ((div_lt_one (by linarith)).mpr hrR)
    have hd : (0 : ℝ) < p.d r := by
      change (0 : ℝ) < (4 * p.n r + 1 : ℕ)
      positivity
    exact Nat.ceil_pos.mpr (by positivity)

end LevelledHE

end
