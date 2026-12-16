module

public import LevelledHE.Defs.Transition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Group.ForwardDiff

/-! Newton interpolation of the residue predicate and the degree of its multilinearization. -/

@[expose] public section

namespace LevelledHE.Lib.Reads

open MvPolynomial

theorem residueValue_eq_indicator_of_abs_le {r s W : ℕ} {v : ℤ}
    (hv : |v| ≤ (W : ℤ)) :
    residueValue r s W v = if v ≡ (s : ℤ) [ZMOD (r : ℤ)] then 1 else 0 := by
  have hbounds := abs_le.mp hv
  let n := (v + W).toNat
  have hn : (n : ℤ) = v + W := Int.toNat_of_nonneg (by omega)
  have hnle : n ≤ 2 * W := by omega
  let f : ℕ → ℤ := fun i => if (i : ℤ) - W ≡ (s : ℤ) [ZMOD (r : ℤ)] then 1 else 0
  have hcoeff (i : ℕ) : newtonCoeff r s W i = (fwdDiff (1 : ℕ))^[i] f 0 := by
    rw [fwdDiff_iter_eq_sum_shift, newtonCoeff]
    simp only [f, nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_id, Nat.cast_id]
  rw [residueValue, ← hn]
  simp only [Ring.choose_natCast]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), newtonCoeff r s W i * (n.choose i : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnle)) fun i _ hi => ?_
      have hni : n < i :=
        Nat.lt_of_succ_le (Nat.le_of_not_gt (fun hi' => hi (Finset.mem_range.mpr hi')))
      rw [Nat.choose_eq_zero_of_lt hni, Nat.cast_zero, mul_zero]
    _ = f n := by
      simp only [hcoeff]
      simpa only [nsmul_eq_mul, mul_one, zero_add, mul_comm, Nat.cast_id] using
        (shift_eq_sum_fwdDiff_iter 1 f n 0).symm
    _ = _ := by
      change (if (n : ℤ) - W ≡ (s : ℤ) [ZMOD (r : ℤ)] then 1 else 0) = _
      rw [show (n : ℤ) - W = v by omega]

private theorem boolEval_indicatorPoint_monomial {σ : Type*} [DecidableEq σ]
    (I : Finset σ) (d : σ →₀ ℕ) (a : ℤ) :
    boolEval (indicatorPoint I) (monomial d a) = if d.support ⊆ I then a else 0 := by
  rw [boolEval, eval_monomial, Finsupp.prod]
  by_cases h : d.support ⊆ I
  · rw [ite_eq_left h, Finset.prod_eq_one, mul_one]
    intro i hi
    simp [indicatorPoint, h hi]
  · obtain ⟨i, hi, hiI⟩ := Finset.not_subset.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero hi, mul_zero]
    simp [indicatorPoint, hiI, Finsupp.mem_support_iff.mp hi]

/-- A monomial can contribute to the Möbius coefficient on `I` only if its support equals `I`. -/
private theorem mobiusCoeff_boolEval_eq_zero_of_support_ne {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℤ) {I : Finset σ}
    (hI : ∀ d ∈ p.support, d.support ≠ I) :
    mobiusCoeff (fun z => boolEval z p) I = 0 := by
  have heval (J : Finset σ) : boolEval (indicatorPoint J) p =
      ∑ d ∈ p.support, boolEval (indicatorPoint J) (monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum]
    exact map_sum (eval _) _ _
  simp only [mobiusCoeff, heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases h : d.support ⊆ I
  · simp only [boolEval_indicatorPoint_monomial, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hcomp :
        (∑ J ∈ I.powerset.filter (fun J => d.support ⊆ J), (-1 : ℤ) ^ (I \ J).card) =
          ∑ K ∈ (I \ d.support).powerset, (-1 : ℤ) ^ K.card := by
      refine Finset.sum_nbij' (I \ ·) (I \ ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro J hJ
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff le_rfl (Finset.mem_filter.mp hJ).2)
      · intro K hK
        have hKsub := Finset.mem_powerset.mp hK
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        exact fun v hv => Finset.mem_sdiff.mpr
          ⟨h hv, fun hvK => (Finset.mem_sdiff.mp (hKsub hvK)).2 hv⟩
      · intro J hJ
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
      · intro K hK
        exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hK).trans Finset.sdiff_subset)
    have hne : (I \ d.support).Nonempty := by
      refine Finset.ne_empty_iff_nonempty.mp fun hempty => ?_
      have he := Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      exact hI d hd he
    rw [hcomp, Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_mul]
  · refine Finset.sum_eq_zero fun J hJ => ?_
    have hnot : ¬ d.support ⊆ J :=
      fun h' => h (h'.trans (Finset.mem_powerset.mp hJ))
    rw [boolEval_indicatorPoint_monomial, ite_eq_right hnot, mul_zero]

private theorem mobiusCoeff_boolEval_eq_zero_of_lt {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℤ) {I : Finset σ} (hI : p.totalDegree < I.card) :
    mobiusCoeff (fun z => boolEval z p) I = 0 := by
  apply mobiusCoeff_boolEval_eq_zero_of_support_ne p
  intro d hd he
  have hdcard : d.support.card ≤ p.totalDegree := calc
    d.support.card = ∑ _ ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v :=
      Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ ≤ p.totalDegree := le_totalDegree hd
  exact hI.not_ge (he ▸ hdcard)

private theorem prod_range_sub_eq_factorial_mul_choose (a : ℤ) (i : ℕ) :
    ∏ k ∈ Finset.range i, (a - (k : ℤ)) = (i.factorial : ℤ) * Ring.choose a i := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction i with
  | zero => simp [descPochhammer_zero, Polynomial.smeval_one]
  | succ i ih =>
    rw [Finset.prod_range_succ, descPochhammer_succ_right, Polynomial.smeval_mul, ih]
    simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
      pow_zero, pow_one, nsmul_eq_mul, mul_one]

/-- The Newton polynomial composed with `Y` and scaled by `(2W)!` to clear the denominators. -/
private noncomputable def scaledResidue {σ : Type*} (r s W : ℕ) (Y : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  ∑ i ∈ Finset.range (2 * W + 1),
    C (newtonCoeff r s W i * (((2 * W).factorial / i.factorial : ℕ) : ℤ)) *
      ∏ k ∈ Finset.range i, (Y + C (W : ℤ) - C (k : ℤ))

private theorem boolEval_scaledResidue {σ : Type*} (r s W : ℕ) (Y : MvPolynomial σ ℤ)
    (z : σ → Bool) :
    boolEval z (scaledResidue r s W Y) =
      ((2 * W).factorial : ℤ) * residueValue r s W (boolEval z Y) := by
  simp only [scaledResidue, residueValue, boolEval, map_sum, map_mul, eval_C, map_prod, map_add,
    map_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [prod_range_sub_eq_factorial_mul_choose]
  have hdiv : (((2 * W).factorial / i.factorial : ℕ) : ℤ) * (i.factorial : ℤ) =
      ((2 * W).factorial : ℤ) := by
    have hle : i ≤ 2 * W := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact_mod_cast (mul_comm _ i.factorial).trans
      (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hle))
  rw [← hdiv]
  ring

private theorem mobiusCoeff_scaledResidue {σ : Type*} [DecidableEq σ]
    (r s W : ℕ) (Y : MvPolynomial σ ℤ) (I : Finset σ) :
    mobiusCoeff (fun z => boolEval z (scaledResidue r s W Y)) I =
      ((2 * W).factorial : ℤ) * mobiusCoeff (fun z => residueValue r s W (boolEval z Y)) I := by
  simp only [mobiusCoeff, boolEval_scaledResidue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem vars_scaledResidue_subset {σ : Type*} [DecidableEq σ] (r s W : ℕ)
    (Y : MvPolynomial σ ℤ) : (scaledResidue r s W Y).vars ⊆ Y.vars := by
  intro v hv
  rw [scaledResidue] at hv
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hv)
  have hprod : v ∈ (∏ k ∈ Finset.range i, (Y + C (W : ℤ) - C (k : ℤ))).vars := by
    simpa only [vars_C, Finset.empty_union] using vars_mul _ _ hi
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (vars_prod _ hprod)
  rw [add_sub_assoc, ← map_sub] at hk
  simpa only [vars_C, Finset.union_empty] using vars_add_subset _ _ hk

private theorem totalDegree_scaledResidue_le {σ : Type*} (r s W : ℕ) (Y : MvPolynomial σ ℤ)
    (hY : Y.totalDegree ≤ 1) : (scaledResidue r s W Y).totalDegree ≤ 2 * W := by
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range i, 1 := by
      refine Finset.sum_le_sum fun k _ => (totalDegree_sub_C_le _ _).trans ?_
      exact (totalDegree_add _ _).trans (max_le hY (by rw [totalDegree_C]; exact Nat.zero_le _))
    _ = i := by simp
    _ ≤ 2 * W := Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem totalDegree_residuePoly_le {π : TransitionParams} (r s : ℕ)
    (Y : MvPolynomial (Var π) ℤ) (hY : Y.totalDegree ≤ 1) :
    (residuePoly π r s Y).totalDegree ≤ 2 * π.W r := by
  let W := π.W r
  rw [residuePoly, multilinearOf]
  refine totalDegree_finsetSum_le fun I _ => ?_
  by_cases hI : I.card ≤ 2 * W
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, monomialOf]
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa only [totalDegree_X, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using hI
  · have hzero := mobiusCoeff_boolEval_eq_zero_of_lt (scaledResidue r s W Y)
      ((totalDegree_scaledResidue_le r s W Y hY).trans_lt (Nat.lt_of_not_ge hI))
    rw [mobiusCoeff_scaledResidue, mul_eq_zero] at hzero
    have hc := hzero.resolve_left (by exact_mod_cast Nat.factorial_ne_zero (2 * W))
    change (C (mobiusCoeff (fun z => residueValue r s W (boolEval z Y)) I) *
      monomialOf I).totalDegree ≤ 2 * W
    rw [hc, map_zero, zero_mul, totalDegree_zero]
    exact Nat.zero_le _

/-- The residue polynomial uses only variables of its input. -/
theorem vars_residuePoly_subset {π : TransitionParams} (r s : ℕ)
    (Y : MvPolynomial (Var π) ℤ) : (residuePoly π r s Y).vars ⊆ Y.vars := by
  let W := π.W r
  intro v hv
  by_contra hY
  rw [residuePoly, multilinearOf] at hv
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hv)
  have hvI : v ∈ I := by
    have hm : v ∈ (monomialOf I : MvPolynomial (Var π) ℤ).vars := by
      simpa only [vars_C, Finset.empty_union] using vars_mul _ _ hI
    rw [monomialOf] at hm
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_prod _ hm)
    rw [vars_X, Finset.mem_singleton] at hvw
    exact hvw.symm ▸ hw
  have hzero := mobiusCoeff_boolEval_eq_zero_of_support_ne (scaledResidue r s W Y)
    (I := I) fun d hd he => hY (vars_scaledResidue_subset r s W Y
      ((mem_vars_iff_mem_support v).mpr ⟨d, hd, he.symm ▸ hvI⟩))
  rw [mobiusCoeff_scaledResidue, mul_eq_zero] at hzero
  have hc := hzero.resolve_left (by exact_mod_cast Nat.factorial_ne_zero (2 * W))
  rw [hc, map_zero, zero_mul, vars_0] at hI
  exact Finset.notMem_empty v hI

end LevelledHE.Lib.Reads

end
