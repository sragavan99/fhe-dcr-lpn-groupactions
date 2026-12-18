module

public import LevelledHE.Lib.SEPairs.Residue
public import LevelledHE.Lib.SEPairs.Parameters
public import LevelledHE.Sanity.Params
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open MvPolynomial
open scoped BigOperators

theorem eval_se_decPoly {π : SE.TransitionParams} (pub : SE.TransitionPublic π) (c : SE.Pair)
    (coins : SE.DecCoins π) (z : SE.Var π → Bool) :
    boolEval z (SE.decPoly pub c coins) = SE.decPolyValue pub c coins z :=
  Sanity.Transition.boolEval_multilinearOf_eq _ _

/-- Add the total degrees of the residue factors of each term before multilinearizing,
as in Part I's `Lib.Transition.decPoly_fieldDegree_le`. -/
theorem totalDegree_decPoly_le {π : SE.TransitionParams} (pub : SE.TransitionPublic π)
    (c : SE.Pair) (coins : SE.DecCoins π) :
    (SE.decPoly pub c coins).totalDegree ≤ ∑ r ∈ π.R, 2 * π.W r := by
  let term (P : π.P) (s : ℕ) : MvPolynomial (SE.Var π) ℤ :=
    C (SE.tab π pub.N P s : ℤ) * ∏ r : π.R, SE.residuePoly π r (s % r) (SE.decRead pub c P r coins)
  let F := (∑ P : π.P, ∑ s ∈ Finset.range (π.T + 1), term P s) -
    C (SE.inverseResidue pub.N π.Q : ℤ)
  have heval (z : SE.Var π → Bool) : boolEval z F = SE.decPolyValue pub c coins z := by
    simp only [F, term, boolEval, map_sub, map_sum, map_mul, map_prod, eval_C, SE.decPolyValue]
    congr 1
    apply Finset.sum_congr rfl
    intro P _
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply Finset.prod_congr rfl
    intro r _
    change boolEval z (SE.residuePoly π r (s % r) (SE.decRead pub c P r coins)) = _
    rw [SE.residuePoly, Sanity.Transition.boolEval_multilinearOf_eq, SE.decRead, boolEval_liftedRead]
  have hF : F.totalDegree ≤ ∑ r ∈ π.R, 2 * π.W r := by
    apply (totalDegree_sub_C_le _ _).trans
    apply totalDegree_finsetSum_le
    intro P _
    apply totalDegree_finsetSum_le
    intro s _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← Finset.sum_coe_sort π.R (fun r => 2 * π.W r)]
    apply Finset.sum_le_sum
    intro r _
    exact totalDegree_se_residuePoly_le r (s % r) _ (totalDegree_liftedRead_le _ _ _)
  change (multilinearOf (fun z => SE.decPolyValue pub c coins z)).totalDegree ≤ _
  simp_rw [← heval]
  exact (totalDegree_multilinearOf_eval_le F).trans hF

private theorem degree_half_of_formula (p : SE.SchemeParams) (hn : p.Rlist.Nodup)
    (hd : p.d = 4 * (p.Rlist.map p.W).sum) :
    (∑ r ∈ p.toTransitionParams.R, 2 * p.W r) = p.d / 2 := by
  change (∑ r ∈ p.Rlist.toFinset, 2 * p.W r) = p.d / 2
  rw [hd, ← Finset.mul_sum, List.sum_toFinset _ hn]
  change 2 * (p.Rlist.map p.W).sum = 4 * (p.Rlist.map p.W).sum / 2
  omega

theorem se_degree_half (lam : ℕ) :
    let π := (SE.params lam).toTransitionParams
    (∑ r ∈ π.R, 2 * π.W r) = π.d / 2 := by
  let p := SE.params lam
  have hR : p.Rlist = takeUntilProductExceeds p.T
      ((List.range' 3 (p.y' - 1) 2).filter Nat.Prime) := by simp only [p, SE.params, SE.paramsAtV]
  have hlist (T B : ℕ) : (takeUntilProductExceeds T ((List.range' 3 B 2).filter Nat.Prime)).Nodup :=
    (Sanity.Params.takeUntilProductExceeds_prefix _ _).sublist.nodup
      ((List.nodup_range' 2).filter _)
  exact degree_half_of_formula p (hR.symm ▸ hlist p.T (p.y' - 1))
    (by simp only [p, SE.params, SE.paramsAtV])

/-- Two checksums in the table range agree if they are congruent at all the small primes.
This follows Part I's `eq_of_modEq_at_primes` in the decryption polynomial proof. -/
private theorem eq_of_se_checksum_modEq {π : SE.TransitionParams} (ha : π.Admissible)
    {a b : ℕ} (haT : a ≤ π.T) (hbT : b ≤ π.T) (h : ∀ r : π.R, a ≡ b [MOD r.val]) : a = b := by
  have hcop : (π.R : Set ℕ).Pairwise (fun p q => IsCoprime (p : ℤ) q) :=
    fun p hp q hq hpq => ((Nat.coprime_primes
      (ha.oddPrime_R p hp).1 (ha.oddPrime_R q hq).1).mpr hpq).isCoprime
  have hdiv : (∏ r ∈ π.R, (r : ℤ)) ∣ (b : ℤ) - a :=
    Finset.prod_dvd_of_coprime (t := π.R) (s := fun r : ℕ => (r : ℤ)) hcop
      fun r hr => (h ⟨r, hr⟩).dvd
  rw [← Nat.cast_prod] at hdiv
  exact (Nat.modEq_iff_dvd.mpr hdiv).eq_of_lt_of_lt (haT.trans_lt ha.T_lt) (hbT.trans_lt ha.T_lt)

/-- Evaluate the decryption polynomial at a good read by selecting one table entry per prime.
This is the affine-checksum variant of Part I's `Lib.Transition.boolEval_betaP_of_interval`. -/
theorem decPolyValue_of_interval {π : SE.TransitionParams} (ha : π.Admissible)
    (pub : SE.TransitionPublic π) (c : SE.Pair) (coins : SE.DecCoins π) (x : ℕ)
    (hS : ∀ P : π.P, SE.checksum π pub.N c P (SE.truePoint x) ≤ π.T)
    (hgood : ∀ (P : π.P) (r : π.R), SE.IntervalEvent x r (SE.decRead pub c P r coins)) :
    SE.decPolyValue pub c coins (SE.truePoint x) =
      (∑ P : π.P, (SE.tab π pub.N P (SE.checksum π pub.N c P (SE.truePoint x)) : ℤ)) -
        (SE.inverseResidue pub.N π.Q : ℤ) := by
  let z : SE.Var π → Bool := SE.truePoint x
  let S (P : π.P) := SE.checksum π pub.N c P z
  let Y (P : π.P) (r : π.R) := SE.liftedValue r (SE.checksumWeights π pub.N c P) (coins P r) z
  have hfactor (P : π.P) (r : π.R) (s : ℕ) :
      residueValue r (s % r) (π.W r) (Y P r) =
        if S P ≡ s [MOD r.val] then 1 else 0 := by
    have hr := (ha.oddPrime_R r r.property).1
    let : NeZero r.val := ⟨hr.ne_zero⟩
    have he : |Y P r| ≤ (π.W r : ℤ) := by
      have h := hgood P r
      simpa only [SE.IntervalEvent, SE.decRead, boolEval_liftedRead] using h
    rw [Reads.residueValue_eq_indicator_of_abs_le he]
    have hm := liftedValue_modEq_checksum pub.N c P r (coins P r) z
    change Y P r ≡ (S P : ℤ) [ZMOD (r.val : ℤ)] at hm
    apply if_congr _ rfl rfl
    constructor
    · intro hy
      exact (Int.natCast_modEq_iff.mp (hm.symm.trans hy)).trans (Nat.mod_modEq _ _)
    · intro hs
      exact hm.trans (Int.natCast_modEq_iff.mpr (hs.trans (Nat.mod_modEq _ _).symm))
  have hprod (P : π.P) (s : ℕ) (hs : s ∈ Finset.range (π.T + 1)) :
      (∏ r : π.R, residueValue r (s % r) (π.W r) (Y P r)) = if s = S P then 1 else 0 := by
    simp only [hfactor, Fintype.prod_boole]
    have heq : (∀ r : π.R, S P ≡ s [MOD r.val]) ↔ s = S P := by
      refine ⟨fun h => (eq_of_se_checksum_modEq ha (hS P)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) h).symm, fun h => h ▸ fun _ => Nat.ModEq.refl _⟩
    simp only [heq]
  change (∑ P : π.P, ∑ s ∈ Finset.range (π.T + 1), (SE.tab π pub.N P s : ℤ) *
      ∏ r : π.R, residueValue r (s % r) (π.W r) (Y P r)) - _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  have hmem : S P ∈ Finset.range (π.T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hS P))
  rw [Finset.sum_eq_single_of_mem (S P) hmem]
  · rw [hprod P _ hmem, ite_eq_left rfl, mul_one]
  · intro s hs hne
    rw [hprod P s hs, ite_eq_right hne, mul_zero]

end LevelledHE.Lib.SEPairs

end
