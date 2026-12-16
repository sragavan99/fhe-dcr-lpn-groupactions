module

public import LevelledHE.Defs.SlotCost
public import LevelledHE.Lib.Efficiency.MonomialStructure
public import LevelledHE.Lib.EfficiencyAlt.SlotKernel
public import LevelledHE.Lib.Reads.LiftedRead
public import LevelledHE.Lib.Reads.Newton
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.Sublists
import LevelledHE.Defs.Levelled

/-! Boolean evaluation and square-free coefficients of the decryption polynomial. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionAlt

open MvPolynomial LevelledHE.Lib.Efficiency
open scoped BigOperators

private theorem degreeOf_monomialOf_le {σ : Type*} [DecidableEq σ]
    (v : σ) (I : Finset σ) : (monomialOf I : MvPolynomial σ ℤ).degreeOf v ≤
      if v ∈ I then 1 else 0 := by
  rw [monomialOf]
  exact (degreeOf_prod_le v I fun w => (X w : MvPolynomial σ ℤ)).trans (by
    simp only [degreeOf_X, Finset.sum_ite_eq, le_refl])

private theorem degreeOf_residue_le {π : TransitionParams}
    (pub : TransitionPublic π) (r s : ℕ) (ω : Fin (4 * π.t) → ZMod r)
    (u : ReadCoins π r) (v : Var π) :
    (residuePoly π r s (liftedRead pub r ω u)).degreeOf v ≤ if v.r = r then 1 else 0 := by
  classical
  by_cases h : v.r = r
  · rw [ite_eq_left h, residuePoly, multilinearOf]
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro I _
    exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_monomialOf_le v I).trans (by split <;> omega))
  · rw [ite_eq_right h, Nat.le_zero]
    exact not_ne_iff.mp fun hdegree => h (Reads.field_of_mem_vars_liftedRead pub r ω u
      (Reads.vars_residuePoly_subset r s _ (mem_vars_iff_degreeOf_ne_zero.mpr hdegree)))

/-- A decryption polynomial is square-free in every variable for all typed inputs. -/
theorem degreeOf_decPoly_le_one {π : TransitionParams} (pub : TransitionPublic π)
    (c : ZMod (pub.N ^ 2)) (u : DecCoins π) (v : Var π) :
    (decPoly pub c u).degreeOf v ≤ 1 := by
  classical
  rw [decPoly]
  refine (degreeOf_sub_le _ _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun P _ => ?_)
  rw [betaP]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  calc
    _ ≤ ∑ r : π.R, if v.r = r.1 then 1 else 0 :=
      Finset.sum_le_sum fun r _ => degreeOf_residue_le pub r (s % (r : ℕ)) _ _ v
    _ = 1 := by
      let r₀ : π.R := ⟨v.r, (TransitionParams.mem_varSet.mp v.2).1⟩
      rw [Finset.sum_eq_single r₀]
      · simp [r₀]
      · intro r _ hr
        exact ite_eq_right fun heq => hr (Subtype.ext heq.symm)
      · simp

private theorem sum_single_one_apply {σ : Type*} [DecidableEq σ] (I : Finset σ) (v : σ) :
    (∑ w ∈ I, Finsupp.single w (1 : ℕ)) v = if v ∈ I then 1 else 0 := by
  simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']

private theorem squarefree_exponent_eq_sum_support {σ : Type*} [DecidableEq σ]
    (d : σ →₀ ℕ) (hd : ∀ v, d v ≤ 1) :
    d = ∑ v ∈ d.support, Finsupp.single v (1 : ℕ) := by
  ext v
  rw [sum_single_one_apply]
  by_cases hv : v ∈ d.support
  · have hn := Finsupp.mem_support_iff.mp hv
    simp only [hv, ite_true]
    exact Nat.le_antisymm (hd v) (Nat.one_le_iff_ne_zero.mpr hn)
  · simp only [hv, ite_false]
    exact Finsupp.notMem_support_iff.mp hv

private theorem support_sum_single_one {σ : Type*} [DecidableEq σ] (I : Finset σ) :
    (∑ v ∈ I, Finsupp.single v (1 : ℕ)).support = I := by
  ext v
  rw [Finsupp.mem_support_iff, sum_single_one_apply]
  by_cases hv : v ∈ I <;> simp [hv]

theorem boolEval_indicatorPoint_eq_sum_coeff {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℤ) (h : ∀ v, p.degreeOf v ≤ 1) (I : Finset σ) :
    boolEval (indicatorPoint I) p =
      ∑ J ∈ I.powerset, p.coeff (∑ v ∈ J, Finsupp.single v (1 : ℕ)) := by
  have heval (d : σ →₀ ℕ) (a : ℤ) :
      boolEval (indicatorPoint I) (monomial d a) = if d.support ⊆ I then a else 0 := by
    rw [boolEval, eval_monomial, Finsupp.prod]
    by_cases hi : d.support ⊆ I
    · rw [ite_eq_left hi, Finset.prod_eq_one, mul_one]
      intro v hv
      simp [indicatorPoint, hi hv]
    · obtain ⟨v, hv, hvI⟩ := Finset.not_subset.mp hi
      rw [ite_eq_right hi, Finset.prod_eq_zero hv, mul_zero]
      simp [indicatorPoint, hvI, Finsupp.mem_support_iff.mp hv]
  have hrepr :
      boolEval (indicatorPoint I) p =
        ∑ d ∈ p.support, boolEval (indicatorPoint I) (monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum]
    exact map_sum (eval _) _ _
  rw [hrepr]
  simp only [heval]
  rw [← Finset.sum_filter]
  let exp : Finset σ → σ →₀ ℕ := fun J => ∑ v ∈ J, Finsupp.single v 1
  change _ = ∑ J ∈ I.powerset, p.coeff (exp J)
  rw [← Finset.sum_filter_ne_zero (f := fun J => p.coeff (exp J)) I.powerset]
  refine Finset.sum_nbij' Finsupp.support exp ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdp, hdI⟩ := Finset.mem_filter.mp hd
    have hexp : d = exp d.support :=
      squarefree_exponent_eq_sum_support d fun v => (monomial_le_degreeOf v hdp).trans (h v)
    rw [Finset.mem_filter, Finset.mem_powerset, ← hexp]
    exact ⟨hdI, mem_support_iff.mp hdp⟩
  · intro J hJ
    obtain ⟨hJI, hJp⟩ := Finset.mem_filter.mp hJ
    rw [Finset.mem_filter, support_sum_single_one]
    exact ⟨mem_support_iff.mpr hJp, Finset.mem_powerset.mp hJI⟩
  · intro d hd
    exact (squarefree_exponent_eq_sum_support d fun v =>
      (monomial_le_degreeOf v (Finset.mem_filter.mp hd).1).trans (h v)).symm
  · exact fun J _ => support_sum_single_one J
  · intro d hd
    exact congrArg p.coeff (squarefree_exponent_eq_sum_support d fun v =>
      (monomial_le_degreeOf v (Finset.mem_filter.mp hd).1).trans (h v))

theorem boolEval_indicatorPoint_decPoly_eq_sum_coeff {π : TransitionParams}
    (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2)) (u : DecCoins π) (I : Finset (Var π)) :
    boolEval (indicatorPoint I) (decPoly pub c u) =
      ∑ J ∈ I.powerset, (decPoly pub c u).coeff (∑ v ∈ J, Finsupp.single v (1 : ℕ)) :=
  boolEval_indicatorPoint_eq_sum_coeff _ (degreeOf_decPoly_le_one pub c u) I

/-- Möbius inversion on the square-free support extracts the specified coefficient. -/
theorem coeff_decPoly_eq_mobiusCoeff {π : TransitionParams}
    (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2)) (u : DecCoins π)
    (I : Finset (Var π)) :
    (decPoly pub c u).coeff (∑ v ∈ I, Finsupp.single v (1 : ℕ)) =
      mobiusCoeff (fun z => boolEval z (decPoly pub c u)) I := by
  let f (J : Finset (Var π)) := (decPoly pub c u).coeff (∑ v ∈ J, Finsupp.single v 1)
  have hsum {J : Finset (Var π)} (hJI : J ⊆ I) :
      ∑ B ∈ J.powerset, f B = ∑ B ∈ I.powerset, if B ⊆ J then f B else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨h.trans hJI, h⟩, And.right⟩
  change f I = mobiusCoeff _ I
  simp only [mobiusCoeff, boolEval_indicatorPoint_decPoly_eq_sum_coeff]
  rw [Finset.sum_congr rfl (fun J hJ => congrArg
    (fun x : ℤ => (-1 : ℤ) ^ (I \ J).card * x) (hsum (Finset.mem_powerset.mp hJ)))]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, Finset.sum_eq_single I]
  · rw [← Finset.sum_filter]
    have hf : (I.powerset.filter fun B => I ⊆ B) = {I} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => by subst J; exact ⟨le_rfl, le_rfl⟩⟩
    rw [hf]
    simp
  · intro B hB hBI
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hb := Finset.mem_powerset.mp hB
    have hcomp :
        (∑ J ∈ I.powerset.filter (fun J => B ⊆ J), (-1 : ℤ) ^ (I \ J).card) =
          ∑ K ∈ (I \ B).powerset, (-1 : ℤ) ^ K.card := by
      refine Finset.sum_nbij' (I \ ·) (I \ ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro J hJ
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff le_rfl (Finset.mem_filter.mp hJ).2)
      · intro K hK
        have hKsub := Finset.mem_powerset.mp hK
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        exact fun v hv => Finset.mem_sdiff.mpr
          ⟨hb hv, fun hvK => (Finset.mem_sdiff.mp (hKsub hvK)).2 hv⟩
      · intro J hJ
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
      · intro K hK
        exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hK).trans Finset.sdiff_subset)
    have hne : (I \ B).Nonempty := by
      refine Finset.ne_empty_iff_nonempty.mp fun hempty => hBI ?_
      exact Finset.Subset.antisymm hb (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    rw [hcomp, Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_mul]
  · simp

/-- Every subset of a dictionary entry is again a dictionary entry. -/
theorem dictionary_mem_of_subset {π : TransitionParams} {I J : Finset (Var π)}
    (hI : I ∈ dictionary π) (hJI : J ⊆ I) : J ∈ dictionary π := by
  simp only [dictionary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_image_iff] at hI ⊢
  exact ⟨fun r hr => (Finset.card_le_card (Finset.filter_subset_filter _ hJI)).trans (hI.1 r hr),
    hI.2.mono hJI⟩

theorem powerset_eq_dictionary_filter {π : TransitionParams} {I : Finset (Var π)}
    (hI : I ∈ dictionary π) : I.powerset = (dictionary π).filter (· ⊆ I) := by
  ext J
  simp only [Finset.mem_powerset, Finset.mem_filter]
  exact ⟨fun h => ⟨dictionary_mem_of_subset hI h, h⟩, And.right⟩

/-- A Boolean evaluation at a dictionary entry only needs the supplied dictionary coefficients. -/
theorem boolEval_decPoly_eq_sum_coeffsOn {π : TransitionParams}
    (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2)) (u : DecCoins π)
    {I : Finset (Var π)} (hI : I ∈ dictionary π) :
    boolEval (indicatorPoint I) (decPoly pub c u) =
      (((monomialSets π).zip (coeffsOn π (decPoly pub c u))).map
        (fun p => if p.1 ⊆ I then p.2 else 0)).sum := by
  have zip_map {α β : Type} (f : α → β) (l : List α) :
      l.zip (l.map f) = l.map (fun x => (x, f x)) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  rw [boolEval_indicatorPoint_decPoly_eq_sum_coeff, coeffsOn, zip_map,
    powerset_eq_dictionary_filter hI, Finset.sum_filter, ← toFinset_monomialSets,
    List.sum_toFinset _ (nodup_monomialSets π), List.map_map]
  rfl

end LevelledHE.Lib.TransitionAlt

end
