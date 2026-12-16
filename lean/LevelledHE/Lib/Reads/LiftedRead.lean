module

public import LevelledHE.Statements.lem_masked_read
public import LevelledHE.Sanity.Transition

/-! The coefficient lifts and the true-point congruence for lifted reads. -/

@[expose] public section

namespace LevelledHE.Lib.Reads

open MvPolynomial
open scoped Matrix

theorem liftCoeff_pair_and_modEq (r κ u : ℕ) :
    (liftCoeff r κ u = (κ : ℤ) - r ∨ liftCoeff r κ u = κ) ∧
      liftCoeff r κ u ≡ κ [ZMOD (r : ℤ)] := by
  by_cases hu : u < κ
  · rw [liftCoeff, ite_eq_left hu]
    refine ⟨Or.inl rfl, (Int.modEq_iff_dvd).2 ?_⟩
    simpa only [sub_sub_cancel] using dvd_refl (r : ℤ)
  · rw [liftCoeff, ite_eq_right hu]
    exact ⟨Or.inr rfl, Int.ModEq.refl _⟩

theorem sum_liftCoeff_eq_zero {r κ : ℕ} (hκ : κ ≤ r) :
    ∑ u ∈ Finset.range r, liftCoeff r κ u = 0 := by
  have hfilter : (Finset.range r).filter (· < κ) = Finset.range κ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le hκ, h⟩⟩
  have hsum : (∑ u ∈ Finset.range r, if u < κ then (r : ℤ) else 0) = (κ : ℤ) * r := by
    rw [← Finset.sum_filter (· < κ), hfilter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    ∑ u ∈ Finset.range r, liftCoeff r κ u =
        ∑ u ∈ Finset.range r, ((κ : ℤ) - if u < κ then (r : ℤ) else 0) := by
      exact Finset.sum_congr rfl fun u _ => by unfold liftCoeff; split_ifs <;> simp
    _ = 0 := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
        sub_self]

/-- The variables of one block are the pairs consisting of a mask coordinate and a nonzero value. -/
private def varBlockEquiv {π : TransitionParams} {r : ℕ} (hr : r ∈ π.R) :
    ↥(Finset.univ.filter fun v : Var π => v.r = r) ≃ Fin (π.d r) × (Finset.Ioo 0 r) where
  toFun v :=
    let he := (Finset.mem_filter.mp v.2).2
    (he ▸ v.1.jFin, ⟨v.1.a, by
      have hv := (TransitionParams.mem_varSet.mp v.1.2).2.2
      change 0 < v.1.a ∧ v.1.a < v.1.r at hv
      rw [he] at hv
      exact Finset.mem_Ioo.mpr hv⟩)
  invFun ja := ⟨⟨(r, ja.1, ja.2), TransitionParams.mem_varSet.mpr
    ⟨hr, ja.1.isLt, Finset.mem_Ioo.mp ja.2.2⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨p, j, a⟩, hv⟩, hm⟩
    have he := (Finset.mem_filter.mp hm).2
    change p = r at he
    subst p
    rfl
  right_inv := by
    rintro ⟨⟨j, hj⟩, ⟨a, ha⟩⟩
    rfl

private theorem sum_kappa_truePoint {π : TransitionParams} (pub : TransitionPublic π)
    (f : Mask π) {r : ℕ} (hr : r ∈ π.R) (ω : Fin (4 * π.t) → ZMod r) :
    (∑ v : Var π, if h : v.r = r then (kappa pub r ω v h : ℤ) *
      (if truePoint f v then 1 else 0) else 0) =
      ∑ j : Fin (π.d r), ∑ a ∈ Finset.Ioo 0 r,
        ((-(a : ZMod r) * ((pub.A r)ᵀ *ᵥ ω) j).val : ℤ) *
          (if f r j = (a : ZMod r) then 1 else 0) := by
  classical
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  let e := varBlockEquiv hr
  let g := fun (ja : Fin (π.d r) × (Finset.Ioo 0 r)) =>
    ((-(ja.2.val : ZMod r) * ((pub.A r)ᵀ *ᵥ ω) ja.1).val : ℤ) *
      (if f r ja.1 = (ja.2.val : ZMod r) then 1 else 0)
  refine Eq.trans (b := ∑ ja, g ja) ?_ ?_
  · refine Finset.sum_nbij' e e.symm (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) (fun v _ => e.symm_apply_apply v)
      (fun ja _ => e.apply_symm_apply ja) ?_
    rintro ⟨⟨⟨p, j, a⟩, hv⟩, hm⟩ _
    have he := (Finset.mem_filter.mp hm).2
    change p = r at he
    subst p
    let j' : Fin (π.d r) := ⟨j, (TransitionParams.mem_varSet.mp hv).2.1⟩
    let c : ℤ := ((-(a : ZMod r) * ((pub.A r)ᵀ *ᵥ ω) j').val : ℤ)
    change c * (if decide (f r j' = (a : ZMod r)) = true then 1 else 0) =
      c * (if f r j' = (a : ZMod r) then 1 else 0)
    by_cases h : f r j' = (a : ZMod r) <;> simp [h]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Finset.sum_subtype (Finset.Ioo 0 r) (fun _ => Iff.rfl) fun a =>
      ((-(a : ZMod r) * ((pub.A r)ᵀ *ᵥ ω) j).val : ℤ) *
        (if f r j = (a : ZMod r) then 1 else 0)).symm

theorem boolEval_liftedRead_truePoint_modEq (maskedRead : Statements.lem_masked_read)
    {π : TransitionParams} (key : TransitionKey π) (hkey : key.Valid) {r : ℕ}
    (hr : r ∈ π.R) (hprime : r.Prime) (ω : Fin (4 * π.t) → ZMod r) (u : ReadCoins π r) :
    boolEval (truePoint key.mask) (liftedRead key.pub r ω u) ≡
      ((ω ⬝ᵥ fun i => if exponentBits π key.pub.N i then 1 else 0).val : ℤ)
      [ZMOD (r : ℤ)] := by
  rw [Sanity.Transition.boolEval_liftedRead]
  have hsum :
      (∑ v : Var π, if h : v.r = r then liftCoeff r (kappa key.pub r ω v h) (u v) *
        (if truePoint key.mask v then 1 else 0) else 0) ≡
      (∑ v : Var π, if h : v.r = r then (kappa key.pub r ω v h : ℤ) *
        (if truePoint key.mask v then 1 else 0) else 0) [ZMOD (r : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v.r = r
    · rw [dite_eq_left hv, dite_eq_left hv, Int.cast_mul, Int.cast_mul]
      congr 1
      exact (ZMod.intCast_eq_intCast_iff _ _ r).2 (liftCoeff_pair_and_modEq _ _ _).2
    · rw [dite_eq_right hv, dite_eq_right hv]
  let : NeZero r := ⟨hprime.ne_zero⟩
  have hcenter : (ω ⬝ᵥ key.pub.y r).valMinAbs ≡ (ω ⬝ᵥ key.pub.y r).val [ZMOD (r : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, ZMod.coe_valMinAbs, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  refine (hcenter.add hsum).trans ?_
  rw [sum_kappa_truePoint key.pub key.mask hr ω]
  exact (maskedRead r π.t (π.d r) hprime (key.pub.A r) (key.mask r) _
    (key.pub.y r) ω (hkey.masked r hr)).2.symm

theorem totalDegree_liftedRead_le {π : TransitionParams} (pub : TransitionPublic π) (r : ℕ)
    (ω : Fin (4 * π.t) → ZMod r) (u : ReadCoins π r) :
    (liftedRead pub r ω u).totalDegree ≤ 1 := by
  rw [liftedRead]
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le _) ?_)
  refine totalDegree_finsetSum_le fun v _ => ?_
  split_ifs
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
  · simp

/-- A lifted read uses only indicators of its field. -/
theorem field_of_mem_vars_liftedRead {π : TransitionParams} (pub : TransitionPublic π) (r : ℕ)
    (ω : Fin (4 * π.t) → ZMod r) (u : ReadCoins π r) {v : Var π}
    (hv : v ∈ (liftedRead pub r ω u).vars) : v.r = r := by
  rw [liftedRead] at hv
  have hsum := vars_add_subset _ _ hv
  rw [vars_C, Finset.empty_union] at hsum
  obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hsum)
  split_ifs at hw with hr
  · have hX := vars_mul _ _ hw
    rw [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at hX
    exact hX.symm ▸ hr
  · simp only [vars_0, Finset.notMem_empty] at hw

end LevelledHE.Lib.Reads

end
