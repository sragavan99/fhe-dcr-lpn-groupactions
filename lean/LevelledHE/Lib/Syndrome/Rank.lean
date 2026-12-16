module

public import LevelledHE.Defs.Prefix
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.GeomSum

/-! Rank and dependence bounds for uniformly sampled finite-field matrices. -/

@[expose] public section

namespace LevelledHE.Lib.Syndrome

open Cslib Cslib.Probability
open scoped BigOperators ENNReal Matrix

theorem row_independent_iff_rank {r a b : ℕ} [Fact r.Prime]
    (A : Matrix (Fin a) (Fin b) (ZMod r)) :
    LinearIndependent (ZMod r) A.row ↔ A.rank = a := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, A.finrank_span_range_row,
    Fintype.card_fin, eq_comm]

theorem exists_rank_eq_height {r a b : ℕ} [Fact r.Prime] (h : a ≤ b) :
    ∃ A : Matrix (Fin a) (Fin b) (ZMod r), A.rank = a := by
  let v : Fin a → Fin b → ZMod r := (Pi.basisFun (ZMod r) (Fin b)) ∘ Fin.castLE h
  have hv : LinearIndependent (ZMod r) v :=
    (Pi.basisFun (ZMod r) (Fin b)).linearIndependent.comp _ (Fin.castLE_injective h)
  exact ⟨Matrix.of v, (row_independent_iff_rank _).mp hv⟩

open Classical in
private theorem card_filter_mem_span_le {r a b : ℕ} [Fact r.Prime]
    (v : Fin a → Fin b → ZMod r) :
    (Finset.univ.filter (fun x => x ∈ Submodule.span (ZMod r) (Set.range v))).card ≤ r ^ a := by
  classical
  let f := Fintype.linearCombination (ZMod r) v
  have hset :
      Finset.univ.filter (fun x => x ∈ Submodule.span (ZMod r) (Set.range v)) =
        Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← Fintype.range_linearCombination (ZMod r) v]
    rfl
  rw [hset]
  calc
    _ ≤ (Finset.univ : Finset (Fin a → ZMod r)).card := Finset.card_image_le
    _ = r ^ a := by simp [ZMod.card]

private theorem uniform_mem_span_le {r a b : ℕ} [Fact r.Prime]
    (v : Fin a → Fin b → ZMod r) :
    (PMF.uniformOfFintype (Fin b → ZMod r)).toOuterMeasure
        (Submodule.span (ZMod r) (Set.range v) : Set (Fin b → ZMod r)) ≤
      (r : ℝ≥0∞) ^ a / (r : ℝ≥0∞) ^ b := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, div_eq_mul_inv]
  gcongr
  exact_mod_cast card_filter_mem_span_le v

private theorem dependent_rows_ennreal_le {r : ℕ} [Fact r.Prime] (b : ℕ) :
    ∀ a : ℕ,
    (PMF.uniformOfFintype (Fin a → Fin b → ZMod r)).toOuterMeasure
        {v | ¬ LinearIndependent (ZMod r) v} ≤
      ∑ i ∈ Finset.range a, (r : ℝ≥0∞) ^ i / (r : ℝ≥0∞) ^ b := by
  intro a
  induction a with
  | zero =>
    have hempty : {v : Fin 0 → Fin b → ZMod r | ¬ LinearIndependent (ZMod r) v} =
        ∅ := by
      ext v
      simp
    rw [hempty]
    simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    let e : (Fin (a + 1) → Fin b → ZMod r) ≃
        (Fin a → Fin b → ZMod r) × (Fin b → ZMod r) :=
      (Fin.consEquiv fun _ : Fin (a + 1) => Fin b → ZMod r).symm.trans (Equiv.prodComm _ _)
    refine PMF.toOuterMeasure_uniformOfFintype_cond_le e
      (fun v : Fin a → Fin b → ZMod r => LinearIndependent (ZMod r) v)
      (fun v : Fin (a + 1) → Fin b → ZMod r => ¬ LinearIndependent (ZMod r) v) ih ?_
    intro v hv
    have hbad : {x : Fin b → ZMod r | ¬ LinearIndependent (ZMod r) (e.symm (v, x))} =
        Submodule.span (ZMod r) (Set.range v) := by
      ext x
      change (¬ LinearIndependent (ZMod r) (Fin.cons x v)) ↔ _
      simp [linearIndependent_finCons, hv]
    rw [hbad]
    exact uniform_mem_span_le v

theorem dependent_rows_le {r : ℕ} [Fact r.Prime] (a b : ℕ) :
    Pr[PMF.uniformOfFintype (Fin a → Fin b → ZMod r), {v | ¬ LinearIndependent (ZMod r) v}] ≤
      (r : ℝ) ^ ((a : ℤ) - b) / ((r : ℝ) - 1) := by
  have hr : (1 : ℝ) < r := by exact_mod_cast (Fact.out : r.Prime).one_lt
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans hr
  calc
    _ ≤ (∑ i ∈ Finset.range a, (r : ℝ≥0∞) ^ i / (r : ℝ≥0∞) ^ b).toReal := by
      apply ENNReal.toReal_mono _ (dependent_rows_ennreal_le b a)
      refine ENNReal.sum_ne_top.mpr fun i _ => ?_
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by exact_mod_cast hr0.ne')))
    _ = (∑ i ∈ Finset.range a, (r : ℝ) ^ i) / (r : ℝ) ^ b := by
      rw [ENNReal.toReal_sum (fun i _ => by
        rw [div_eq_mul_inv]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
          (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by exact_mod_cast hr0.ne'))))]
      simp_rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast]
      rw [Finset.sum_div]
    _ ≤ (r : ℝ) ^ ((a : ℤ) - b) / ((r : ℝ) - 1) := by
      rw [geom_sum_eq hr.ne', zpow_sub₀ hr0.ne', zpow_natCast, zpow_natCast]
      have hden : 0 < (r : ℝ) - 1 := sub_pos.mpr hr
      have hpow : 0 < (r : ℝ) ^ b := pow_pos hr0 _
      apply (div_le_div_iff₀ hpow hden).mpr
      rw [div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hpow.ne']
      exact sub_le_self _ zero_le_one

end LevelledHE.Lib.Syndrome

end
