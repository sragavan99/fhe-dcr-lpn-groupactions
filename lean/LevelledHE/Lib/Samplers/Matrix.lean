module

public import LevelledHE.Lib.Samplers.Retry
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.BigOperators.Intervals

/-! Invertible matrices over an odd prime field comprise more than half of all square matrices. -/

@[expose] public section

namespace LevelledHE.Lib.Samplers

open Cslib Cslib.Probability
open scoped ENNReal BigOperators

private theorem inverse_power_product_lower (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 3) (n : ℕ) :
    (1 / 2 : ℝ) + x ^ n / 2 ≤ ∏ i ∈ Finset.range n, (1 - x ^ (i + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hx1 : x ≤ 1 := by linarith
    have hn : x ^ n ≤ 1 := pow_le_one₀ hx hx1
    have hnext : 0 ≤ 1 - x ^ (n + 1) := sub_nonneg.mpr (pow_le_one₀ hx hx1)
    have hterm : 0 ≤ 1 - (2 + x ^ n) * x := by
      apply sub_nonneg.mpr
      calc
        _ ≤ (2 + 1) * x := mul_le_mul_of_nonneg_right (by linarith) hx
        _ ≤ _ := by linarith
    calc
      _ ≤ (1 / 2 + x ^ n / 2) * (1 - x ^ (n + 1)) := by
        have h := mul_nonneg (show 0 ≤ x ^ n / 2 by positivity) hterm
        rw [pow_succ]
        linarith only [show
          (1 / 2 + x ^ n / 2) * (1 - x ^ n * x) - (1 / 2 + x ^ n * x / 2) =
            (x ^ n / 2) * (1 - (2 + x ^ n) * x) by ring, h]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hnext

private theorem count_invertible (r dim : ℕ) [NeZero r] (hr : r.Prime) :
    (Finset.univ.filter (fun M : Matrix (Fin dim) (Fin dim) (ZMod r) =>
      IsUnit M.det)).card = ∏ i : Fin dim, (r ^ dim - r ^ (i : ℕ)) := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  let M := Matrix (Fin dim) (Fin dim) (ZMod r)
  let e : Mˣ ≃ {x : M // IsUnit x.det} :=
    { toFun := fun u => ⟨u, (Matrix.isUnit_iff_isUnit_det _).mp u.isUnit⟩
      invFun := fun x => ((Matrix.isUnit_iff_isUnit_det _).mpr x.2).unit
      left_inv := fun u => Units.ext
        (((Matrix.isUnit_iff_isUnit_det (u : M)).mpr
          ((Matrix.isUnit_iff_isUnit_det (u : M)).mp u.isUnit)).unit_spec)
      right_inv := fun x => Subtype.ext
        (((Matrix.isUnit_iff_isUnit_det (x : M)).mpr x.2).unit_spec) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr e]
  simpa only [ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod r) dim

private theorem invertible_sampler_success_toReal (r dim tries : ℕ) [NeZero r] (hr : r.Prime) :
    (invertibleSampler r dim tries).successProb.toReal =
      ∏ i ∈ Finset.range dim, (1 - (r : ℝ)⁻¹ ^ (i + 1)) := by
  classical
  change ((ProbComp.eval (ProbComp.uniform (Matrix (Fin dim) (Fin dim) (ZMod r)))).toOuterMeasure
    {M | IsUnit M.det}).toReal = _
  rw [ProbComp.eval_uniform, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard : Fintype.card (Matrix (Fin dim) (Fin dim) (ZMod r)) = r ^ (dim * dim) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card] using
      (Matrix.card_matrix (m := Fin dim) (n := Fin dim) (α := ZMod r))
  change ((Finset.univ.filter fun M : Matrix (Fin dim) (Fin dim) (ZMod r) => IsUnit M.det).card : ℝ) /
    (Fintype.card (Matrix (Fin dim) (Fin dim) (ZMod r)) : ℝ) = _
  rw [hcard, count_invertible r dim hr, Nat.cast_prod, Nat.cast_pow, pow_mul]
  have he : ((r : ℝ) ^ dim) ^ dim = ∏ _i : Fin dim, (r : ℝ) ^ dim := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [he, ← Finset.prod_div_distrib]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hterm (i : Fin dim) :
      ((r ^ dim - r ^ (i : ℕ) : ℕ) : ℝ) / (r : ℝ) ^ dim =
        1 - (r : ℝ)⁻¹ ^ (dim - (i : ℕ)) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right hr.pos i.isLt.le), Nat.cast_pow, Nat.cast_pow,
      sub_div, div_self (by positivity), inv_pow]
    have heq : (r : ℝ) ^ dim = (r : ℝ) ^ (i : ℕ) * (r : ℝ) ^ (dim - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
    nth_rw 1 [heq]
    field_simp [hrpos.ne']
  simp_rw [hterm]
  rw [Fin.prod_univ_eq_prod_range (fun i => (1 - (r : ℝ)⁻¹ ^ (dim - i))) dim]
  rw [← Finset.prod_range_reflect (fun i => (1 - (r : ℝ)⁻¹ ^ (i + 1))) dim]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [show dim - i = dim - 1 - i + 1 by omega]

theorem invertible_sampler (r : ℕ) [NeZero r] (hr : r.Prime) (hr2 : r ≠ 2)
    (dim tries : ℕ) :
    1 / 2 < (invertibleSampler r dim tries).successProb ∧
    (1 ≤ tries → (invertibleSampler r dim tries).exhaustion < ((2 : ℝ≥0∞) ^ tries)⁻¹) := by
  let s := invertibleSampler r dim tries
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hrc : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hrpos : (0 : ℝ) < r := by linarith
  have hs_le : s.successProb ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  have hs : (1 : ℝ≥0∞) / 2 < s.successProb := by
    apply (ENNReal.toReal_lt_toReal (by simp)
      (ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) hs_le)).mp
    rw [show s.successProb.toReal = _ from invertible_sampler_success_toReal r dim tries hr]
    rw [show ((1 : ℝ≥0∞) / 2).toReal = (1 : ℝ) / 2 by norm_num]
    have h := inverse_power_product_lower ((r : ℝ)⁻¹) (by positivity)
      (by rw [← one_div, div_le_div_iff_of_pos_left (by norm_num) hrpos (by norm_num)]; exact hrc) dim
    have hxpos : 0 < (r : ℝ)⁻¹ ^ dim / 2 := by positivity
    exact (lt_add_of_pos_right _ hxpos).trans_le h
  refine ⟨hs, ?_⟩
  intro htries
  have hf : 1 - s.successProb < (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top (by simp) hs_le) hs_le]
    have hh : (1 : ℝ≥0∞) = 2⁻¹ + 1 / 2 := by
      simpa only [one_div] using (ENNReal.add_halves 1).symm
    rw [hh]
    exact ENNReal.add_lt_add_left (by simp) hs
  rw [show (invertibleSampler r dim tries).exhaustion = _ from exhaustion_eq s,
    show s.cap = tries from rfl, ENNReal.inv_pow]
  exact (ENNReal.pow_lt_pow_left_iff (by omega : tries ≠ 0)).mpr hf

end LevelledHE.Lib.Samplers

end
