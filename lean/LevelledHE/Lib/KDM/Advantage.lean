module

public import LevelledHE.Defs.Adversary
public import CslibFrontier.Probability.PMF.RealExpect
public import CslibFrontier.Probability.PMF.Bool
public import CslibFrontier.Probability.PMF.Map
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal BigOperators

/-- The real probability of accepting in a Boolean experiment. -/
noncomputable def acceptance (p : PMF Bool) : ℝ := (p true).toReal

/-- The signed acceptance gap between the two challenges. -/
noncomputable def acceptanceGap (p : Bool → PMF Bool) : ℝ :=
  acceptance (p true) - acceptance (p false)

/-- At a fixed vector of exponent ciphertexts, independently test the real challenge
and a fresh known-bit challenge, and flip the first answer on an incorrect prediction. -/
noncomputable def reflectAnswer (p : Bool → PMF Bool) (b : Bool) : PMF Bool :=
  (PMF.uniformOfFintype Bool).bind fun trial =>
    (p b).bind fun answer => (p trial).map fun guess =>
      if guess = trial then answer else !answer

private theorem reflectAnswer_acceptance (p : Bool → PMF Bool) (b : Bool) :
    acceptance (reflectAnswer p b) =
      (1 + acceptanceGap p) / 2 * acceptance (p b) +
      (1 - acceptanceGap p) / 2 * (1 - acceptance (p b)) := by
  simp only [reflectAnswer, acceptance, acceptanceGap, PMF.bind_apply_toReal,
    PMF.map_apply_toReal, Fintype.sum_bool]
  norm_num [PMF.uniformOfFintype_apply, Fintype.card_bool, PMF.toReal_false_eq_one_sub]
  ring

/-- With independent challenges and independent test coins, the signed reflected
gap is the square of the original signed gap for every fixed exponent-bit vector. -/
theorem reflectAnswer_gap (p : Bool → PMF Bool) :
    acceptanceGap (reflectAnswer p) = acceptanceGap p ^ 2 := by
  unfold acceptanceGap
  rw [reflectAnswer_acceptance, reflectAnswer_acceptance]
  unfold acceptanceGap
  ring

private noncomputable def average {U : Type*} (μ : PMF U) (f : U → ℝ) : ℝ :=
  ∑' u, (μ u).toReal * f u

private theorem summable_average {U : Type*} (μ : PMF U) {f : U → ℝ} {C : ℝ}
    (hf : ∀ u, |f u| ≤ C) : Summable fun u => (μ u).toReal * f u := by
  apply Summable.of_norm_bounded ((PMF.summable_toReal μ).mul_right C)
  intro u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf u) ENNReal.toReal_nonneg

private theorem average_acceptanceGap {U : Type*} (μ : PMF U) (p : U → Bool → PMF Bool) :
    acceptanceGap (fun b => μ.bind (fun u => p u b)) =
      average μ (fun u => acceptanceGap (p u)) := by
  unfold acceptanceGap acceptance average
  rw [PMF.bind_apply_toReal_tsum, PMF.bind_apply_toReal_tsum]
  have h (b : Bool) : Summable fun u => (μ u).toReal * ((p u b) true).toReal :=
    summable_average μ fun u => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact PMF.toReal_apply_le_one _ _
  simp only [mul_sub, (h true).tsum_sub (h false)]

private theorem average_sq_ge {U : Type*} (μ : PMF U) (f : U → ℝ) (hf : ∀ u, |f u| ≤ 1) :
    average μ f ^ 2 ≤ average μ (fun u => f u ^ 2) := by
  let M := average μ f
  have hs := summable_average μ hf
  have hsq : ∀ u, |f u ^ 2| ≤ 1 := by
    intro u
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hf u) 2).trans_eq (one_pow 2)
  have hs' := summable_average μ hsq
  have hb : 0 ≤ ∑' u, (μ u).toReal * (f u - M) ^ 2 :=
    tsum_nonneg fun u => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have heq (u : U) : (μ u).toReal * (f u - M) ^ 2 =
      (μ u).toReal * f u ^ 2 - 2 * M * ((μ u).toReal * f u) + (μ u).toReal * M ^ 2 := by
    ring
  rw [tsum_congr heq, (hs'.sub (hs.mul_left (2 * M))).tsum_add
    ((PMF.summable_toReal μ).mul_right (M ^ 2)),
    hs'.tsum_sub (hs.mul_left (2 * M)), tsum_mul_left, tsum_mul_right,
    PMF.tsum_toReal, one_mul] at hb
  change 0 ≤ average μ (fun u => f u ^ 2) - 2 * M * M + M ^ 2 at hb
  change M ^ 2 ≤ average μ (fun u => f u ^ 2)
  nlinarith only [hb]

private theorem abs_acceptanceGap_le_one (p : Bool → PMF Bool) : |acceptanceGap p| ≤ 1 := by
  apply abs_le.mpr
  unfold acceptanceGap acceptance
  exact ⟨by linarith only [ENNReal.toReal_nonneg (a := p true true), PMF.toReal_apply_le_one (p false) true],
    by linarith only [ENNReal.toReal_nonneg (a := p false true), PMF.toReal_apply_le_one (p true) true]⟩

/-- If the exact simulated law contains a fixed fraction of the ideal law, the
reflected two-call test has at least that fraction of the squared ideal advantage. -/
theorem squared_advantage_le {U : Type*} (ideal actual : PMF U) (p : U → Bool → PMF Bool)
    {factor : ℝ} (hf : 0 ≤ factor)
    (hdom : ∀ u, factor * (ideal u).toReal ≤ (actual u).toReal) :
    factor * |acceptanceGap (fun b => ideal.bind (fun u => p u b))| ^ 2 ≤
      acceptanceGap (fun b => actual.bind (fun u => reflectAnswer (p u) b)) := by
  have habs (u : U) := abs_acceptanceGap_le_one (p u)
  rw [sq_abs, average_acceptanceGap, average_acceptanceGap]
  simp only [reflectAnswer_gap]
  refine (mul_le_mul_of_nonneg_left (average_sq_ge ideal _ habs) hf).trans ?_
  have hbound (u : U) : |acceptanceGap (p u) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (habs u) 2).trans_eq (one_pow 2)
  unfold average
  rw [← tsum_mul_left]
  apply (summable_average ideal hbound |>.mul_left factor).tsum_le_tsum
    (fun u => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hdom u) (sq_nonneg _))
    (summable_average actual hbound)

/-- Statistical distance bounds the change in the true probability of a Boolean test. -/
theorem acceptance_sub_le_of_close {p q : PMF Bool} {e : ℝ} (he : 0 ≤ e)
    (hc : CloseTo p q (ENNReal.ofReal e)) : |acceptance p - acceptance q| ≤ e := by
  have hd₁ := hc {true}
  have hd₂ := hc.symm {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hd₁ hd₂
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨q.apply_ne_top _, ENNReal.ofReal_ne_top⟩) hd₁
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨p.apply_ne_top _, ENNReal.ofReal_ne_top⟩) hd₂
  rw [ENNReal.toReal_add (q.apply_ne_top _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at h₁
  rw [ENNReal.toReal_add (p.apply_ne_top _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at h₂
  unfold acceptance
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Two per-challenge approximation errors add to at most twice the common error. -/
theorem abs_gap_le_of_close {p q : Bool → PMF Bool} {e : ℝ} (he : 0 ≤ e)
    (hc : ∀ b, CloseTo (p b) (q b) (ENNReal.ofReal e)) :
    |acceptanceGap p| ≤ |acceptanceGap q| + 2 * e := by
  have h₀ := acceptance_sub_le_of_close he (hc false)
  have h₁ := acceptance_sub_le_of_close he (hc true)
  unfold acceptanceGap
  calc
    _ = |(acceptance (q true) - acceptance (q false)) +
        ((acceptance (p true) - acceptance (q true)) -
          (acceptance (p false) - acceptance (q false)))| := by congr 1; ring
    _ ≤ |acceptance (q true) - acceptance (q false)| +
        (|acceptance (p true) - acceptance (q true)| +
          |acceptance (p false) - acceptance (q false)|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ _ := by linarith only [h₀, h₁]

/-- The cslib-frontier game advantage is the absolute signed acceptance gap. -/
theorem game_advantage_eq_abs_gap (p : Bool → PMF Bool) :
    (Game.advantage (p false) (p true) : ℝ) = |acceptanceGap p| := by
  rw [Game.coe_advantage]
  unfold acceptanceGap acceptance
  rw [abs_sub_comm]
  rfl

end LevelledHE.Lib.KDM

end
