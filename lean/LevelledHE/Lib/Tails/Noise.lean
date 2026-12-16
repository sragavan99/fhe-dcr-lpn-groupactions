module

public import LevelledHE.Defs.Prefix
public import LevelledHE.Statements.lem_chernoff
public import LevelledHE.Statements.lem_hoeffding
import LevelledHE.Sanity.Prefix
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal

/-! # Tail bounds for the Hamming weight of a fresh noise word -/

@[expose] public section

namespace LevelledHE.Lib.Tails

open Cslib Cslib.Probability

theorem tauBar_le_rate (r : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : tauBar r τ ≤ τ := by
  unfold tauBar
  have h : 1 - 1 / (r : ℝ) ≤ 1 := by
    have h' : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith only [h']
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h hτ

theorem tauBar_pos_of_prime (r : ℕ) [Fact r.Prime] {τ : ℝ} (hτ : 0 < τ) :
    0 < tauBar r τ := by
  have hr : (1 : ℝ) < r := by exact_mod_cast (Fact.out : r.Prime).one_lt
  have hdiv : 1 / (r : ℝ) < 1 :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < r)).mpr (by simpa only [one_mul] using hr)
  exact mul_pos (sub_pos.mpr hdiv) hτ

private def nonzeroScore {F : Type} [Zero F] [DecidableEq F] (x : F) : ℝ :=
  if x ≠ 0 then 1 else 0

private theorem hammingNorm_eq_sum_nonzeroScore {ι F : Type} [Fintype ι] [Zero F]
    [DecidableEq F] (f : ι → F) :
    (hammingNorm f : ℝ) = ∑ i, nonzeroScore (f i) := by
  simp only [hammingNorm, nonzeroScore, Finset.sum_boole]

private theorem replacement_hamming_mean (r k : ℕ) [NeZero r] {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    (∑ f, (replacementNoiseVec r τ k f).toReal * (hammingNorm f : ℝ)) = tauBar r τ * k := by
  simp_rw [hammingNorm_eq_sum_nonzeroScore]
  rw [replacementNoiseVec, PMF.sum_pi_mul_sum]
  have hsingle : (∑ x, (replacementNoise r τ x).toReal * nonzeroScore x) = tauBar r τ := by
    have hsum : (∑ x, (replacementNoise r τ x).toReal) = 1 := PMF.sum_toReal _
    have hzero := Sanity.Prefix.replacementNoise_apply_zero_eq r hτ₀ hτ₁
    have hsplit : (∑ x, (replacementNoise r τ x).toReal * nonzeroScore x) +
        (replacementNoise r τ 0).toReal = ∑ x, (replacementNoise r τ x).toReal := by
      have hzeroSum : (∑ x : ZMod r, if x = 0 then (replacementNoise r τ x).toReal else 0) =
          (replacementNoise r τ 0).toReal := by
        rw [Finset.sum_eq_single (0 : ZMod r)]
        · simp
        · intro x _ hx
          simp only [hx, ite_false]
        · simp
      rw [← hzeroSum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by by_cases hx : x = 0 <;> simp [nonzeroScore, hx])
    linarith only [hsplit, hsum, hzero]
  simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_comm _ _

/-- A deviation from the expected number of nonzero entries of a fresh batch. -/
theorem replacement_batch_tail (chernoff : Statements.lem_chernoff) (r : ℕ) [Fact r.Prime]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1 / 8) (d m : ℕ) (hd : 1 ≤ d)
    (hm : 16 * (d : ℝ) ^ 2 / tauBar r τ ≤ m) :
    Pr[replacementNoiseVec r τ m,
        {f | tauBar r τ * m / (16 * d) < |(hammingNorm f : ℝ) - tauBar r τ * m|}] ≤
      2 * Real.exp (-(tauBar r τ * m) / (768 * (d : ℝ) ^ 2)) := by
  let p := replacementNoise r τ
  let E := tauBar r τ * m
  let Δ := E / (16 * d)
  let S (f : Fin m → ZMod r) : ℝ := ∑ i, nonzeroScore (f i)
  have hmean : (∑ f, (replacementNoiseVec r τ m f).toReal * S f) = E := by
    simpa only [S, ← hammingNorm_eq_sum_nonzeroScore] using
      replacement_hamming_mean r m hτ₀.le (by linarith only [hτ₁])
  have ht : 0 < tauBar r τ := tauBar_pos_of_prime r hτ₀
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith only [hd']
  have hm' : (0 : ℝ) < m :=
    lt_of_lt_of_le (div_pos (by positivity) ht) hm
  have hE : 0 < E := mul_pos ht hm'
  have hΔ : 0 < Δ := div_pos hE (by positivity)
  have hΔE : Δ < E := div_lt_self hE (by linarith only [hd'])
  have hbinary (i : Fin m) (x : ZMod r) (_ : x ∈ p.support) :
      nonzeroScore x = 0 ∨ nonzeroScore x = 1 := by
    by_cases hx : x = 0 <;> simp [nonzeroScore, hx]
  have htail := (chernoff (Fin m) (fun _ => ZMod r) (fun _ => p)
    (fun _ => nonzeroScore) hbinary).2
  let ES := ∑ f, (replacementNoiseVec r τ m f).toReal * S f
  change ∀ Δ' : ℝ, 0 < Δ' → Δ' < ES →
    Pr[replacementNoiseVec r τ m, {f | Δ' ≤ |S f - ES|}] ≤ 2 * Real.exp (-(Δ' ^ 2 / (3 * ES)))
    at htail
  change ES = E at hmean
  rw [hmean] at htail
  have htail' := htail Δ hΔ hΔE
  have hexp : -(Δ ^ 2 / (3 * E)) = -E / (768 * (d : ℝ) ^ 2) := by
    dsimp only [Δ]
    field_simp; ring
  change _ ≤ 2 * Real.exp (-(Δ ^ 2 / (3 * E))) at htail'
  rw [hexp] at htail'
  refine le_trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((replacementNoiseVec r τ m).toOuterMeasure.mono ?_)) htail'
  intro f hf
  change Δ < |(hammingNorm f : ℝ) - E| at hf
  change Δ ≤ |S f - E|
  dsimp only [S]
  rw [← hammingNorm_eq_sum_nonzeroScore]
  exact le_of_lt hf

/-- With rate at most one eighth, the probability of a non-light word has the claimed
one-sided Hoeffding bound. -/
theorem replacement_not_light (hoeffding : Statements.lem_hoeffding) (r : ℕ) [Fact r.Prime]
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1 / 8) (d : ℕ) (hd : 1 ≤ d) :
    Pr[replacementNoiseVec r τ d, {f | ¬IsLight f}] ≤ Real.exp (-(d : ℝ) / 32) := by
  let p := replacementNoise r τ
  let S (f : Fin d → ZMod r) : ℝ := ∑ i, nonzeroScore (f i)
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmean : (∑ f, (replacementNoiseVec r τ d f).toReal * S f) = tauBar r τ * d := by
    simpa only [S, ← hammingNorm_eq_sum_nonzeroScore] using
      replacement_hamming_mean r d hτ₀ (by linarith only [hτ₁])
  have htail := (hoeffding.1 (Fin d) (fun _ => ZMod r) (fun _ => p) (fun _ => nonzeroScore)
    1 (by simpa using hd) one_pos
    (fun _ => ⟨0, fun x _ => by by_cases hx : x = 0 <;> simp [nonzeroScore, hx]⟩)
    ((d : ℝ) / 8) (by positivity)).1
  change Pr[replacementNoiseVec r τ d,
      {f | (d : ℝ) / 8 ≤ S f - ∑ g, (replacementNoiseVec r τ d g).toReal * S g}] ≤
    Real.exp (-(2 * ((d : ℝ) / 8) ^ 2) / ((Fintype.card (Fin d) : ℝ) * (1 : ℝ) ^ 2)) at htail
  rw [hmean, Fintype.card_fin, one_pow, mul_one,
    show -(2 * ((d : ℝ) / 8) ^ 2) / d = -(d : ℝ) / 32 by
      field_simp; ring] at htail
  refine le_trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((replacementNoiseVec r τ d).toOuterMeasure.mono ?_)) htail
  intro f hf
  change ¬ (hammingNorm f : ℝ) ≤ (d : ℝ) / 4 at hf
  change (d : ℝ) / 8 ≤ S f - tauBar r τ * d
  dsimp only [S]
  rw [← hammingNorm_eq_sum_nonzeroScore]
  have hμ : tauBar r τ * d ≤ 1 / 8 * (d : ℝ) :=
    mul_le_mul_of_nonneg_right ((tauBar_le_rate r hτ₀).trans hτ₁) hdp.le
  linarith only [lt_of_not_ge hf, hμ]

end LevelledHE.Lib.Tails

end
