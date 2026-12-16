module

public import LevelledHE.Sanity.Amplifier
public import LevelledHE.Lib.SupportTest.Estimates
public import LevelledHE.Statements.lem_batch_reuse
public import LevelledHE.Statements.lem_column_test
public import CslibFrontier.Probability.PMF.EventCalculus
public import CslibFrontier.Probability.PMF.Event

@[expose] public section

namespace LevelledHE.Lib.Amplification

open Cslib Cslib.Probability LevelledHE.Sanity.Amplifier
open scoped Matrix

variable {r n : ℕ} [Fact r.Prime]

/-- A batch whose Hamming weight satisfies the tolerance of the batch-reuse lemma. -/
def IsTypicalBatch (τ : ℝ) {m : ℕ} (n : ℕ) (e : Fin m → ZMod r) : Prop :=
  |(hammingNorm e : ℝ) - tauBar r τ * m| ≤ tauBar r τ * m / (16 * (4 * n + 1 : ℕ))

theorem ampTrials_lower {γ : ℝ} : 16 / γ ≤ (ampTrials γ : ℝ) :=
  Nat.le_ceil _

theorem ampTrials_upper {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (ampTrials γ : ℝ) ≤ 17 * γ⁻¹ := by
  have hi : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 16 / γ by positivity)
  change (ampTrials γ : ℝ) < 16 / γ + 1 at hceil
  rw [div_eq_mul_inv] at hceil
  linarith only [hceil, hi]

theorem ampTrials_pos {γ : ℝ} (hγ : 0 < γ) : 1 ≤ ampTrials γ := by
  have hp : (0 : ℝ) < ampTrials γ := (by positivity : 0 < 16 / γ).trans_le ampTrials_lower
  exact Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hp

theorem ampReps_pos_and_tail {γ : ℝ} (hγ : 0 < γ) :
    1 ≤ ampReps n γ ∧
      2 * (1 + ((4 * n + 1 : ℕ) : ℝ) * ampTrials γ) *
          Real.exp (-((ampReps n γ : ℝ) * γ ^ 2) / 128) ≤ 1 / 32 := by
  let C : ℝ := 64 * ((4 * n + 1 : ℕ) + 1 : ℝ) * ampTrials γ
  have hT : (1 : ℝ) ≤ ampTrials γ := by exact_mod_cast ampTrials_pos hγ
  have hd : (1 : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 4 * n + 1 by omega)
  have hC : 1 < C := by
    unfold C
    have := mul_le_mul_of_nonneg_left hT
      (show (0 : ℝ) ≤ 64 * (((4 * n + 1 : ℕ) : ℝ) + 1) by positivity)
    nlinarith only [this, hd]
  have hk : 128 * γ⁻¹ ^ 2 * Real.log C ≤ (ampReps n γ : ℝ) := Nat.le_ceil _
  have hkpos : (0 : ℝ) < ampReps n γ := by
    have := Real.log_pos hC
    exact (by positivity : 0 < 128 * γ⁻¹ ^ 2 * Real.log C).trans_le hk
  refine ⟨Nat.one_le_iff_ne_zero.mpr (fun h => by simp [h] at hkpos), ?_⟩
  have hh : 128 * Real.log C ≤ (ampReps n γ : ℝ) * γ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg γ)
    convert hm using 1
    field_simp [ne_of_gt hγ]
  have hC0 : 0 < C := by linarith only [hC]
  have hE : Real.exp (-((ampReps n γ : ℝ) * γ ^ 2) / 128) ≤ C⁻¹ := by
    rw [← Real.exp_log hC0, ← Real.exp_neg, Real.exp_le_exp]
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ hC0]
  unfold C
  nlinarith only [hT]

theorem amp_failure_constants :
    Real.exp (-4) + (1 / 32 : ℝ) ≤ 1 / 20 := by
  rw [show (-4 : ℝ) = (4 : ℕ) * (-1) by norm_num, Real.exp_natCast_mul]
  have h := pow_le_pow_left₀ (Real.exp_nonneg (-1)) Real.exp_neg_one_lt_d9.le 4
  norm_num at h ⊢
  linarith only [h]

private theorem cast_ampSamples (n : ℕ) : (ampSamples n : ℝ) = 256 * (n : ℝ) ^ 8 := by
  simp only [ampSamples, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  norm_num

theorem dim_le_ampSamples (hn : 1 ≤ n) : 4 * n + 1 ≤ ampSamples n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ 1 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ hn' (by decide)
  rw [pow_one] at hpow
  exact_mod_cast (show ((4 * n + 1 : ℕ) : ℝ) ≤ (ampSamples n : ℝ) by
    rw [cast_ampSamples]
    push_cast
    linarith only [hn', hpow])

omit [Fact r.Prime] in
private theorem amp_batch_estimates {τ : ℝ} (hn : 2 ≤ n)
    (ht : 1 / (n : ℝ) ≤ tauBar r τ) :
    16 * ((4 * n + 1 : ℕ) : ℝ) ^ 2 / tauBar r τ ≤ ampSamples n ∧
      (n : ℝ) ^ 5 / 75 ≤ tauBar r τ * ampSamples n / (768 * ((4 * n + 1 : ℕ) : ℝ) ^ 2) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn2]
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hτ : 0 < tauBar r τ := (by positivity : 0 < 1 / (n : ℝ)).trans_le ht
  have htn : 1 ≤ tauBar r τ * (n : ℝ) := (div_le_iff₀ hn0).mp ht
  have hd : ((4 * n + 1 : ℕ) : ℝ) ≤ 5 * (n : ℝ) := by push_cast; linarith only [hn1]
  have hd2 : ((4 * n + 1 : ℕ) : ℝ) ^ 2 ≤ 25 * (n : ℝ) ^ 2 := by
    simpa only [mul_pow, show (5 : ℝ) ^ 2 = 25 by norm_num] using
      pow_le_pow_left₀ (by positivity) hd 2
  have htm : 256 * (n : ℝ) ^ 7 ≤ tauBar r τ * ampSamples n := by
    rw [cast_ampSamples]
    convert mul_le_mul_of_nonneg_right htn (show 0 ≤ 256 * (n : ℝ) ^ 7 by positivity) using 1 <;>
      ring
  refine ⟨(div_le_iff₀ hτ).mpr ?_, (le_div_iff₀ (by positivity)).mpr ?_⟩
  · have hpow : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 7 := by
      calc
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
        _ = (n : ℝ) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hn1 (by decide)
    rw [mul_comm _ (tauBar r τ)]
    linarith only [hd2, htm, hpow, sq_nonneg (n : ℝ)]
  · calc
      _ ≤ ((n : ℝ) ^ 5 / 75) * (768 * (25 * (n : ℝ) ^ 2)) := by gcongr
      _ = 256 * (n : ℝ) ^ 7 := by ring
      _ ≤ _ := htm

/-- The empirical-weight exceptional event contributes at most the first term of `ampDelta`. -/
theorem atypicalBatch_probability_le (hbatch : Statements.lem_batch_reuse) (_hr2 : r ≠ 2)
    (hn : 2 ≤ n) {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 8)
    (ht : 1 / (n : ℝ) ≤ tauBar r τ) :
    Pr[replacementNoiseVec r τ (ampSamples n), {e | ¬ IsTypicalBatch τ n e}] ≤
      2 * Real.exp (-((n : ℝ) ^ 5 / 75)) := by
  have h := amp_batch_estimates hn ht
  have htail := (hbatch r τ hτ0 hτ (4 * n + 1) (by omega) (ampSamples n) h.1).2
  have hE : {e : Fin (ampSamples n) → ZMod r | ¬ IsTypicalBatch τ n e} =
      {e | tauBar r τ * (ampSamples n : ℝ) / (16 * ((4 * n + 1 : ℕ) : ℝ)) <
        |(hammingNorm e : ℝ) - tauBar r τ * ampSamples n|} := by
    ext e
    simp only [Set.mem_ofPred_eq, IsTypicalBatch, not_le]
  rw [hE]
  refine htail.trans ?_
  gcongr
  rw [neg_div]
  linarith only [h.2]

/-- With a typical batch, the true secret passes validation. -/
theorem isValidCandidate_of_typicalBatch {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 8)
    {m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod r)) (s : Fin n → ZMod r)
    {e : Fin m → ZMod r} (he : IsTypicalBatch τ n e) :
    IsValidCandidate A (A *ᵥ s + e) s := by
  classical
  have hd : (1 : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 4 * n + 1 by omega)
  have ht : tauBar r τ ≤ τ := by
    have hr : 0 ≤ 1 / (r : ℝ) := by positivity
    exact mul_le_of_le_one_left hτ0 (sub_le_self _ hr)
  have hbound : tauBar r τ * m / (16 * ((4 * n + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / 128 := by
    have hm : tauBar r τ * m ≤ (m : ℝ) / 8 := by
      simpa [div_eq_mul_inv, mul_comm] using
        (mul_le_mul_of_nonneg_right (ht.trans hτ) (Nat.cast_nonneg m))
    refine (div_le_iff₀ (by positivity)).mpr ?_
    nlinarith only [hm, mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg (α := ℝ) m)]
  have hw : (hammingNorm e : ℝ) ≤ (m : ℝ) / 2 := by
    have h := (abs_le.mp he).2
    have hm := mul_le_mul_of_nonneg_right (ht.trans hτ) (Nat.cast_nonneg (α := ℝ) m)
    linarith only [h, hbound, hm, Nat.cast_nonneg (α := ℝ) m]
  have heq : (Finset.univ.filter fun i => A i ⬝ᵥ s = (A *ᵥ s + e) i) =
      (Finset.univ.filter fun i => e i = 0) := by
    ext i
    simp [Matrix.mulVec]
  unfold IsValidCandidate
  rw [heq]
  have hcard : hammingNorm e + (Finset.univ.filter fun i => e i = 0).card = m := by
    simpa [hammingNorm] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin m => e i ≠ 0)
  have hcard' : (hammingNorm e : ℝ) + ((Finset.univ.filter fun i => e i = 0).card : ℝ) = m := by
    exact_mod_cast hcard
  linarith only [hcard', hw]

private theorem event_probability_scale_le {α : Type} [Fintype α] {p q : PMF α} (E : Set α)
    {c : ℝ} (h : ∀ a, c * (p a).toReal ≤ (q a).toReal) :
    c * Pr[p, E] ≤ Pr[q, E] := by
  classical
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ E <;> simp only [ha, ite_true, ite_false, mul_one, mul_zero]
  · exact h a
  · exact le_rfl

/-- A typical batch produces a revealing light word with probability at least `γ/4`. -/
theorem reveals_word_probability_ge (hbatch : Statements.lem_batch_reuse)
    (hcolumn : Statements.lem_column_test) (_hr2 : r ≠ 2) (hn : 2 ≤ n)
    {τ γ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 8) (ht : 1 / (n : ℝ) ≤ tauBar r τ)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hexp : Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (hgap : γ ≤ gap T τ)
    {e : Fin (ampSamples n) → ZMod r} (he : IsTypicalBatch τ n e) :
    γ / 4 ≤ Pr[reusedWord r (4 * n + 1) (ampSamples n) e, {f | IsRevealing T γ f ∧ IsLight f}] := by
  have h := (amp_batch_estimates hn ht).1
  have hsep := (hbatch r τ hτ0 hτ (4 * n + 1) (by omega) (ampSamples n) h).1 e he
  have hrev := ((hcolumn r n τ hτ0.le (by linarith only [hτ]) T γ hγ0 hγ1).2 hgap).2 hτ
  have hmass := event_probability_scale_le {f | IsRevealing T γ f ∧ IsLight f} hsep
  linarith only [hrev, hmass, hexp, hγ0]

theorem referenceEstimate_tail_le (hhoeffding : Statements.lem_hoeffding)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) {κ : ℕ} (hκ : 1 ≤ κ)
    {γ : ℝ} (hγ : 0 < γ) :
    Pr[referenceEstimate T κ, {aStar | ¬ |aStar - accStar T| ≤ γ / 16}] ≤
      2 * Real.exp (-((κ : ℝ) * γ ^ 2) / 128) := by
  rw [referenceEstimate, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_toReal_mono_on_support _
    (t := {o | γ / 16 ≤ |fractionTrue o - accStar T|}) ?_).trans ?_
  · intro o _ ho
    exact (lt_of_not_ge ho).le
  · simpa only [referenceRun_true] using
      LevelledHE.Lib.SupportTest.fractionTrue_sixteenth_tail_le hhoeffding (referenceRun T) hκ hγ

end LevelledHE.Lib.Amplification

end
