module

public import LevelledHE.Lib.SEParams.PrimePair
public import LevelledHE.Lib.Samplers.Prime
public import CslibFrontier.Probability.PMF.UniformImage

@[expose] public section

namespace LevelledHE.Lib.SEParams

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

/-- Every successful leading-one retry satisfies the test and the interval bounds.
This follows Part I's `good_prime_capped` before specializing the acceptance predicate. -/
theorem good_of_prime_retry {s : CappedSampler ℕ} {t p : ℕ} (ht : 1 ≤ t)
    (hatt : s.attempt = primeAttempt t) (hp : some p ∈ (ProbComp.eval s.run).support) :
    s.good p ∧ 2 ^ (t - 1) ≤ p ∧ p < 2 ^ t := by
  rw [ProbComp.support_eval] at hp
  unfold CappedSampler.run at hp
  let _ := s.decGood
  obtain ⟨hg, ha⟩ := OracleComp.mem_supportWith_retry hp
  have ha : p ∈ (ProbComp.eval s.attempt).support := ProbComp.support_eval _ ▸ ha
  rw [hatt, PMF.mem_support_iff,
    Sanity.Samplers.eval_primeAttempt t ht p] at ha
  split at ha
  · next hRange => exact ⟨hg, hRange⟩
  · exact (ha rfl).elim

/-- Acceptance has exactly the cardinality-based mass of the leading-one proposal. -/
theorem prime_retry_success {s : CappedSampler ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hatt : s.attempt = primeAttempt t) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) ∧ s.good p) :
    s.successProb = (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (t - 1))⁻¹ := by
  refine Lib.Samplers.successProb_of_uniform s _ S _ (by simp) ?_ hS
  intro p
  simpa only [hatt, Finset.mem_Ico] using Sanity.Samplers.eval_primeAttempt t ht p

/-- The same uniform rejection formula serves prime and safe-prime requests. -/
theorem prime_retry_uniform {s : CappedSampler ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hatt : s.attempt = primeAttempt t) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) ∧ s.good p)
    (hs : s.successProb ≠ 0) (hex : s.exhaustion < 1) :
    SE.SuccessfulPrimesUniform s.run S := by
  have hS₀ : S.Nonempty := by
    rw [prime_retry_success ht hatt hS, mul_ne_zero_iff, Nat.cast_ne_zero] at hs
    exact Finset.card_ne_zero.mp hs.1
  have hatt' (p : ℕ) : ProbComp.eval s.attempt p =
      if p ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) then ((2 : ℝ≥0∞) ^ (t - 1))⁻¹ else 0 := by
    simpa only [hatt, Finset.mem_Ico] using Sanity.Samplers.eval_primeAttempt t ht p
  have he := (Sanity.Samplers.exact_of_uniform s _ S _ (by simp) (by simp) hatt' hS hS₀).2
  exact ⟨hS₀, hex, fun p => (Lib.Samplers.eval_run_some s hs p).trans
    (congrArg ((1 - s.exhaustion) * ·) (he p))⟩

/-- Each capped atom is bounded by the reciprocal of the number of allowed values. -/
theorem prime_retry_atom {run : ProbComp (Option ℕ)} {S : Finset ℕ}
    (h : SE.SuccessfulPrimesUniform run S) (p : ℕ) :
    (ProbComp.eval run (some p)).toReal ≤ (S.card : ℝ)⁻¹ := by
  rw [h.2.2]
  split
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hle : (1 - ProbComp.eval run none).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (by simp) tsub_le_self
    exact mul_le_of_le_one_left (by positivity) hle
  · simp

/-- At the relevant lengths the Part I balanced-modulus law and the ordered-pair law agree. -/
theorem eq_dcrModulusLaw {t : ℕ} (ht : 3 ≤ t) {μ : PMF (Option (ℕ × ℕ))}
    (h : SE.OrderedDistinctPrimesUniform μ (SE.bitPrimes t)) :
    μ = (dcrModulusLaw t).map (fun d => some d.val) := by
  classical
  let S := SE.bitPrimes t
  let T := (S ×ˢ S).filter (fun pq : ℕ × ℕ => pq.1 ≠ pq.2)
  have hT (pq : ℕ × ℕ) : pq ∈ T ↔
      SE.IsBitPrime t pq.1 ∧ SE.IsBitPrime t pq.2 ∧ pq.1 ≠ pq.2 := by
    simp only [T, S, SE.bitPrimes, SE.IsBitPrime, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ico]
    tauto
  have himage : (dcrPairs t).image (fun d => some d.val) = T.image some := by
    ext o
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨h₁, h₂⟩ := (Sanity.Assumptions.mem_dcrPairs d).mp hd
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_Ico.mp h₁
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ico.mp h₂
      exact ⟨d.val, (hT _).mpr ⟨⟨d.property.prime_fst, hp₁, hp₂⟩,
        ⟨d.property.prime_snd, hq₁, hq₂⟩, d.property.fst_ne_snd⟩, rfl⟩
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩
      obtain ⟨⟨hp, h₁, h₂⟩, ⟨hq, h₃, h₄⟩, hne⟩ := (hT _).mp hpq
      let d : BalancedModulus.Desc := ⟨(p, q),
        Sanity.Assumptions.valid_of_mem_interval ht hp hq hne h₁ h₂ h₃ h₄⟩
      exact ⟨d, (Sanity.Assumptions.mem_dcrPairs d).mpr
        ⟨Finset.mem_Ico.mpr ⟨h₁, h₂⟩, Finset.mem_Ico.mpr ⟨h₃, h₄⟩⟩, rfl⟩
  have hn : (T.image some).Nonempty := by
    obtain ⟨pq, hpq⟩ := PMF.exists_some_ne_zero_of_none_lt_one μ (by rw [h.1]; norm_num)
    have hmem : pq ∈ T := by
      by_contra hc
      exact hpq ((h.2 pq).trans (ite_eq_right hc))
    exact ⟨some pq, Finset.mem_image.mpr ⟨pq, hmem, rfl⟩⟩
  have hd : (dcrPairs t).Nonempty := Finset.Nonempty.of_image (himage.symm ▸ hn)
  rw [dcrModulusLaw, dite_eq_left hd, PMF.map_uniformOfFinset_of_injOn _ _
    (fun a _ b _ h => Subtype.ext (Option.some.inj h))]
  ext o
  cases o with
  | none => rw [h.1, PMF.uniformOfFinset_apply, himage]; simp
  | some pq =>
    rw [h.2, PMF.uniformOfFinset_apply, himage]
    simp only [Finset.card_image_of_injective _ (Option.some_injective _), Finset.mem_image,
      Option.some.injEq, exists_eq_right]
    rfl

/-- Rewrite the advertised failure bound at a fourth-power length. -/
theorem failureBound_fourth (v : ℕ) :
    SE.primeFailureBound (v ^ 4) = Real.exp (-8 * (v : ℝ) ^ 2) := by
  unfold SE.primeFailureBound
  rw [Nat.cast_pow, show (v : ℝ) ^ 4 = ((v : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Across both concrete instances the failure term is already small at their first length. -/
theorem two_failureBound_lt_three_quarters {v : ℕ} (hv : 3 ≤ v) :
    2 * SE.primeFailureBound (v ^ 4) < (3 : ℝ) / 4 := by
  rw [failureBound_fourth]
  have hv' : (3 : ℝ) ≤ v := by exact_mod_cast hv
  have h : Real.exp (-8 * (v : ℝ) ^ 2) < 1 / 4 := by
    calc
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by nlinarith only [hv'])
      _ < _ := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        norm_num
        have := Real.add_one_le_exp (1 : ℝ)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        nlinarith
  linarith

end LevelledHE.Lib.SEParams

end
