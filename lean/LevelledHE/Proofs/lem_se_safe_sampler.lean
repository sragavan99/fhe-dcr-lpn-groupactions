module

public import LevelledHE.Statements.lem_se_safe_sampler
public import LevelledHE.Lib.SEParams.PrimeDecay
public import LevelledHE.Lib.SEInfraAlt.SamplerClock

@[expose] public section

namespace LevelledHE

open SE Cslib Cslib.Probability Filter Lib.SEParams
open scoped ENNReal

private noncomputable def safeSamplerAt (G : Polynomial ℕ) (t v : ℕ) : CappedSampler ℕ :=
  ⟨primeAttempt t, IsSafePrime, Classical.decPred _, 8 * G.eval t * v ^ 2⟩

private theorem safeRun_fourth (G : Polynomial ℕ) (v : ℕ) (ht : 64 ≤ v ^ 4) :
    safePrimeRun G (v ^ 4) = (safeSamplerAt G (v ^ 4) v).run := by
  have hroot : Nat.nthRoot 4 (v ^ 4) = v :=
    Nat.nthRoot_eq_of_le_of_lt le_rfl
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  simp [safePrimeRun, safeSamplerAt, ht, hroot]

private theorem safeRun_support (G : Polynomial ℕ) (t : ℕ) (ht : 3 ≤ t) (p : ℕ)
    (hp : some p ∈ (ProbComp.eval (safePrimeRun G t)).support) :
    IsSafePrime p ∧ IsBitPrime t p := by
  dsimp only [safePrimeRun] at hp
  split at hp
  · have h := good_of_prime_retry (le_trans (by decide : 1 ≤ 3) ht) rfl hp
    exact ⟨h.1, h.1.1, h.2⟩
  · simp [ProbComp.eval_pure] at hp

private theorem safeSampler_good (G : Polynomial ℕ) (t v p : ℕ) :
    p ∈ bitSafePrimes t ↔
      p ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) ∧ (safeSamplerAt G t v).good p := by
  simp only [bitSafePrimes, bitPrimes, Finset.mem_filter, safeSamplerAt]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩

private theorem positive_eval {G : Polynomial ℕ} (hG : G ≠ 0) {t : ℕ} (ht : 0 < t) :
    0 < G.eval t := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  have hm := Polynomial.natDegree_mem_support_of_ne_zero hG
  exact (Nat.mul_pos (Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hm))
    (Nat.pow_pos ht)).trans_le (Finset.single_le_sum (f := fun i => G.coeff i * t ^ i)
      (fun i _ => Nat.zero_le _) hm)

private theorem safeSampler_bounds (G : Polynomial ℕ) (hG : G ≠ 0) (v : ℕ)
    (ht : 64 ≤ v ^ 4)
    (hdensity : (((G.eval (v ^ 4) : ℕ) : ℝ)⁻¹) ≤ safePrimeProposalMass (v ^ 4)) :
    let t := v ^ 4
    (ProbComp.eval (safePrimeRun G t) none).toReal ≤ primeFailureBound t ∧
      (∀ p, (ProbComp.eval (safePrimeRun G t) (some p)).toReal ≤ safePrimeAtomBound G t) ∧
      SuccessfulPrimesUniform (safePrimeRun G t) (bitSafePrimes t) := by
  let t := v ^ 4
  let s := safeSamplerAt G t v
  let a : ℝ := ((G.eval t : ℕ) : ℝ)⁻¹
  have heval : 0 < G.eval t := positive_eval hG (by omega)
  have ha : 0 < a := by dsimp [a]; positivity
  have hsuccess : ENNReal.ofReal a ≤ s.successProb := by
    have h : a ≤ s.successProb.toReal := hdensity
    exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le
  have hs : s.successProb ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ha) hsuccess).ne'
  have hex := Lib.Samplers.exhaustion_le_exp s a ha.le hsuccess
  have hcap : -(s.cap : ℝ) * a = -8 * (v : ℝ) ^ 2 := by
    change -((8 * G.eval t * v ^ 2 : ℕ) : ℝ) * (((G.eval t : ℕ) : ℝ)⁻¹) = _
    have hGreal : ((G.eval t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast heval.ne'
    push_cast
    field_simp
  rw [hcap] at hex
  have hv : 3 ≤ v := by
    by_contra! h
    have := Nat.pow_le_pow_left (show v ≤ 2 by omega) 4
    omega
  have hv' : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hfailurelt : Real.exp (-8 * (v : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
  have huniform := prime_retry_uniform (by omega : 1 ≤ t) (s := s) rfl
    (safeSampler_good G t v) hs (hex.trans_lt (by simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr hfailurelt))
  have hcard : a ≤ ((bitSafePrimes t).card : ℝ) * ((2 : ℝ) ^ (t - 1))⁻¹ := by
    have hm : a ≤ s.successProb.toReal := hdensity
    rw [prime_retry_success (by omega : 1 ≤ t) (s := s) rfl (safeSampler_good G t v),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] at hm
    exact hm
  have hratio : ((bitSafePrimes t).card : ℝ)⁻¹ ≤ safePrimeAtomBound G t := by
    have hS : (0 : ℝ) < (bitSafePrimes t).card :=
      by exact_mod_cast Finset.card_pos.mpr huniform.1
    have hGpos : (0 : ℝ) < G.eval t := by exact_mod_cast heval
    have hc : (2 : ℝ) ^ (t - 1) ≤ ((bitSafePrimes t).card : ℝ) * G.eval t := by
      rw [show a = ((G.eval t : ℕ) : ℝ)⁻¹ from rfl, ← div_eq_mul_inv] at hcard
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (t - 1))).mp hcard
      rw [inv_mul_eq_div] at h
      exact (div_le_iff₀ hGpos).mp h
    unfold safePrimeAtomBound
    have h1 : 1 ≤ t := by omega
    rw [show (1 - (t : ℝ)) = -((t - 1 : ℕ) : ℝ) by rw [Nat.cast_sub h1]; push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
    rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ hS, mul_comm]
    exact hc
  change (ProbComp.eval (safePrimeRun G (v ^ 4)) none).toReal ≤ primeFailureBound (v ^ 4) ∧ _
  rw [safeRun_fourth G v ht, failureBound_fourth]
  exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top hex).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le),
    fun p => (prime_retry_atom huniform p).trans hratio, huniform⟩

private theorem safeAtom_le_quarter (G : Polynomial ℕ) {t : ℕ} (ht : 3 ≤ t)
    (hG : G.eval t ≤ 2 ^ (t - 3)) : safePrimeAtomBound G t ≤ (1 : ℝ) / 4 := by
  have h : ((G.eval t : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) - 3) := by
    rw [show (t : ℝ) - 3 = ((t - 3 : ℕ) : ℝ) from (Nat.cast_sub ht).symm, Real.rpow_natCast]
    exact_mod_cast hG
  calc
    _ ≤ (2 : ℝ) ^ ((t : ℝ) - 3) * (2 : ℝ) ^ (1 - (t : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (1 : ℝ) / 4 := by
      rw [← Real.rpow_add (by norm_num), show (t : ℝ) - 3 + (1 - t) = -(2 : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_two]
      norm_num

theorem lem_se_safe_sampler : Statements.lem_se_safe_sampler := by
  classical
  intro G hG
  obtain ⟨clock, hclock⟩ := Lib.SEInfraAlt.safePrimeRun_runsInTime G
  refine ⟨⟨fun t ht p hp => (safeRun_support G t ht p hp).2,
    fun t ht p hp => (safeRun_support G t ht p hp).1, clock, hclock⟩, ?_⟩
  rintro ⟨k₀, hk₀⟩
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (eventually_polynomial_le_pow_sub_three G)
  have hcut : ∃ n : ℕ, 64 ≤ n ∧ ∀ k ≥ n,
      (((G.eval k : ℕ) : ℝ)⁻¹) ≤ safePrimeProposalMass k ∧ G.eval k ≤ 2 ^ (k - 3) := by
    refine ⟨max 64 (max k₀ k₁), le_max_left _ _, fun k hk => ⟨hk₀ k ?_, hk₁ k ?_⟩⟩ <;> omega
  refine ⟨hcut, ?_⟩
  let t₀ := Nat.find hcut
  have ht₀ := Nat.find_spec hcut
  let P : PrimeSampler := {
    run := safePrimeRun G
    clock := clock
    lengths := {t | ∃ v : ℕ, t = v ^ 4 ∧ t₀ ≤ t}
    delta := primeFailureBound
    epsilon := safePrimeAtomBound G
    lengths_ge := by
      rintro t ⟨v, rfl, ht⟩
      have h := ht₀.1
      omega
    validOutputs := fun t ht p hp => (safeRun_support G t ht p hp).2
    runsInTime := hclock
    failure_le := by
      rintro t ⟨v, rfl, ht⟩
      exact (safeSampler_bounds G hG v (ht₀.1.trans ht) (ht₀.2 _ ht).1).1
    atom_le := by
      rintro t ⟨v, rfl, ht⟩ p _
      exact (safeSampler_bounds G hG v (ht₀.1.trans ht) (ht₀.2 _ ht).1).2.1 p
    bound_lt_one := by
      rintro t ⟨v, rfl, ht⟩
      have ht64 := ht₀.1.trans ht
      have hv : 3 ≤ v := by
        by_contra! h
        have := Nat.pow_le_pow_left (show v ≤ 2 by omega) 4
        omega
      have h₁ := two_failureBound_lt_three_quarters hv
      have h₂ := safeAtom_le_quarter G (by omega) (ht₀.2 _ ht).2
      linarith
  }
  refine ⟨P, rfl, rfl, fun v hv => ⟨v, rfl, hv⟩, rfl, rfl, ?_, ?_⟩
  · exact ⟨prime_failure_negligible, safe_atom_negligible G⟩
  · intro t ht
    obtain ⟨v, rfl, hv⟩ := ht
    have h := (safeSampler_bounds G hG v (ht₀.1.trans hv) (ht₀.2 _ hv).1).2.2
    exact ⟨h, modulusLaw_distinct_uniform P ⟨v, rfl, hv⟩ h⟩

end LevelledHE

end
