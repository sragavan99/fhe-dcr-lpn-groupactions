module

public import LevelledHE.Statements.lem_se_uniform_sampler
public import LevelledHE.Lib.SEParams.PrimeDecay
public import LevelledHE.Lib.SEInfraAlt.SamplerClock
public import LevelledHE.Proofs.lem_prime_counts

@[expose] public section

namespace LevelledHE

open SE Cslib Cslib.Probability Filter Lib.SEParams
open scoped ENNReal

private theorem primeRun_fourth (v : ℕ) (hv : 3 ≤ v) :
    uniformPrimeRun (v ^ 4) =
      (LevelledHE.SamplerRequest.prime (v ^ 4) v none).sampler.run := by
  have hroot : Nat.nthRoot 4 (v ^ 4) = v :=
    Nat.nthRoot_eq_of_le_of_lt le_rfl
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  simp [uniformPrimeRun, hv, hroot]

private theorem uniformRun_support : PrimeSamplerValidOutputs uniformPrimeRun := by
  intro t ht p hp
  dsimp only [uniformPrimeRun] at hp
  split at hp
  · have h := good_of_prime_retry (le_trans (by decide : 1 ≤ 3) ht) rfl hp
    exact ⟨h.1.1, h.2⟩
  · simp [ProbComp.eval_pure] at hp

private theorem uniformSampler_good (t v p : ℕ) :
    p ∈ bitPrimes t ↔ p ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) ∧
      (LevelledHE.SamplerRequest.prime t v none).sampler.good p := by
  simp [bitPrimes, LevelledHE.SamplerRequest.sampler]

private theorem t_ge_of_v_ge {v : ℕ} (hv : 3 ≤ v) : 64 ≤ v ^ 4 :=
  (by decide : 64 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left hv _)

private theorem v_ge_of_t_ge {v : ℕ} (hv : 64 ≤ v ^ 4) : 3 ≤ v := by
  by_contra! h
  have := Nat.pow_le_pow_left (show v ≤ 2 by omega) 4
  omega

private theorem uniform_failure_law (v : ℕ) (hv : 3 ≤ v) :
    (ProbComp.eval (uniformPrimeRun (v ^ 4)) none).toReal ≤ primeFailureBound (v ^ 4) ∧
    SuccessfulPrimesUniform (uniformPrimeRun (v ^ 4)) (bitPrimes (v ^ 4)) := by
  let t := v ^ 4
  let s := (LevelledHE.SamplerRequest.prime t v none).sampler
  have ht := t_ge_of_v_ge hv
  have hcard := lem_prime_counts.1 t ht
  have hsuccess := Lib.Samplers.prime_sampler_success t v ht hcard none
  have hex := Lib.Samplers.prime_sampler_exhaustion t v ht hcard none
  have hv' : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hlt : Real.exp (-8 * (v : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
  have ht' : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top t
  have hn : s.successProb ≠ 0 :=
    (ne_of_gt ((by simp [one_div, ENNReal.mul_ne_top ENNReal.ofNat_ne_top ht'] :
      0 < 1 / (4 * (t : ℝ≥0∞))).trans_le hsuccess))
  rw [primeRun_fourth v hv, failureBound_fourth]
  exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top hex).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le),
    prime_retry_uniform (by omega : 1 ≤ t) (s := s) rfl (uniformSampler_good t v) hn
      (hex.trans_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hlt))⟩

private theorem uniformAtom_bound (v : ℕ) (hv : 3 ≤ v) (p : ℕ) :
    (ProbComp.eval (uniformPrimeRun (v ^ 4)) (some p)).toReal ≤ uniformPrimeAtomBound (v ^ 4) := by
  let t := v ^ 4
  have ht := t_ge_of_v_ge hv
  have hlaw := (uniform_failure_law v hv).2
  have hcard := (lem_prime_counts.1 t ht).le
  change (2 ^ (t - 1) : ℝ) / (2 * t) ≤ ((bitPrimes t).card : ℝ) at hcard
  have htR : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hS : (0 : ℝ) < (bitPrimes t).card := by exact_mod_cast Finset.card_pos.mpr hlaw.1
  apply (prime_retry_atom hlaw p).trans
  change ((bitPrimes t).card : ℝ)⁻¹ ≤ (t : ℝ) * (2 : ℝ) ^ (2 - (t : ℝ))
  have he : (2 - (t : ℝ)) = 1 - ((t - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t)]
    push_cast
    ring
  rw [he, Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast, ← mul_div_assoc,
    le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ hS, mul_comm (t : ℝ) 2]
  exact ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)).mp hcard).trans_eq (mul_comm _ _)

private theorem uniformAtom_exp (v : ℕ) (hv : 1 ≤ v) :
    uniformPrimeAtomBound (v ^ 4) ≤ (2 : ℝ) ^ (4 * (v : ℝ) - 2 - (v : ℝ) ^ 4) := by
  have h : v ≤ 2 ^ (v - 1) := by
    have h' := Nat.lt_pow_self (n := v - 1) (a := 2) (by decide)
    omega
  have hpow := Nat.pow_le_pow_left h 4
  rw [← pow_mul] at hpow
  have hpow' : (v : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * (v : ℝ) - 4) := by
    rw [show (4 * (v : ℝ) - 4) = (((v - 1) * 4 : ℕ) : ℝ) by
      rw [Nat.cast_mul, Nat.cast_sub hv]; push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hpow
  unfold uniformPrimeAtomBound
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ (4 * (v : ℝ) - 4) * (2 : ℝ) ^ (2 - (v : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right hpow' (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num)]
      ring_nf

private theorem uniformAtom_le_quarter {v : ℕ} (hv : 3 ≤ v) :
    uniformPrimeAtomBound (v ^ 4) ≤ (1 : ℝ) / 4 := by
  have hvR : (3 : ℝ) ≤ v := by exact_mod_cast hv
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hvR 2
  have hfour : (v : ℝ) ^ 4 ≥ 9 * (v : ℝ) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (v : ℝ))]
  calc
    _ ≤ (2 : ℝ) ^ (4 * (v : ℝ) - 2 - (v : ℝ) ^ 4) := uniformAtom_exp v (by omega)
    _ ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hfour, hvR, sq_nonneg ((v : ℝ) - 1)])
    _ = _ := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num

private theorem uniformAtom_le_twelve {v : ℕ} (hv : 4 ≤ v) :
    uniformPrimeAtomBound (v ^ 4) ≤ (2 : ℝ) ^ (-12 * (v : ℝ) ^ 2) := by
  have hvR : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hvR 2
  have hfour : (v : ℝ) ^ 4 ≥ 16 * (v : ℝ) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (v : ℝ))]
  exact (uniformAtom_exp v (by omega)).trans (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (by nlinarith only [hfour, hvR, sq_nonneg ((v : ℝ) - 1)]))

private theorem params_v_ge_four (lam : ℕ) (ht : SE.SetupTests lam) : 4 ≤ (SE.params lam).v := by
  let p := SE.params lam
  have h3 : 3 ≤ p.v := v_ge_of_t_ge ht.t_ge
  by_contra! h
  change p.v < 4 at h
  have hv : p.v = 3 := by omega
  have hp : p = paramsAtV 3 := congrArg paramsAtV hv
  have hG : (paramsAtV 3).Gamma = 9 * 13 ^ 3 + 1 := by decide
  have hB : 1 ≤ Nat.clog 2 ((paramsAtV 3).B0 + 1) := by
    apply Nat.clog_pos (by decide)
    change 1 < 16 * ((paramsAtV 3).Kstar + 4) + 1
    omega
  have h := ht.precision
  change (p.Gamma + 1) * Nat.clog 2 (p.B0 + 1) + _ + 6 ≤ 2 * p.t - 2 at h
  rw [hp, hG, show (paramsAtV 3).t = 81 from rfl] at h
  have hmin := Nat.mul_le_mul_left (9 * 13 ^ 3 + 1 + 1) hB
  omega

private theorem uniform_numeric (P : PrimeSampler) (hP : P.IsUniform) (v : ℕ) (hv : 4 ≤ v) :
    let t := v ^ 4
    let w : ℝ := (v : ℝ) ^ 2
    let unitFailure := Real.exp (-2 * (t : ℝ) ^ 2)
    let rangeFailure := (2 : ℝ) ^ (-((t : ℝ) ^ 2))
    P.delta t = Real.exp (-8 * w) ∧ P.epsilon t ≤ (2 : ℝ) ^ (-12 * w) ∧
    setupError P t = 2 * Real.exp (-8 * w) + uniformPrimeAtomBound t + unitFailure ∧
    P.dummyBound t + Real.exp (-81 * w) ≤ (2 : ℝ) ^ (-10 * w) ∧
    P.dummyBound t ≤ (2 : ℝ) ^ (-w) ∧
    4 * P.delta t + 2 * P.epsilon t ≤ (2 : ℝ) ^ (3 - 11 * w) ∧
    (∀ hops : ℕ,
      P.dummyBound t + (hops : ℝ) * (2 : ℝ) ^ (-w) ≤
        ((hops : ℝ) + 1) * (2 : ℝ) ^ (-w)) ∧
    (∀ J' : ℕ, J' ≤ 2 ^ v →
      2 * Real.exp (-8 * w) + uniformPrimeAtomBound t + unitFailure +
        ((J' : ℝ) + 1) * rangeFailure ≤ (2 : ℝ) ^ (-11 * w)) := by
  let t := v ^ 4
  let w : ℝ := (v : ℝ) ^ 2
  let e := uniformPrimeAtomBound t
  let δ := Real.exp (-8 * w)
  let x := (2 : ℝ) ^ (-11 * w)
  have hδ : P.delta t = δ := by rw [hP.2.2.1, failureBound_fourth]
  have he : P.epsilon t = e := congrFun hP.2.2.2 t
  have hd : P.dummyBound t = 2 * δ + e := by rw [PrimeSampler.dummyBound, hδ, he]
  have hvR : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have hw : 16 ≤ w := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hvR 2
    norm_num at h
    exact h
  have hx : 0 ≤ x := by positivity
  have hrpow {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hshift (a : ℝ) : (2 : ℝ) ^ (a - 11 * w) = (2 : ℝ) ^ a * x := by
    rw [show a - 11 * w = a + (-11 * w) by ring, Real.rpow_add (by norm_num)]
  have hδ' : δ ≤ x := exp_neg_mul_le_two_rpow (by positivity) (by linarith [Real.log_two_lt_d9])
  have he' : e ≤ (2 : ℝ) ^ (-12 * w) := uniformAtom_le_twelve hv
  have hex : e ≤ x := he'.trans (hrpow (by linarith))
  have h81 : Real.exp (-81 * w) ≤ x :=
    exp_neg_mul_le_two_rpow (by positivity) (by linarith [Real.log_two_lt_d9])
  have h4x : 4 * x ≤ (2 : ℝ) ^ (-10 * w) := by
    have hh := hrpow (show 2 - 11 * w ≤ -10 * w by linarith)
    rwa [hshift, Real.rpow_two, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] at hh
  have hdw : P.dummyBound t ≤ (2 : ℝ) ^ (-w) := by
    calc
      _ ≤ 4 * x := by rw [hd]; linarith
      _ ≤ _ := h4x.trans (hrpow (by linarith))
  refine ⟨hδ, he.symm ▸ he', by rw [setupError, hd], ?_, hdw, ?_, ?_, ?_⟩
  · rw [hd]
    exact (show 2 * δ + e + Real.exp (-81 * w) ≤ 4 * x by linarith).trans h4x
  · rw [hδ, he, hshift, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    linarith
  · intro hops
    rw [add_mul, one_mul, add_comm ((hops : ℝ) * _)]
    exact add_le_add_left hdw _
  · intro J' hJ
    have hsmall : (2 : ℝ) ^ (-3 - 11 * w) = x / 8 := by
      rw [hshift, Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
      ring
    have hδexp : δ ≤ (2 : ℝ) ^ (-(23 / 2) * w) :=
      exp_neg_mul_le_two_rpow (by positivity) (by linarith [Real.log_two_lt_d9])
    have hδsmall : 2 * δ ≤ x / 8 := by
      calc
        _ ≤ (2 : ℝ) ^ (1 - (23 / 2) * w) := by
          rw [show (1 - (23 / 2) * w) = (1 : ℝ) + (-(23 / 2) * w) by ring,
            Real.rpow_add (by norm_num), Real.rpow_one]
          gcongr
        _ ≤ (2 : ℝ) ^ (-3 - 11 * w) := hrpow (by linarith)
        _ = _ := hsmall
    have hesmall : e ≤ x / 8 := he'.trans ((hrpow (by linarith) :
      (2 : ℝ) ^ (-12 * w) ≤ (2 : ℝ) ^ (-3 - 11 * w)).trans_eq hsmall)
    have hunit : Real.exp (-2 * (t : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-(t : ℝ) ^ 2) := by
      simpa only [one_mul, neg_mul, neg_one_mul] using
        (exp_neg_mul_le_two_rpow (x := (t : ℝ) ^ 2) (a := 2) (b := 1)
          (by positivity) (by linarith [Real.log_two_lt_d9]))
    have hJ' : (J' : ℝ) ≤ (2 : ℝ) ^ (v : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hJ
    have hvpow : (2 : ℝ) ≤ (2 : ℝ) ^ (v : ℝ) := by
      have h := hrpow (show (1 : ℝ) ≤ v by linarith)
      rwa [Real.rpow_one] at h
    have ht2 : 11 * w + (v : ℝ) + 3 ≤ (t : ℝ) ^ 2 := by
      change 11 * (v : ℝ) ^ 2 + (v : ℝ) + 3 ≤ ((v ^ 4 : ℕ) : ℝ) ^ 2
      push_cast
      have h1 := mul_le_mul_of_nonneg_right hw (sq_nonneg (v : ℝ))
      have h2 : (v : ℝ) ^ 4 ≤ ((v : ℝ) ^ 4) ^ 2 := by
        have : (1 : ℝ) ≤ (v : ℝ) ^ 4 := one_le_pow₀ (by linarith)
        nlinarith only [mul_le_mul_of_nonneg_right this (show 0 ≤ (v : ℝ) ^ 4 by positivity)]
      nlinarith only [h1, h2, hvR, sq_nonneg ((v : ℝ) - 1)]
    have hrange :
        Real.exp (-2 * (t : ℝ) ^ 2) + ((J' : ℝ) + 1) * (2 : ℝ) ^ (-(t : ℝ) ^ 2) ≤ x / 2 := by
      calc
        _ ≤ ((2 : ℝ) ^ (v : ℝ) + 2) * (2 : ℝ) ^ (-(t : ℝ) ^ 2) := by
          rw [add_mul]
          nlinarith only [hunit, mul_le_mul_of_nonneg_right hJ'
            (show 0 ≤ (2 : ℝ) ^ (-(t : ℝ) ^ 2) by positivity)]
        _ ≤ (2 : ℝ) ^ ((v : ℝ) + 2) * (2 : ℝ) ^ (-(t : ℝ) ^ 2) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_two]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (2 : ℝ) ^ (-1 - 11 * w) := by
          rw [← Real.rpow_add (by norm_num)]
          exact hrpow (by linarith)
        _ = x / 2 := by
          rw [hshift, Real.rpow_neg_one]
          ring
    change 2 * δ + e + _ + _ ≤ x
    linarith

theorem lem_se_uniform_sampler : Statements.lem_se_uniform_sampler := by
  refine ⟨?_, ?_⟩
  · intro P t ht
    exact ⟨sub_pos.mpr (P.bound_lt_one t ht), sub_le_sub_left
      (drawModulus_failure_le P ht) 1, fun _ => modulusLaw_distinct_uniform P ht⟩
  · obtain ⟨clock, hclock⟩ := Lib.SEInfraAlt.uniformPrimeRun_runsInTime
    let P : PrimeSampler := {
      run := uniformPrimeRun
      clock := clock
      lengths := uniformPrimeLengths
      delta := primeFailureBound
      epsilon := uniformPrimeAtomBound
      lengths_ge := by
        rintro t ⟨v, hv, rfl⟩
        exact le_trans (by decide) (t_ge_of_v_ge hv)
      validOutputs := uniformRun_support
      runsInTime := hclock
      failure_le := by
        rintro t ⟨v, hv, rfl⟩
        exact (uniform_failure_law v hv).1
      atom_le := by
        rintro t ⟨v, hv, rfl⟩ p _
        exact uniformAtom_bound v hv p
      bound_lt_one := by
        rintro t ⟨v, hv, rfl⟩
        have h₁ := two_failureBound_lt_three_quarters hv
        have h₂ := uniformAtom_le_quarter hv
        linarith
    }
    have hP : P.IsUniform := ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨P, hP, (fun v hv => ⟨v, v_ge_of_t_ge hv, rfl⟩), ?_, ?_, uniform_numeric P hP, ?_⟩
    · refine ⟨prime_failure_negligible, negligible_of_eventually_fourth_bound _ ?_⟩
      filter_upwards [eventually_ge_atTop 4] with v hv
      refine (uniformAtom_le_twelve hv).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      nlinarith only [sq_nonneg (v : ℝ)]
    · intro t ht
      obtain ⟨v, hv, rfl⟩ := ht
      have hs := (uniform_failure_law v hv).2
      have hPair := modulusLaw_distinct_uniform P (t := v ^ 4) ⟨v, hv, rfl⟩ hs
      exact ⟨hs, hPair, eq_dcrModulusLaw (le_trans (by decide) (t_ge_of_v_ge hv)) hPair⟩
    · intro lam ht
      have hv := params_v_ge_four lam ht
      exact ⟨⟨(SE.params lam).v, by omega, rfl⟩, hv, ht.dictionary_budget⟩

end LevelledHE

end
