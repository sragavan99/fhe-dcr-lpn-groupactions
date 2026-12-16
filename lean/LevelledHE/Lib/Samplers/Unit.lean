module

public import LevelledHE.Lib.Samplers.Retry

/-! The unit sampler proposes all representatives below the squared modulus. -/

@[expose] public section

namespace LevelledHE.Lib.Samplers

open Cslib Cslib.Probability
open LevelledHE.Sanity.Samplers
open scoped ENNReal

private theorem modulus_sq_lt (t N : ℕ) (hN : IsModulus t N) : N ^ 2 < 2 ^ (4 * t) := by
  obtain ⟨p, q, hp, hq, _, _, hp', _, hq', rfl⟩ := hN
  calc
    (p * q) ^ 2 < (2 ^ t * 2 ^ t : ℕ) ^ 2 := by
      gcongr
    _ = 2 ^ (4 * t) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega

private theorem modulus_sq_lower (t N : ℕ) (ht : 1 ≤ t) (hN : IsModulus t N) :
    2 ^ (4 * t) ≤ 16 * N ^ 2 := by
  obtain ⟨p, q, _, _, _, hp, _, hq, _, rfl⟩ := hN
  calc
    2 ^ (4 * t) = 16 * ((2 ^ (t - 1) * 2 ^ (t - 1)) ^ 2 : ℕ) := by
      rw [← pow_add, ← pow_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
      congr 1
      omega
    _ ≤ _ := by gcongr

private theorem modulus_totient_lower (t N : ℕ) (hN : IsModulus t N) :
    N ^ 2 ≤ 4 * (N ^ 2).totient := by
  obtain ⟨p, q, hp, hq, hpq, _, _, _, _, rfl⟩ := hN
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  calc
    (p * q) ^ 2 = (p * q) * (p * q) := by ring
    _ ≤ (p * q) * ((2 * (p - 1)) * (2 * (q - 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = 4 * ((p * q) ^ 2).totient := by
      rw [mul_pow, Nat.totient_mul (Nat.coprime_pow_primes 2 2 hp hq hpq),
        show 2 = 1 + 1 by decide, Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq]
      ring

private def unitChoices (N : ℕ) : Finset ℕ :=
  (Finset.range (N ^ 2)).filter fun c => Nat.Coprime c N

private theorem mem_unitChoices (N c : ℕ) :
    c ∈ unitChoices N ↔ c < N ^ 2 ∧ Nat.Coprime c N := by
  simp [unitChoices]

private theorem card_unitChoices (N : ℕ) : (unitChoices N).card = (N ^ 2).totient := by
  unfold unitChoices Nat.totient
  congr 1
  ext c
  simp only [Finset.mem_filter]
  rw [show (N ^ 2).Coprime c ↔ c.Coprime (N ^ 2) from Nat.coprime_comm, Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ))]

private theorem unitChoices_spec (t N : ℕ) (hN : IsModulus t N) (c : ℕ) :
    c ∈ unitChoices N ↔ c ∈ Finset.range (2 ^ (4 * t)) ∧
      (SamplerRequest.unit t N).sampler.good c := by
  rw [mem_unitChoices, Finset.mem_range]
  exact ⟨fun hc => ⟨hc.1.trans (modulus_sq_lt t N hN), hc⟩, And.right⟩

private theorem eval_unit_attempt (t N c : ℕ) :
    ProbComp.eval (SamplerRequest.unit t N).sampler.attempt c =
      if c ∈ Finset.range (2 ^ (4 * t)) then ((2 : ℝ≥0∞) ^ (4 * t))⁻¹ else 0 := by
  change ProbComp.eval (fairNumber (4 * t)) c = _
  simpa only [Finset.mem_range] using eval_fairNumber (4 * t) c

theorem exact_unit_sampler (t N : ℕ) (hN : IsModulus t N) :
    (SamplerRequest.unit t N).sampler.exact none = 0 ∧
    ∀ c : ℕ, (SamplerRequest.unit t N).sampler.exact (some c) =
      if c < N ^ 2 ∧ Nat.Coprime c N then ((N ^ 2).totient : ℝ≥0∞)⁻¹ else 0 := by
  have h : 1 < N := by
    obtain ⟨p, q, hp, hq, _, _, _, _, _, rfl⟩ := hN
    exact one_lt_mul_of_le_of_lt hp.one_lt.le hq.one_lt
  have hu : (unitChoices N).Nonempty :=
    ⟨1, (mem_unitChoices _ _).mpr ⟨by nlinarith, Nat.coprime_one_left _⟩⟩
  obtain ⟨hn, hs⟩ := exact_of_uniform (SamplerRequest.unit t N).sampler
    (Finset.range (2 ^ (4 * t))) (unitChoices N) (((2 : ℝ≥0∞) ^ (4 * t))⁻¹)
    (by simp) (by simp) (eval_unit_attempt t N) (unitChoices_spec t N hN) hu
  exact ⟨hn, fun c => by simpa only [card_unitChoices, mem_unitChoices] using hs c⟩

theorem unit_sampler (t N : ℕ) (ht : 64 ≤ t) (hN : IsModulus t N) :
    1 / 64 ≤ (SamplerRequest.unit t N).sampler.successProb ∧
    (SamplerRequest.unit t N).sampler.exhaustion ≤ ENNReal.ofReal (Real.exp (-2 * (t : ℝ) ^ 2)) ∧
    (∀ c ∈ (ProbComp.eval (DrawComp.run (drawUnit t N))).support,
      c < N ^ 2 ∧ IsUnit (c : ZMod (N ^ 2))) ∧
    (∀ c : ℕ, ProbComp.eval (SamplerRequest.unit t N).sampler.run (some c) =
      (1 - (SamplerRequest.unit t N).sampler.exhaustion) *
        (if c < N ^ 2 ∧ Nat.Coprime c N then ((N ^ 2).totient : ℝ≥0∞)⁻¹ else 0)) := by
  let s := (SamplerRequest.unit t N).sampler
  have hs : 1 / 64 ≤ s.successProb := by
    have heq := successProb_of_uniform s (Finset.range (2 ^ (4 * t))) (unitChoices N)
      (((2 : ℝ≥0∞) ^ (4 * t))⁻¹) (by simp) (eval_unit_attempt t N) (unitChoices_spec t N hN)
    rw [heq, card_unitChoices, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
    rw [mul_comm, ← mul_div_assoc, mul_one, ENNReal.div_le_iff (by norm_num) (by norm_num)]
    have hb : 2 ^ (4 * t) ≤ 64 * (N ^ 2).totient :=
      (modulus_sq_lower t N (by omega) hN).trans
        (by simpa only [← mul_assoc, show (16 : ℕ) * 4 = 64 by decide] using
          Nat.mul_le_mul_left 16 (modulus_totient_lower t N hN))
    exact_mod_cast (by simpa only [mul_comm 64] using hb : 2 ^ (4 * t) ≤ (N ^ 2).totient * 64)
  have hpos : s.successProb ≠ 0 := (lt_of_lt_of_le (by norm_num) hs).ne'
  have hes : s.exhaustion ≤ ENNReal.ofReal (Real.exp (-2 * (t : ℝ) ^ 2)) := by
    have he := exhaustion_le_exp s (1 / 64) (by norm_num) (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num
      simpa only [one_div] using hs)
    change s.exhaustion ≤ ENNReal.ofReal (Real.exp (-2 * (t : ℝ) ^ 2))
    rw [show (-(s.cap : ℝ) * (1 / 64 : ℝ)) = -2 * (t : ℝ) ^ 2 by
      change -((128 * t ^ 2 : ℕ) : ℝ) * (1 / 64) = _
      push_cast
      ring] at he
    exact he
  have hmass (c : ℕ) := (eval_run_some s hpos c).trans (by rw [(exact_unit_sampler t N hN).2 c])
  refine ⟨hs, hes, ?_, hmass⟩
  intro c hc
  rw [drawUnit, DrawComp.run, eval_cappedRun, OracleComp.evalWith_bind, OracleComp.evalWith_query,
    PMF.mem_support_bind_iff] at hc
  obtain ⟨o, ho, hc⟩ := hc
  have hgood : c < N ^ 2 ∧ Nat.Coprime c N := by
    cases o with
    | none =>
      have hc' : c = 1 := by simpa [OracleComp.evalWith_pure] using hc
      subst c
      obtain ⟨p, q, hp, hq, _, _, _, _, _, rfl⟩ := hN
      have h : 1 < p * q := one_lt_mul_of_le_of_lt hp.one_lt.le hq.one_lt
      exact ⟨by nlinarith, Nat.coprime_one_left _⟩
    | some a =>
      have hc' : c = a := by simpa [OracleComp.evalWith_pure] using hc
      subst c
      by_contra h
      apply (PMF.mem_support_iff _ _).mp ho
      change s.run.eval (some a) = 0
      rw [hmass, ite_eq_right h, mul_zero]
  exact ⟨hgood.1, (ZMod.isUnit_iff_coprime _ _).mpr (hgood.2.pow_right 2)⟩

end LevelledHE.Lib.Samplers

end
