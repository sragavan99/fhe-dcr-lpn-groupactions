module

public import LevelledHE.Statements.lem_amplifier_size
public import LevelledHE.Lib.AmpSize.Streaming
public import LevelledHE.Lib.AmpSizeAlt.KernelBasis
import LevelledHE.Lib.AmpSize.AmplifierTime
import LevelledHE.Lib.AmpSizeAlt.MainClockBounds

/-! Proof of the amplifier's size and its pointwise approximation. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability
open LevelledHE.Lib.AmpSize LevelledHE.Lib.AmpSizeAlt
open scoped ENNReal

/-- One machine for the streaming amplifier with binary counts in its advice. This is the
machine-level obligation of the "Gates" paragraph of the proof of the amplifier-size lemma
in the sampling appendix. A round must work in polynomial time in the dimension apart from the
linear cost of copying the advised prefix and running the fixed adversary. The schedule charges
each reference experiment, coordinate experiment, trial, and input sample. -/
private theorem amplifier_machine_certificate (𝒜 : AdvisedTest) :
    ∃ (p : Polynomial ℕ) (ℬ : AdvisedTest),
      ∀ (r n k reps trials threshold cutoff : ℕ) [Fact r.Prime],
      ∀ (_hr : 3 ≤ r), 16 ≤ n → r ≤ n → reps.size ≤ 4 * n + 20 → trials.size ≤ n + 5 →
      threshold.size ≤ 4 * n + 20 → cutoff < 2 ^ n →
      ∀ (a : List Bool) (S : ℝ), (k : ℝ) ≤ S →
      𝒜.SizeAtMostOn k a (Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1))) S →
      ∀ (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r),
        let a' := encodeAmplifierAdvice r (ampSamples n) reps trials threshold cutoff k a
        let x := encLPNInput r (ampSamples n) n (A, o)
        (ℬ.atSize n a' x).eval =
            (streamingAmplifier r n reps trials threshold cutoff (by omega : 2 ≤ r)
              (prefixProgram 𝒜 r n k a) trialLeftKernelBasis A o).eval ∧
          (ℬ.time ((n, a'), x) : ℝ) ≤ ((p.eval n : ℕ) : ℝ) *
            ((reps * (1 + (4 * n + 1) * trials) + trials + ampSamples n + 1 : ℕ) : ℝ) *
              (S + 1) := by
  obtain ⟨t, C, d, hTidy, hTime⟩ := exists_tidy_amplifierWords 𝒜
  let P : Polynomial ℕ := Polynomial.C C * (Polynomial.X + 1) ^ d
  refine ⟨P, ⟨amplifierWords 𝒜, t, computesInTimeOn_of_tidy_sample hTidy⟩, ?_⟩
  intro r n k reps trials threshold cutoff hPrime hr _hn hrn hreps htrials hthreshold hcutoff
    a S hk hS A o
  let s := ⌊S⌋₊
  have hs : (s : ℝ) ≤ S := Nat.floor_le ((Nat.cast_nonneg k).trans hk)
  refine ⟨eval_amplifierWords 𝒜 (by omega) reps trials threshold cutoff k a A o, ?_⟩
  have hTimeWords := hTime r n reps trials threshold cutoff k hrn hreps htrials hthreshold hcutoff
    a A o s (Nat.le_floor hk) (Nat.le_floor hS.1) (fun x hx => Nat.le_floor (hS.2 x hx))
  let W := reps * (1 + (4 * n + 1) * trials) + trials + ampSamples n + 1
  have hWork := ampWorkCount_product_le n reps trials
  have hTimeNat :
      t ((n, encodeAmplifierAdvice r (ampSamples n) reps trials threshold cutoff k a),
        encLPNInput r (ampSamples n) n (A, o)) ≤ C * (n + 1) ^ d * W * (s + 1) :=
    hTimeWords.trans (by
      rw [Nat.mul_assoc (C * (n + 1) ^ d)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hWork))
  change (t ((n, encodeAmplifierAdvice r (ampSamples n) reps trials threshold cutoff k a),
    encLPNInput r (ampSamples n) n (A, o)) : ℝ) ≤ ((P.eval n : ℕ) : ℝ) * (W : ℝ) * (S + 1)
  have hEval : P.eval n = C * (n + 1) ^ d := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [hEval]
  calc
    _ ≤ ((C * (n + 1) ^ d * W * (s + 1) : ℕ) : ℝ) := by exact_mod_cast hTimeNat
    _ ≤ ((C * (n + 1) ^ d : ℕ) : ℝ) * (W : ℝ) * (S + 1) := by
      push_cast
      gcongr

theorem lem_amplifier_size : Statements.lem_amplifier_size := by
  intro 𝒜
  obtain ⟨p, ℬ, hmachine⟩ := amplifier_machine_certificate 𝒜
  let q := p + ampAdviceDrawPolynomial + 3
  refine ⟨q * ampWorkPolynomial, ℬ, fun r n k reps trials threshold cutoff a =>
    encodeAmplifierAdvice r (ampSamples n) reps trials threshold cutoff k a, ?_⟩
  intro r hprime hrne n hn hrn τη τ _ hτητ hτ γ hγ hγ₁ he k a S hk hS
  have hr : 3 ≤ r := by
    have hp := hprime.out.two_le
    omega
  let a' := amplifierAdvice r n k τη τ γ a
  let W : ℝ := (ampWorkCount n γ : ℕ)
  let qn : ℝ := (q.eval n : ℕ)
  let Sℬ := qn * W * (S + 1)
  have hS₀ : 0 ≤ S := (Nat.cast_nonneg k).trans hk
  have hS₁ : 1 ≤ S + 1 := le_add_of_nonneg_left hS₀
  have hW₁ : 1 ≤ W := by
    have hW : 1 ≤ ampWorkCount n γ := by unfold ampWorkCount; omega
    dsimp only [W]
    exact_mod_cast hW
  have hq :
      qn = ((p.eval n : ℕ) : ℝ) + ((ampAdviceDrawPolynomial.eval n : ℕ) : ℝ) + 3 := by
    have h3 : (3 : Polynomial ℕ).eval n = 3 := Polynomial.eval_natCast (n := 3)
    simp only [qn, q, Polynomial.eval_add, h3, Nat.cast_add, Nat.cast_ofNat]
  have hpq : ((p.eval n : ℕ) : ℝ) ≤ qn := by
    rw [hq]
    linarith only [Nat.cast_nonneg (α := ℝ) (ampAdviceDrawPolynomial.eval n)]
  have hdq : ((ampAdviceDrawPolynomial.eval n : ℕ) : ℝ) ≤ qn := by
    rw [hq]
    linarith only [Nat.cast_nonneg (α := ℝ) (p.eval n)]
  have hq₃ : 3 ≤ qn := by
    rw [hq]
    linarith only [Nat.cast_nonneg (α := ℝ) (p.eval n),
      Nat.cast_nonneg (α := ℝ) (ampAdviceDrawPolynomial.eval n)]
  have hq₀ : 0 ≤ qn := by linarith only [hq₃]
  have hcoef : 300 * ((n : ℝ) + 1) ≤ ((ampAdviceDrawPolynomial.eval n : ℕ) : ℝ) := by
    simp only [ampAdviceDrawPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    push_cast
    nlinarith only [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hadvice : (a'.length : ℝ) ≤ Sℬ := by
    have hl : (a'.length : ℝ) ≤ 300 * ((n : ℝ) + 1) + 2 * (k : ℝ) + (a.length : ℝ) := by
      exact_mod_cast length_amplifierAdvice_le hn hrn hτητ hτ hγ hγ₁ he a
    calc
      _ ≤ 300 * ((n : ℝ) + 1) + 3 * S := by linarith only [hl, hk, hS.1]
      _ ≤ qn + qn * S := add_le_add (hcoef.trans hdq) (mul_le_mul_of_nonneg_right hq₃ hS₀)
      _ = qn * (S + 1) := by ring
      _ ≤ Sℬ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq₀ hW₁) (by linarith only [hS₁])
  have hdraw : (ampDrawCount n (ampReps n γ) (ampTrials γ) : ℝ) ≤ Sℬ := by
    have hd : (ampDrawCount n (ampReps n γ) (ampTrials γ) : ℝ) ≤
        ((ampAdviceDrawPolynomial.eval n : ℕ) : ℝ) * W := by
      dsimp only [W]
      exact_mod_cast ampDrawCount_le n γ
    calc
      _ ≤ ((ampAdviceDrawPolynomial.eval n : ℕ) : ℝ) * W := hd
      _ ≤ qn * W := mul_le_mul_of_nonneg_right hdq (by linarith only [hW₁])
      _ ≤ Sℬ := le_mul_of_one_le_right
        (mul_nonneg hq₀ (by linarith only [hW₁])) hS₁
  have hm := hmachine r n k (ampReps n γ) (ampTrials γ) (ampThreshold n γ)
    (ampTopUpCutoff n τη τ) hr hn hrn (size_ampReps_le hn hγ hγ₁ he)
    (size_ampTrials_le hn hγ hγ₁ he) (size_ampThreshold_le hn hγ hγ₁ he)
    (Sanity.Amplifier.ampTopUpCutoff_spec n hτητ hτ).1 a S hk hS
  refine ⟨Sℬ, ?_, ⟨hadvice, ?_⟩, ?_⟩
  · change qn * W * (S + 1) ≤ _
    rw [Polynomial.eval_mul, Nat.cast_mul]
    change qn * W * (S + 1) ≤ qn * ((ampWorkPolynomial.eval n : ℕ) : ℝ) * γ⁻¹ ^ 4 * (S + 1)
    rw [mul_assoc qn _ (γ⁻¹ ^ 4)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ampWorkCount_le hγ hγ₁) hq₀) (by linarith only [hS₁])
  · rintro x ⟨⟨A, o⟩, rfl⟩
    exact (hm A o).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpq (by linarith only [hW₁])) (by linarith only [hS₁]))
  · intro A o
    change CloseTo (ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, o))).eval _ _
    rw [show (ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, o))).eval = _ from (hm A o).1,
      eval_streamingAmplifier]
    refine (closeTo_cappedAmplifier r n hr hn (prefixProgram 𝒜 r n k a) trialLeftKernelBasis
      (fun _ h => trialLeftKernelBasis_spec h) hτητ hτ hγ A o).mono ?_
    have hdraw₂ : (ampDrawCount n (ampReps n γ) (ampTrials γ) : ℝ) ≤ 2 * Sℬ := by
      have hSℬ : 0 ≤ Sℬ := (Nat.cast_nonneg _).trans hdraw
      linarith only [hdraw, hSℬ]
    rw [ampSampleError, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      zpow_neg, zpow_natCast]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hdraw₂ (by positivity))

end LevelledHE

end
