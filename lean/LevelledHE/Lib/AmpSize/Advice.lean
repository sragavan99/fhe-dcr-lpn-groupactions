module

public import LevelledHE.Lib.AmpSize.Counts
public import LevelledHE.Sanity.Amplifier
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-! Encoding the integers of the amplifier's advice and charging the number of its random draws. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Turing.MultiTapeTM

/-- The field order, batch size, repetition count, trial count, comparison threshold, and
top-up cutoff are binary. The adversary's size parameter and advice use their usual encodings. -/
def encodeAmplifierAdvice (r m reps trials threshold cutoff k : ℕ) (a : List Bool) : List Bool :=
  encProd (encList encNat) (encProd encUnary encBits) ([r, m, reps, trials, threshold, cutoff], (k, a))

/-- Advice for one invocation of the amplifier on the paper's parameters. -/
noncomputable def amplifierAdvice (r n k : ℕ) (τη τ γ : ℝ) (a : List Bool) : List Bool :=
  encodeAmplifierAdvice r (ampSamples n) (ampReps n γ) (ampTrials γ)
    (ampThreshold n γ) (ampTopUpCutoff n τη τ) k a

theorem size_ampSamples_le (n : ℕ) : (ampSamples n).size ≤ 8 * (n + 1) := by
  have h : 2 * n < 2 ^ (n + 1) := by
    rw [pow_succ, mul_comm 2 n]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by decide)
  rw [Nat.size_le, ampSamples, mul_comm 8, pow_mul]
  exact Nat.pow_lt_pow_left h (by decide)

theorem length_amplifierAdvice_le {r n k : ℕ} (hn : 16 ≤ n) (hr : r ≤ n)
    {τη τ γ : ℝ} (hτητ : τη ≤ τ) (hτ : τ < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (he : Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8) (a : List Bool) :
    (amplifierAdvice r n k τη τ γ a).length ≤ 300 * (n + 1) + 2 * k + a.length := by
  have hrsize := length_encNat_le_of_lt_two_pow (hr.trans_lt Nat.lt_two_pow_self)
  have hmsize := length_encNat_le_of_lt_two_pow (Nat.size_le.mp (size_ampSamples_le n))
  have hKsize := length_encNat_le_of_lt_two_pow (Nat.size_le.mp (size_ampReps_le hn hγ hγ₁ he))
  have hTsize := length_encNat_le_of_lt_two_pow (Nat.size_le.mp (size_ampTrials_le hn hγ hγ₁ he))
  have hθsize := length_encNat_le_of_lt_two_pow (Nat.size_le.mp (size_ampThreshold_le hn hγ hγ₁ he))
  have hcsize := length_encNat_le_of_lt_two_pow (Sanity.Amplifier.ampTopUpCutoff_spec n hτητ hτ).1
  simp only [amplifierAdvice, encodeAmplifierAdvice, Cslib.Encoding.length_encProd,
    Cslib.Encoding.length_encList, encUnary_apply, encBits_apply,
    List.length_replicate, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil]
  omega

theorem four_mul_add_one_le_ampSamples {n : ℕ} (hn : 16 ≤ n) :
    4 * n + 1 ≤ ampSamples n := by
  have h₁ : 1 ≤ 2 * n := by omega
  have h₂ : 4 * n + 1 ≤ (2 * n) ^ 2 := by
    have hn' : 4 ≤ n := by omega
    nlinarith [Nat.mul_le_mul_left n hn']
  exact h₂.trans (Nat.pow_le_pow_right h₁ (by decide))

theorem ampReps_pos {n : ℕ} {γ : ℝ} (hγ : 0 < γ) : 0 < ampReps n γ := by
  have hT : (1 : ℝ) ≤ ampTrials γ := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr (show 0 < (16 : ℝ) / γ by positivity))
  rw [ampReps, Nat.ceil_pos]
  apply mul_pos (by positivity)
  apply Real.log_pos
  push_cast
  nlinarith only [hT, Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hT)]

/-- The number charged for top-up coins and scalar draws, reference scalars, trial indices,
multipliers and square matrices, and the support experiments' matrices and replacement columns.
A matrix draw is charged once, with its nested scalar draws included in its own error. -/
def ampDrawCount (n reps trials : ℕ) : ℕ :=
  2 * ampSamples n + reps * ((2 * n + 1) * (4 * n + 2)) +
    trials * (2 * (4 * n + 1) + 1) + reps * (4 * n + 1) * trials * (1 + (2 * n + 1))

/-- A common polynomial covering the advice header and the number of draws per counted
amplifier operation. -/
noncomputable def ampAdviceDrawPolynomial : Polynomial ℕ :=
  Polynomial.C 300 * (Polynomial.X + 1) ^ 2

theorem ampDrawCount_le (n : ℕ) (γ : ℝ) :
    ampDrawCount n (ampReps n γ) (ampTrials γ) ≤ (ampAdviceDrawPolynomial.eval n) * ampWorkCount n γ := by
  have hn : n + 1 ≤ (n + 1) ^ 2 := by
    have := Nat.pow_le_pow_right (show 1 ≤ n + 1 by omega) (show 1 ≤ 2 by decide)
    simpa only [pow_one] using this
  set p : ℕ := 300 * (n + 1) ^ 2
  have hp : 2 ≤ p := by dsimp only [p]; omega
  have href : (2 * n + 1) * (4 * n + 2) ≤ p := by
    calc
      _ ≤ (2 * (n + 1)) * (4 * (n + 1)) := by gcongr <;> omega
      _ = 8 * (n + 1) ^ 2 := by ring
      _ ≤ p := Nat.mul_le_mul_right _ (by decide)
  have htrial : 2 * (4 * n + 1) + 1 ≤ p := by dsimp only [p]; omega
  have hsupport : 1 + (2 * n + 1) ≤ p := by dsimp only [p]; omega
  rw [ampDrawCount]
  calc
    _ ≤ p * ampSamples n + ampReps n γ * p + ampTrials γ * p +
          ampReps n γ * (4 * n + 1) * ampTrials γ * p := by gcongr
    _ ≤ p * ampWorkCount n γ := by
      rw [ampWorkCount]
      calc
        _ = p * (ampReps n γ * (1 + (4 * n + 1) * ampTrials γ) + ampTrials γ + ampSamples n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = _ := by
      simp only [ampAdviceDrawPolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, p]

end LevelledHE.Lib.AmpSize

end
