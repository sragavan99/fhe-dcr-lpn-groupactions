module

public import LevelledHE.Defs.Amplifier
public import LevelledHE.Sanity.Prefix
public import LevelledHE.Statements.lem_amplification
public import LevelledHE.Statements.lem_amplifier_size
public import LevelledHE.Statements.lem_prefix
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Sanity checks for `Defs/Amplifier.lean`

Each definition of `Defs/Amplifier.lean` is checked on a small instance, with a negative control
that a plausible wrong variant fails:

- `ampSamples`, `ampTrials`, `ampReps`: values (`m = 256` at `n = 1`; `⌈16/γ⌉ = 27` at `γ = 3/5`,
  not the floor `26`; `𝖪 = 976` at `n = 0`, `γ = 1`, and `𝖪 = 4259` at `γ = 1/2`, against `2130`
  with `γ^{-1}` in place of `γ^{-2}`; `𝖪 = ⌈128 ln 6144⌉ = 1117` at `n = 1`, `γ = 1`, against `1065`
  with `d = 2n + 1` in place of `4n + 1`, which the examples at `n = 0` cannot tell).
- `topUpRate`: the non-replacement probabilities multiply, `(1 - τ_η)(1 - ρ) = 1 - τ`; the rate
  `τ - τ_η` does not.
- The hardwired integers (`252fd8d2`, the paper's F5): `ampThreshold 1 1 = ⌊1117/4⌋ = 279`, against
  the ceiling `280`; `ampTopUpCutoff`: for `τ_η ≤ τ < 1` the cutoff is below `2^n` and the coin's
  bias `c/2^n` is the exact one rounded down to a multiple of `2^{-n}` (`ampTopUpCutoff_spec`),
  against the cutoff of the rate `τ - τ_η` (`2` against `1` at `n = 2`, `τ_η = 1/2`, `τ = 3/4`); the
  comparison `|â_i - â_*| ≤ γ/4` of fractions of `𝖪` runs is the integer comparison
  `|𝖪â_i - 𝖪â_*| ≤ ⌊𝖪γ/4⌋` (`abs_fractionTrue_sub_le_iff`, and `supportEstimate_eq_threshold` for
  the set `Ŝ` with the reference estimate, whose values are such fractions,
  `mem_support_referenceEstimate`), against the ceiling `⌈𝖪γ/4⌉` (counts `1`, `0` at `𝖪 = 4`,
  `γ = 1/2`).
- `referenceRun`, `referenceEstimate`: the mass of a reference run at `1` is `acc_*`; the test
  `[y = 0]` separates it from a variant that feeds `𝒜` the label `0`; a test that always answers
  `1` gives the estimate `1`; with a fair-coin test and `𝖪 = 2` runs, the estimate is `1/2` with
  probability `1/2` (fresh coins per run), and `0` with one coin reused for both runs (gate 1b
  external audit, group 4, finding 7).
- `trialDraw`: the trial's noise word `(ϖ_l e_{i_l})_l` has law `reusedWord` (`lem:batch-reuse`);
  its tuple is a uniform embedding (`trialDraw_map_tuple`), and the paper's sequential description
  ("its `𝔦`-th entry as a uniform element of the `m-𝔦+1` indices not drawn before", `252fd8d2`)
  gives that law at `d = 2`, `m = 3` (`seqTwoIndices_eq`: mass `1/6` on each ordered pair of
  distinct indices), against two independent indices, which give `(0, 0)` positive mass. (A sorted
  tuple is separated from it in `Sanity/Prefix.lean`, `mutant_reusedWordInOrder`.) The joint law
  (gate 1 delta external audit, group 2, F4): every injection with nonzero multipliers has mass
  `(1/#injections) · (1/(r-1))^d` (`trialDraw_apply_of_ne`; `1/24` at `r = 3`, `d = 2`, `m = 3`), the
  word law `reusedWord` at `(2, 0)` for `e = (1, 0)` is the sum `1/8 + 1/8` of the joint masses of
  its two preimages (`reusedWord_pushforward`), and a shared-multiplier draw and the audit's
  pairwise-only draw give mass `0` to points of mass `1/8` (`sharedDraw_apply`,
  `pairwiseDraw_apply`); the pairwise-only draw has the correct word law on the all-ones batch
  `e = (1, 1)` (`pairwiseDraw_word`), so only the joint check separates it there.
- `trialMatrix`, `trialLabels`: `õ = Ã s + f` for `o' = A s + e`, with `f = (ϖ_l e_{i_l})_l`; with
  unscaled rows the identity fails.
- `trialCandidate`: the solution of a `1 × 1` system; no candidate without a word or a solution.
- `IsValidCandidate`: agreement on exactly `m/2` labels passes; the strict variant fails.
- `amplifierTrial`, `amplifier`: on the zero matrix every trial ends at the rank test, so `ℬ`
  outputs `0`, whatever its other inputs; the variant that accepts unless a candidate fails
  outputs `1` there.
- The full-rank branch (gate 1b pre-pass, group 4, G4-3): every `G` a trial draws satisfies
  `G Ã = 0`, so for labels `A s + e` the support test receives `G f` with `f = (ϖ_l e_{i_l})_l`, the
  syndrome of the trial's noise word (`amplifierTrial_planted`); `ℬ` is the program without the
  top-up run on `o + e` (`amplifier_eq_topUp`), so with planted labels `A s + e₀` the trials see the
  noise `e₀ + e` (`amplifier_planted`). Negative controls: the variant without the top-up
  (`ampNoTopUp`) also outputs `0` on the zero matrix (so that check alone does not separate it),
  but its trials see `e₀`: at `r = 3`, `τ_η = 0`, `τ = 1` a label's noise is `0` with probability
  `1/3` in `ℬ` and `1` without the top-up; and for a `G` outside the left kernel the secret reaches
  the support test (`G(Ã s + f) ≠ G f`). The output laws of `ℬ` and of the variant are not compared
  (`m = (2n)^8` labels: far beyond a small instance).
- `AdvisedTest.prefixTest`, `prefixRealWord`, `prefixRandomWord`: the advantage of an advised test
  between the two encoded laws is the gap of its prefix test (the identity behind the reading of
  `lem:prefix`); a coin-flipping advised test exists and has gap `0`.
- The guard of `lem:prefix` (`252fd8d2`, the paper's F6: the gap "defined as `0` at every `λ` at
  which a setup test fails"): between the guarded first law and the uniform law the advantage is
  the gap where the guard holds and `0` where it fails (`advantage_guardedPrefixWords`); the guard
  fails at `λ = 0` for the exhibit template (`not_setupTests_zero`, `prefixGuard_zero`); negative
  control: without the guard the real and uniform laws differ for every `r ≥ 2`, `n` and rate
  (`prefixRealWord_ne_prefixRandomWord`: the word of `(0, e_1)`). The actual proposition
  `Statements.lem_prefix` is the specification written out here, by `Iff.rfl`
  (`lem_prefix_iff_spec`; gate 1 delta external audit, group 2, F1), with the first law a shared
  definition whose two branches are exercised (`prefixFirstLaw_branches`): an inverted or dropped
  guard, or swapped laws, in the statement alone break this file.
- The ordered basis: over `𝔽_2` the computed basis times a uniform invertible matrix is
  `leftKernelBasisLaw`; over `𝔽_3`, where the left kernel of `(1, 0)ᵀ` has two ordered bases, each
  has mass `1/2` (`Sanity.Prefix.leftKernelBasisLaw_colA3`), which a fixed computed basis would not
  give (gate 1b external audit, group 4, finding 7).

The last sections check `Δ_amp` and the numerical hypotheses: `ampDelta 3 16 1 0 ∈ (0.0016, 0.0019)`
(the term `1105 · 65 · 3^{-16}`), against `< 0.0011` with `d₀ = 2n+1` in place of `d = 4n+1`;
`Δ_amp < 0.45` at `n = 40`, `r = 3`, `γ = 1/2` for every `S_ℬ ≤ 2^{30}` (the advantage bound is
then above `1/2`); at the cost floor `S_ℬ = mn = 256 n^9`, `0.95 - Δ_amp` is in `(1/3, 1/2)` at
`n = 65` and above `1/2` at `n = 66` (`ampDelta_floor_sixtyFive`, `ampDelta_floor_sixtySix`; gate 1
delta external audit, group 2, F3); the two exponential terms are pinned by an exact identity for the
residual after subtracting the two rational terms (`ampDelta_sub_rational`), which the variant
without them fails although it passes every numerical window (`ampDeltaNoExp_residual`,
`ampDeltaNoExp_windows`; F2); the numerical hypotheses of `lem:amplification` hold together
(`n = 40`), they imply those of `lem:amplifier-size` (`amplification_hyps_imp_size_hyps`:
`log² n ≤ n` for `n ≥ 16`); the actual propositions `Statements.lem_amplification` and
`Statements.lem_amplifier_size` are specifications written out here from named clauses, by
`Iff.rfl` (`lem_amplification_iff_spec`, `lem_amplifier_size_iff_spec`; F2), so that a change to a
hypothesis, the sign, the closeness allowance, `Δ_amp` or the shared budget in either statement
breaks this file; `lem_amplifier_size` gives the prefix of `lem_amplification` with its size and
closeness clauses, for the same `π₀`, `ℬ` and advice function (`lem_amplifier_size_size_clauses`). The numerical
hypotheses of `lem:amplifier-size` hold together.

Not checked (gate 1b external audit, group 4, finding 7 and instantiation 1): a positive-gap
instance of all the hypotheses, and the possible correlation of the trials through the shared
labels and estimate (the trials may be correlated; on the zero matrix they all fail,
`amplifierTrial_zero`). At the audit's instance (`n = 64`, `r = 3`, `τ = 3/128`, `γ = 1/64`, the test `[y = 0]`) the
gap is `(63/64)^{257}(1 - 3^{-129})`, which needs the law of `B f` for a uniform `129 × 257` matrix
`B` and every nonzero `f` (`acc` of `[y = 0]` is computed in `Sanity/Prefix.lean` at `f = 0` only),
and the joint law of two trials needs `m = 2^{56}` labels; both are beyond a quick check. The
documentation of `amplifier` now says that the trials are independent given `(o', â_*)`, and that
unconditionally they may be correlated.
-/

@[expose] public section

namespace LevelledHE.Sanity.Amplifier

open Cslib Cslib.Crypto Cslib.Probability LevelledHE LevelledHE.Sanity.Prefix
open scoped Matrix

/-! ### `ampSamples`, `ampTrials`, `ampReps`, `topUpRate` -/

/-- `m = (2n)^8`: `256` at `n = 1`. -/
example : ampSamples 1 = 256 := by decide

/-- Negative control: not `2 n^8`. -/
example : ampSamples 1 ≠ 2 * 1 ^ 8 := by decide

/-- `⌈16/γ⌉` at `γ = 1` and `γ = 1/2`. -/
example : ampTrials 1 = 16 ∧ ampTrials (1 / 2) = 32 := by
  constructor <;> norm_num [ampTrials]

/-- `⌈16/γ⌉ = 27` at `γ = 3/5` (`16/γ = 26.67`); the floor would be `26`. -/
theorem ampTrials_three_fifths : ampTrials (3 / 5) = 27 := by
  rw [ampTrials, Nat.ceil_eq_iff (by norm_num)]
  norm_num

example : ampTrials (3 / 5) ≠ ⌊(16 : ℝ) / (3 / 5)⌋₊ := by
  rw [ampTrials_three_fifths, show ⌊(16 : ℝ) / (3 / 5)⌋₊ = 26 by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num]
  decide

/-- `ln 2` to nine decimals. -/
theorem log_two_bounds : 0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

/-- `𝖪 = ⌈128 ln 2048⌉ = 976` at `n = 0` (`d = 1`) and `γ = 1`. -/
theorem ampReps_zero_one : ampReps 0 1 = 976 := by
  have ht : ampTrials 1 = 16 := by norm_num [ampTrials]
  have hlog : Real.log (64 * ((4 * 0 + 1 : ℕ) + 1 : ℝ) * ((16 : ℕ) : ℝ)) = 11 * Real.log 2 := by
    rw [show (64 * ((4 * 0 + 1 : ℕ) + 1 : ℝ) * ((16 : ℕ) : ℝ)) = 2 ^ 11 by norm_num,
      Real.log_pow]
    norm_num
  rw [ampReps, ht, hlog, Nat.ceil_eq_iff (by norm_num)]
  obtain ⟨h1, h2⟩ := log_two_bounds
  constructor <;> norm_num <;> linarith

/-- `𝖪 = ⌈512 ln 4096⌉ = 4259` at `n = 0` and `γ = 1/2`. -/
theorem ampReps_zero_half : ampReps 0 (1 / 2) = 4259 := by
  have ht : ampTrials (1 / 2) = 32 := by norm_num [ampTrials]
  have hlog : Real.log (64 * ((4 * 0 + 1 : ℕ) + 1 : ℝ) * ((32 : ℕ) : ℝ)) = 12 * Real.log 2 := by
    rw [show (64 * ((4 * 0 + 1 : ℕ) + 1 : ℝ) * ((32 : ℕ) : ℝ)) = 2 ^ 12 by norm_num,
      Real.log_pow]
    norm_num
  rw [ampReps, ht, hlog, Nat.ceil_eq_iff (by norm_num)]
  obtain ⟨h1, h2⟩ := log_two_bounds
  constructor <;> norm_num <;> linarith

/-- Negative control: with `γ^{-1}` in place of `γ^{-2}`, `𝖪` would be `⌈256 ln 4096⌉ = 2130` at
`γ = 1/2`, not `4259`. -/
example : ⌈128 * (1 / 2 : ℝ)⁻¹ * Real.log (64 * ((4 * 0 + 1 : ℕ) + 1 : ℝ) *
    ((ampTrials (1 / 2) : ℕ) : ℝ))⌉₊ = 2130 ∧ ampReps 0 (1 / 2) ≠ 2130 := by
  refine ⟨?_, by rw [ampReps_zero_half]; decide⟩
  have ht : ampTrials (1 / 2) = 32 := by norm_num [ampTrials]
  have hlog : Real.log (64 * ((4 * 0 + 1 : ℕ) + 1 : ℝ) * ((32 : ℕ) : ℝ)) = 12 * Real.log 2 := by
    rw [show (64 * ((4 * 0 + 1 : ℕ) + 1 : ℝ) * ((32 : ℕ) : ℝ)) = 2 ^ 12 by norm_num,
      Real.log_pow]
    norm_num
  rw [ht, hlog, Nat.ceil_eq_iff (by norm_num)]
  obtain ⟨h1, h2⟩ := log_two_bounds
  constructor <;> norm_num <;> linarith

/-- **`𝖪 = ⌈128 ln 6144⌉ = 1117` at `n = 1` (`d = 5`) and `γ = 1`** (gate 1b external audit, group 4,
finding 7): `64 (d + 1) ⌈16/γ⌉ = 64 · 6 · 16 = 2^11 · 3`. The examples at `n = 0` do not see the
factor `4` of `d = 4n + 1`. -/
theorem ampReps_one_one : ampReps 1 1 = 1117 := by
  have ht : ampTrials 1 = 16 := by norm_num [ampTrials]
  have hlog : Real.log (64 * ((4 * 1 + 1 : ℕ) + 1 : ℝ) * ((16 : ℕ) : ℝ)) =
      11 * Real.log 2 + Real.log 3 := by
    rw [show (64 * ((4 * 1 + 1 : ℕ) + 1 : ℝ) * ((16 : ℕ) : ℝ)) = 2 ^ 11 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [ampReps, ht, hlog, Nat.ceil_eq_iff (by norm_num)]
  obtain ⟨h1, h2⟩ := log_two_bounds
  have h3 := Real.log_three_gt_d9
  have h4 := Real.log_three_lt_d9
  constructor <;> norm_num <;> linarith

/-- Negative control: with `d = 2n + 1` in place of `4n + 1`, `𝖪` would be `⌈128 ln 4096⌉ = 1065` at
`n = 1`, `γ = 1`, not `1117`. -/
example : ⌈128 * (1 : ℝ)⁻¹ ^ 2 * Real.log (64 * ((2 * 1 + 1 : ℕ) + 1 : ℝ) *
    ((ampTrials 1 : ℕ) : ℝ))⌉₊ = 1065 ∧ ampReps 1 1 ≠ 1065 := by
  refine ⟨?_, by rw [ampReps_one_one]; decide⟩
  have ht : ampTrials 1 = 16 := by norm_num [ampTrials]
  have hlog : Real.log (64 * ((2 * 1 + 1 : ℕ) + 1 : ℝ) * ((16 : ℕ) : ℝ)) = 12 * Real.log 2 := by
    rw [show (64 * ((2 * 1 + 1 : ℕ) + 1 : ℝ) * ((16 : ℕ) : ℝ)) = 2 ^ 12 by norm_num, Real.log_pow]
    norm_num
  rw [ht, hlog, Nat.ceil_eq_iff (by norm_num)]
  obtain ⟨h1, h2⟩ := log_two_bounds
  constructor <;> norm_num <;> linarith

/-- The top-up rate makes the non-replacement probabilities multiply: a coordinate of law
`𝒟_{τ_η}` plus an independent one of law `𝒟_ρ` is unreplaced exactly when both are, which has
probability `(1 - τ_η)(1 - ρ) = 1 - τ` (Security, "Setup", "Replacement noise"). -/
theorem topUpRate_spec {τη τ : ℝ} (h : τη < 1) : (1 - τη) * (1 - topUpRate τη τ) = 1 - τ := by
  have h' : 1 - τη ≠ 0 := by linarith
  rw [topUpRate]
  field_simp
  ring

/-- Negative control: the difference `τ - τ_η` is not the top-up rate (`τ_η = 1/2`, `τ = 3/4`). -/
example : (1 - (1 / 2 : ℝ)) * (1 - (3 / 4 - 1 / 2)) ≠ 1 - 3 / 4 := by norm_num

/-! ### The hardwired integers `⌊𝖪γ/4⌋` and `⌊2^n(τ-τ_η)/(1-τ_η)⌋` (`252fd8d2`, the paper's F5) -/

/-- `⌊𝖪γ/4⌋ = ⌊1117/4⌋ = 279` at `n = 1`, `γ = 1` (`𝖪 = 1117`, `ampReps_one_one`). -/
theorem ampThreshold_one_one : ampThreshold 1 1 = 279 := by
  rw [ampThreshold, ampReps_one_one, Nat.floor_eq_iff (by norm_num)]
  norm_num

/-- Negative control: the ceiling `⌈𝖪γ/4⌉` would be `280`. -/
example : ⌈((ampReps 1 1 : ℕ) : ℝ) * 1 / 4⌉₊ = 280 ∧ ampThreshold 1 1 ≠ 280 := by
  refine ⟨?_, by rw [ampThreshold_one_one]; decide⟩
  rw [ampReps_one_one, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- The top-up rate of rates `τ_η ≤ τ < 1` is a probability below `1`. -/
theorem topUpRate_mem {τη τ : ℝ} (h1 : τη ≤ τ) (h2 : τ < 1) :
    0 ≤ topUpRate τη τ ∧ topUpRate τη τ < 1 := by
  have : 0 < 1 - τη := by linarith
  exact ⟨div_nonneg (by linarith) this.le, (div_lt_one this).mpr (by linarith)⟩

/-- **The top-up coin with the hardwired cutoff** (`cons:amplifier`, "Top-up"; "Sampling in
reductions"): for `τ_η ≤ τ < 1` the cutoff `c = ⌊2^n (τ-τ_η)/(1-τ_η)⌋` is below `2^n` (so `n` fair
bits compared with it make a coin), and the coin's bias `c/2^n` is the exact bias rounded down to a
multiple of `2^{-n}`: `c/2^n ≤ (τ-τ_η)/(1-τ_η) < c/2^n + 2^{-n}`. So the implemented coin differs
from the exact one, of `amplifier`, with probability below `2^{-n}`. -/
theorem ampTopUpCutoff_spec (n : ℕ) {τη τ : ℝ} (h1 : τη ≤ τ) (h2 : τ < 1) :
    ampTopUpCutoff n τη τ < 2 ^ n ∧
      (ampTopUpCutoff n τη τ : ℝ) / 2 ^ n ≤ topUpRate τη τ ∧
      topUpRate τη τ < (ampTopUpCutoff n τη τ : ℝ) / 2 ^ n + (2 ^ n)⁻¹ := by
  obtain ⟨hρ0, hρ1⟩ := topUpRate_mem h1 h2
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hx : 0 ≤ (2 : ℝ) ^ n * topUpRate τη τ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [ampTopUpCutoff, Nat.floor_lt hx]
    push_cast
    nlinarith
  · rw [div_le_iff₀ h2n, mul_comm]
    exact Nat.floor_le hx
  · have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * topUpRate τη τ)
    rw [ampTopUpCutoff, show (⌊(2 : ℝ) ^ n * topUpRate τη τ⌋₊ : ℝ) / 2 ^ n + (2 ^ n)⁻¹ =
      ((⌊(2 : ℝ) ^ n * topUpRate τη τ⌋₊ : ℝ) + 1) / 2 ^ n by field_simp, lt_div_iff₀ h2n]
    linarith

/-- Negative control: the cutoff of the rate `τ - τ_η` (without the division by `1 - τ_η`) is another
integer: at `n = 2`, `τ_η = 1/2`, `τ = 3/4` it is `⌊4 · 1/4⌋ = 1`, while the top-up cutoff is
`⌊4 · 1/2⌋ = 2`. -/
example : ampTopUpCutoff 2 (1 / 2) (3 / 4) = 2 ∧ ⌊(2 : ℝ) ^ 2 * (3 / 4 - 1 / 2)⌋₊ = 1 := by
  constructor
  · rw [ampTopUpCutoff, topUpRate]; norm_num
  · norm_num

/-! ### Reference -/

section Reference

variable {r d₀ d : ℕ} [NeZero r]

/-- The mass of one reference run at `1` is `acc_*`. -/
theorem referenceRun_true (A : PrefixTest r d₀ d) : (referenceRun A true).toReal = accStar A :=
  rfl

/-- A plausible wrong reference run: `𝒜` on `(B, 0)` instead of a uniform label. -/
noncomputable def zeroLabelRun (A : PrefixTest r d₀ d) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Fin d₀) (Fin d) (ZMod r))).bind fun B => A B 0

/-- Negative control: for the test `[y = 0]` with `d₀ ≥ 1` and `r ≥ 2`, the variant has mass `1` at
`1`, and the reference run does not (its mass is `r^{-d₀} < 1`, `accStar_zeroTest`; the check states
`≠ 1`). -/
theorem zeroLabelRun_ne (hr : 2 ≤ r) (hd₀ : 1 ≤ d₀) :
    (zeroLabelRun (zeroTest (r := r) (d₀ := d₀) (d := d)) true).toReal = 1 ∧
      (referenceRun (zeroTest (r := r) (d₀ := d₀) (d := d)) true).toReal ≠ 1 := by
  refine ⟨by simp [zeroLabelRun, zeroTest, PMF.bind_const], ?_⟩
  rw [referenceRun_true, accStar_zeroTest]
  have : (1 : ℝ) < (r : ℝ) ^ d₀ :=
    one_lt_pow₀ (by exact_mod_cast hr) (by omega)
  intro h
  have := inv_eq_one.mp h
  linarith

/-- A test that always answers `1` gives the reference estimate `1`, for `κ ≥ 1` runs. -/
theorem referenceEstimate_constTrue {κ : ℕ} (hκ : 1 ≤ κ) :
    referenceEstimate (constTest (r := r) (d₀ := d₀) (d := d) (PMF.pure true)) κ =
      PMF.pure 1 := by
  have hrun : referenceRun (constTest (r := r) (d₀ := d₀) (d := d) (PMF.pure true)) =
      PMF.pure true := by
    simp [referenceRun, constTest, PMF.bind_const]
  rw [referenceEstimate, hrun, pi_pure (fun _ : Fin κ => true), PMF.pure_map]
  congr 1
  have hcard : (Finset.univ.filter fun j : Fin κ => (fun _ : Fin κ => true) j = true).card = κ := by
    simp
  rw [fractionTrue, hcard]
  have : (κ : ℝ) ≠ 0 := by exact_mod_cast (show κ ≠ 0 by omega)
  field_simp

/-- A reference run of a test that ignores its input has the test's law. -/
theorem referenceRun_constTest (q : PMF Bool) :
    referenceRun (constTest (r := r) (d₀ := d₀) (d := d) q) = q := by
  simp [referenceRun, constTest, PMF.bind_const]

/-- The fraction of `1`s in two bits. -/
theorem fractionTrue_two (f : Fin 2 → Bool) :
    fractionTrue f = ((if f 0 then 1 else 0) + (if f 1 then 1 else 0) : ℝ) / 2 := by
  rw [fractionTrue, Finset.card_filter, Fin.sum_univ_two]
  cases f 0 <;> cases f 1 <;> norm_num

/-- **The reference runs use fresh coins** (gate 1b external audit, group 4, finding 7): with a
fair-coin test and `𝖪 = 2` runs, the estimate `â_*` is `1/2` with probability `1/2` (one run of each
outcome). -/
theorem referenceEstimate_two_coins :
    referenceEstimate (constTest (r := r) (d₀ := d₀) (d := d) (PMF.uniformOfFintype Bool)) 2
      (1 / 2) = 2⁻¹ := by
  rw [referenceEstimate, referenceRun_constTest, PMF.map_apply, tsum_fintype,
    ← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [fractionTrue_two]
  simp [piFinTwoEquiv, PMF.pi_apply]
  rw [← two_mul, pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Mutant: one run of `𝒜`, its output reused for all `κ` reference runs. -/
noncomputable def referenceEstimateOneCoin (𝒜 : PrefixTest r d₀ d) (κ : ℕ) : PMF ℝ :=
  (referenceRun 𝒜).map fun b => fractionTrue fun _ : Fin κ => b

/-- Negative control: with one coin reused, the estimate is `0` or `1`, never `1/2`. (A constant
test, as in `referenceEstimate_constTrue`, cannot tell the two apart.) -/
theorem referenceEstimateOneCoin_two :
    referenceEstimateOneCoin (constTest (r := r) (d₀ := d₀) (d := d) (PMF.uniformOfFintype Bool)) 2
      (1 / 2) = 0 := by
  rw [referenceEstimateOneCoin, referenceRun_constTest, PMF.map_apply, tsum_fintype,
    Fintype.sum_bool]
  have h1 : fractionTrue (fun _ : Fin 2 => true) = 1 := by
    rw [fractionTrue]; simp
  have h0 : fractionTrue (fun _ : Fin 2 => false) = 0 := by
    rw [fractionTrue]; simp
  rw [h1, h0]
  norm_num

/-- **The comparison of fractions is a comparison of counts** (`cons:amplifier`, "Trials": "`𝖪 â_i`
and `𝖪 â_*` are integers, so the test `|â_i - â_*| ≤ γ/4` is the comparison
`|𝖪 â_i - 𝖪 â_*| ≤ ⌊𝖪γ/4⌋` of integers"): for `κ ≥ 1` outcomes with `c'` ones and `γ ≥ 0`,
`|c'/κ - c/κ| ≤ γ/4` iff `|c' - c| ≤ ⌊κγ/4⌋`. -/
theorem abs_fractionTrue_sub_le_iff {κ : ℕ} (hκ : 1 ≤ κ) {γ : ℝ} (hγ : 0 ≤ γ) (o : Fin κ → Bool)
    (c : ℕ) :
    |fractionTrue o - (c : ℝ) / κ| ≤ γ / 4 ↔
      (((Finset.univ.filter fun j => o j = true).card : ℤ) - c).natAbs ≤ ⌊(κ : ℝ) * γ / 4⌋₊ := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  rw [Nat.le_floor_iff (by positivity), Nat.cast_natAbs, fractionTrue, ← sub_div, abs_div,
    abs_of_pos hκ', div_le_iff₀ hκ']
  push_cast
  constructor <;> intro h <;> linarith

/-- **In the amplifier, the support test's set `Ŝ` is the integer comparison with the hardwired
`⌊𝖪γ/4⌋`**: with `𝖪 = ampReps n γ ≥ 1` experiments per coordinate and the reference estimate
`â_* = fractionTrue ref` of `𝖪` reference runs (the values `referenceEstimate` takes),
`{i : |â_i - â_*| ≤ γ/4} = {i : |𝖪 â_i - 𝖪 â_*| ≤ ampThreshold n γ}`. So `amplifier`, which keeps the
comparison of fractions, is the paper's circuit in this step. -/
theorem supportEstimate_eq_threshold {d n : ℕ} {γ : ℝ} (hK : 1 ≤ ampReps n γ) (hγ : 0 ≤ γ)
    (ref : Fin (ampReps n γ) → Bool) (o : Fin d → Fin (ampReps n γ) → Bool) :
    supportEstimate γ (fractionTrue ref) o = Finset.univ.filter fun i =>
      (((Finset.univ.filter fun j => o i j = true).card : ℤ) -
        (Finset.univ.filter fun j => ref j = true).card).natAbs ≤ ampThreshold n γ := by
  unfold supportEstimate ampThreshold
  refine Finset.filter_congr fun i _ => ?_
  exact abs_fractionTrue_sub_le_iff hK hγ (o i) (Finset.univ.filter fun j => ref j = true).card

/-- The reference estimate takes only the values `fractionTrue ref` of `κ` recorded runs, to which
`supportEstimate_eq_threshold` applies. -/
theorem mem_support_referenceEstimate (A : PrefixTest r d₀ d) (κ : ℕ) {x : ℝ}
    (hx : x ∈ (referenceEstimate A κ).support) : ∃ ref : Fin κ → Bool, x = fractionTrue ref := by
  rw [referenceEstimate, PMF.support_map] at hx
  obtain ⟨ref, -, rfl⟩ := hx
  exact ⟨ref, rfl⟩

/-- Negative control: with the ceiling `⌈𝖪γ/4⌉` in place of the floor, the integer comparison would
accept counts that the support test rejects: at `𝖪 = 4`, `γ = 1/2`, counts `1` and `0`:
`|1/4 - 0| > 1/8`, `|1 - 0| ≤ ⌈1/2⌉ = 1`, and `|1 - 0| > ⌊1/2⌋ = 0`. -/
example : ¬ |fractionTrue (![true, false, false, false] : Fin 4 → Bool) - ((0 : ℕ) : ℝ) / 4| ≤
      (1 / 2 : ℝ) / 4 ∧
    ((1 : ℤ) - 0).natAbs ≤ ⌈(4 : ℝ) * (1 / 2) / 4⌉₊ ∧
    ¬ ((1 : ℤ) - 0).natAbs ≤ ⌊(4 : ℝ) * (1 / 2) / 4⌋₊ := by
  have hf : fractionTrue (![true, false, false, false] : Fin 4 → Bool) = 1 / 4 := by
    rw [fractionTrue]
    have : (Finset.univ.filter fun j : Fin 4 =>
        (![true, false, false, false] : Fin 4 → Bool) j = true).card = 1 := by decide
    rw [this]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]; norm_num [abs_of_pos]
  · norm_num
  · norm_num

end Reference

/-! ### Trials: `trialDraw`, `trialMatrix`, `trialLabels`, `trialCandidate` -/

section Trials

variable {r : ℕ} [NeZero r]

/-- The trial's noise word `(ϖ_l e_{i_l})_l` has law `reusedWord r d m e`: the trial draws its
indices and scalars exactly as `lem:batch-reuse` does. -/
theorem trialDraw_map_word {d m : ℕ} (h : d ≤ m) (e : Fin m → ZMod r) :
    (trialDraw r d m h).map (fun p l => p.2 l * e (p.1 l)) = reusedWord r d m e := by
  simp only [trialDraw, reusedWord, h, ↓reduceDIte]
  rw [PMF.map_bind]
  congr 1
  funext idx
  rw [PMF.map_comp]
  rfl

omit [NeZero r] in
/-- For labels `o' = A s + e`, the trial's labels are `õ = Ã s + f` with `f = (ϖ_l e_{i_l})_l`. -/
theorem trialLabels_eq {d m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod r)) (s : Fin n → ZMod r)
    (e : Fin m → ZMod r) (idx : Fin d ↪ Fin m) (ϖ : Fin d → ZMod r) :
    trialLabels (A *ᵥ s + e) idx ϖ =
      trialMatrix A idx ϖ *ᵥ s + fun l => ϖ l * e (idx l) := by
  funext l
  simp only [trialLabels, trialMatrix, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    mul_add, Finset.mul_sum, mul_assoc]

/-- Negative control: with the rows of `Ã` not scaled by `ϖ`, the identity fails (`r = 3`, one
sample, `A = (1)`, `s = (1)`, `e = 0`, `ϖ = (2)`: `õ = 2`, `A s = 1`). -/
example : trialLabels (r := 3) ((!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ ![1] + 0)
      (Function.Embedding.refl (Fin 1)) ![2] ≠
    (Matrix.of fun l j => (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3))
      ((Function.Embedding.refl (Fin 1)) l) j) *ᵥ ![1] + fun _ => 0 := by
  intro h
  have := congrFun h 0
  revert this
  decide

/-- Small instance of `trialCandidate` over `𝔽_3`: `Ã = (1)`, `õ = (2)`, `f' = (1)`: the system
`s' = 1` has the solution `1`. -/
theorem trialCandidate_small :
    trialCandidate (r := 3) (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) ![2] (some ![1]) =
      some ![1] := by
  have huniq : ∀ s' : Fin 1 → ZMod 3, (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ s' =
      ![2] - ![1] → s' = ![1] := by
    intro s' hs
    funext i
    fin_cases i
    have h0 := congrFun hs 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, Pi.sub_apply] at h0
    exact h0.trans (by decide)
  have hex : ∃ s' : Fin 1 → ZMod 3, (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ s' =
      ![2] - ![1] := ⟨![1], by decide⟩
  rw [trialCandidate, Option.bind_some]
  split_ifs with h
  · exact congrArg some (huniq _ h.choose_spec)
  · exact absurd hex h

/-- No word from the support test (`⊥`), or no solution of the system, gives no candidate. -/
example : trialCandidate (r := 3) (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) ![2] none = none :=
  rfl

theorem trialCandidate_no_solution :
    trialCandidate (r := 3) (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)) ![1] (some ![0]) = none := by
  have hno : ¬ ∃ s' : Fin 1 → ZMod 3, (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ s' =
      ![1] - ![0] := by
    rintro ⟨s', hs⟩
    have := congrFun hs 0
    simp at this
  simp only [trialCandidate, Option.bind_some, hno, ↓reduceDIte]

end Trials

/-! ### The ordered tuple of a trial: the sequential draw (`252fd8d2`, the paper's F16) -/

theorem erase_nonempty_fin {m : ℕ} (h : 2 ≤ m) (i : Fin m) : (Finset.univ.erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- **The paper's sequential description of the tuple**, for `d = 2` (`cons:amplifier`, "Trials":
"its `𝔦`-th entry as a uniform element of the `m-𝔦+1` indices not drawn before"): the first index
uniform in `Fin m`, the second uniform among the `m - 1` others. -/
noncomputable def seqTwoIndices (m : ℕ) [NeZero m] (h : 2 ≤ m) : PMF (Fin 2 → Fin m) :=
  (PMF.uniformOfFintype (Fin m)).bind fun i =>
    (PMF.uniformOfFinset (Finset.univ.erase i) (erase_nonempty_fin h i)).map fun j => ![i, j]

theorem vec2_eq_iff {m : ℕ} (f : Fin 2 → Fin m) (i j : Fin m) :
    f = ![i, j] ↔ f 0 = i ∧ f 1 = j := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩; funext l; fin_cases l <;> simp [h0, h1]

/-- The masses of the sequential draw: `1/(m(m-1))` on each pair of distinct indices, `0` on a
repeated index. -/
theorem seqTwoIndices_apply {m : ℕ} [NeZero m] (h : 2 ≤ m) (f : Fin 2 → Fin m) :
    seqTwoIndices m h f =
      if f 0 = f 1 then 0 else (m : ENNReal)⁻¹ * ((m - 1 : ℕ) : ENNReal)⁻¹ := by
  rw [seqTwoIndices, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.map_apply, vec2_eq_iff]
  rw [Finset.sum_eq_single (f 0)]
  · rw [tsum_fintype, Finset.sum_eq_single (f 1)]
    · simp only [ite_true, PMF.uniformOfFinset_apply, Finset.mem_erase, Finset.mem_univ,
        and_true, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      by_cases hf : f 0 = f 1
      · simp [hf]
      · simp [hf, Ne.symm hf]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · intro i _ hi
    rw [tsum_fintype]
    simp [Ne.symm hi]
  · simp

/-- The masses of the uniform law on the ordered pairs of distinct indices (embeddings
`Fin 2 ↪ Fin m`, of which there are `m(m-1)`). -/
theorem uniformEmbedding_map_apply {m : ℕ} [Nonempty (Fin 2 ↪ Fin m)] (f : Fin 2 → Fin m) :
    (PMF.uniformOfFintype (Fin 2 ↪ Fin m)).map (fun e : Fin 2 ↪ Fin m => (e : Fin 2 → Fin m)) f =
      if f 0 = f 1 then 0 else ((m.descFactorial 2 : ℕ) : ENNReal)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_embedding_eq, Fintype.card_fin]
  by_cases hf : f 0 = f 1
  · rw [ite_eq_left_iff.mpr (fun h => absurd hf h)]
    refine Finset.sum_eq_zero fun e _ => ite_eq_right_iff.mpr fun hfe => ?_
    subst hfe
    exact absurd (e.injective hf) (by decide : (0 : Fin 2) ≠ 1)
  · simp only [hf, ↓reduceIte]
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hf | exact absurd hab.symm hf
    rw [Finset.sum_eq_single ⟨f, hinj⟩]
    · simp
    · intro e _ he
      refine ite_eq_right_iff.mpr fun hfe => absurd ?_ he
      exact DFunLike.coe_injective hfe.symm
    · simp

/-- The tuple of a trial's draw (`trialDraw`) is a uniform embedding: the multipliers do not change
its law. -/
theorem trialDraw_map_tuple (r : ℕ) [NeZero r] {d m : ℕ} (h : d ≤ m) :
    haveI : Nonempty (Fin d ↪ Fin m) := ⟨Fin.castLEEmb h⟩
    (trialDraw r d m h).map (fun p => (p.1 : Fin d → Fin m)) =
      (PMF.uniformOfFintype (Fin d ↪ Fin m)).map
        (fun e : Fin d ↪ Fin m => (e : Fin d → Fin m)) := by
  simp only [trialDraw, PMF.map_bind, PMF.map_comp]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext idx
  simp only [Function.comp_def]
  exact PMF.map_const _ _

/-- **The sequential draw gives the trial's tuple** (`d = 2`, `m = 3`): the paper's description, each
index uniform among those not drawn before, has the law of the tuple of `trialDraw`, uniform among
the `6` ordered pairs of distinct indices. -/
theorem seqTwoIndices_eq (r : ℕ) [NeZero r] :
    seqTwoIndices 3 (by norm_num) =
      (trialDraw r 2 3 (by norm_num)).map (fun p => (p.1 : Fin 2 → Fin 3)) := by
  have : Nonempty (Fin 2 ↪ Fin 3) := ⟨Fin.castLEEmb (by norm_num)⟩
  rw [trialDraw_map_tuple]
  ext f
  rw [seqTwoIndices_apply, uniformEmbedding_map_apply]
  split_ifs
  · rfl
  · rw [show Nat.descFactorial 3 2 = 6 by decide, show (3 - 1 : ℕ) = 2 by rfl,
      ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num

/-- A plausible wrong draw: two independent uniform indices (with replacement). -/
noncomputable def withReplacementTwo (m : ℕ) [NeZero m] : PMF (Fin 2 → Fin m) :=
  (PMF.uniformOfFintype (Fin m)).bind fun i =>
    (PMF.uniformOfFintype (Fin m)).map fun j => ![i, j]

/-- Negative control: with replacement, the repeated tuple `(0, 0)` has positive mass; the trial's
tuple never repeats an index. -/
example (r : ℕ) [NeZero r] : withReplacementTwo 3 ![0, 0] ≠ 0 ∧
    (trialDraw r 2 3 (by norm_num)).map (fun p => (p.1 : Fin 2 → Fin 3)) ![0, 0] = 0 := by
  have : Nonempty (Fin 2 ↪ Fin 3) := ⟨Fin.castLEEmb (by norm_num)⟩
  refine ⟨?_, by rw [trialDraw_map_tuple, uniformEmbedding_map_apply]; simp⟩
  rw [Ne, PMF.apply_eq_zero_iff, not_not, withReplacementTwo, PMF.mem_support_bind_iff]
  refine ⟨0, by simp, ?_⟩
  rw [PMF.support_map]
  exact ⟨0, by simp, rfl⟩

/-! ### The joint law of a trial's draw: point masses (gate 1 delta external audit, group 2, F4)

The checks above test the tuple marginal (`trialDraw_map_tuple`, `seqTwoIndices_eq`) and, in
`Sanity/Prefix.lean`, supports of the word law (a shared scalar cannot give `(1, 2)` for
`e = (1, 1)`). Neither pins the **joint** law of the tuple and all `d` multipliers: a draw with the
correct tuple marginal, uniform multipliers and all pairwise independences can still give zero mass
to a tuple-and-multipliers event that `lem:batch-reuse` needs (the audit's instantiation 1). Here
every point of the joint draw has mass `(1/#injections) · (1/(r-1))^d` (`trialDraw_apply_of_ne`), the
word law `reusedWord` is checked against the sum of two such masses at a point
(`reusedWord_pushforward`), and a shared-multiplier draw and a pairwise-only draw give mass `0` to a
point of mass `1/8` (`sharedDraw_apply`, `pairwiseDraw_apply`), although the pairwise-only draw has
the correct word law on the all-ones batch (`pairwiseDraw_word`). -/

section JointDraw

/-- The mass of `uniformNonzero r` at a nonzero element is `1/(r - 1)`. -/
theorem uniformNonzero_apply_of_ne {r : ℕ} [NeZero r] {x : ZMod r} (hx : x ≠ 0) :
    uniformNonzero r x = ((r - 1 : ℕ) : ENNReal)⁻¹ := by
  have hne : (Finset.univ.erase (0 : ZMod r)).Nonempty := ⟨x, by simp [hx]⟩
  rw [uniformNonzero, dite_eq_left hne, PMF.uniformOfFinset_apply]
  simp only [Finset.mem_erase, ne_eq, hx, not_false_eq_true, Finset.mem_univ, and_self, ↓reduceIte]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- The mass of `uniformNonzero r` at `0` is `0` (for `r ≥ 2`). -/
theorem uniformNonzero_apply_zero {r : ℕ} [NeZero r] (hr : 2 ≤ r) : uniformNonzero r 0 = 0 := by
  have h1 : (1 : ZMod r) ≠ 0 := by
    have : Fact (1 < r) := ⟨hr⟩
    exact one_ne_zero
  have hne : (Finset.univ.erase (0 : ZMod r)).Nonempty := ⟨1, by simp [h1]⟩
  rw [uniformNonzero, dite_eq_left hne, PMF.uniformOfFinset_apply]
  simp

/-- **The joint mass of a trial's draw**: the injection `idx` and the multipliers `ϖ` have mass
`(1/#{injections Fin d ↪ Fin m}) · ∏_l Pr[uniformNonzero r = ϖ_l]`, the product of the uniform mass
of the tuple and of the masses of the `d` multipliers: the tuple and the multipliers are mutually
independent. -/
theorem trialDraw_apply (r : ℕ) [NeZero r] {d m : ℕ} (h : d ≤ m) (idx : Fin d ↪ Fin m)
    (ϖ : Fin d → ZMod r) :
    trialDraw r d m h (idx, ϖ) =
      (Fintype.card (Fin d ↪ Fin m) : ENNReal)⁻¹ * ∏ l, uniformNonzero r (ϖ l) := by
  simp only [trialDraw, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single idx]
  · congr 1
    rw [Finset.sum_eq_single ϖ]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **The point mass at nonzero multipliers**: `(1/m(m-1)⋯(m-d+1)) · (1/(r-1))^d`. -/
theorem trialDraw_apply_of_ne (r : ℕ) [NeZero r] {d m : ℕ} (h : d ≤ m) (idx : Fin d ↪ Fin m)
    {ϖ : Fin d → ZMod r} (hϖ : ∀ l, ϖ l ≠ 0) :
    trialDraw r d m h (idx, ϖ) =
      ((m.descFactorial d : ℕ) : ENNReal)⁻¹ * ((r - 1 : ℕ) : ENNReal)⁻¹ ^ d := by
  rw [trialDraw_apply, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp [uniformNonzero_apply_of_ne (hϖ _)]

/-- **A small instance**: at `r = 3`, `d = 2`, `m = 3`, every injection with the multipliers `(2, 1)`
has mass `1/6 · 1/4 = 1/24` (six ordered pairs of distinct indices, two nonzero multipliers per
coordinate). -/
theorem trialDraw_three_two_three (idx : Fin 2 ↪ Fin 3) :
    trialDraw 3 2 3 (by norm_num) (idx, ![2, 1]) = 24⁻¹ := by
  rw [trialDraw_apply_of_ne 3 _ idx (by intro l; fin_cases l <;> decide)]
  rw [show Nat.descFactorial 3 2 = 6 by decide, show (3 - 1 : ℕ) = 2 by rfl, ← ENNReal.inv_pow,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- At `r = 3`, `d = m = 2`, each injection with nonzero multipliers has mass `1/2 · 1/4 = 1/8`. -/
theorem trialDraw_three_two_two (idx : Fin 2 ↪ Fin 2) {ϖ : Fin 2 → ZMod 3} (hϖ : ∀ l, ϖ l ≠ 0) :
    trialDraw 3 2 2 le_rfl (idx, ϖ) = 8⁻¹ := by
  rw [trialDraw_apply_of_ne 3 _ idx hϖ]
  rw [show Nat.descFactorial 2 2 = 2 by decide, show (3 - 1 : ℕ) = 2 by rfl, ← ENNReal.inv_pow,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- An injection `Fin 2 ↪ Fin 2` that sends `0` to `0` is the identity. -/
theorem emb_two_eq_refl {idx : Fin 2 ↪ Fin 2} (h : idx 0 = 0) : idx = Function.Embedding.refl _ := by
  have h1 : idx 1 = 1 := by
    rcases fin_two_cases (idx 1) with h1 | h1
    · exact absurd (idx.injective (h1.trans h.symm)) (by decide)
    · exact h1
  ext l
  rcases fin_two_cases l with rfl | rfl
  · simp [h]
  · simp [h1]

/-- **The push-forward to `reusedWord` at a point** (`trialDraw_map_word`: the word law is the
push-forward of the joint draw under `(idx, ϖ) ↦ (ϖ_l e_{idx l})_l`): at `r = 3`, `d = m = 2`,
`e = (1, 0)`, the word `(2, 0)` has mass `1/4`, the sum of the joint masses of its two preimages
`(id, (2, 1))` and `(id, (2, 2))` (the second multiplier meets the zero entry of `e`, so it is
free; the swapped tuple would put the zero entry first). -/
theorem reusedWord_pushforward :
    reusedWord 3 2 2 ![1, 0] ![2, 0] = 4⁻¹ ∧
      reusedWord 3 2 2 ![1, 0] ![2, 0] =
        trialDraw 3 2 2 le_rfl (Function.Embedding.refl _, ![2, 1]) +
          trialDraw 3 2 2 le_rfl (Function.Embedding.refl _, ![2, 2]) := by
  have hval : reusedWord 3 2 2 ![1, 0] ![2, 0] = 4⁻¹ := by
    rw [reusedWord, dite_eq_left (le_refl 2), PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single (Function.Embedding.refl _)]
    · rw [PMF.uniformOfFintype_apply, Fintype.card_embedding_eq, Fintype.card_fin,
        show Nat.descFactorial 2 2 = 2 by decide, ← PMF.pi_map (fun _ => uniformNonzero 3)
          (fun l ξ => ξ * (![1, 0] : Fin 2 → ZMod 3) ((Function.Embedding.refl (Fin 2)) l)),
        PMF.pi_apply, Fin.prod_univ_two]
      have h0 : (uniformNonzero 3).map (fun ξ => ξ * (![1, 0] : Fin 2 → ZMod 3)
          ((Function.Embedding.refl (Fin 2)) 0)) = uniformNonzero 3 := by
        simp only [Function.Embedding.refl_apply, Matrix.cons_val_zero, mul_one]
        exact PMF.map_id _
      have h1 : (uniformNonzero 3).map (fun ξ => ξ * (![1, 0] : Fin 2 → ZMod 3)
          ((Function.Embedding.refl (Fin 2)) 1)) = PMF.pure 0 := by
        simp only [Function.Embedding.refl_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_zero]
        exact PMF.map_const _ _
      rw [h0, h1, uniformNonzero_apply_of_ne (by decide)]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PMF.pure_apply, ↓reduceIte,
        mul_one, show (3 - 1 : ℕ) = 2 by rfl]
      rw [← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    · intro idx _ hidx
      have h0 : idx 0 = 1 := by
        rcases fin_two_cases (idx 0) with h | h
        · exact absurd (emb_two_eq_refl h) hidx
        · exact h
      rw [← PMF.pi_map (fun _ => uniformNonzero 3)
          (fun l ξ => ξ * (![1, 0] : Fin 2 → ZMod 3) (idx l)), PMF.pi_apply, Fin.prod_univ_two]
      have hc : (uniformNonzero 3).map (fun ξ => ξ * (![1, 0] : Fin 2 → ZMod 3) (idx 0)) =
          PMF.pure 0 := by
        simp only [h0, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
        exact PMF.map_const _ _
      rw [hc]
      have h2 : ¬ ((2 : ZMod 3) = 0) := by decide
      simp only [Matrix.cons_val_zero, PMF.pure_apply, h2, ↓reduceIte, zero_mul, mul_zero]
    · simp
  refine ⟨hval, ?_⟩
  rw [hval, trialDraw_three_two_two _ (by intro l; fin_cases l <;> decide),
    trialDraw_three_two_two _ (by intro l; fin_cases l <;> decide), ← two_mul,
    show (8 : ENNReal) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- A plausible wrong joint draw: one multiplier shared by all coordinates. -/
noncomputable def sharedDraw (r d m : ℕ) [NeZero r] (h : d ≤ m) :
    PMF ((Fin d ↪ Fin m) × (Fin d → ZMod r)) :=
  haveI : Nonempty (Fin d ↪ Fin m) := ⟨Fin.castLEEmb h⟩
  (PMF.uniformOfFintype (Fin d ↪ Fin m)).bind fun idx =>
    (uniformNonzero r).map fun ξ => (idx, fun _ => ξ)

/-- Negative control: the shared-multiplier draw gives mass `0` to the identity tuple with the
multipliers `(2, 1)`, which has mass `1/8` in `trialDraw` (`r = 3`, `d = m = 2`). -/
theorem sharedDraw_apply :
    sharedDraw 3 2 2 le_rfl (Function.Embedding.refl _, ![2, 1]) = 0 ∧
      trialDraw 3 2 2 le_rfl (Function.Embedding.refl _, ![2, 1]) = 8⁻¹ := by
  refine ⟨?_, trialDraw_three_two_two _ (by intro l; fin_cases l <;> decide)⟩
  rw [PMF.apply_eq_zero_iff, sharedDraw, PMF.mem_support_bind_iff]
  rintro ⟨idx, -, h⟩
  rw [PMF.mem_support_map_iff] at h
  obtain ⟨ξ, -, hξ⟩ := h
  have h2 := congrArg (fun p => p.2 0) hξ
  have h3 := congrArg (fun p => p.2 1) hξ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2 h3
  rw [h2] at h3
  revert h3
  decide

/-- A plausible wrong joint draw with only pairwise independence (the audit's instantiation 1, at
`r = 3`, `d = m = 2`): a uniform injection, a uniform nonzero `ξ`, and the multipliers `(ξ, -ξ)` if
the first index is `0`, `(ξ, ξ)` otherwise. Given the tuple each multiplier is uniform, and each
pair among the tuple and the two multipliers has the product law (each pair of multipliers has mass
`1/4`; the audit enumerated the same rule at `m = 768`), but the three are not mutually
independent. -/
noncomputable def pairwiseDraw : PMF ((Fin 2 ↪ Fin 2) × (Fin 2 → ZMod 3)) :=
  haveI : Nonempty (Fin 2 ↪ Fin 2) := ⟨Function.Embedding.refl _⟩
  (PMF.uniformOfFintype (Fin 2 ↪ Fin 2)).bind fun idx =>
    (uniformNonzero 3).map fun ξ => (idx, ![ξ, if idx 0 = 0 then -ξ else ξ])

/-- Negative control: the pairwise-only draw gives mass `0` to the identity tuple with the
multipliers `(1, 1)`, which has mass `1/8` in `trialDraw`. -/
theorem pairwiseDraw_apply :
    pairwiseDraw (Function.Embedding.refl _, ![1, 1]) = 0 ∧
      trialDraw 3 2 2 le_rfl (Function.Embedding.refl _, ![1, 1]) = 8⁻¹ := by
  refine ⟨?_, trialDraw_three_two_two _ (by intro l; fin_cases l <;> decide)⟩
  rw [PMF.apply_eq_zero_iff, pairwiseDraw, PMF.mem_support_bind_iff]
  rintro ⟨idx, -, h⟩
  rw [PMF.mem_support_map_iff] at h
  obtain ⟨ξ, -, hξ⟩ := h
  simp only [Prod.mk.injEq] at hξ
  obtain ⟨rfl, hξ⟩ := hξ
  have h2 := congrFun hξ 0
  have h3 := congrFun hξ 1
  simp only [Function.Embedding.refl_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ↓reduceIte] at h2 h3
  rw [h2] at h3
  revert h3
  decide

/-- The injection `Fin 2 ↪ Fin 2` that swaps the two indices. -/
def swapEmb : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding

/-- The two injections `Fin 2 ↪ Fin 2`: the identity and the swap. -/
theorem emb_two_cases (idx : Fin 2 ↪ Fin 2) :
    idx = Function.Embedding.refl _ ∨ idx = swapEmb := by
  rcases fin_two_cases (idx 0) with h | h
  · exact Or.inl (emb_two_eq_refl h)
  · right
    have h1 : idx 1 = 0 := by
      rcases fin_two_cases (idx 1) with h1 | h1
      · exact h1
      · exact absurd (idx.injective (h1.trans h.symm)) (by decide)
    ext l
    rcases fin_two_cases l with rfl | rfl
    · simp [swapEmb, h]
    · simp [swapEmb, h1]

/-- **The pairwise-only draw has the correct word law on the all-ones batch** (the audit's
instantiation 1, item 2): at `r = 3`, `d = m = 2`, `e = (1, 1)`, its word `(ϖ_l e_{idx l})_l` has the
law `reusedWord 3 2 2 (1, 1)` (both are uniform on the four words with nonzero entries). So no check
of the word law at this batch separates it from `trialDraw`; the joint point mass does
(`pairwiseDraw_apply`). -/
theorem pairwiseDraw_word :
    pairwiseDraw.map (fun p l => p.2 l * (![1, 1] : Fin 2 → ZMod 3) (p.1 l)) =
      reusedWord 3 2 2 ![1, 1] := by
  have h1 : ∀ j : Fin 2, (![1, 1] : Fin 2 → ZMod 3) j = 1 := by decide
  have hR : reusedWord 3 2 2 ![1, 1] = PMF.pi fun _ : Fin 2 => uniformNonzero 3 := by
    rw [reusedWord, dite_eq_left le_rfl]
    simp only [h1, mul_one]
    rw [show (fun ξ : Fin 2 → ZMod 3 => fun l => ξ l) = id from rfl, PMF.map_id, PMF.bind_const]
  have hrs : Function.Embedding.refl (Fin 2) ≠ swapEmb := by
    intro h
    have := congrArg (fun e : Fin 2 ↪ Fin 2 => e 0) h
    simp [swapEmb] at this
  rw [hR, pairwiseDraw, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, h1, mul_one]
  ext f
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_add (Function.Embedding.refl _) swapEmb hrs]
  · simp only [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype, PMF.pi_apply,
      Fin.prod_univ_two]
    rw [Finset.sum_eq_single (f 0), Finset.sum_eq_single (f 0)]
    · have hf : f = ![f 0, f 1] := by
        funext l; rcases fin_two_cases l with rfl | rfl <;> rfl
      generalize f 0 = a, f 1 = b at hf
      subst hf
      have hs0 : swapEmb 0 = 1 := rfl
      have hd : Nat.descFactorial 2 2 = 2 := by decide
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      simp only [Function.Embedding.refl_apply, hs0, Fintype.card_embedding_eq, Fintype.card_fin,
        ↓reduceIte, h10, hd]
      have hu0 := uniformNonzero_apply_zero (r := 3) (by norm_num)
      have hu1 := uniformNonzero_apply_of_ne (r := 3) (x := 1) (by decide)
      have hu2 := uniformNonzero_apply_of_ne (r := 3) (x := 2) (by decide)
      have h3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases h3 a with rfl | rfl | rfl <;> rcases h3 b with rfl | rfl | rfl <;>
        simp (config := {decide := true}) [hu0, hu1, hu2]
    all_goals first
      | (intro h; exact absurd (Finset.mem_univ _) h)
      | (intro b _ hb
         exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (by simpa using (congrFun h 0).symm)))
  · intro c _ hc
    rcases emb_two_cases c with h | h
    · exact absurd h hc.1
    · exact absurd h hc.2
  all_goals (intro h; exact absurd (Finset.mem_univ _) h)

end JointDraw

/-! ### Validation -/

/-- Small instance of `IsValidCandidate` at the boundary: `m = 2` labels, the candidate agrees with
exactly one, `m/2`; it passes. -/
theorem isValidCandidate_boundary :
    IsValidCandidate (r := 3) (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 3)) ![1, 0] ![1] := by
  have h : (Finset.univ.filter fun i : Fin 2 =>
      (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 3)) i ⬝ᵥ ![1] = ![1, 0] i).card = 1 := by decide
  rw [IsValidCandidate, h]
  norm_num

/-- With `m = 3` labels and one match the candidate fails (`3/2 > 1`); with the natural division
`⌊3/2⌋ = 1` it would pass (gate 1b external audit, group 4, sanity table). -/
example : ¬ IsValidCandidate (r := 3) (!![1; 1; 1] : Matrix (Fin 3) (Fin 1) (ZMod 3)) ![1, 0, 0] ![1] ∧
    3 / 2 ≤ 1 := by
  have h : (Finset.univ.filter fun i : Fin 3 =>
      (!![1; 1; 1] : Matrix (Fin 3) (Fin 1) (ZMod 3)) i ⬝ᵥ ![1] = ![1, 0, 0] i).card = 1 := by decide
  refine ⟨?_, by decide⟩
  rw [IsValidCandidate, h]
  norm_num

/-- Negative control: the strict variant ("more than `m/2` labels") rejects that candidate. -/
example : ¬ ((2 : ℝ) / 2 < ((Finset.univ.filter fun i : Fin 2 =>
    (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 3)) i ⬝ᵥ ![1] = ![1, 0] i).card : ℝ)) := by
  have h : (Finset.univ.filter fun i : Fin 2 =>
      (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 3)) i ⬝ᵥ ![1] = ![1, 0] i).card = 1 := by decide
  rw [h]
  norm_num

/-! ### `amplifierTrial` and `amplifier` on a matrix of low rank -/

section ZeroMatrix

variable {r : ℕ} [NeZero r] [Fact (1 < r)]

/-- On the zero matrix (`n ≥ 1`), `Ã = 0` has rank `0 < n`, so every trial ends with no
candidate. -/
theorem amplifierTrial_zero {n m : ℕ} (hn : 1 ≤ n) (γ : ℝ)
    (A : PrefixTest r (2 * n + 1) (4 * n + 1)) (κ : ℕ) (o' : Fin m → ZMod r) (aStar : ℝ) :
    amplifierTrial r n m γ A κ 0 o' aStar = PMF.pure none := by
  rw [amplifierTrial]
  split_ifs with h
  · have hzero : ∀ p : (Fin (4 * n + 1) ↪ Fin m) × (Fin (4 * n + 1) → ZMod r),
        trialMatrix (0 : Matrix (Fin m) (Fin n) (ZMod r)) p.1 p.2 = 0 := by
      intro p
      ext l j
      simp [trialMatrix]
    have hrank : ∀ p : (Fin (4 * n + 1) ↪ Fin m) × (Fin (4 * n + 1) → ZMod r),
        (trialMatrix (0 : Matrix (Fin m) (Fin n) (ZMod r)) p.1 p.2).rank < n := by
      intro p
      rw [hzero p, Matrix.rank_zero]
      omega
    simp only [hrank, ↓reduceIte, PMF.bind_const]
  · rfl

/-- On the zero matrix (`n ≥ 1`), `ℬ` outputs `0` with probability one, whatever the labels, the
rates, `γ` and the test: no trial records a candidate, so the validation finds none. -/
theorem amplifier_zero {n : ℕ} (hn : 1 ≤ n) (τη τ γ : ℝ)
    (A : PrefixTest r (2 * n + 1) (4 * n + 1)) (o : Fin (ampSamples n) → ZMod r) :
    amplifier r n τη τ γ A 0 o = PMF.pure false := by
  rw [amplifier]
  simp only [amplifierTrial_zero hn]
  rw [show (PMF.pi fun _ : Fin (ampTrials γ) => (PMF.pure none : PMF (Option (Fin n → ZMod r)))) =
      PMF.pure (fun _ => none) from pi_pure (fun _ : Fin (ampTrials γ) => none)]
  simp [PMF.pure_map, PMF.bind_const]

open Classical in
/-- A plausible wrong decision rule: output `1` unless some candidate fails the validation. -/
noncomputable def acceptUnlessRefuted (r n : ℕ) [NeZero r] (τη τ γ : ℝ)
    (A : PrefixTest r (2 * n + 1) (4 * n + 1)) (Ain : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
    (o : Fin (ampSamples n) → ZMod r) : PMF Bool :=
  (replacementNoiseVec r (topUpRate τη τ) (ampSamples n)).bind fun e =>
    (referenceEstimate A (ampReps n γ)).bind fun aStar =>
      (PMF.pi fun _ : Fin (ampTrials γ) =>
          amplifierTrial r n (ampSamples n) γ A (ampReps n γ) Ain (o + e) aStar).map fun cands =>
        decide (¬ ∃ (j : Fin (ampTrials γ)) (s' : Fin n → ZMod r),
          cands j = some s' ∧ ¬ IsValidCandidate Ain (o + e) s')

/-- Negative control: on the zero matrix the variant outputs `1`, where `ℬ` outputs `0`. -/
theorem acceptUnlessRefuted_zero {n : ℕ} (hn : 1 ≤ n) (τη τ γ : ℝ)
    (A : PrefixTest r (2 * n + 1) (4 * n + 1)) (o : Fin (ampSamples n) → ZMod r) :
    acceptUnlessRefuted r n τη τ γ A 0 o = PMF.pure true := by
  rw [acceptUnlessRefuted]
  simp only [amplifierTrial_zero hn]
  rw [show (PMF.pi fun _ : Fin (ampTrials γ) => (PMF.pure none : PMF (Option (Fin n → ZMod r)))) =
      PMF.pure (fun _ => none) from pi_pure (fun _ : Fin (ampTrials γ) => none)]
  simp [PMF.pure_map, PMF.bind_const]

end ZeroMatrix

/-! ### The full-rank branch of a trial: the support test sees only the noise -/

section FullRank

variable {r : ℕ} [NeZero r]

/-- Every matrix in the support of `leftKernelBasisLaw r k Ã` annihilates `Ã` on the left,
`G Ã = 0`: its rows span the left kernel (or it is the fallback `0`). -/
theorem mul_eq_zero_of_mem_leftKernelBasisLaw {k d n : ℕ} (At : Matrix (Fin d) (Fin n) (ZMod r))
    {G : Matrix (Fin k) (Fin d) (ZMod r)} (hG : G ∈ (leftKernelBasisLaw r k At).support) :
    G * At = 0 := by
  classical
  unfold leftKernelBasisLaw at hG
  split_ifs at hG with h
  · rw [PMF.mem_support_uniformOfFinset_iff, Finset.mem_filter] at hG
    obtain ⟨-, -, hspan⟩ := hG
    ext i j
    have hi : G i ∈ leftKernel At := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    have h0 : Matrix.vecMul (G i) At = 0 := LinearMap.mem_ker.mp hi
    have := congrFun h0 j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hG
    subst hG
    exact Matrix.zero_mul At

/-- A bind depends on its continuation only on the support of the first stage. -/
theorem bind_congr_of_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, zero_mul, zero_mul]

omit [NeZero r] in
/-- **The kernel identity**: if `G Ã = 0`, then `G (Ã s + f) = G f`. -/
theorem mulVec_add_of_mul_eq_zero {k d n : ℕ} {G : Matrix (Fin k) (Fin d) (ZMod r)}
    {At : Matrix (Fin d) (Fin n) (ZMod r)} (h : G * At = 0) (s : Fin n → ZMod r)
    (f : Fin d → ZMod r) : G *ᵥ (At *ᵥ s + f) = G *ᵥ f := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec, zero_add]

/-- **On the full-rank branch, a trial's support test receives the syndrome of its noise word**
(gate 1b pre-pass, group 4, G4-3). For labels `o' = A s + e`, the trial is the same program with the
support test run on `(G, G f, â_*)`, where `f = (ϖ_l e_{i_l})_l` is the trial's noise word: `õ = Ã s + f`
(`trialLabels_eq`) and `G Ã = 0` for every `G` the trial can draw. So the secret `s` reaches the
support test only through `Ã`, as `lem:syndrome` and `lem:support-test` assume. -/
theorem amplifierTrial_planted {n m : ℕ} (γ : ℝ) (𝒜 : PrefixTest r (2 * n + 1) (4 * n + 1))
    (κ : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod r)) (s : Fin n → ZMod r) (e : Fin m → ZMod r)
    (aStar : ℝ) :
    amplifierTrial r n m γ 𝒜 κ A (A *ᵥ s + e) aStar =
      if h : 4 * n + 1 ≤ m then
        (trialDraw r (4 * n + 1) m h).bind fun p =>
          if (trialMatrix A p.1 p.2).rank < n then PMF.pure none
          else
            (leftKernelBasisLaw r (3 * n + 1) (trialMatrix A p.1 p.2)).bind fun G =>
              (supportTest 𝒜 κ γ aStar G (G *ᵥ fun l => p.2 l * e (p.1 l))).map
                (trialCandidate (trialMatrix A p.1 p.2) (trialLabels (A *ᵥ s + e) p.1 p.2))
      else PMF.pure none := by
  rw [amplifierTrial]
  split_ifs with h
  · refine congrArg (PMF.bind _) (funext fun p => ?_)
    split_ifs with hr
    · rfl
    · refine bind_congr_of_support _ _ _ fun G hG => ?_
      rw [trialLabels_eq, mulVec_add_of_mul_eq_zero (mul_eq_zero_of_mem_leftKernelBasisLaw _ hG)]
  · rfl

open Classical in
/-- A plausible wrong amplifier: no top-up (the labels `o` used as they are, in the trials and in
the validation). It is also the part of `ℬ` after the top-up (`amplifier_eq_topUp`). -/
noncomputable def ampNoTopUp (r n : ℕ) [NeZero r] (γ : ℝ)
    (𝒜 : PrefixTest r (2 * n + 1) (4 * n + 1)) (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
    (o : Fin (ampSamples n) → ZMod r) : PMF Bool :=
  (referenceEstimate 𝒜 (ampReps n γ)).bind fun aStar =>
    (PMF.pi fun _ : Fin (ampTrials γ) =>
        amplifierTrial r n (ampSamples n) γ 𝒜 (ampReps n γ) A o aStar).map fun cands =>
      decide (∃ (j : Fin (ampTrials γ)) (s' : Fin n → ZMod r),
        cands j = some s' ∧ IsValidCandidate A o s')

/-- `ℬ` is the program without the top-up, run on the topped-up labels `o + e`, with `e` of law
`𝒟_{(τ-τ_η)/(1-τ_η)}^m`: the trials and the validation see `o + e`; the reference does not read the
labels (it runs `𝒜` on fresh uniform pairs). In a trial, the support test sees only the syndrome
of the noise (`amplifierTrial_planted`: the planted secret cancels), while the solve and the
validation use the labels `o + e` (gate 1b external audit, group 4, finding 5). -/
theorem amplifier_eq_topUp {n : ℕ} (τη τ γ : ℝ) (𝒜 : PrefixTest r (2 * n + 1) (4 * n + 1))
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    amplifier r n τη τ γ 𝒜 A o =
      (replacementNoiseVec r (topUpRate τη τ) (ampSamples n)).bind fun e =>
        ampNoTopUp r n γ 𝒜 A (o + e) :=
  rfl

/-- **In `ℬ`, with planted labels `o = A s + e₀`, every trial sees the noise `e₀ + e`**, where `e`
is the top-up noise: the trials and the validation run on `A s + (e₀ + e)`. With
`amplifierTrial_planted`, each trial's support test receives `G f` with
`f = (ϖ_l (e₀ + e)_{i_l})_l`, a word of the topped-up noise (`𝒟_τ` when `e₀ ∼ 𝒟_{τ_η}`). In the
variant without the top-up (`ampNoTopUp`, by its definition) the trials run on `A s + e₀`, and the
support test receives a word of `e₀`, of rate `τ_η` instead of `τ`. -/
theorem amplifier_planted {n : ℕ} (τη τ γ : ℝ) (𝒜 : PrefixTest r (2 * n + 1) (4 * n + 1))
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (s : Fin n → ZMod r)
    (e₀ : Fin (ampSamples n) → ZMod r) :
    amplifier r n τη τ γ 𝒜 A (A *ᵥ s + e₀) =
      (replacementNoiseVec r (topUpRate τη τ) (ampSamples n)).bind fun e =>
        ampNoTopUp r n γ 𝒜 A (A *ᵥ s + (e₀ + e)) := by
  rw [amplifier_eq_topUp]
  simp only [add_assoc]

/-- The variant without the top-up agrees with `ℬ` on the zero matrix (both output `0`), so
`amplifier_zero` does not separate them. -/
theorem ampNoTopUp_zero [Fact (1 < r)] {n : ℕ} (hn : 1 ≤ n) (γ : ℝ)
    (𝒜 : PrefixTest r (2 * n + 1) (4 * n + 1)) (o : Fin (ampSamples n) → ZMod r) :
    ampNoTopUp r n γ 𝒜 0 o = PMF.pure false := by
  rw [ampNoTopUp]
  simp only [amplifierTrial_zero hn]
  rw [show (PMF.pi fun _ : Fin (ampTrials γ) => (PMF.pure none : PMF (Option (Fin n → ZMod r)))) =
      PMF.pure (fun _ => none) from pi_pure (fun _ : Fin (ampTrials γ) => none)]
  simp [PMF.pure_map, PMF.bind_const]

/-- **Negative control: the top-up changes the noise a trial sees.** At `r = 3`, `τ_η = 0`,
`τ = 1`: a label's noise in `ℬ` is `e₀ + e` with `e₀ ∼ 𝒟_0` and `e ∼ 𝒟_{topUpRate 0 1} = 𝒟_1`
(uniform), which is `0` with probability `1/3`; in the variant without the top-up it is `e₀`, which
is `0` with probability `1`. (The output laws of the two programs are not computed: `m = (2n)^8`
labels and `𝖪` experiments per coordinate are far beyond a small instance.) -/
theorem topUp_noise_separates :
    (((replacementNoise 3 0).bind fun x => (replacementNoise 3 (topUpRate 0 1)).map (x + ·)) 0).toReal
        = 1 / 3 ∧ (replacementNoise 3 0 0).toReal = 1 := by
  have hcoin : PMF.coin (rate 0) = PMF.pure false := by
    ext b
    cases b <;> simp [PMF.coin_apply, coe_rate (le_refl (0 : ℝ)) zero_le_one, PMF.pure_apply]
  have h0 : replacementNoise 3 0 = PMF.pure 0 := by
    rw [replacementNoise, hcoin, PMF.pure_bind]
    rfl
  have h1 : topUpRate 0 1 = 1 := by norm_num [topUpRate]
  refine ⟨?_, by rw [replacementNoise_apply_zero 3 le_rfl (by norm_num)]; norm_num⟩
  rw [h0, PMF.pure_bind, h1]
  have hid : ((0 : ZMod 3) + ·) = id := funext fun x => zero_add x
  rw [hid, PMF.map_id, replacementNoise_apply_zero 3 (by norm_num) le_rfl]
  norm_num

/-- Negative control for the kernel identity: for a matrix `G` outside the left kernel (a variant
drawing `G` uniformly among all matrices), the secret leaks into the support test's input. Over
`𝔽_3`: `Ã = (1)`, `s = (1)`, `f = 0`, `G = (1)`: `G(Ã s + f) = 1 ≠ 0 = G f`. -/
theorem kernel_identity_needs_kernel :
    (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ ((!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ ![1]
      + 0) ≠ (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ 0 := by
  intro h
  have := congrFun h 0
  revert this
  decide

end FullRank

/-! ### The prefix experiment on encoded inputs -/

section PrefixWords

variable {r : ℕ} [NeZero r]

/-- The real game of a word test on `prefixRealWord` draws `B`, then `f`, and runs the prefix test
on `(B, B f)`. -/
theorem distinguishingGame_prefixRealWord (D : AdvisedTest) (k : ℕ) (a : List Bool) (n : ℕ)
    (τ : ℝ) :
    distinguishingGame (prefixRealWord r n τ) (D.atSize k a) =
      (PMF.uniformOfFintype (Matrix (Fin (2 * n + 1)) (Fin (4 * n + 1)) (ZMod r))).bind fun B =>
        (replacementNoiseVec r τ (4 * n + 1)).bind fun f =>
          D.prefixTest k a r (2 * n + 1) (4 * n + 1) B (B *ᵥ f) := by
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, prefixRealWord, PMF.bind_bind]
  congr 1
  funext B
  rw [PMF.bind_map]
  rfl

/-- The game of a word test on `prefixRandomWord` is a reference run of its prefix test. -/
theorem distinguishingGame_prefixRandomWord (D : AdvisedTest) (k : ℕ) (a : List Bool) (n : ℕ) :
    distinguishingGame (prefixRandomWord r n) (D.atSize k a) =
      referenceRun (D.prefixTest k a r (2 * n + 1) (4 * n + 1)) := by
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, prefixRandomWord, PMF.bind_bind,
    referenceRun]
  congr 1
  funext B
  rw [PMF.bind_map]
  rfl

/-- **The advantage of an advised test between the encoded laws of the prefix experiment is the
gap of its prefix test**: `|Pr[𝒜(B, B f) = 1] - Pr[𝒜(B, u) = 1]| = |E_f acc(f) - acc_*|`. This is
the identity behind the reading of `lem:prefix` (negligible advantage between `prefixRealWord` and
`prefixRandomWord`) and its use of `lem:amplification` (gap at least `γ`). -/
theorem advantage_prefixWords_eq_gap (D : AdvisedTest) (k : ℕ) (a : List Bool) (n : ℕ) (τ : ℝ) :
    (Game.advantage (distinguishingGame (prefixRealWord r n τ) (D.atSize k a))
        (distinguishingGame (prefixRandomWord r n) (D.atSize k a)) : ℝ) =
      gap (D.prefixTest k a r (2 * n + 1) (4 * n + 1)) τ := by
  set T := D.prefixTest k a r (2 * n + 1) (4 * n + 1)
  rw [Game.coe_advantage, gap, distinguishingGame_prefixRealWord,
    distinguishingGame_prefixRandomWord]
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, referenceRun_true]
  congr 2
  have hfin : ∀ f : Fin (4 * n + 1) → ZMod r,
      (replacementNoiseVec r τ (4 * n + 1)) f *
        ((PMF.uniformOfFintype (Matrix (Fin (2 * n + 1)) (Fin (4 * n + 1)) (ZMod r))).bind
          fun B => T B (B *ᵥ f)) true ≠ ⊤ :=
    fun f => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp only [acc]
  rw [← Finset.sum_congr rfl fun f _ => ENNReal.toReal_mul, ← ENNReal.toReal_sum fun f _ => hfin f]
  congr 1
  simp only [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- An advised test exists: one fair coin, one step (`ComputesInTimeOn.uniform_bool`). -/
noncomputable def coinTest : AdvisedTest where
  run _ := ProbComp.uniform Bool
  time _ := 1
  realized := ComputesInTimeOn.uniform_bool _

/-- The prefix test of the coin-flipping advised test ignores its input; its gap is `0`, so the
hypothesis "gap at least `γ > 0`" of `lem:amplification` excludes it. -/
theorem gap_coinTest (k : ℕ) (a : List Bool) (n : ℕ) (τ : ℝ) :
    gap (coinTest.prefixTest k a r (2 * n + 1) (4 * n + 1)) τ = 0 := by
  have h : coinTest.prefixTest k a r (2 * n + 1) (4 * n + 1) =
      constTest (PMF.uniformOfFintype Bool) := by
    funext B y
    simp [AdvisedTest.prefixTest, AdvisedTest.atSize, coinTest, constTest]
  rw [h, gap_constTest]

end PrefixWords

/-! ### `lem:prefix`: the gap is `0` where a setup test fails (`252fd8d2`, the paper's F6) -/

section PrefixGuard

variable {r : ℕ} [NeZero r]

/-- **The advantage between the guarded laws of `lem:prefix` is the gap where the guard holds and `0`
elsewhere**: with `P` the setup tests at `λ`, the first law is `(B, B f)` if `P` and `(B, u)` if not,
the second is `(B, u)`; the advantage of every advised test is its gap if `P`, and `0` if not, "the
gap ... defined as `0` at every `λ` at which a setup test fails". -/
theorem advantage_guardedPrefixWords (D : AdvisedTest) (k : ℕ) (a : List Bool) (n : ℕ) (τ : ℝ)
    (P : Prop) [Decidable P] :
    (Game.advantage
        (distinguishingGame (if P then prefixRealWord r n τ else prefixRandomWord r n) (D.atSize k a))
        (distinguishingGame (prefixRandomWord r n) (D.atSize k a)) : ℝ) =
      if P then gap (D.prefixTest k a r (2 * n + 1) (4 * n + 1)) τ else 0 := by
  split_ifs
  · exact advantage_prefixWords_eq_gap D k a n τ
  · simp

/-- **The guard is not vacuous**: at the exhibit template `(9/2, 4, 3/5)` the setup tests fail at
`λ = 0` (`t = 1 < 64`), so there the first law of `lem:prefix` is the uniform one. -/
theorem not_setupTests_zero : ¬ SetupTests (9 / 2) 4 (3 / 5) 0 := fun h => by
  have := h.t_ge
  have ht : (params (9 / 2) 4 (3 / 5) 0).t = 1 := by
    show ⌈((logLam 0 : ℕ) : ℝ) ^ (((4 : ℚ)) : ℝ)⌉₊ = 1
    rw [show logLam 0 = 1 by decide]; simp
  omega

open Classical in
/-- At `λ = 0` and the exhibit template, for every choice of `r_0`, the first law of `lem:prefix`
is the uniform law `prefixRandomWord`. -/
theorem prefixGuard_zero (rr : ℕ → ℕ) [∀ lam, NeZero (rr lam)] :
    (if SetupTests (9 / 2) 4 (3 / 5) 0 then
        prefixRealWord (rr 0) ((params (9 / 2) 4 (3 / 5) 0).n (rr 0))
          ((params (9 / 2) 4 (3 / 5) 0).tau (rr 0))
      else prefixRandomWord (rr 0) ((params (9 / 2) 4 (3 / 5) 0).n (rr 0))) =
      prefixRandomWord (rr 0) ((params (9 / 2) 4 (3 / 5) 0).n (rr 0)) := by
  simp only [not_setupTests_zero, ↓reduceIte]

/-- **Negative control: without the guard the two laws differ** (for `r ≥ 2`, every `n` and every
rate, in particular at a `λ` where a setup test fails): the word of `(0, e_1)` has positive mass in
the uniform law and mass `0` in the real law, whose label `B f` is `0` when `B = 0`. So the unguarded
statement (the Lean before `252fd8d2`) asks something at those `λ` (with the rate clamped to `[0, 1]`
when `τ_r > 1`), and the guarded one does not. -/
theorem prefixRealWord_ne_prefixRandomWord [Fact (1 < r)] (n : ℕ) (τ : ℝ) :
    prefixRealWord r n τ ≠ prefixRandomWord r n := by
  intro h
  set u : Fin (2 * n + 1) → ZMod r := Pi.single 0 1 with hu
  set w := encPrefixInput r (2 * n + 1) (4 * n + 1) (0, u)
  have hrand : w ∈ (prefixRandomWord r n).support := by
    rw [prefixRandomWord, PMF.mem_support_bind_iff]
    refine ⟨0, by simp, ?_⟩
    rw [PMF.support_map]
    exact ⟨u, by simp, rfl⟩
  have hreal : w ∉ (prefixRealWord r n τ).support := by
    rw [prefixRealWord, PMF.mem_support_bind_iff]
    rintro ⟨B, -, hB⟩
    rw [PMF.support_map] at hB
    obtain ⟨f, -, hf⟩ := hB
    have h2 := (encPrefixInput r (2 * n + 1) (4 * n + 1)).injective hf
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, h3⟩ := h2
    have := congrFun h3 0
    simp [hu] at this
  exact hreal (h ▸ hrand)

end PrefixGuard

/-! ### `lem:prefix`: the actual proposition against a written-out specification

Gate 1 delta external audit, group 2, finding F1: the checks above spell the guard out locally
(`if P then prefixRealWord …`), so a change to the guard of `Statements.lem_prefix` alone would leave
them intact. Here the actual proposition is compared, by definitional equality (`Iff.rfl`), with a
specification written out in this file: inverting the guard, dropping it, swapping the two laws or
changing the hypothesis on `r_λ` in the statement breaks `lem_prefix_iff_spec`. The first law is
a shared definition (`prefixFirstLaw`), whose two branches are exercised. -/

section PrefixSpec

open Classical in
/-- **The first law of `lem:prefix`, written out**: at `λ`, with `r = r_λ`, `n = n_r` and `τ = τ_r`
of `params α θ δ' λ`, the encoded law of `(B, B f)` if the setup tests pass at `λ`, and of `(B, u)`
if one fails ("the gap ... defined as `0` at every `λ` at which a setup test fails"). -/
noncomputable def prefixFirstLaw (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)] (lam : ℕ) :
    PMF (List Bool) :=
  if SetupTests α θ δ' lam then
    prefixRealWord (r lam) ((params α θ δ' lam).n (r lam)) ((params α θ δ' lam).tau (r lam))
  else prefixRandomWord (r lam) ((params α θ δ' lam).n (r lam))

/-- **The second law of `lem:prefix`**: the encoded law of `(B, u)` at every `λ`. -/
noncomputable def prefixSecondLaw (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)] (lam : ℕ) :
    PMF (List Bool) :=
  prefixRandomWord (r lam) ((params α θ δ' lam).n (r lam))

/-- **The specification of `lem:prefix`**: for a template `(α, θ, δ')` for `(ε_D, δ, ε_L)`, under
`asm:lpn` with exponents `ε_L` and `δ`, for every choice `λ ↦ r_λ` with `r_λ ∈ ℛ` wherever the setup
tests pass (and arbitrary elsewhere), the first and second laws are nonuniformly
indistinguishable. -/
def lemPrefixSpec : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' → LPNAssumption εL δ →
  ∀ (r : ℕ → ℕ) [∀ lam, NeZero (r lam)],
    (∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) →
    NonuniformlyIndistinguishable (prefixFirstLaw α θ δ' r) (prefixSecondLaw α θ δ' r)

/-- **`Statements.lem_prefix` is the specification**, by definitional equality. -/
theorem lem_prefix_iff_spec : Statements.lem_prefix ↔ lemPrefixSpec := Iff.rfl

/-- The first law is the real law `(B, B f)` where the setup tests pass. -/
theorem prefixFirstLaw_of_pass (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)] {lam : ℕ}
    (h : SetupTests α θ δ' lam) :
    prefixFirstLaw α θ δ' r lam =
      prefixRealWord (r lam) ((params α θ δ' lam).n (r lam)) ((params α θ δ' lam).tau (r lam)) := by
  simp [prefixFirstLaw, h]

/-- The first law is the second law `(B, u)` where a setup test fails. -/
theorem prefixFirstLaw_of_fail (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)] {lam : ℕ}
    (h : ¬ SetupTests α θ δ' lam) : prefixFirstLaw α θ δ' r lam = prefixSecondLaw α θ δ' r lam := by
  simp [prefixFirstLaw, prefixSecondLaw, h]

/-- **Both branches matter**: where the setup tests pass (and `r_λ ≥ 2`), the first and second laws
differ (`prefixRealWord_ne_prefixRandomWord`), so a statement with the guard inverted or dropped
would compare other laws there; at `λ = 0` for the exhibit template, where the tests fail, they are
equal (`not_setupTests_zero`). With `lem_prefix_iff_spec`, a guard inverted in the statement alone
(which would make the two laws equal wherever the tests pass, so the conclusion trivial) fails this
file. -/
theorem prefixFirstLaw_branches (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)] :
    (∀ lam, SetupTests α θ δ' lam → 1 < r lam →
      prefixFirstLaw α θ δ' r lam ≠ prefixSecondLaw α θ δ' r lam) ∧
    prefixFirstLaw (9 / 2) 4 (3 / 5) r 0 = prefixSecondLaw (9 / 2) 4 (3 / 5) r 0 := by
  refine ⟨fun lam h hr => ?_, prefixFirstLaw_of_fail _ _ _ r not_setupTests_zero⟩
  have : Fact (1 < r lam) := ⟨hr⟩
  rw [prefixFirstLaw_of_pass α θ δ' r h, prefixSecondLaw]
  exact prefixRealWord_ne_prefixRandomWord _ _

/-- **The projection used by the security proof**: from the actual proposition, for a template, the
assumption and an admissible `r`, the shared first law (the real law wherever the tests pass,
`prefixFirstLaw_of_pass`) is indistinguishable from the uniform law. -/
theorem lem_prefix_proj (h : Statements.lem_prefix) {εD δ εL : ℝ} {α θ δ' : ℚ}
    (hT : IsTemplate εD δ εL α θ δ') (hL : LPNAssumption εL δ) (r : ℕ → ℕ)
    [∀ lam, NeZero (r lam)] (hr : ∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) :
    NonuniformlyIndistinguishable (prefixFirstLaw α θ δ' r) (prefixSecondLaw α θ δ' r) :=
  h εD δ εL α θ δ' hT hL r hr

end PrefixSpec

/-! ### The ordered basis of a trial: a computed basis times a uniform invertible matrix -/

/-- The paper's way of drawing `G` ("computes a basis of the left kernel of `Ã` and multiplies it
by a uniform invertible matrix") gives the law `leftKernelBasisLaw` that `amplifierTrial` draws
from, on a small instance: over `𝔽_2`, for `Ã = (1, 0)ᵀ`, the basis `(0 1)` times a uniform
invertible `1 × 1` matrix (`uniformRankMatrix 2 1 1 1`) is the uniformly random ordered basis. -/
theorem basis_mul_uniformInvertible_colA :
    (uniformRankMatrix 2 1 1 1).map (fun U => U * rowG) = leftKernelBasisLaw 2 1 colA := by
  rw [uniformRankMatrix_two_one_one_one, PMF.pure_map, Matrix.one_mul, leftKernelBasisLaw_colA]

/-- Negative control: multiplying the basis by a uniform matrix that need not be invertible gives
the zero matrix, which is not an ordered basis, mass `1/2`. -/
example : ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 2))).map
      (fun U => U * rowG)) 0 ≠ leftKernelBasisLaw 2 1 colA 0 := by
  have hpre : ∀ U : Matrix (Fin 1) (Fin 1) (ZMod 2), U * rowG = 0 ↔ U = 0 := by
    intro U
    constructor
    · intro h
      have := congrFun (congrFun h 0) 1
      ext i j
      fin_cases i; fin_cases j
      simpa [rowG, Matrix.mul_apply] using this
    · rintro rfl
      exact Matrix.zero_mul _
  rw [leftKernelBasisLaw_colA, PMF.pure_apply, ite_eq_right (fun h => by
    have := congrFun (congrFun h 0) 1
    simp [rowG] at this), PMF.map_apply]
  simp only [PMF.uniformOfFintype_apply, tsum_fintype]
  rw [Finset.sum_eq_single (0 : Matrix (Fin 1) (Fin 1) (ZMod 2))]
  · simp
  · intro U _ hU
    rw [ite_eq_right (fun h => hU ((hpre U).mp h.symm))]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The trial draws a uniformly random ordered basis, not a fixed one** (gate 1b external audit,
group 4, finding 7): over `𝔽_3` the left kernel of `(1, 0)ᵀ` has the two ordered bases `(0 1)` and
`(0 2)`, each of mass `1/2` under `leftKernelBasisLaw` (`Sanity.Prefix.leftKernelBasisLaw_colA3`);
a trial that always used one computed basis (a point mass) would give the other mass `0`. Over
`𝔽_2` (`basis_mul_uniformInvertible_colA`) the basis is unique and cannot tell them apart. -/
theorem trialBasis_uniform_F3 : leftKernelBasisLaw 3 1 colA3 rowG31 = 2⁻¹ ∧
    leftKernelBasisLaw 3 1 colA3 rowG32 = 2⁻¹ ∧ (PMF.pure rowG31 : PMF _) rowG32 = 0 := by
  refine ⟨leftKernelBasisLaw_colA3.1, leftKernelBasisLaw_colA3.2, ?_⟩
  have hne : rowG32 ≠ rowG31 := by
    intro h
    have := congrFun (congrFun h 0) 1
    revert this
    decide
  simp [PMF.pure_apply, hne]

/-! ### The hypotheses of `lem:amplification` hold together -/

/-- At `n = 40`, `r = 3`, `τ_η = 0`, `τ = 1/8` and `γ = 1/2`: `16 ≤ n`, `r ≤ log² n`,
`τ̄ = 1/12 ≥ 1/n`, and `e^{-d/32} = e^{-161/32} ≤ γ/8`. (At `n = 16` the last condition fails for
every `γ ≤ 1`: `e^{-65/32} > 1/8`.) -/
example : (16 : ℕ) ≤ 40 ∧ ((3 : ℕ) : ℝ) ≤ Real.logb 2 (40 : ℕ) ^ 2 ∧
    1 / ((40 : ℕ) : ℝ) ≤ tauBar 3 (1 / 8) ∧
    Real.exp (-((4 * 40 + 1 : ℕ) : ℝ) / 32) ≤ (1 / 2 : ℝ) / 8 := by
  refine ⟨by norm_num, ?_, by norm_num [tauBar], ?_⟩
  · have h5 : (5 : ℝ) ≤ Real.logb 2 (40 : ℕ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      norm_num
    have h25 : (25 : ℝ) ≤ Real.logb 2 (40 : ℕ) ^ 2 := by nlinarith
    norm_num at h25 ⊢
    linarith
  · have he : (16 : ℝ) ≤ Real.exp 5 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc (16 : ℝ) ≤ 2 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := by gcongr
        _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
    have hle : Real.exp (-((4 * 40 + 1 : ℕ) : ℝ) / 32) ≤ Real.exp (-5) :=
      Real.exp_le_exp.mpr (by norm_num)
    rw [Real.exp_neg] at hle
    calc Real.exp (-((4 * 40 + 1 : ℕ) : ℝ) / 32) ≤ (Real.exp 5)⁻¹ := hle
      _ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
      _ = (1 / 2 : ℝ) / 8 := by norm_num

/-- At `n = 16` the condition `e^{-d/32} ≤ γ/8` fails even for `γ = 1`: `e^{-65/32} > 1/8`. -/
example : ¬ Real.exp (-((4 * 16 + 1 : ℕ) : ℝ) / 32) ≤ (1 : ℝ) / 8 := by
  intro h
  have hlog : (65 / 32 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  have h8 : Real.exp (65 / 32) < 8 :=
    calc Real.exp (65 / 32) < Real.exp (Real.log 8) := Real.exp_lt_exp.mpr hlog
      _ = 8 := Real.exp_log (by norm_num)
  have hpos := Real.exp_pos (65 / 32 : ℝ)
  rw [show -((4 * 16 + 1 : ℕ) : ℝ) / 32 = -(65 / 32) by norm_num, Real.exp_neg] at h
  have := (inv_le_comm₀ hpos (by norm_num)).mp (h.trans_eq (by norm_num : (1 : ℝ) / 8 = 8⁻¹))
  linarith

/-! ### `Δ_amp` (`ampDelta`, given exactly at `252fd8d2`) -/

theorem exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

/-- `Δ_amp` at `r = 3`, `n = 16`, `γ = 1`, `S = 0` is about `1105 · 65 · 3^{-16} ≈ 0.00167` (the other
terms are below `0.00015`). -/
theorem ampDelta_three_sixteen :
    (16 / 10000 : ℝ) < ampDelta 3 16 1 0 ∧ ampDelta 3 16 1 0 < 19 / 10000 := by
  have e1 := exp_neg_le_inv_one_add (x := ((16 : ℕ) : ℝ) ^ 5 / 75) (by positivity)
  have e2 := exp_neg_le_inv_one_add (x := ((16 : ℕ) : ℝ) ^ 8) (by positivity)
  have p1 := Real.exp_pos (-(((16 : ℕ) : ℝ) ^ 5 / 75))
  have p2 := Real.exp_pos (-(((16 : ℕ) : ℝ) ^ 8))
  rw [ampDelta]
  norm_num at p1 p2 e1 e2 ⊢
  constructor <;> linarith

/-- A plausible wrong `Δ_amp`, with `d₀ = 2n+1` in place of `d = 4n+1`. -/
noncomputable def ampDeltaHalfWidth (r n : ℕ) (γ S : ℝ) : ℝ :=
  2 * Real.exp (-((n : ℝ) ^ 5 / 75)) +
    1105 * ((2 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 3 +
    Real.exp (-((n : ℝ) ^ 8)) + 4 * S * (2 : ℝ) ^ (-(n : ℤ))

/-- Negative control: the variant is below `0.0011` at the same point, so `ampDelta_three_sixteen`
separates them. -/
example : ampDeltaHalfWidth 3 16 1 0 < 11 / 10000 := by
  have e1 := exp_neg_le_inv_one_add (x := ((16 : ℕ) : ℝ) ^ 5 / 75) (by positivity)
  have e2 := exp_neg_le_inv_one_add (x := ((16 : ℕ) : ℝ) ^ 8) (by positivity)
  rw [ampDeltaHalfWidth]
  norm_num at e1 e2 ⊢
  linarith

/-- **The arithmetic of `Δ_amp`** at `n = 40`, `r = 3`, `γ = 1/2`, where the numerical hypotheses
hold (the example below): `Δ_amp < 0.45` for every size bound `S_ℬ ≤ 2^{30}`. This checks the
formula, not a reachable instance: the paper's `ℬ` validates a candidate with `mn ≈ 2^{56}` products
at `n = 40`, so its size is far above `2^{30}`.

Under the cost floor `S_ℬ ≥ mn = 256 n^9` (an arithmetic illustration from the paper's validation
cost; no machine of that size is claimed to exist), the last term `4 S_ℬ 2^{-n}` is at least
`1024 n^9 2^{-n}`, which decreases from `n = 16` on (by the ratio `(1 + 1/n)^9/2 < 1`) and is exactly
`1` at `n = 64`. At the floor, with `r = 3` and `γ = 1/64` (where the numerical hypotheses hold from
`n = 65`), the lower bound `0.95 - Δ_amp` is therefore negative up to `n = 64`; at `n = 65` it is
positive and already above `1/3`, but below `1/2` (`ampDelta_floor_sixtyFive`); from `n = 66` it is
above `1/2` (`ampDelta_floor_sixtySix`). Three questions are distinct: where the bound is positive
(from `n = 65` at the floor), where it beats `1/2`, which the contradiction in the proof of
`lem:prefix` needs (`LPNAssumption` bounds the advantage by `1/2`; from `n = 66` at the floor), and
whether a machine of that cost exists at all (not addressed). `lem:amplification` itself gives a
finite bound at every `n ≥ 16` that meets its hypotheses; only its use in `lem:prefix` is
asymptotic (gate 1 delta, internal group 2, F4; external group 2, F3). -/
theorem ampDelta_forty_lt {S : ℝ} (hS : S ≤ 2 ^ 30) : ampDelta 3 40 (1 / 2) S < 45 / 100 := by
  have e1 := exp_neg_le_inv_one_add (x := ((40 : ℕ) : ℝ) ^ 5 / 75) (by positivity)
  have e2 := exp_neg_le_inv_one_add (x := ((40 : ℕ) : ℝ) ^ 8) (by positivity)
  rw [ampDelta]
  norm_num at e1 e2 ⊢
  nlinarith

/-- **At the cost floor `S_ℬ = mn = 256 n^9`, `n = 65`** (`r = 3`, `γ = 1/64`): the lower bound
`0.95 - Δ_amp` is above `1/3` but below `1/2` (`4 S_ℬ 2^{-65} = (65/64)^9/2 ≈ 0.575`). -/
theorem ampDelta_floor_sixtyFive :
    1 / 3 < 95 / 100 - ampDelta 3 65 (1 / 64) (256 * 65 ^ 9) ∧
      95 / 100 - ampDelta 3 65 (1 / 64) (256 * 65 ^ 9) < 1 / 2 := by
  have e1 := exp_neg_le_inv_one_add (x := ((65 : ℕ) : ℝ) ^ 5 / 75) (by positivity)
  have e2 := exp_neg_le_inv_one_add (x := ((65 : ℕ) : ℝ) ^ 8) (by positivity)
  have p1 := Real.exp_pos (-(((65 : ℕ) : ℝ) ^ 5 / 75))
  have p2 := Real.exp_pos (-(((65 : ℕ) : ℝ) ^ 8))
  rw [ampDelta]
  norm_num at p1 p2 e1 e2 ⊢
  constructor <;> linarith

/-- **At the cost floor `S_ℬ = mn = 256 n^9`, `n = 66`** (`r = 3`, `γ = 1/64`): the lower bound
`0.95 - Δ_amp` is above `1/2` (`4 S_ℬ 2^{-66} = (33/32)^9/4 ≈ 0.330`): the first `n` at the floor at
which the bound beats the `1/2` of `LPNAssumption`, as the contradiction in the proof of `lem:prefix`
needs. -/
theorem ampDelta_floor_sixtySix :
    1 / 2 < 95 / 100 - ampDelta 3 66 (1 / 64) (256 * 66 ^ 9) := by
  have e1 := exp_neg_le_inv_one_add (x := ((66 : ℕ) : ℝ) ^ 5 / 75) (by positivity)
  have e2 := exp_neg_le_inv_one_add (x := ((66 : ℕ) : ℝ) ^ 8) (by positivity)
  rw [ampDelta]
  norm_num at e1 e2 ⊢
  linarith

/-- **The two exponential terms of `Δ_amp`, pinned exactly** (gate 1 delta external audit, group 2,
finding F2): for every `r`, `n`, `γ`, `S`, after subtracting the two rational terms
`1105 (4n+1) / (r^n γ^3)` and `4 S / 2^n`, what remains of `ampDelta r n γ S` is
`2 / e^{n^5/75} + 1 / e^{n^8}`. The numerical windows (`ampDelta_three_sixteen`,
`ampDelta_three_seventeen`, `ampDelta_forty_lt`) do not pin these terms: removing both leaves values
inside every window (`ampDeltaNoExp_windows`). -/
theorem ampDelta_sub_rational (r n : ℕ) (γ S : ℝ) :
    ampDelta r n γ S - 1105 * (4 * n + 1) / ((r : ℝ) ^ n * γ ^ 3) - 4 * S / 2 ^ n =
      2 / Real.exp ((n : ℝ) ^ 5 / 75) + 1 / Real.exp ((n : ℝ) ^ 8) := by
  rw [ampDelta, Real.exp_neg, Real.exp_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  push_cast
  ring

/-- A plausible wrong `Δ_amp` without the two exponential terms. -/
noncomputable def ampDeltaNoExp (r n : ℕ) (γ S : ℝ) : ℝ :=
  1105 * ((4 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 3 + 4 * S * (2 : ℝ) ^ (-(n : ℤ))

/-- Negative control: the variant without the exponentials leaves the residual `0`, while the
residual of `Δ_amp` is positive at every `n` (`ampDelta_sub_rational`). -/
theorem ampDeltaNoExp_residual (r n : ℕ) (γ S : ℝ) :
    ampDeltaNoExp r n γ S - 1105 * (4 * n + 1) / ((r : ℝ) ^ n * γ ^ 3) - 4 * S / 2 ^ n = 0 ∧
      0 < ampDelta r n γ S - 1105 * (4 * n + 1) / ((r : ℝ) ^ n * γ ^ 3) - 4 * S / 2 ^ n := by
  refine ⟨?_, ?_⟩
  · rw [ampDeltaNoExp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    push_cast
    ring
  · rw [ampDelta_sub_rational]
    positivity

/-- The variant without the exponentials passes the numerical windows at `n = 16` and `n = 17` (and,
being smaller than `Δ_amp` everywhere, the bound at `n = 40`), so only `ampDelta_sub_rational`
separates it. -/
theorem ampDeltaNoExp_windows :
    (16 / 10000 : ℝ) < ampDeltaNoExp 3 16 1 0 ∧ ampDeltaNoExp 3 16 1 0 < 19 / 10000 ∧
      (40047 / 10000 : ℝ) < ampDeltaNoExp 3 17 (1 / 2) (2 ^ 17) ∧
      ampDeltaNoExp 3 17 (1 / 2) (2 ^ 17) < 40049 / 10000 ∧
      ∀ (r n : ℕ) (γ S : ℝ), ampDeltaNoExp r n γ S < ampDelta r n γ S := by
  refine ⟨by norm_num [ampDeltaNoExp], by norm_num [ampDeltaNoExp], by norm_num [ampDeltaNoExp],
    by norm_num [ampDeltaNoExp], fun r n γ S => ?_⟩
  have h := ampDeltaNoExp_residual r n γ S
  linarith [h.1, h.2]

/-- **`Δ_amp` pinned at `γ < 1` and `S > 0`** (gate 1 delta, internal group 2, F3), at `n = 17`, the
least `n` at which the numerical hypotheses can hold (at `n = 16`, `e^{-65/32} > 1/8 ≥ γ/8`):
`Δ_amp(3, 17, 1/2, 2^17) = 4 + 1105 · 69 · 8 / 3^17 + 2e^{-17^5/75} + e^{-17^8} ∈ (4.0047, 4.0049)`.
It fixes the exponent of `γ` and the coefficient of `S`. -/
theorem ampDelta_three_seventeen :
    (40047 / 10000 : ℝ) < ampDelta 3 17 (1 / 2) (2 ^ 17) ∧
      ampDelta 3 17 (1 / 2) (2 ^ 17) < 40049 / 10000 := by
  have e1 := exp_neg_le_inv_one_add (x := ((17 : ℕ) : ℝ) ^ 5 / 75) (by positivity)
  have e2 := exp_neg_le_inv_one_add (x := ((17 : ℕ) : ℝ) ^ 8) (by positivity)
  have p1 := Real.exp_pos (-(((17 : ℕ) : ℝ) ^ 5 / 75))
  have p2 := Real.exp_pos (-(((17 : ℕ) : ℝ) ^ 8))
  rw [ampDelta]
  norm_num at p1 p2 e1 e2 ⊢
  constructor <;> linarith

/-- A plausible wrong `Δ_amp`, with `γ^{-2}` in place of `γ^{-3}`. -/
noncomputable def ampDeltaGammaSq (r n : ℕ) (γ S : ℝ) : ℝ :=
  2 * Real.exp (-((n : ℝ) ^ 5 / 75)) +
    1105 * ((4 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 2 +
    Real.exp (-((n : ℝ) ^ 8)) + 4 * S * (2 : ℝ) ^ (-(n : ℤ))

/-- A plausible wrong `Δ_amp`, with `2 S` in place of `4 S`. -/
noncomputable def ampDeltaTwoS (r n : ℕ) (γ S : ℝ) : ℝ :=
  2 * Real.exp (-((n : ℝ) ^ 5 / 75)) +
    1105 * ((4 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 3 +
    Real.exp (-((n : ℝ) ^ 8)) + 2 * S * (2 : ℝ) ^ (-(n : ℤ))

/-- Negative controls: both variants fall below `4.0047` at the same point, so
`ampDelta_three_seventeen` separates them (about `4.0024` and `2.0047`). -/
example : ampDeltaGammaSq 3 17 (1 / 2) (2 ^ 17) < 40047 / 10000 ∧
    ampDeltaTwoS 3 17 (1 / 2) (2 ^ 17) < 40047 / 10000 := by
  have e1 := exp_neg_le_inv_one_add (x := ((17 : ℕ) : ℝ) ^ 5 / 75) (by positivity)
  have e2 := exp_neg_le_inv_one_add (x := ((17 : ℕ) : ℝ) ^ 8) (by positivity)
  rw [ampDeltaGammaSq, ampDeltaTwoS]
  norm_num at e1 e2 ⊢
  constructor <;> linarith

/-! ### `lem:amplifier-size` and `lem:amplification` fit together -/

/-- `log₂ x ≤ √x` for `x ≥ 16` (equality at `16`). -/
theorem logb_two_le_sqrt {x : ℝ} (hx : 16 ≤ x) : Real.logb 2 x ≤ Real.sqrt x := by
  set s := Real.sqrt x with hs
  have hs4 : 4 ≤ s := by
    rw [hs, show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hxs : x = s ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog : Real.log (s / 4) ≤ s / 4 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogs : Real.log s = 2 * Real.log 2 + Real.log (s / 4) := by
    rw [Real.log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [Real.logb, hxs, Real.log_pow, div_le_iff₀ (by linarith)]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hs4) (le_of_lt (sub_pos.mpr hl2))]

/-- `log₂² x ≤ x` for `x ≥ 16`. -/
theorem logb_two_sq_le {x : ℝ} (hx : 16 ≤ x) : Real.logb 2 x ^ 2 ≤ x := by
  have h0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two (by linarith)
  calc Real.logb 2 x ^ 2 ≤ Real.sqrt x ^ 2 := pow_le_pow_left₀ h0 (logb_two_le_sqrt hx) 2
    _ = x := Real.sq_sqrt (by linarith)

/-- **The hypotheses of `lem:amplification` imply those of `lem:amplifier-size`** (the paper's proof
of `lem:amplification`, "Size": "as `r ≤ log² n ≤ n` for `n ≥ 16`, the bound on `|ℬ|` is
`lem:amplifier-size`"): `r ≤ log² n` gives `r ≤ n`, and `τ ≤ 1/8` gives `τ < 1`. -/
theorem amplification_hyps_imp_size_hyps {r n : ℕ} (hn : 16 ≤ n)
    (hr : (r : ℝ) ≤ Real.logb 2 n ^ 2) {τ : ℝ} (hτ : τ ≤ 1 / 8) : r ≤ n ∧ τ < 1 := by
  refine ⟨?_, by linarith⟩
  have := hr.trans (logb_two_sq_le (by exact_mod_cast hn))
  exact_mod_cast this

/-! ### `lem:amplification` and `lem:amplifier-size`: the actual propositions against written-out
specifications

Gate 1 delta external audit, group 2, finding F2: the earlier composition check took
`h : Statements.lem_amplifier_size` and reproduced the size and closeness clauses of
`lem_amplification` written out by hand, so a change to `lem_amplification` alone would have left
it intact. Here both actual propositions are compared, by definitional equality (`Iff.rfl`), with
specifications written out in this file from named clauses (`AmpSizeBound`, `AmpRealized`,
`AmpCloseToAmplifier`, `AmpAdvantage`) and the two quantifier-and-hypothesis prefixes
(`AmplificationForm`, `AmplifierSizeForm`). A change in either statement to a hypothesis, to the
sign of the advantage (real game minus random game), to the closeness allowance `2 S_ℬ 2^{-n}`, to
`Δ_amp`, or to the shared advice function and budget `S_ℬ` breaks
`lem_amplification_iff_spec` or `lem_amplifier_size_iff_spec`. The composition check
(`lem_amplifier_size_size_clauses`) then concludes `AmplificationForm` of the first three clauses:
the prefix and the clauses of `lem_amplification` itself, without the advantage. -/

/-- The size clause: `S_ℬ ≤ π₀(n) γ^{-4} (S + 1)`. -/
def AmpSizeBound (π₀ : Polynomial ℕ) (n : ℕ) (γ S Sℬ : ℝ) : Prop :=
  Sℬ ≤ ((π₀.eval n : ℕ) : ℝ) * γ⁻¹ ^ 4 * (S + 1)

/-- `ℬ`, read at size `n` with advice `a'`, has size at most `S_ℬ` (advice and steps) on the encoded
LPN instances with `m = (2n)^8` samples. -/
def AmpRealized (ℬ : AdvisedTest) (r : ℕ) (n : ℕ) (a' : List Bool) (Sℬ : ℝ) : Prop :=
  ℬ.SizeAtMostOn n a' (Set.range (encLPNInput r (ampSamples n) n)) Sℬ

/-- The closeness clause: on every input `(A, o)`, the output law of `ℬ` (size `n`, advice `a'`) is
within `2 S_ℬ 2^{-n}` of the exact-draw amplifier run with the prefix test of `𝒜` (size `k`, advice
`a`). -/
def AmpCloseToAmplifier (𝒜 ℬ : AdvisedTest) (r : ℕ) [Fact r.Prime] (n : ℕ) (τη τ γ : ℝ) (k : ℕ)
    (a a' : List Bool) (Sℬ : ℝ) : Prop :=
  ∀ (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r),
    CloseTo (ProbComp.eval (ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, o))))
      (amplifier r n τη τ γ (𝒜.prefixTest k a r (2 * n + 1) (4 * n + 1)) A o)
      (ENNReal.ofReal (2 * Sℬ * (2 : ℝ) ^ (-(n : ℤ))))

/-- The advantage clause: the success probability of `ℬ` (size `n`, advice `a'`) in the real LPN game
(secret uniform, noise `𝒟_{τ_η}^m`) **minus** that in the random game is at least
`0.95 - Δ_amp(r, n, γ, S_ℬ)`. -/
def AmpAdvantage (ℬ : AdvisedTest) (r : ℕ) [Fact r.Prime] (n : ℕ) (τη γ : ℝ) (a' : List Bool)
    (Sℬ : ℝ) : Prop :=
  (95 / 100 : ℝ) - ampDelta r n γ Sℬ ≤
    ((LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod r)) (replacementNoiseVec r τη (ampSamples n))
        (fun A b => ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, b)))).succProbability : ℝ) -
      ((LWE.randomGame
        (fun A b => ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, b)))).succProbability : ℝ)

/-- The type of a conclusion of the two amplifier statements, as a function of `𝒜`, `π₀`, `ℬ`, the
parameters `r, n, τ_η, τ, γ, k, a, S` and the witnesses `a'`, `S_ℬ`. -/
abbrev AmpConclusion : Type :=
  AdvisedTest → Polynomial ℕ → AdvisedTest → ∀ (r : ℕ) [Fact r.Prime],
    ℕ → ℝ → ℝ → ℝ → ℕ → List Bool → ℝ → List Bool → ℝ → Prop

/-- The witnesses `π₀`, `ℬ` and the advice function of `lem:amplification` are chosen for `𝒜`
before the numeric parameters. The advice receives `r`, `n`, `k`, the four hardwired integers,
and `𝒜`'s advice. At each supported instance a budget `S_ℬ` satisfies `C` for that advice. -/
def AmplificationForm (C : AmpConclusion) : Prop :=
  ∀ 𝒜 : AdvisedTest, ∃ (π₀ : Polynomial ℕ) (ℬ : AdvisedTest)
    (advice : (r n k reps trials threshold cutoff : ℕ) → List Bool → List Bool),
  ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 →
  ∀ n : ℕ, 16 ≤ n → (r : ℝ) ≤ Real.logb 2 n ^ 2 →
  ∀ τη τ : ℝ, 0 ≤ τη → τη ≤ τ → τ ≤ 1 / 8 → 1 / (n : ℝ) ≤ tauBar r τ →
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8 →
  ∀ (k : ℕ) (a : List Bool) (S : ℝ),
    γ ≤ gap (𝒜.prefixTest k a r (2 * n + 1) (4 * n + 1)) τ →
    (k : ℝ) ≤ S → 𝒜.SizeAtMostOn k a (Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1))) S →
    let a' := advice r n k (ampReps n γ) (ampTrials γ) (ampThreshold n γ) (ampTopUpCutoff n τη τ) a
    ∃ Sℬ : ℝ, C 𝒜 π₀ ℬ r n τη τ γ k a S a' Sℬ

/-- **The quantifiers and hypotheses of `lem:amplifier-size`**, applied to a conclusion `C`: as
`AmplificationForm`, with `r ≤ n` in place of `r ≤ log² n`, `τ < 1` in place of `τ ≤ 1/8` and
`τ̄ ≥ 1/n`, and no gap hypothesis. -/
def AmplifierSizeForm (C : AmpConclusion) : Prop :=
  ∀ 𝒜 : AdvisedTest, ∃ (π₀ : Polynomial ℕ) (ℬ : AdvisedTest)
    (advice : (r n k reps trials threshold cutoff : ℕ) → List Bool → List Bool),
  ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 →
  ∀ n : ℕ, 16 ≤ n → r ≤ n →
  ∀ τη τ : ℝ, 0 ≤ τη → τη ≤ τ → τ < 1 →
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8 →
  ∀ (k : ℕ) (a : List Bool) (S : ℝ),
    (k : ℝ) ≤ S → 𝒜.SizeAtMostOn k a (Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1))) S →
    let a' := advice r n k (ampReps n γ) (ampTrials γ) (ampThreshold n γ) (ampTopUpCutoff n τη τ) a
    ∃ Sℬ : ℝ, C 𝒜 π₀ ℬ r n τη τ γ k a S a' Sℬ

/-- **The specification of `lem:amplification`**: the size bound, the size of `ℬ` on the LPN
instances, closeness to the exact-draw amplifier and the signed advantage, all for the same advice
`a'` and budget `S_ℬ`. -/
def lemAmplificationSpec : Prop :=
  AmplificationForm fun 𝒜 π₀ ℬ r _ n τη τ γ k a S a' Sℬ =>
    AmpSizeBound π₀ n γ S Sℬ ∧ AmpRealized ℬ r n a' Sℬ ∧
      AmpCloseToAmplifier 𝒜 ℬ r n τη τ γ k a a' Sℬ ∧ AmpAdvantage ℬ r n τη γ a' Sℬ

/-- **The specification of `lem:amplifier-size`**: the size bound, the size of `ℬ` on the LPN
instances and closeness to the exact-draw amplifier, for the same advice `a'` and budget `S_ℬ`. -/
def lemAmplifierSizeSpec : Prop :=
  AmplifierSizeForm fun 𝒜 π₀ ℬ r _ n τη τ γ k a S a' Sℬ =>
    AmpSizeBound π₀ n γ S Sℬ ∧ AmpRealized ℬ r n a' Sℬ ∧
      AmpCloseToAmplifier 𝒜 ℬ r n τη τ γ k a a' Sℬ

/-- **`Statements.lem_amplification` is the specification**, by definitional equality. -/
theorem lem_amplification_iff_spec : Statements.lem_amplification ↔ lemAmplificationSpec :=
  Iff.rfl

/-- **`Statements.lem_amplifier_size` is the specification**, by definitional equality. -/
theorem lem_amplifier_size_iff_spec : Statements.lem_amplifier_size ↔ lemAmplifierSizeSpec :=
  Iff.rfl

/-- `lem_amplifier_size` supplies the size and closeness clauses of `lem_amplification` with
the same `π₀`, machine and advice function. The advantage proof uses those witnesses. -/
theorem lem_amplifier_size_size_clauses (h : Statements.lem_amplifier_size) :
    AmplificationForm fun 𝒜 π₀ ℬ r _ n τη τ γ k a S a' Sℬ =>
      AmpSizeBound π₀ n γ S Sℬ ∧ AmpRealized ℬ r n a' Sℬ ∧
        AmpCloseToAmplifier 𝒜 ℬ r n τη τ γ k a a' Sℬ := by
  intro 𝒜
  obtain ⟨π₀, ℬ, advice, hB⟩ := lem_amplifier_size_iff_spec.mp h 𝒜
  refine ⟨π₀, ℬ, advice, fun r _ hr2 n hn hrn τη τ h0 h1 h2 _ γ hγ0 hγ1 he k a S _ hk hS => ?_⟩
  obtain ⟨hrn', hτ1⟩ := amplification_hyps_imp_size_hyps hn hrn h2
  exact hB r hr2 n hn hrn' τη τ h0 h1 hτ1 γ hγ0 hγ1 he k a S hk hS

/-- Two rates within one cutoff interval give the same integer advice inputs. -/
theorem advice_at_equal_cutoffs
    (advice : (r n k reps trials threshold cutoff : ℕ) → List Bool → List Bool) (a : List Bool) :
    advice 3 16 2 (ampReps 16 1) (ampTrials 1) (ampThreshold 16 1)
      (ampTopUpCutoff 16 0 (1 / 16)) a =
    advice 3 16 2 (ampReps 16 1) (ampTrials 1) (ampThreshold 16 1)
      (ampTopUpCutoff 16 0 (8193 / 131072)) a := by
  have h₁ : ampTopUpCutoff 16 0 (1 / 16) = 4096 := by norm_num [ampTopUpCutoff, topUpRate]
  have h₂ : ampTopUpCutoff 16 0 (8193 / 131072) = 4096 := by
    rw [ampTopUpCutoff, topUpRate, Nat.floor_eq_iff' (by decide : (4096 : ℕ) ≠ 0)]
    norm_num
  rw [h₁, h₂]

/-- The numerical hypotheses of `lem:amplifier-size` hold together: at `n = 40`, `r = 3 ≤ n`,
`τ_η = τ = 0 < 1`, `γ = 1/2` and `e^{-161/32} ≤ γ/8` (from the example for `lem:amplification` and
`amplification_hyps_imp_size_hyps`); at `n = 40` they are those of `lem:amplification` (with
`τ = 1/8`) with `r ≤ n` for `r ≤ log² n`. -/
example : (16 : ℕ) ≤ 40 ∧ (3 : ℕ) ≤ 40 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
    Real.exp (-((4 * 40 + 1 : ℕ) : ℝ) / 32) ≤ (1 / 2 : ℝ) / 8 := by
  refine ⟨by norm_num, by norm_num, le_rfl, one_pos, ?_⟩
  have he : (16 : ℝ) ≤ Real.exp 5 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (16 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr
      _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
  have hle : Real.exp (-((4 * 40 + 1 : ℕ) : ℝ) / 32) ≤ Real.exp (-5) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_neg] at hle
  calc Real.exp (-((4 * 40 + 1 : ℕ) : ℝ) / 32) ≤ (Real.exp 5)⁻¹ := hle
    _ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
    _ = (1 / 2 : ℝ) / 8 := by norm_num

end LevelledHE.Sanity.Amplifier

end
