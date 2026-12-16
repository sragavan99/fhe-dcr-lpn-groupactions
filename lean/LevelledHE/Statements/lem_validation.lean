module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import CslibFrontier.Languages.Probabilistic.Notation
public import Cslib.Probability.PMF

/-!
# `lem:validation`

`lem:validation`, paper-v2 app_amplification.tex at f8b6d4a6. The
uniform product law draws `A` and the labels independently. The agreement
count is compared with `m / 2` over the reals, including when `m` is odd.

The paper's statement includes `m = 0`, when the event is certain and
the bound is `r^n ≥ 1`. Its proof invokes Hoeffding with `m` indicators
and states that `m/2 - m/3 > 0`. The Lean proof treats the empty case
directly before using Hoeffding for positive `m`.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability
open scoped Matrix

/-- `lem:validation`, paper-v2 app_amplification.tex at f8b6d4a6.
Let `r ≥ 3`, let `𝐀` be uniform in `𝔽_r^{m×n}` with rows `𝐚_1^⊤, …, 𝐚_m^⊤`, and let `𝐛` be
uniform in `𝔽_r^m`, independent of `𝐀`. The probability that
some `𝐬' ∈ 𝔽_r^n` satisfies `⟨𝐚_i, 𝐬'⟩ = b_i` for at least `m/2` indices `i` is at most
`r^n e^{-m/18}`. -/
def lem_validation : Prop :=
  ∀ (r : ℕ) [Fact r.Prime], 3 ≤ r → ∀ m n : ℕ,
    Pr[PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod r) × (Fin m → ZMod r)),
        {Ab | ∃ s' : Fin n → ZMod r,
          (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i => Ab.1 i ⬝ᵥ s' = Ab.2 i).card : ℝ)}] ≤
      (r : ℝ) ^ n * Real.exp (-(m : ℝ) / 18)

end LevelledHE.Statements

end
