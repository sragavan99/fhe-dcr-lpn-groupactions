module

public import LevelledHE.Defs.Prefix
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power

/-!
# `lem:compression-variance`

`lem:compression-variance`, paper-v2 app_amplification.tex at f8b6d4a6.
The text gives the lemma for every prime and every number of columns.
Expectations over `G` and `X` are uniform averages over all matrices
of their respective shapes. Variances are population variances
`E[(F - E[F])²]`. The average over `M` uses its full-row-rank law,
independently of `G`.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability LevelledHE
open scoped BigOperators

/-- `lem:compression-variance`, paper-v2 app_amplification.tex at f8b6d4a6.
Let `k ≤ k'` be positive integers and `F : 𝔽_r^{k×d} → [0,1]`. Let `G` be uniform in
`𝔽_r^{k'×d}`, `X` uniform in `𝔽_r^{k×d}`, and `M` uniform among the `k × k'`
matrices of rank `k`, independent of `G`; let `F̄(G) = E_M F(M G)`. Then
`E_G F̄(G) = E_X F(X)` and `Var_G F̄(G) ≤ r^{-(k'-k)} Var_X F(X)`.

For every prime `r` and every number of columns `d`, as the paper says. -/
def lem_compression_variance : Prop :=
  ∀ (r : ℕ) [Fact r.Prime] (d k k' : ℕ), 0 < k → k ≤ k' →
    ∀ F : Matrix (Fin k) (Fin d) (ZMod r) → ℝ, (∀ X, 0 ≤ F X ∧ F X ≤ 1) →
      let Fbar : Matrix (Fin k') (Fin d) (ZMod r) → ℝ := fun G =>
        ∑ M : Matrix (Fin k) (Fin k') (ZMod r), (uniformRankMatrix r k k' k M).toReal * F (M * G)
      (𝔼 G, Fbar G) = (𝔼 X, F X) ∧
        (𝔼 G, (Fbar G - 𝔼 G', Fbar G') ^ 2) ≤
          (r : ℝ) ^ (-((k' : ℤ) - k)) * 𝔼 X, (F X - 𝔼 X', F X') ^ 2

end LevelledHE.Statements

end
