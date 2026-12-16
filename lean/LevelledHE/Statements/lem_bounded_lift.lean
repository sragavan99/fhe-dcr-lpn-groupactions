module

public import LevelledHE.Defs.Transition

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:bounded-lift` (paper-v2 p1_read.tex at f8b6d4a6).
Fix a valid transition key from `N`, a unit `c ∈ ℤ_{N²}^*` with plaintext `μ`, and the coins of `Φ_c`.
(a) The polynomial `Φ_c` has integer coefficients by its type and degree at most `2W_r` in each
field `r`. (b) If every read `Y_{P,r}` satisfies its interval event, then
`Φ_c(𝐳(𝐟)) = Nμ + k + lN²` for integers `k, l` with `0 ≤ k < K` and `|l| ≤ K + 2`. -/
def lem_bounded_lift : Prop :=
  ∀ π : TransitionParams, π.Admissible → ∀ key : TransitionKey π, key.Valid →
  ∀ c : ZMod (key.pub.N ^ 2), IsUnit c → ∀ coins : DecCoins π,
    -- (a)
    (∀ r ∈ π.R, fieldDegree (decPoly key.pub c coins) r ≤ 2 * π.W r) ∧
    -- (b)
    ((∀ (P : π.P) (r : π.R), IntervalEvent key r (decRead key.pub c P r coins)) →
      ∃ k l : ℤ, 0 ≤ k ∧ k < π.K ∧ |l| ≤ π.K + 2 ∧
        boolEval (truePoint key.mask) (decPoly key.pub c coins) =
          key.pub.N * plaintext key.pub.N c + k + l * key.pub.N ^ 2)

end LevelledHE.Statements

end
