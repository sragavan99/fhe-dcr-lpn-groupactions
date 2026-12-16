module

public import LevelledHE.Defs.Params

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:prime-counts`, paper-v2 app_primes.tex at f8b6d4a6.
(a) For every `t ≥ 64`, `[2^{t-1}, 2^t)` contains more than `2^{t-1}/(2t)` primes.
(b) The CRT prime product exceeds `2^{4t(4t+⌈log(K_*+1)⌉)}`, and `K < K_*` and every CRT prime
is less than `K_*`.
(c) The small prime product exceeds `T = 4t(2y - 2)`, and every small prime is less than
`65 log₂ T` at every `t ≥ 64` (L31).
The final conjunction gives the list product inequalities of test (3). The prime searches depend
only on `t`, which ranges over every positive integer as the parameter inputs vary. -/
def lem_prime_counts : Prop :=
  (∀ t : ℕ, 64 ≤ t →
    (2 ^ (t - 1) : ℝ) / (2 * t) <
      (((Finset.Ico (2 ^ (t - 1)) (2 ^ t)).filter Nat.Prime).card : ℝ)) ∧
  ∀ (α θ δ' : ℚ) (lam : ℕ),
    let p := params α θ δ' lam
    let π := p.toTransitionParams
    let Qmin := TransitionParams.crtProductBound p.t p.Kstar
    64 ≤ p.t →
      (Qmin < π.Q ∧ π.K < p.Kstar ∧ (∀ P ∈ π.P, P < p.Kstar)) ∧
      ((p.T < ∏ r ∈ π.R, r) ∧ (∀ r ∈ π.R, (r : ℝ) < 65 * Real.logb 2 p.T)) ∧
      (Qmin < p.Plist.prod ∧ p.T < p.Rlist.prod)

end LevelledHE.Statements

end
