module

public import LevelledHE.Defs.SE.Params

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE LevelledHE.SE

/-- `lem:se-admissible`, short-exponent write-up s3_params.tex at a7d4e8d8.
The checksum bound is given pointwise on the CRT primes. The transition admissibility record
also exposes their primality, the odd primality of the small primes, and the read width. -/
def lem_se_admissible : Prop :=
  ∀ lam : ℕ, 1 ≤ lam →
    let p := LevelledHE.SE.params lam
    let π := p.toTransitionParams
    π.K < p.y ∧ p.ell + 1 ≤ 4 * p.t ∧
    (SE.SetupTests lam →
      π.Admissible ∧
      (∀ P ∈ π.P, π.K < p.y ∧ p.y ≤ P ∧ P < p.Kstar ∧ p.Kstar < 2 ^ (p.t - 1)) ∧
      2 ^ p.B < π.Q ∧
      (∀ N : ℕ, IsModulus p.t N → IsKeyModulus π N) ∧
      (∀ N : ℕ, IsKeyModulus π N →
        IsUnit (π.Q : ZMod (N ^ 2)) ∧ ∀ P ∈ π.P, IsUnit (P : ZMod (N ^ 2))) ∧
      1 ≤ p.d ∧ p.J ≤ 2 ^ p.v ∧ 2 ^ p.v < 2 * (lam + 2) ∧
      (∀ i : SE.Var π, {i} ∈ SE.dictionary π) ∧
      2 ^ 126 ≤ p.Nstar ∧ SE.errorBound π p.Gamma ≤ 1 / 64 ∧
      (∀ P ∈ π.P, (p.ell + 1) * (P - 2) ≤ p.T) ∧ p.T < (∏ r ∈ π.R, r) ∧
      2 * (p.H : ℝ) * π.K * π.R.card * (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) <
        (1 / (2 : ℝ) ^ (16 : ℕ) + 1 / (2 : ℝ) ^ (12 : ℕ)) ∧
      (1 / (2 : ℝ) ^ (16 : ℕ) + 1 / (2 : ℝ) ^ (12 : ℕ)) < 1 / 2048)

end LevelledHE.Statements

end
