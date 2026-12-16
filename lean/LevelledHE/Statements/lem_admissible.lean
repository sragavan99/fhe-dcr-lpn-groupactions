module

public import LevelledHE.Defs.Params

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:admissible`, paper-v2 p1_levelled.tex at f8b6d4a6. For every `λ`, the dictionary size
`J` is at most two to the power of the sum in test (7). If the tests pass, the transition
parameters are admissible, every CRT prime is less than `K_*`, and `J ≤ 2^v < 2(λ+2)`.
The parameters are defined on every rational triple, and the stated bounds use that whole domain. -/
def lem_admissible : Prop :=
  ∀ (α θ δ' : ℚ) (lam : ℕ),
    let p := params α θ δ' lam
    let π := p.toTransitionParams
    let J := numMonomials π
    J ≤ 2 ^ p.dictionaryLogBound ∧
    (SetupTests α θ δ' lam →
      π.Admissible ∧ (∀ P ∈ π.P, P < p.Kstar) ∧ J ≤ 2 ^ logLam lam ∧
      2 ^ logLam lam < 2 * (lam + 2))

end LevelledHE.Statements

end
