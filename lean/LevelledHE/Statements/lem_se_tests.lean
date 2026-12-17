module

public import LevelledHE.Defs.SE.Params

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE

/-- `lem:se-tests`, short-exponent write-up s3_params.tex at a7d4e8d8.
The sufficient cutoff is `2^(2^512 - 1) - 1`, equivalently `v ≥ 2^512`. -/
def lem_se_tests : Prop :=
  (∀ lam : ℕ, setupCutoff ≤ lam ↔ 2 ^ 512 ≤ LevelledHE.logLam lam) ∧
  (∀ lam : ℕ, setupCutoff ≤ lam → SE.SetupTests lam) ∧
  {lam : ℕ | ¬ SE.SetupTests lam}.Finite

end LevelledHE.Statements

end
