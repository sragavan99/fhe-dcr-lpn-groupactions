module

public import LevelledHE.Statements.lem_mask_hybrid

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib.Crypto Cslib.Probability

open Classical in
/-- `lem:weight-cap`, paper-v2 p1_security.tex at f625dadd.
For each choice of a prime `r ∈ ℛ` at passing parameters, bound the probability that the
replacement-noise mask exceeds the cap `w_r` before clipping. The right side uses
`tauBar r τ = (1 - 1/r) τ`, and the same bound extended by zero at failed tests is negligible. -/
def lem_weight_cap : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' →
    ∀ (r : ℕ → ℕ) [∀ lam, NeZero (r lam)],
      (∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) →
      (∀ lam, SetupTests α θ δ' lam →
        let P := params α θ δ' lam
        Pr[replacementNoiseVec (r lam) (P.tau (r lam)) (P.d (r lam)),
            {f | P.w (r lam) < hammingNorm f}] ≤
          (Real.exp 1 / 4) ^ ((P.d (r lam) : ℝ) * tauBar (r lam) (P.tau (r lam)))) ∧
      Negligible fun lam =>
        if SetupTests α θ δ' lam then
          let P := params α θ δ' lam
          Real.toNNReal ((Real.exp 1 / 4) ^ ((P.d (r lam) : ℝ) * tauBar (r lam) (P.tau (r lam))))
        else 0

end LevelledHE.Statements

end
