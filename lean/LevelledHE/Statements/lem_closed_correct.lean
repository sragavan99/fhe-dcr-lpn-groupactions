module

public import LevelledHE.Defs.Closed
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Probability

/-- `lem:closed-correct`, paper-v2 p1_cycle.tex at f8b6d4a6. For any fixed
closed key and good singleton or delivered input bundles, the probability that the output
bundle is not good is at most `(σ-1) exp(-ν_(L_σ)/38) + exp(-ν/38) ≤ 2^(-log₂² λ)`.
The output identity is included in `σ`. Use `lem:lane-votes-generic` with goodness threshold `7/8`
and independent lane failures of probability at most `1/100` given the history and good operands.
Fresh selections, derived reads and slot reads belong to each lane's own draw program. -/
def lem_closed_correct : Prop :=
  ∀ S : LevelledSetup, IsLaneCircuitGenerator S.nandGen S.identGen →
    ∀ lam : ℕ, S.Tests lam →
    ∀ key : TransitionKey (S.tp lam), key.IsClosed →
    ∀ (ℓ : ℕ) (C : NandCircuit ℓ 1) (μ : Fin ℓ → Bool) (inputs : Fin ℓ → List ℕ),
      let N := key.pub.N
      let ν := (S.prm lam).nu
      let σ := closedGateCount C
      (∀ i, ClosedBundleShape ν N (inputs i) ∧ GoodBundle N (inputs i) (μ i)) →
      Pr[ProbComp.eval (DrawComp.run (S.closedEvalBundles lam key.pub C inputs)),
        {B | ¬ GoodBundle N B (NandCircuit.eval C μ 0)}] ≤ closedEvalBound lam ν σ ∧
      closedEvalBound lam ν σ ≤ closedError lam

end LevelledHE.Statements

end
