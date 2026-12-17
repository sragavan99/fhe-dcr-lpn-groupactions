module

public import LevelledHE.Defs.SE.Closed
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability

/-- `lem:se-closed-correct`, short-exponent write-up s11_closed.tex at a7d4e8d8.
The exact constructed Eval on good singleton or evaluated input bundles is good, except with
probability at most `(σ-1) exp(-ν_(L_σ)/38) + exp(-ν/38) ≤ 2^(-v²)`. -/
def lem_se_closed_correct : Prop :=
  ∀ lam, SE.SetupTests lam →
    let p := SE.params lam
    ∀ key : SE.ClosedKey p.toTransitionParams, key.Valid →
    ∀ (m : ℕ) (C : SE.SchemeCircuit m) (μ : Fin m → Bool) (inputs : Fin m → List SE.Pair),
      (∀ i, (inputs i).length = 1 ∨ (inputs i).length = p.nu) →
      (∀ i, ∀ c ∈ inputs i, c.1 < 2 ^ (4 * p.t) ∧ c.2 < 2 ^ (4 * p.t)) →
      (∀ i, SE.GoodBundle key.publicData.N key.x (inputs i) (μ i)) →
      let words := List.ofFn fun i => (inputs i).flatMap (SE.pairWord p.t)
      let law := ProbComp.eval (SE.closedEval lam key.words.evk ⟨m, C⟩ words).run
      let bound := closedEvalBound lam p.nu (SE.closedGateCount C)
      Pr[law, {word | ¬ SE.closedGood lam key.words.sk word (C.eval SE.schemeInterpretation μ 0)}]
        ≤ bound ∧ bound ≤ SE.closedError lam

end LevelledHE.Statements

end
