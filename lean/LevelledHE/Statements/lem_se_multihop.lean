module

public import LevelledHE.Defs.SE.Closed
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability

/-- `lem:se-multihop`, short-exponent write-up s11_closed.tex at a7d4e8d8.
At passing tests and a certified prime length, the probability of a dummy key or any bad
produced bundle is at most `2δ(t)+ε(t)+q 2^(-v²)`. The probability of any wrong returned
value has the same bound. The uniform sampler gives `(q+1) 2^(-v²)`.
Stopping and the error event use the finite-prefix experiment of Part I. -/
def lem_se_multihop : Prop :=
  ∀ P : SE.PrimeSampler, ∀ lam q, SE.SetupTests lam → (SE.params lam).t ∈ P.lengths →
    ∀ strategy : MultiHopStrategy SE.SchemeCircuit SE.ClosedKeys,
      let run := SE.closedMultiHopRun P lam strategy
      MultiHopTrace.Stops run → MultiHopTrace.BoundedEvaluations run q →
      let bound := P.dummyBound (SE.params lam).t + (q : ℝ) * SE.closedError lam
      (⨆ fuel : ℕ, Pr[ProbComp.eval (run fuel), {r | r.1.sk = [false] ∨
        ∃ c ∈ r.2.outputs, ¬ SE.closedGood lam r.1.sk c.1 c.2}]) ≤ bound ∧
      (MultiHopTrace.errorProbability run (fun keys => SE.closedDec lam keys.sk) : ℝ) ≤ bound ∧
      (P.IsUniform → bound ≤ ((q + 1 : ℕ) : ℝ) * SE.closedError lam)

end LevelledHE.Statements

end
