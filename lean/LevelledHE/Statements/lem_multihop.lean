module

public import LevelledHE.Defs.Closed
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Probability

/-- `lem:multihop`, paper-v2 p1_cycle.tex at f8b6d4a6. At a security parameter at which setup
passes, any strategy that stops almost surely (L28) with at most `q` evaluation requests has
probability at most `(q+1) 2^(-log₂² λ)` of producing a ciphertext that is not good for its value.
The same bound applies to wrong decryption. Each probability is the supremum over finite
prefixes. The strategy may see the secret key and issue any finite number of encryption requests. -/
def lem_multihop : Prop :=
  ∀ S : LevelledSetup, IsLaneCircuitGenerator S.nandGen S.identGen →
    ∀ (lam q : ℕ), S.Tests lam →
    ∀ strategy : MultiHopStrategy (fun ℓ => NandCircuit ℓ 1) ClosedKeys,
      let run := S.closedMultiHopRun lam strategy
      MultiHopTrace.Stops run →
      MultiHopTrace.BoundedEvaluations run q →
      let bound := ((q + 1 : ℕ) : ℝ) * closedError lam
      (⨆ fuel : ℕ, Pr[ProbComp.eval (run fuel),
        {r | ∃ c ∈ r.2.outputs, ¬ S.ClosedGood lam r.1.pk c.1 c.2}]) ≤ bound ∧
      (MultiHopTrace.errorProbability run (fun keys => S.closedDec lam keys.sk) : ℝ) ≤ bound

end LevelledHE.Statements

end
