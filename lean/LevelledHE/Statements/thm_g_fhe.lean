module

public import LevelledHE.Defs.G.ClosedCycle
public import LevelledHE.Defs.G.ClosedEval
public import LevelledHE.Defs.G.MultiHop

@[expose] public section

namespace LevelledHE.Statements

open G Cslib Cslib.Crypto Cslib.Probability Filter

/-- `thm:g-fhe`, paper-v3 intro.tex at 42f397fa.
The only hardness hypothesis is the self-cycle game. The construction `closedScheme F`
samples its description inside depth-free KeyGen. It has fixed-schedule, gate-only FHE
correctness and adaptive multi-hop correctness with the full record, including for its
installed schedule `EvalSchedule.ofCoh F`. The compactness constants are uniform over
action families, and the evaluated width is subpolynomial. Partial (L25), D5. Efficiency
charges the certified classical work and the Eval procedure with clocks in the whole
encoding on supported keys. The paper's point-membership sentence is exposition. -/
def thm_g_fhe : Prop :=
  ∃ B K : ℝ, 0 < B ∧ 0 < K ∧
    ∀ F : ActionFamily, KeyCycleAssumption F →
      ∃ width : ℕ → ℕ,
        let E := closedScheme F
        (∀ lam,
          (E.keyLaw lam ()).map (fun keys => (P2.readFrame keys.publicKey).map Prod.fst) =
            ProbComp.eval (F.setup (G.params lam).b)) ∧
        IsQuantumFHE E width ∧ QuantumMultiHopCorrect E ∧
        (∀ (strategy : QuantumMultiHopStrategy P2.QuantumKeys) (q : ℕ → ℕ),
          PolynomiallyBounded q →
          (∀ lam, P2.QuantumMultiHopTrace.Stops (quantumMultiHopRun E lam strategy)) →
          (∀ lam, P2.QuantumMultiHopTrace.BoundedEvaluations (quantumMultiHopRun E lam strategy) (q lam)) →
          Negligible fun lam => P2.QuantumMultiHopTrace.errorProbability (quantumMultiHopRun E lam strategy)
            (fun keys => E.decrypt lam keys.secretKey)) ∧
        (∀ᶠ lam : ℕ in atTop,
          (width lam : ℝ) ≤ B * (Real.logb 2 lam) ^ (K * Real.sqrt (Real.logb 2 (Real.logb 2 lam)))) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℕ in atTop, (width lam : ℝ) ≤ (lam : ℝ) ^ ε

end LevelledHE.Statements
