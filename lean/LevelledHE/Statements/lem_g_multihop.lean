module

public import LevelledHE.Defs.G.ClosedCorrectness

@[expose] public section

namespace LevelledHE.Statements

open G Filter

/-- `lem:g-multihop`, paper-v3 g_cycle.tex at 42f397fa.
Almost-sure stopping (L28) and at most `t` evaluations suffice for the bad-key or
bad-ciphertext bound `f + 2^(-b²) + 2t exp(-117 (v² + 1))`. Each Eval is fresh, uses the
fixed schedule (L38, L41), and exposes its whole measurement record (L39). -/
def lem_g_multihop : Prop :=
  ∀ F : ActionFamily, ∀ᶠ lam : ℕ in atTop,
    let p := G.params lam
    let E := closedScheme F
    ∀ (t : ℕ) (strategy : QuantumMultiHopStrategy P2.QuantumKeys) (schedule : EvalSchedule),
      let run := closedMultiHopRun F p schedule strategy
      let publicRun := quantumMultiHopRunWithSchedule E lam schedule strategy
      (∀ fuel, (run fuel).map (fun (key, trace) => (closedKeyWords key, trace)) = publicRun fuel) ∧
      (quantumMultiHopScheduleHasError E lam schedule strategy →
        P2.QuantumMultiHopTrace.Stops publicRun → P2.QuantumMultiHopTrace.BoundedEvaluations publicRun t →
        closedMultiHopBadProbability F p schedule strategy ≤
          closedKeyError F p + t * closedEvaluationError p ∧
        ∀ fuel result, result ∈ (run fuel).support → ¬ closedMultiHopBad F result →
          ∀ output ∈ result.2.outputs,
            E.decrypt lam (closedKeyWords result.1).secretKey output.1.1 = output.2)

end LevelledHE.Statements
