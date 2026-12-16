module

public import LevelledHE.Defs.G.ClosedCorrectness

@[expose] public section

namespace LevelledHE.Statements

open G Filter

/-- `lem:g-closed-correct`, paper-v3 g_cycle.tex at 42f397fa.
At any circuit size or arity, the probability of a bad output is at most
`2 exp(-117 (v² + 1))`. The vote trace keeps the current controller record and earlier
bundles (L43), and conditional independence is retained under each qualifying fixed
schedule (L38, L41). -/
def lem_g_closed_correct : Prop :=
  ∀ F : ActionFamily, ∀ᶠ lam : ℕ in atTop,
    let p := G.params lam
    ∀ (D : G.GroupAction p.b) (C : P2.BooleanCircuit) (s : ClosedEvalSetting F p D C),
      let proc := closedEval F p (closedKeyWords (some s.key)).evalKey
        (some C) (List.ofFn s.ciphertexts)
      Program.OnlyAction s.procedure.program ∧
      s.procedure.program.SupportedCalls D.toGroupAction s.procedure.initialState ∧
      ∀ schedule : EvalSchedule, proc.ScheduleHasError schedule →
        s.BundleLaws schedule ∧
          P2.closedEventProbability (proc.runRecorded schedule)
            (fun result => ¬ s.key.GoodCiphertext D result.2 (C.eval s.bits)) ≤ closedEvaluationError p

end LevelledHE.Statements
