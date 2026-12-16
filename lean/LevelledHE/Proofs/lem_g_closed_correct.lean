module

public import LevelledHE.Statements.lem_g_closed_correct
public import LevelledHE.Lib.GClosed.BundleLaws
public import LevelledHE.Lib.GClosed.Vote

@[expose] public section

namespace LevelledHE

open G Lib.GClosed Lib.GLevelled Filter

private theorem closed_correct_ready (F : ActionFamily) (p : Params)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b)
    (D : GroupAction p.b) (C : P2.BooleanCircuit) (s : ClosedEvalSetting F p D C) :
    Program.OnlyAction s.procedure.program ∧
    s.procedure.program.SupportedCalls D.toGroupAction s.procedure.initialState ∧
    ∀ schedule : EvalSchedule, (closedSettingEval s).ScheduleHasError schedule →
      s.BundleLaws schedule ∧
      P2.closedEventProbability ((closedSettingEval s).runRecorded schedule)
        (fun result => ¬ s.key.GoodCiphertext D result.2 (C.eval s.bits)) ≤ closedEvaluationError p := by
  have h := closedStages_actionCount p D.order D.pointBits C (s.key.rawEvalKey D.pointBits)
    (List.ofFn s.ciphertexts)
  refine ⟨h.1, closedSetting_supported s hP hF, ?_⟩
  intro schedule hs
  have laws := closedSetting_bundle_laws_of_procError s hP hF schedule hs
  exact ⟨laws, closedVote_error_of_bundleLaws s schedule laws (closedSetting_output_good s schedule)⟩

theorem lem_g_closed_correct : Statements.lem_g_closed_correct := by
  intro F
  obtain ⟨_, _, _, _, _, _, hF⟩ := lem_g_params
  filter_upwards [eventually_evalParametersReady, hF F] with lam hP hF
  exact closed_correct_ready F (G.params lam) hP hF

end LevelledHE
end
