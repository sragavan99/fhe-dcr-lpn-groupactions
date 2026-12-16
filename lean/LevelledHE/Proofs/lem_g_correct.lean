module

public import LevelledHE.Statements.lem_g_correct
public import LevelledHE.Lib.GLevelled.FixedCorrectness
public import LevelledHE.Lib.GSecurityAlt.CorrectGame

@[expose] public section

namespace LevelledHE

theorem lem_g_correct : Statements.lem_g_correct := by
  intro F p hReady hF L C hDepth schedule
  refine ⟨?_, ?_⟩
  · intro D hD s hSchedule
    exact Lib.GLevelled.levelled_fixed_key_correct F hReady hF hD s schedule hSchedule
  · intro bits inputs hHonest
    exact Lib.GSecurityAlt.levelledCorrectness_of_fixed F p hReady hF L C hDepth schedule
      (fun t _ hD s hSchedule =>
        Lib.GLevelled.levelled_fixed_key_correct F hReady hF hD s t hSchedule) bits hHonest

end LevelledHE
end
