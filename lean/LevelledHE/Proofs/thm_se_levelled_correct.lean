module

public import LevelledHE.Statements.thm_se_levelled_correct
public import LevelledHE.Lib.SELevelled.WrapperCorrect
public import LevelledHE.Proofs.lem_se_efficiency

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.SELevelled

theorem thm_se_levelled_correct : Statements.thm_se_levelled_correct := by
  intro P coverage
  obtain ⟨p, hp⟩ := lem_se_efficiency P.clock
  refine ⟨raw_correctness_bounds P, ?_, raw_secret_shape P, ⟨p, hp P rfl⟩,
    wrapper_anyArityCorrect P coverage⟩
  intro lam evk C cs c hc
  have he := eval_width lam evk C cs hc
  constructor
  · intro ht
    have hp := (pass_iff lam).mpr ht
    rw [SE.levelledCiphertextWidth, ite_eq_left hp] at he
    refine ⟨he, ?_⟩
    rw [he]
    exact raw_width_lt lam
  · intro ht
    have hp : ¬ SE.paramsTestsPass lam = true := fun hp => ht ((pass_iff lam).mp hp)
    rw [SE.levelledCiphertextWidth, ite_eq_right hp] at he
    exact he

end LevelledHE

end
