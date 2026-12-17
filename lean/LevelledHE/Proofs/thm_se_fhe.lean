module

public import LevelledHE.Statements.thm_se_fhe
import LevelledHE.Proofs.lem_se_closed_efficiency
import LevelledHE.Proofs.lem_se_cycle_game
import LevelledHE.Lib.SEClosed.Basics
import LevelledHE.Lib.SEClosed.Headline
import LevelledHE.Lib.SEClosed.Strict
import LevelledHE.Lib.SEClosed.DecTime
import LevelledHE.Lib.SECycle.ShiftLaw

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.SEClosed Lib.SECycle

theorem thm_se_fhe : Statements.thm_se_fhe := by
  refine ⟨lem_se_closed_efficiency, ?_⟩
  intro P hcover
  dsimp only
  refine ⟨closedScheme_oneHop_bounds P, closedScheme_multiHop_bounds P,
    fun lam evk C cs c hc => (closedEval_length lam evk C cs hc).le,
    closedWidth_le, uniform_negligible_of_uniform, ?_, keyCycleCpaSecurity_of_keyCycleAssumption P⟩
  intro hn
  have hcorrect := closedScheme_negligiblyCorrect P hcover hn
  have hcycle := (lem_se_cycle_game.2.2.2 P hcover hn).2
  refine ⟨hcorrect, closedScheme_multiHopCorrect P hcover hn, hcycle, ?_⟩
  intro hassume
  obtain ⟨p, hp⟩ := lem_se_closed_efficiency.2 P.clock
  have htiming := hp P rfl
  exact {
    permits_all := fun _ _ => trivial
    correct := fun C bits _ hb => hcorrect C bits hb
    compact := closedWidth_poly
    evaluate_length_le := fun lam keys _ C cs c hc =>
      (closedEval_length lam _ ⟨C.1, SE.schemeOfBoolean C.2⟩ cs hc).le
    keyGen_ppt := closedScheme_keyGen_of_timed P p htiming.2.1
    encrypt_ppt := closedScheme_encrypt_ppt P
    evaluate_ppt := closedScheme_evaluate_of_timed P p htiming.2.2.2.2.2.1
    decrypt_polyTime := closedDec_polyTime
    secure := hcycle.mpr (keyCycleCpaSecurity_of_keyCycleAssumption P hassume) }

end LevelledHE

end
