module

public import LevelledHE.Statements.thm_g_fhe
public import LevelledHE.Lib.GCycle.Codec
public import LevelledHE.Lib.GCycle.Correctness
public import LevelledHE.Lib.GCycle.Width
public import LevelledHE.Lib.GLevelled.ProgramFacts
public import LevelledHE.Lib.GInfra.Precision
public import LevelledHE.Proofs.lem_g_closed_correct
public import LevelledHE.Proofs.lem_g_closed_efficiency
public import LevelledHE.Proofs.lem_g_closed_good
public import LevelledHE.Proofs.lem_g_cycle_game
public import LevelledHE.Proofs.lem_g_multihop
public import LevelledHE.Proofs.lem_g_params

@[expose] public section

namespace LevelledHE

open G Cslib.Crypto Filter
open Lib.GCycle

/-- The fresh-tape schedule meets the declared precision at every closed Eval procedure for
eventual parameters, using the Coh bound of Definition g:action in prelims.tex. -/
theorem closedEval_installedPrecision (F : ActionFamily) :
    ∀ᶠ lam : ℕ in atTop, ∀ evk C cts,
      (closedEval F (G.params lam) evk C cts).ScheduleHasError (EvalSchedule.ofCoh F) := by
  filter_upwards [lem_g_params.2.2.2.2.2.2 F] with lam h
  intro evk C cts
  unfold closedEval
  have hcoh (pp : List Bool) D (hd : F.description (G.params lam).b pp = some D) :
      CohBound F.coh (F.tapeBits (G.params lam).b) D := by
    apply h.2.2
    rwa [ActionFamily.ValidDescription, F.descriptionWord _ _ _ hd]
  split
  · split
    · split
      · exact Or.inl rfl
      · exact Lib.GInfra.installedPrecision_ofRaw F _ _ _ _ (hcoh _)
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem thm_g_fhe : Statements.thm_g_fhe := by
  obtain ⟨⟨B, K, hB, hK, hbound⟩, hefficiency⟩ := lem_g_closed_efficiency
  have hsub := width_subpolynomial hB hK hbound
  refine ⟨B, K, hB, hK, fun F hCycle => ?_⟩
  let E := closedScheme F
  let width := fun lam => closedEvalWidth (G.params lam)
  have ⟨heff, hleaves, _⟩ := hefficiency F
  obtain ⟨_, _, _, _, _, _, hclassical, heval⟩ := heff
  have hinstalled := closedEval_installedPrecision F
  refine ⟨width, fun lam => closedKeyGen_setupFrame F (G.params lam), ?_, ?_, ?_, hbound, hsub⟩
  · exact {
      correct := closedOneHop_negligible F lem_g_params lem_g_closed_good lem_g_closed_correct
      installedPrecision := hinstalled.mono fun lam hp C bits _ keys _ ciphertexts _ =>
        hp keys.evalKey (some C) ciphertexts
      compact := ⟨polynomiallyBounded_of_subpoly hsub, fun lam depth keys _ word ciphertexts =>
        Lib.GLevelled.allLeaves_imp (hleaves lam keys.evalKey word ciphertexts) (fun _ h => h.le)⟩
      classicalEfficient := hclassical
      evaluateEfficient := heval
      secure := (lem_g_cycle_game F).2.2.2.2.mpr hCycle
    }
  · intro strategy q schedule hq hs hstops hbounded
    exact closedMultiHop_negligible F lem_g_params lem_g_multihop strategy schedule hq
      (Eventually.of_forall hs) hstops hbounded
  · intro strategy q hq hstops hbounded
    exact closedMultiHop_negligible F lem_g_params lem_g_multihop strategy
      (fun _ => EvalSchedule.ofCoh F) hq
      (hinstalled.mono fun lam hp => multiHop_scheduleHasError_of_supportedEval F lam
        (EvalSchedule.ofCoh F) strategy (fun keys _ C cts => hp keys.evalKey (some C) cts))
      hstops hbounded

end LevelledHE

end
