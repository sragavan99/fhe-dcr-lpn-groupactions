module

public import LevelledHE.Statements.lem_g_label
public import LevelledHE.Lib.GTransition.Concentration
public import LevelledHE.Lib.GTransition.Operations
public import LevelledHE.Lib.GTransition.ActorCap
public import LevelledHE.Lib.GTransition.TrialAssembly
public import LevelledHE.Lib.GSetupAlt.TrialEstimateReadout
public import LevelledHE.Lib.GInfra.Placement

@[expose] public section

namespace LevelledHE

open G Cslib.Quantum P2 Lib.GTransition Lib.GInfra

/-- The translation tests on the two postmeasurement actor words leave the recorded
estimate and qubit of the successful ensemble. -/
private theorem trialReadout_recordedState {b : ℕ} (D : G.GroupAction b)
    (reference shift : D.Group) :
    PrimitiveCode.recordedState (trialReadoutOutput D (Lib.GCycleAlt.trialReadoutState D reference shift)) =
      PrimitiveCode.recordedState (trialSuccessEnsemble b shift) :=
  Lib.GSetupAlt.trialEstimateProgram_recordedState D reference shift _
    (Lib.GCycleAlt.trialReadoutState_entries D reference shift)

theorem lem_g_label : Statements.lem_g_label := by
  intro b D pair shift hidden
  dsimp only
  refine ⟨rawTrial_actorExhaustion_bound D pair, labelEstimateLaw_success D.orderUpper,
    rawTrial_recordedState_of_readout D pair shift hidden (fun ref => trialReadout_recordedState D ref shift),
    (rawTrial_action_calls _ _ _ _).1,
    rawTrial_supported D pair, ?_⟩
  intro n wires outside
  refine ⟨(supportedCalls_rewire D.toGroupAction (rawTrialProcedure D pair).program wires
    (rawTrialProcedure D pair).initialState outside).2 (rawTrial_supported D pair), ?_⟩
  exact runJoint_rewire D wires .exact (rawTrialProcedure D pair).program
    (rawTrialProcedure D pair).initialState outside

end LevelledHE

end
