module

public import LevelledHE.Lib.FHEEvalScheduleAlt.Schedule
public import LevelledHE.Lib.ClosedMachineAlt.Soundness
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTime

/-! The typed input and state shared by the ordinary closed Eval phases. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Turing.MultiTapeTM Lib.EfficiencyAlt

abbrev ClosedOrdinaryInput :=
  ℕ × TransitionData × EvalCircuit × List (List Bool)

abbrev encClosedOrdinaryInput : ClosedOrdinaryInput ↪ List Bool :=
  encProd encUnary (encProd encTransitionData (encProd encNandCircuit (encList encBits)))

def ClosedOrdinarySupported (S : LevelledSetup) (a : ClosedOrdinaryInput) : Prop :=
  S.Tests a.1 ∧ a.2.1.WellFormed (S.tp a.1) ∧ a.2.1.N' = a.2.1.N

/-- The numeric store and pending gate indices of the ordinary evaluator. The final identity
reads the designated output after all of these gates have run. -/
structure ClosedGateState where
  lam : ℕ
  key : TransitionData
  arity : ℕ
  gates : List EvalGateCode
  indices : List ℕ
  laneCount : ℕ
  outWire : ℕ
  finalCount : ℕ
  bundles : List (List ℕ)

enc_structure encClosedGateState : ClosedGateState where
  lam : encUnary,
  key : encTransitionData,
  arity : encUnary,
  gates : (encList encEvalGateCode),
  indices : (encList encUnary),
  laneCount : encUnary,
  outWire : encNat,
  finalCount : encUnary,
  bundles : (encList (encList encNat))

def ClosedGateSupported (S : LevelledSetup) (a : ClosedGateState) : Prop :=
  S.Tests a.lam ∧ a.key.WellFormed (S.tp a.lam) ∧ a.key.N' = a.key.N

end LevelledHE.Lib.FHE

end
