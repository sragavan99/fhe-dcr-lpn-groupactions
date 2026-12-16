module

public import LevelledHE.Defs.G.TransitionLaws

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.G Cslib.Quantum
open LevelledHE.P2 (PointPair Density QWord PrimitiveCode OutsideWires)

/-- `lem:g-label`, paper-v3 g_transition.tex at 42f397fa ("The label of one trial").
On success the cq output is the uniform true-label ensemble, with the estimate
distributed by its independent-test law.
The placed exact trial factors from any independent outside register. -/
def lem_g_label : Prop :=
  ∀ (b : ℕ) (D : GroupAction b) (pair : PointPair D.Point) (shift : D.Group),
    HasHiddenShift D pair shift →
    let proc := rawTrialProcedure D pair
    let law := rawTrialOutputLaw D pair
    let failure := ((law.map Prod.fst) none).toReal
    let failed : PMF (Option D.Group × Density (QWord 1)) :=
      PMF.pure (none, Density.basis (fun _ => false))
    failure ≤ actionError b ∧
    (∀ label : D.Group, 1 - trialLabelError b ≤ (labelEstimateLaw b label label).toReal) ∧
    PrimitiveCode.recordedState law =
      ((1 - failure : ℝ) : ℂ) • PrimitiveCode.recordedState (trialSuccessEnsemble b shift) +
        (failure : ℂ) • PrimitiveCode.recordedState failed ∧
    Program.OnlyAction proc.program ∧
    proc.program.SupportedCalls D.toGroupAction proc.initialState ∧
    ∀ (n : ℕ) (wires : Fin proc.qubits ↪ Fin n) (outside : Density (OutsideWires wires)),
      let joint := (proc.initialState.tensor outside).reindex (splitEquiv wires)
      let placed := proc.program.rewire wires
      placed.SupportedCalls D.toGroupAction joint ∧
        Program.runJoint D .exact placed joint =
          (Program.runJoint D .exact proc.program proc.initialState).map
            (fun (history, record, out, state) =>
              (history, record, out, (state.tensor outside).reindex (splitEquiv wires)))

end LevelledHE.Statements
