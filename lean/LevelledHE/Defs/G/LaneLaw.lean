module

public import LevelledHE.Defs.G.LaneProgram
public import LevelledHE.Defs.G.TransitionLaws

/-! # The law of lane formation and the read event -/

@[expose] public section

namespace LevelledHE.G

open P2

/-- Form a lane from a given header and qubit, adding fresh zero wires for the coins. -/
noncomputable def formLaneLaw (p : Grid) (D : GroupAction p.b) (header : D.Group)
    (qubit : Density (QWord 1)) : PMF (Lane p) :=
  let coins : Density (QWord (laneCoinQubits p)) := Density.basis (fun _ => false)
  let initial := (qubit.tensor coins).reindex (splitWord 1 (laneCoinQubits p))
  (G.Program.runController D .exact (formLaneProgram p D.order D.pointBits header.val) initial).map
    fun (_, lane, _) => lane

/-- The probability that a lane drawn from the given law reads the specified bit. -/
noncomputable def laneReadProbability {p : Grid} (law : PMF (Lane p)) (actor : ℕ)
    (bit : Bool) : ℝ :=
  ((law.map fun lane => lane.read actor == bit) true).toReal

end LevelledHE.G
