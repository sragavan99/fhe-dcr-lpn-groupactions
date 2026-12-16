module

public import LevelledHE.Defs.G.LaneLaw
public import LevelledHE.Sanity.G.Action
public import LevelledHE.Sanity.G.Lane

/-! The small procedure traces pin the fresh wires, the quarter turn and both failures. -/

@[expose] public section

namespace LevelledHE.Sanity.G.LaneProgram

open LevelledHE.G

def replay {b width n : ℕ} {A : Type} (program : P2.Program b width n A)
    (operations : ℕ) (outcomes : List Bool) : Option A :=
  match program.atPrefix operations outcomes with
  | some (.done result) => some result
  | _ => none

/-- The all-ones proposal is rejected. With another attempt one can recover from rejection. -/
theorem capped_draw :
    laneDrawQubits 1 3 = 2 ∧
    replay (laneDrawProgram 1 0 3) 4 [true, true] = some none ∧
    replay (laneDrawProgram 1 0 3) 4 [true, false] = some (some 1) ∧
    replay (laneDrawProgram 2 0 3) 8 [true, true, false, true] = some (some 2) := by
  decide +kernel

/-- Every row gets its own proposal in the public prime and row order. -/
theorem table_draws :
    laneTablesQubits 1 [2, 3] = 8 ∧
    replay (laneTableProgram 1 0 2) 4 [false, true] = some (some [0, 1]) ∧
    replay (laneTablesProgram 1 0 [2, 3]) 16
      [false, true, true, false, false, true, false, false] =
        some (some [[0, 1], [1, 2, 0]]) := by
  decide +kernel

/-- A quarter turn at one uses six T gates before H. A positive quarter turn
would finish after only two T gates and fail this trace. -/
theorem inverse_quarter_turn :
    replay (quarterTurnMeasurement (b := 0) (width := 0) 1 (0 : Fin 1)) 8 [true] = some true ∧
    (replay (quarterTurnMeasurement (b := 0) (width := 0) 1 (0 : Fin 1)) 4 [true]).isNone =
      true := by
  decide +kernel

/-- At empty grids only the two angle bits and the qubit measurement are performed. -/
theorem angle_and_outcome :
    let grid : Grid := ⟨0⟩
    laneCoinQubits grid = 2 ∧
    ((replay (formLaneProgram grid 3 0 0) 12 [true, false, true]).map G.Lane.word) =
      some [true, false, true] := by
  decide +kernel

/-- Exhausting a table draw ends the sequence at that row. -/
theorem exhausted_table :
    replay (laneTablesProgram 1 0 [2, 3]) 8 [false, false, true, true] = some none := by
  decide +kernel

/-- The two rows for prime two accept, then all four attempts for the first row of
prime three fail. Formation returns the zero lane before drawing the angle. -/
theorem zero_after_exhaustion :
    let replayed := replay (formLaneProgram Lane.grid 3 0 1) 20
      ([false, false] ++ List.replicate 8 true)
    (replayed.map fun lane => (lane.theta.val, lane.outcome, (lane.weights 0).val)) =
      some (0, false, 0) := by
  decide +kernel

/-- Accepting the first proposal in every row passes both header-dependent weights and
the chosen measurement outcome to the completed lane. -/
theorem formed_weights :
    let replayed := replay (formLaneProgram Lane.grid 3 0 1) 456
      (List.replicate 227 false ++ [true])
    (replayed.map fun lane => ((lane.weights 0).val, (lane.weights 1).val, lane.outcome)) =
      some (170170, 340340, true) := by
  decide +kernel

/-- Phase with no terms hands its accumulator to the lane. A nonzero term with no permitted
trials terminates at a zero lane. -/
theorem lane_after_phase :
    let grid : Grid := ⟨0⟩
    let pair : P2.RawPointPair 0 := (Fin.elim0, Fin.elim0)
    phaseLaneQubits grid 0 1 1 0 = 3 ∧
    ((replay (phaseLaneProgramRaw grid 3 0 1 1 []) 13 [true, false, true]).map G.Lane.word) =
      some [true, false, true] ∧
    ((replay (phaseLaneProgramRaw grid 3 0 0 1 [(pair, 1 / 2)]) 1 []).map G.Lane.word) =
      some (zeroLane grid).word := by
  decide +kernel

/-- The typed wrapper uses the same register allocation at the two-element action. -/
theorem typed_allocation :
    let grid : Grid := ⟨2⟩
    (phaseLaneProcedure grid Action.two 1 1 []).qubits = phaseLaneQubits grid 2 1 1 0 := rfl

/-- The outcome of the signed example is false, but its read at actor zero is true. -/
theorem read_event :
    laneReadProbability (PMF.pure Lane.fixture) 0 true = 1 ∧
    laneReadProbability (PMF.pure Lane.fixture) 1 true = 0 := by
  simp [laneReadProbability, Lane.read_signed_offset.2.2.2.1, Lane.read_signed_offset.2.2.2.2.1]

end LevelledHE.Sanity.G.LaneProgram
