module

public import LevelledHE.Defs.LaneVotes
public import LevelledHE.Defs.Levelled
public import LevelledHE.Defs.SE.AppCircuit
public import LevelledHE.Defs.SE.Gates

@[expose] public section

namespace LevelledHE.SE

/-- A unit pair valid under the indicated index's exponent. -/
def ValidLane (N x : ℕ) (c : Pair) : Prop := ∃ μ, IsPairPlaintext N x c μ

/-- A correct lane is valid under the exponent of its key index and decodes to its intended bit. -/
def CorrectLane (N x : ℕ) (c : Pair) (b : Bool) : Prop :=
  ValidLane N x c ∧ bitX N x c = b

/-- `def:se-good`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
At least seven eighths of the lanes are correct for the bit. -/
def GoodBundle (N x : ℕ) (B : List Pair) (b : Bool) : Prop :=
  LaneVotes.IsGood (7 / 8) (CorrectLane N x) b B

/-- One uniform selection on singleton and power-of-two lane counts, the counts used by Eval. -/
def selectLane (B : List Pair) : DrawComp Pair := do
  let i ← DrawComp.ofPartI (LevelledHE.selectIndex B.length)
  pure (B.getD i (1, 1))

/-- Form the exact NAND or identity circuit from the ordered selections. -/
noncomputable def laneCircuit (t ell N : ℕ) (ty : NodeType) (selected : List (List Pair)) :
    LeveledCircuit :=
  match ty with
  | .nand => laneNandGen (t, ell, N, selected.flatten)
  | .ident => laneIdentGen (t, ell, N, selected.flatten)

/-- The slot run of a lane once its selections and derived inputs are fixed. -/
noncomputable def laneWithSelections (p : SchemeParams) (N : ℕ)
    (keys : ℕ → TransitionPublic p.toTransitionParams) (inputs : List Pair)
    (ty : NodeType) (selected : List (List Pair)) : DrawComp Pair :=
  laneRun p.toTransitionParams p.Gamma keys (laneCircuit p.t p.ell N ty selected) inputs

/-- A distinct batch of 33 independent selections from each operand, including when the
two operand bundles coincide. -/
def selectLaneInputs (operands : List (List Pair)) : DrawComp (List (List Pair)) :=
  operands.mapM fun B => (List.range 33).mapM fun _ => selectLane B

/-- Run a lane by selecting its operands and using the resulting decoding circuit. -/
noncomputable def laneWithInputs (p : SchemeParams) (N : ℕ)
    (keys : ℕ → TransitionPublic p.toTransitionParams) (inputs : List Pair)
    (ty : NodeType) (operands : List (List Pair)) : DrawComp Pair := do
  let selected ← selectLaneInputs operands
  laneWithSelections p N keys inputs ty selected

/-- Derived input pairs for the bits of the preceding exponent, in bit order. -/
def derivedInputs {π : TransitionParams} (table : TransitionPublic π) : List Pair :=
  List.ofFn (derivedBit table)

end LevelledHE.SE

end
