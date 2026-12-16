module

public import LevelledHE.Defs.SlotCost
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSelection

/-! The single-layer input to one run of Lane and its exact capped semantics. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- The data consumed by one run of Lane. The width and level count are prepared from the
parameter table, and the modulus, keys and ciphertexts are for the selected layer. -/
structure LaneInput where
  /-- Scheme security parameter. -/
  lam : ℕ
  /-- Prime bit width. -/
  width : ℕ
  /-- Number of slot layers. -/
  levels : ℕ
  /-- Boundary modulus from which the operand bundles come. -/
  modulus : ℕ
  /-- Transition data for each slot layer. -/
  transitions : List TransitionData
  /-- Encrypted key bits serving as initial slot inputs. -/
  keyBits : List ℕ
  /-- The NAND generator is selected by `true`, the identity generator by `false`. -/
  nand : Bool
  /-- The ordered operand bundles as residue lists. -/
  operands : List (List ℕ)

/-- Encode the security parameter, width and level count in unary, the other numbers in binary,
and the arrays as framed lists. -/
enc_structure encLaneInput : LaneInput where
  lam : encUnary,
  width : encUnary,
  levels : encUnary,
  modulus : encNat,
  transitions : (encList encTransitionData),
  keyBits : (encList encNat),
  nand : encBool,
  operands : (encList (encList encNat))

/-- Extract exactly the data read by the frozen Lane at the indicated layer. -/
noncomputable def laneInputOf (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (i : ℕ)
    (ty : NodeType) (operands : List (List ℕ)) : LaneInput where
  lam := lam
  width := (S.paramTable lam).t
  levels := (S.paramTable lam).Gamma
  modulus := ek.boundary.getD i 0
  transitions := ek.transitions.getD i []
  keyBits := ek.keyBits.getD i []
  nand := match ty with | .nand => true | .ident => false
  operands := operands

/-- The squaring lists passed to the configured generator. -/
def laneSquareRows (a : LaneInput) (selected : List (List ℕ)) : List (List ℕ) :=
  selected.flatten.map fun c =>
    List.ofFn fun i : Fin (4 * a.width) => squarings a.modulus (c : ZMod (a.modulus ^ 2)) i

/-- Generate the circuit for the sampled ciphertexts. -/
def laneGeneratedCircuit (S : LevelledSetup) (a : LaneInput) (selected : List (List ℕ)) :
    LeveledCircuit :=
  if a.nand then S.nandGen (a.width, a.modulus, laneSquareRows a selected)
  else S.identGen (a.width, a.modulus, laneSquareRows a selected)

/-- Lane on the extracted data, with the same capped draws as the frozen scheme. -/
noncomputable def preparedLane (S : LevelledSetup) (a : LaneInput) : ProbComp ℕ :=
  DrawComp.run do
    let selected ← selectLaneRows a.operands
    laneRun (S.tp a.lam) a.levels (fun h => (a.transitions.getD h default).toPublic (S.tp a.lam))
      (laneGeneratedCircuit S a selected) a.keyBits

/-- Extracting a layer preserves the exact law, including the behavior of default lookups. -/
theorem prepared_lane_eq (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (i : ℕ)
    (ty : NodeType) (operands : List (List ℕ)) :
    preparedLane S (laneInputOf S lam ek i ty operands) = (S.lane lam ek i ty operands).run := by
  cases ty <;> rfl

end LevelledHE.Lib.EfficiencyAlt

end
