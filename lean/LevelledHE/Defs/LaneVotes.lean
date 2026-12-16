module

public import Cslib.Computability.Circuit.Program
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The finite gate process of `lem:lane-votes-generic`, paper-v2 prelims.tex at f8b6d4a6. -/

@[expose] public section

namespace LevelledHE.LaneVotes

open Cslib.Circuits

variable {Lane Record : Type} {inputs gates : ℕ} {laneCount : Fin gates → ℕ}

open Classical in
/-- The number of lanes in the bundle that are correct for the bit. -/
noncomputable def correctCount (correct : Lane → Bool → Prop) (b : Bool) (bundle : List Lane) : ℕ :=
  (bundle.filter fun lane => decide (correct lane b)).length

/-- The bundle is good when its correct lane count is at least `a` times its length. -/
def IsGood (a : ℝ) (correct : Lane → Bool → Prop) (b : Bool) (bundle : List Lane) : Prop :=
  a * (bundle.length : ℝ) ≤ (correctCount correct b bundle : ℝ)

/-- A complete run of the gate process. The record at a gate includes its random choices and
    other computed data. Every run has the same number of output lanes at each gate. -/
structure Trace {gates : ℕ} (laneCount : Fin gates → ℕ) (Lane Record : Type) where
  /-- Computed data already present before the first gate. The input bundles are fixed separately. -/
  initial : Record
  /-- The record of a gate's computation and the lanes it outputs. -/
  stages : (u : Fin gates) → Record × (Fin (laneCount u) → Lane)

namespace Trace

/-- The bundle of a wire is either given at the start or taken from its gate's output. -/
def bundle (trace : Trace laneCount Lane Record) (initial : Fin inputs → List Lane) :
    Wire inputs gates → List Lane
  | .input i => initial i
  | .gate u => List.ofFn (trace.stages u).2

/-- A history immediately before `u` records the initial data and every earlier gate's record
    and bundle. The fixed input and constant bundles are implicit in every history. -/
def historyBefore (trace : Trace laneCount Lane Record) (u : Fin gates) :
    Record × ((v : Fin u.val) → Record × (Fin (laneCount ⟨v.val, v.isLt.trans u.isLt⟩) → Lane)) :=
  (trace.initial, fun v => trace.stages ⟨v.val, v.isLt.trans u.isLt⟩)

/-- The conditional law of a run given the history of a supported run just before `u`. The
    conditioning event has positive probability because that supported run belongs to it. -/
noncomputable def conditionBefore (law : PMF (Trace laneCount Lane Record)) (u : Fin gates)
    (trace : law.support) : PMF (Trace laneCount Lane Record) :=
  law.filter {other | other.historyBefore u = trace.val.historyBefore u}
    ⟨trace.val, rfl, trace.property⟩

end Trace

variable {σ : Signature}

/-- The gate `v` is an immediate operand of the gate `u`. -/
def IsGateOperand (C : Program σ inputs gates) (v u : Fin gates) : Prop :=
  ∃ i, (C.lines u).wires i = .gate v

open Classical in
/-- The gate `out` and all gates with a path of operands to `out`. -/
noncomputable def outputCone (C : Program σ inputs gates) (out : Fin gates) : Finset (Fin gates) :=
  Finset.univ.filter fun u => Relation.ReflTransGen (IsGateOperand C) u out

end LevelledHE.LaneVotes

end
