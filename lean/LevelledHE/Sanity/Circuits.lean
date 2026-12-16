module

public import LevelledHE.Defs.Circuits
public import Mathlib.Tactic.IntervalCases

/-!
# Sanity checks for `Defs/Circuits.lean`

Paper: `def:slot`, last paragraph: "A circuit with `Γ'` levels has wires at levels `0, …, Γ'`: the
wires at level `0` are its inputs, and each wire at level `h + 1` is the NAND of two wires at level
`h`, the identity of one wire at level `h`, or a constant bit; its output wire is the only wire at
level `Γ'`." The words "the only wire at level `Γ'`" are the paper's since its commit `87819eb`
(paper issue P5; before, "its output wire is at level `Γ'`"); the Lean's `Computes` asked for a
single top wire already. Its gate count is its number of gates, not counting the input wires ("The
scheme", "Setup").
-/

@[expose] public section

namespace LevelledHE.Sanity.Circuits

open LevelledHE LevelledHE.LeveledCircuit

/-- `WellFormed` is a bounded quantification over the gates, hence decidable. -/
instance (C : LeveledCircuit) : Decidable C.WellFormed := by
  unfold LeveledCircuit.WellFormed; infer_instance

/-- `NAND(x₀, x₁)` with one level. -/
def nandCircuit : LeveledCircuit := ⟨2, [[.nand 0 1]]⟩

/-- **The one-level circuit computes NAND of its two inputs.** -/
theorem nandCircuit_computes : nandCircuit.Computes fun x => !(x.getD 0 false && x.getD 1 false) := by
  refine ⟨by decide, by decide, fun x hx => ?_⟩
  match x, hx with
  | [a, b], _ => cases a <;> cases b <;> rfl

theorem nandCircuit_shape : nandCircuit.levels = 1 ∧ nandCircuit.size = 1 ∧
    nandCircuit.width 0 = 2 ∧ nandCircuit.width 1 = 1 := by decide

/-- It does not compute AND. -/
theorem nandCircuit_not_and : ¬ nandCircuit.Computes fun x => x.getD 0 false && x.getD 1 false :=
  fun h => by have := h.2.2 [true, true] rfl; revert this; decide

/-- `XOR(x₀, x₁)` with three levels and identity gates:
`NAND(NAND(x₀, NAND(x₀, x₁)), NAND(x₁, NAND(x₀, x₁)))`, the inputs carried up by identities. -/
def xorCircuit : LeveledCircuit :=
  ⟨2, [[.id 0, .id 1, .nand 0 1], [.nand 0 2, .nand 1 2], [.nand 0 1]]⟩

theorem xorCircuit_computes : xorCircuit.Computes fun x => xor (x.getD 0 false) (x.getD 1 false) := by
  refine ⟨by decide, by decide, fun x hx => ?_⟩
  match x, hx with
  | [a, b], _ => cases a <;> cases b <;> rfl

/-- Gate count `6` (inputs not counted), three levels, widths `2, 3, 2, 1`. -/
theorem xorCircuit_shape : xorCircuit.levels = 3 ∧ xorCircuit.size = 6 ∧
    (List.range 4).map xorCircuit.width = [2, 3, 2, 1] := by decide

/-- A constant gate: zero inputs, one level, output `1`. -/
theorem constCircuit_computes : (⟨0, [[.const true]]⟩ : LeveledCircuit).Computes fun _ => true :=
  ⟨by decide, by decide, fun x hx => by
    match x, hx with
    | [], _ => rfl⟩

/-- A circuit with zero levels and one input computes the identity. -/
theorem idCircuit_computes : (⟨1, []⟩ : LeveledCircuit).Computes fun x => x.getD 0 false :=
  ⟨by decide, by decide, fun x hx => by
    match x, hx with
    | [a], _ => rfl⟩

/-- **A gate may read only the level just below.** `NAND(x₀, x₂)` on two inputs reads a wire that
does not exist: not well formed, so it computes nothing. -/
theorem badCircuit_not_wellFormed : ¬ (⟨2, [[.nand 0 2]]⟩ : LeveledCircuit).WellFormed := by decide

theorem badCircuit_not_computes (f : List Bool → Bool) :
    ¬ (⟨2, [[.nand 0 2]]⟩ : LeveledCircuit).Computes f :=
  fun h => badCircuit_not_wellFormed h.1

/-- A gate at level `2` reading a level-`0` wire that is absent from level `1`: not well formed.
(Level `1` has one wire, so index `1` is out of range at level `1`, although the inputs have it.) -/
theorem skipLevel_not_wellFormed :
    ¬ (⟨2, [[.nand 0 1], [.nand 0 1]]⟩ : LeveledCircuit).WellFormed := by decide

/-- The top level must have exactly one wire ("its output wire is the only wire at level `Γ'`",
`def:slot` since the paper's commit `87819eb`, P5): two wires at the top compute nothing. -/
theorem twoOutputs_not_computes (f : List Bool → Bool) :
    ¬ (⟨2, [[.nand 0 1, .id 0]]⟩ : LeveledCircuit).Computes f :=
  fun h => by have := h.2.1; simp [LeveledCircuit.width, LeveledCircuit.levels] at this

/-! ### Mutants -/

/-- Mutant: a gate evaluator in which the binary gate is AND instead of NAND. -/
def evalAndMutant (below : List Bool) : LevelGate → Bool
  | .nand i j => below.getD i false && below.getD j false
  | .id i => below.getD i false
  | .const b => b

/-- Mutant run of a circuit with the AND evaluator. -/
def valuesAtAndMutant (C : LeveledCircuit) (x : List Bool) : ℕ → List Bool
  | 0 => x
  | h + 1 => (C.layers.getD h []).map (evalAndMutant (valuesAtAndMutant C x h))

theorem mutant_evalAnd :
    valuesAtAndMutant nandCircuit [true, true] 1 ≠ nandCircuit.valuesAt [true, true] 1 := by decide

/-- Mutant: the size counts input wires too (the paper's `|C|` for the circuits `Eval` takes, but not
the gate count of a circuit with levels). -/
def sizeWithInputs (C : LeveledCircuit) : ℕ := C.inputs + C.size

theorem mutant_sizeWithInputs : sizeWithInputs xorCircuit ≠ xorCircuit.size := by decide

/-- Mutant: well-formedness checked against the inputs instead of the level below. It accepts the
circuit of `skipLevel_not_wellFormed`. -/
def WellFormedInputsMutant (C : LeveledCircuit) : Prop :=
  ∀ h < C.levels, ∀ g ∈ C.layers.getD h [], ∀ i ∈ g.reads, i < C.inputs

theorem mutant_wellFormedInputs :
    WellFormedInputsMutant (⟨2, [[.nand 0 1], [.nand 0 1]]⟩ : LeveledCircuit) := by
  intro h hh g hg i hi
  simp [LeveledCircuit.levels] at hh
  interval_cases h <;> simp_all [LevelGate.reads] <;> omega

end LevelledHE.Sanity.Circuits

end
