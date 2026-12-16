module

public import LevelledHE.Sanity.Levelled
public import CslibFrontier.Computability.Circuit.Depth

/-! The preceding-layer operands of the levelized NAND circuit. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Circuits

variable {ℓ : ℕ} (C : Circuit nandSignature ℓ 1)

/-- The output wire has a node at the last layer whenever the depth bound holds. -/
theorem outWire_isNode {L : ℕ} (hdepth : C.depth ≤ L) : IsNode C L (outWire C) L :=
  Sanity.Levelled.isNode_outWire C L hdepth

/-- Every wire of a circuit occurs in the enumeration used to evaluate its layers. -/
theorem mem_wireList (w : Wire ℓ C.size) : w ∈ wireList C := by
  cases w <;> simp [wireList]

/-- A node of layer zero is an input wire. -/
theorem isNode_zero_input {L : ℕ} {w : Wire ℓ C.size} (h : IsNode C L w 0) :
    ∃ i, w = Wire.input i := by
  have hz : 0 = layerOf C w := by
    rcases h.2.2 with h | h | h
    · exact h
    · omega
    · omega
  cases w with
  | input i => exact ⟨i, rfl⟩
  | gate g =>
    have hp : 0 < layerOf C (.gate g) := C.program.depths_pos g
    omega

/-- Every operand of a node at level `k+1` is itself present at level `k`. -/
theorem operand_isNode {L k : ℕ} {w u : Wire ℓ C.size} (hw : IsNode C L w (k + 1))
    (hu : u ∈ operandWires C w (k + 1)) : IsNode C L u k :=
  Sanity.Levelled.isNode_operands C (fun g a => C.program.wireDepths_lines_lt g a) L k w hw u hu

/-- An input wire's value is the input bit at that index. -/
theorem wireValue_input (μ : Fin ℓ → Bool) (i : Fin ℓ) : wireValue C μ (.input i) = μ i := rfl

/-- A gate wire's value is the NAND of the values of the two wires it reads. -/
theorem wireValue_gate (μ : Fin ℓ → Bool) (g : Fin C.size) :
    wireValue C μ (.gate g) = !(wireValue C μ ((C.program.lines g).wires 0) &&
      wireValue C μ ((C.program.lines g).wires 1)) := by
  exact (C.program.lines_eval nandInterpretation μ g).symm

/-- The value of the output wire is the circuit's single output. -/
theorem wireValue_outWire (μ : Fin ℓ → Bool) :
    wireValue C μ (outWire C) = C.eval nandInterpretation μ 0 := rfl

/-- The relevant nodes at distance `d` below the output, with sharing. -/
noncomputable def relevantWires (L : ℕ) : ℕ → Finset (Wire ℓ C.size)
  | 0 => {outWire C}
  | d + 1 => (relevantWires L d).biUnion fun w => (operandWires C w (L - d)).toFinset

/-- Each positive-layer node has at most two operand wires. -/
theorem card_operandWires_toFinset (w : Wire ℓ C.size) (k : ℕ) :
    (operandWires C w k).toFinset.card ≤ 2 := by
  refine (List.toFinset_card_le (operandWires C w k)).trans ?_
  cases w with
  | input i => simp [operandWires]
  | gate g =>
    by_cases h : layerOf C (.gate g) = k <;> simp [operandWires, h]

/-- The output has at most `2^d` relevant nodes at distance `d`. -/
theorem card_relevantWires_le (L d : ℕ) : (relevantWires C L d).card ≤ 2 ^ d := by
  induction d with
  | zero => simp [relevantWires]
  | succ d ih =>
    simp only [relevantWires, pow_succ]
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun w _ => card_operandWires_toFinset C w _)).trans
      (Nat.mul_le_mul_right _ ih)

/-- Every recursively listed ancestor lies at the claimed level. -/
theorem relevant_isNode {L : ℕ} (hdepth : C.depth ≤ L) {d : ℕ} (hd : d ≤ L)
    {w : Wire ℓ C.size} (hw : w ∈ relevantWires C L d) : IsNode C L w (L - d) := by
  induction d generalizing w with
  | zero =>
    simp only [relevantWires, Finset.mem_singleton] at hw
    subst w
    simpa only [Nat.sub_zero] using outWire_isNode C hdepth
  | succ d ih =>
    simp only [relevantWires, Finset.mem_biUnion, List.mem_toFinset] at hw
    obtain ⟨u, hu, hw⟩ := hw
    have h := ih (Nat.le_of_succ_le hd) hu
    have hstep : L - d = L - (d + 1) + 1 := by omega
    rw [hstep] at h hw
    exact operand_isNode C h hw

end LevelledHE.Lib.Lanes

end
