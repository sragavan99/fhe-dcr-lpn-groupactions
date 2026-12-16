module

public import LevelledHE.Lib.Arith.Adder

/-! Comparison with a public threshold by substituting constant wires into the adder. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib.Circuits
open LevelledHE.Lib.DecCircuit (program_depth_comp_le)

/-- Wire the second summand to the bits of `2^u - threshold`. -/
def comparisonInputs (p : ℕ × ℕ) : Fin (p.1 + p.1 + 2) → Fin (p.1 + 2) :=
  Fin.addCases
    (Fin.addCases (Fin.castAdd 2)
      (fun i : Fin p.1 => constWire p.1 ((2 ^ p.1 - p.2).testBit i)))
    (Fin.natAdd p.1)

/-- Read the high carry with the second summand fixed to the complement of the threshold. -/
def comparator (p : ℕ × ℕ) : NandCircuit p.1 1 :=
  (Circuit.wiring nandSignature (fun _ : Fin 1 => Fin.last p.1)).comp
    ((adder p.1).comp (Circuit.wiring nandSignature (comparisonInputs p)))

theorem comparator_size_le (p : ℕ × ℕ) :
    (comparator p).size ≤ 3 * p.1 ^ 2 + 10 * p.1 := by
  simpa [comparator] using adder_size_le p.1

theorem comparator_depth_le (p : ℕ × ℕ) :
    (comparator p).depth ≤ 2 * Nat.clog 2 p.1 + 6 := by
  unfold comparator NandCircuit.depth
  refine (program_depth_comp_le _ _).trans ?_
  rw [program_depth_wiring, Nat.zero_add]
  refine (program_depth_comp_le _ _).trans ?_
  rw [program_depth_wiring, Nat.add_zero]
  exact adder_depth_le p.1

private theorem comparison_inputs_eval (u threshold a : ℕ) :
    Fin.append (bitsOf u a) ![false, true] ∘ comparisonInputs (u, threshold) =
      Fin.append (Fin.append (bitsOf u a) (bitsOf u (2 ^ u - threshold))) ![false, true] := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      simp only [Function.comp_apply, comparisonInputs, Fin.addCases_left, Fin.append_left]
    | right i =>
      simp only [Function.comp_apply, comparisonInputs, Fin.addCases_left, Fin.addCases_right,
        nand_input_const, Fin.append_right, Fin.append_left, bitsOf]
  | right i =>
    simp only [Function.comp_apply, comparisonInputs, Fin.addCases_right, Fin.append_right]

private theorem top_bit_eq_decide (u a : ℕ) (ha : a < 2 ^ u * 2) :
    a.testBit u = decide (2 ^ u ≤ a) := by
  have hdiv : a / 2 ^ u < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u)).mpr (by simpa [Nat.mul_comm] using ha)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hdiv]
  have hiff : a / 2 ^ u = 1 ↔ 2 ^ u ≤ a := by
    nth_rw 2 [← Nat.one_mul (2 ^ u)]
    rw [← Nat.le_div_iff_mul_le (Nat.two_pow_pos u)]
    omega
  simp only [hiff]

theorem comparator_eval (u threshold a : ℕ)
    (hpos : 1 ≤ threshold) (hle : threshold ≤ 2 ^ u) (ha : a < 2 ^ u) :
    (comparator (u, threshold)).eval (bitsOf u a) 0 = decide (threshold ≤ a) := by
  unfold comparator NandCircuit.eval
  simp only [Circuit.eval_comp, Circuit.eval_wiring, comparison_inputs_eval, Function.comp_apply]
  change (adder u).eval (Fin.append (bitsOf u a) (bitsOf u (2 ^ u - threshold))) (Fin.last u) = _
  rw [adder_eval u _ _ ha (by omega)]
  have hsum : a + (2 ^ u - threshold) < 2 ^ u * 2 := by omega
  change (a + (2 ^ u - threshold)).testBit u = _
  rw [top_bit_eq_decide u _ hsum]
  have hiff : 2 ^ u ≤ a + (2 ^ u - threshold) ↔ threshold ≤ a := by omega
  simp only [hiff]

end LevelledHE.Lib.Arith

end
