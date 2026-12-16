module

public import LevelledHE.Lib.Arith.SumTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The schoolbook multiplier adds its shifted rows in a balanced tree. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib.Circuits
open LevelledHE.Lib.DecCircuit (program_depth_comp_le program_depth_parallel_le
  program_depth_pi_le)

variable {u : ℕ}

/-- Inputs of the AND computing bit `j` in shifted row `i`. -/
def rowBitInputs (i j : Fin u) : Fin 2 → Fin (u + u + 2) :=
  ![Fin.castAdd 2 (Fin.castAdd u i), ⟨u + (j.val - i.val), by omega⟩]

/-- A bit below its row's shift is zero. Each other bit is a conjunction. -/
def rowBit (i j : Fin u) : Circuit nandSignature (u + u + 2) 1 :=
  if i.val ≤ j.val then andGate.comp (Circuit.wiring nandSignature (rowBitInputs i j))
  else Circuit.wiring nandSignature (fun _ => constWire (u + u) false)

theorem row_bit_size_le (i j : Fin u) : (rowBit i j).size ≤ 2 := by
  unfold rowBit
  split <;> simp

theorem row_bit_depth_le (i j : Fin u) : (rowBit i j).program.depth ≤ 2 := by
  by_cases h : i.val ≤ j.val
  · rw [rowBit, ite_eq_left h]
    simpa only [program_depth_wiring, and_gate_program_depth, Nat.add_zero] using
      program_depth_comp_le andGate (Circuit.wiring nandSignature (rowBitInputs i j))
  · rw [rowBit, ite_eq_right h, program_depth_wiring]
    exact Nat.zero_le _

/-- A shifted row of the multiplication, padded by the two constants. -/
def productRow (i : Fin u) : Circuit nandSignature (u + u + 2) (u + 2) :=
  (Circuit.pi (rowBit i)).append (Circuit.wiring nandSignature (Fin.natAdd (u + u)))

theorem product_row_size_le (i : Fin u) : (productRow i).size ≤ 2 * u := by
  rw [productRow, Circuit.size_append, Circuit.size_wiring, Nat.add_zero, Circuit.size_pi,
    Nat.mul_comm 2 u]
  calc
    _ ≤ ∑ _ : Fin u, 2 := Finset.sum_le_sum fun j _ => row_bit_size_le i j
    _ = u * 2 := by simp

theorem product_row_depth_le (i : Fin u) : (productRow i).program.depth ≤ 2 := by
  unfold productRow
  exact (program_depth_parallel_le _ _).trans
    (max_le (program_depth_pi_le _ (row_bit_depth_le i)) (by simp))

/-- The natural number in a row before truncation to the low `u` bits. -/
def productRowValue (a b : ℕ) (i : Fin u) : ℕ :=
  (a.testBit i).toNat * b * 2 ^ (i : ℕ)

private theorem row_bit_eval (a b : ℕ) (i j : Fin u) :
    (rowBit i j).eval nandInterpretation
        (Fin.append (Fin.append (bitsOf u a) (bitsOf u b)) ![false, true]) 0 =
      (productRowValue a b i).testBit j := by
  have hshift : (productRowValue a b i).testBit j =
      (decide (i.val ≤ j.val) && (a.testBit i && b.testBit (j.val - i.val))) := by
    unfold productRowValue
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    cases a.testBit i <;> simp
  rw [hshift]
  unfold rowBit
  split_ifs with hj
  · have hright : (⟨u + (j.val - i.val), by omega⟩ : Fin (u + u + 2)) =
        Fin.castAdd 2 (Fin.natAdd u ⟨j.val - i.val, by omega⟩) := rfl
    rw [Circuit.eval_comp, and_gate_eval, Circuit.eval_wiring]
    change
      (Fin.append (Fin.append (bitsOf u a) (bitsOf u b)) ![false, true]
          (Fin.castAdd 2 (Fin.castAdd u i)) &&
        Fin.append (Fin.append (bitsOf u a) (bitsOf u b)) ![false, true]
          (⟨u + (j.val - i.val), by omega⟩ : Fin (u + u + 2))) = _
    rw [hright]
    simp only [Fin.append_left, Fin.append_right, bitsOf, hj, decide_true,
      Bool.true_and]
  · simp [hj]

theorem product_row_eval (a b : ℕ) (i : Fin u) :
    (productRow i).eval nandInterpretation
        (Fin.append (Fin.append (bitsOf u a) (bitsOf u b)) ![false, true]) =
      paddedBits u (productRowValue a b i) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    simpa only [productRow, Circuit.eval_append, Fin.append_left, Circuit.eval_pi, paddedBits,
      bitsOf] using row_bit_eval a b i j
  | right j =>
    simp [productRow, paddedBits]

theorem product_row_sum (a b : ℕ) (ha : a < 2 ^ u) :
    ((List.finRange u).map (productRowValue a b)).sum = a * b := by
  have hbits : (Nat.ofBits fun i : Fin u => a.testBit i) = a := by
    rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ha]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  calc
    _ = (∑ i : Fin u, (a.testBit i).toNat * 2 ^ (i : ℕ)) * b := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by unfold productRowValue; ac_rfl
    _ = a * b := by rw [sum_bit_weights, hbits]

/-- The schoolbook circuit, with the constant wires dropped from its output. -/
def multiplier (A : NandCircuit (u + u) (u + 1)) : NandCircuit (u + u) u :=
  (Circuit.wiring nandSignature (Fin.castAdd 2)).comp
    (Circuit.balanced (paddedAdd A) (paddedZero (u + u) u) ((List.finRange u).map productRow))

theorem multiplier_size_le (A : NandCircuit (u + u) (u + 1)) (hu : 8 ≤ u)
    (hA : A.size ≤ 3 * u ^ 2 + 10 * u) :
    (multiplier A).size ≤ 4 * u ^ 3 := by
  have hne : (List.finRange u).map productRow ≠ [] := by
    simp
    omega
  unfold multiplier
  rw [Circuit.size_comp, Circuit.size_wiring, Nat.add_zero, Circuit.size_balanced _ _ hne]
  simp only [List.length_map, List.length_finRange, padded_add_size, List.map_map]
  have hrows : ((List.finRange u).map (Circuit.size ∘ productRow)).sum ≤ u * (2 * u) := by
    calc
      _ ≤ ((List.finRange u).map fun _ => 2 * u).sum :=
        List.sum_le_sum fun i _ => product_row_size_le i
      _ = _ := by simp
  refine (Nat.add_le_add hrows (Nat.mul_le_mul_left _ hA)).trans ?_
  rcases lt_or_ge u 9 with h | h
  · have hu8 : u = 8 := by omega
    subst u
    decide
  · have hm := congrArg (fun v : ℕ => v * (3 * u ^ 2 + 10 * u))
      (show u - 1 + 1 = u by omega)
    simp only [Nat.add_mul, one_mul] at hm
    have hcube : 9 * u ^ 2 ≤ u ^ 3 := by
      calc
        _ ≤ u * u ^ 2 := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    nlinarith only [hm, hcube]

theorem multiplier_depth_le (A : NandCircuit (u + u) (u + 1))
    (hA : A.depth ≤ 2 * Nat.clog 2 u + 6) :
    (multiplier A).depth ≤ 2 + Nat.clog 2 u * (2 * Nat.clog 2 u + 6) := by
  unfold multiplier NandCircuit.depth
  refine (program_depth_comp_le _ _).trans ?_
  rw [program_depth_wiring, Nat.zero_add, Nat.mul_comm (Nat.clog 2 u)]
  have htree := program_depth_balanced_le (paddedAdd A) (paddedZero (u + u) u)
    (d := 2) (leaves := (List.finRange u).map productRow)
    (fun c hc => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact product_row_depth_le i)
    (fun _ => by simp [paddedZero])
  rw [List.length_map, List.length_finRange] at htree
  exact htree.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    ((padded_add_depth_le A).trans hA)) _)

theorem multiplier_eval (A : NandCircuit (u + u) (u + 1))
    (hA : ∀ a b : ℕ, a < 2 ^ u → b < 2 ^ u →
      A.eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf (u + 1) (a + b))
    (a b : ℕ) (ha : a < 2 ^ u) :
    (multiplier A).eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf u (a * b % 2 ^ u) := by
  unfold multiplier NandCircuit.eval
  rw [Circuit.eval_comp, add_tree_eval A hA _ _ (List.finRange u) _ (productRowValue a b)
    (padded_zero_eval _ _ _) (fun i _ => product_row_eval a b i),
    product_row_sum a b ha, bits_of_mod_two_pow]
  funext j
  simp [paddedBits]

end LevelledHE.Lib.Arith

end
