module

public import LevelledHE.Lib.Arith.BinaryAddition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Carry lookahead with one balanced generate-and-propagate tree for each prefix. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib.Circuits
open LevelledHE.Lib.DecCircuit (program_depth_comp_le program_depth_parallel_le
  program_depth_pi_le)

variable {u : ℕ}

/-- Read one bit from each of the two input words. -/
def addBitInputs (i : Fin u) : Fin 2 → Fin (u + u + 2) :=
  ![Fin.castAdd 2 (Fin.castAdd u i), Fin.castAdd 2 (Fin.natAdd u i)]

/-- The first stage computes the propagate bits, the generate bits, and the constant wires. -/
def generatePropagate (u : ℕ) : Circuit nandSignature (u + u + 2) (u + u + 2) :=
  ((gateLayer xorGate addBitInputs).append (gateLayer andGate addBitInputs)).append
    (Circuit.wiring nandSignature (Fin.natAdd (u + u)))

private def gpValues (u a b : ℕ) : Fin (u + u + 2) → Bool :=
  Fin.append (Fin.append (fun i : Fin u => propagateBit a b i) (fun i : Fin u => generateBit a b i))
    ![false, true]

private theorem gp_stage_eval (u a b : ℕ) :
    (generatePropagate u).eval nandInterpretation
      (Fin.append (Fin.append (bitsOf u a) (bitsOf u b)) ![false, true]) = gpValues u a b := by
  funext i
  unfold generatePropagate gpValues
  simp only [Circuit.eval_append]
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, gate_layer_eval, xor_gate_eval, Function.comp_apply, addBitInputs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_right, bitsOf, propagateBit]
    | right i =>
      simp only [Fin.append_right, gate_layer_eval, and_gate_eval, Function.comp_apply,
        addBitInputs, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_left, bitsOf, generateBit]
  | right i =>
    simp only [Fin.append_right, Circuit.eval_wiring, Function.comp_apply]

private theorem gp_stage_size (u : ℕ) : (generatePropagate u).size = 6 * u := by
  simp [generatePropagate]
  omega

private theorem gp_stage_depth (u : ℕ) : (generatePropagate u).program.depth ≤ 3 := by
  unfold generatePropagate
  apply (program_depth_parallel_le _ _).trans
  refine max_le ((program_depth_parallel_le _ _).trans (max_le ?_ ?_)) (by simp)
  · simpa only [xor_gate_program_depth] using gate_layer_program_depth_le xorGate addBitInputs
  · exact (gate_layer_program_depth_le andGate addBitInputs).trans (by decide)

/-- Merge a lower and a higher interval in two NAND levels, in the order
`(generateLow, propagateLow, generateHigh, propagateHigh)`. -/
def carryMerge : Circuit nandSignature (2 + 2) 2 where
  program := ((((Program.empty.gate ⟨NandOp.nand, ![.input 2, .input 2]⟩).gate
    ⟨NandOp.nand, ![.input 3, .input 0]⟩).gate ⟨NandOp.nand, ![.gate 0, .gate 1]⟩).gate
    ⟨NandOp.nand, ![.input 3, .input 1]⟩).gate ⟨NandOp.nand, ![.gate 3, .gate 3]⟩
  outputs := ![.gate 2, .gate 4]

@[simp] theorem carry_merge_size : carryMerge.size = 5 := rfl

@[simp] theorem carry_merge_depth : carryMerge.program.depth = 2 := by decide

private def carryTransfer (gp : Fin 2 → Bool) (c : Bool) : Bool := gp 0 || (gp 1 && c)

private theorem carry_merge_transfer (lo hi : Fin 2 → Bool) (c : Bool) :
    carryTransfer (carryMerge.eval nandInterpretation (Fin.append lo hi)) c =
      carryTransfer hi (carryTransfer lo c) := by
  change ((!(!(hi 0 && hi 0) && !(hi 1 && lo 0))) ||
      ((!(!(hi 1 && lo 1) && !(hi 1 && lo 1))) && c)) =
    (hi 0 || (hi 1 && (lo 0 || (lo 1 && c))))
  cases lo 0 <;> cases lo 1 <;> cases hi 0 <;> cases hi 1 <;> cases c <;> rfl

/-- The empty prefix transmits its carry unchanged, using the two constants. -/
def carryUnit (u : ℕ) : Circuit nandSignature (u + u + 2) 2 :=
  Circuit.wiring nandSignature (Fin.natAdd (u + u))

/-- The generate and propagate wires representing a single-bit interval. -/
def carryLeaf (i : Fin u) : Circuit nandSignature (u + u + 2) 2 :=
  Circuit.wiring nandSignature ![Fin.castAdd 2 (Fin.natAdd u i), Fin.castAdd 2 (Fin.castAdd u i)]

/-- The incoming carry after the first `j` positions, from the generate output of a tree. -/
def carryCircuit (j : Fin (u + 1)) : Circuit nandSignature (u + u + 2) 1 :=
  (Circuit.wiring nandSignature (fun _ : Fin 1 => 0 : Fin 1 → Fin 2)).comp
    (Circuit.balanced carryMerge (carryUnit u) (((List.finRange u).take j.val).map carryLeaf))

private theorem carry_fold (u a b j : ℕ) (hj : j ≤ u) :
    ((List.finRange u).take j).foldl
        (fun c (i : Fin u) => generateBit a b i || (propagateBit a b i && c)) false =
      carryBit a b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < (List.finRange u).length := by simpa using hj
    rw [List.take_succ_eq_append_getElem hj', List.foldl_append, ih (by omega)]
    simp [carryBit]

private theorem carry_tree_transfer (unit : Circuit nandSignature (u + u + 2) 2)
    (L : List (Circuit nandSignature (u + u + 2) 2)) (x : Fin (u + u + 2) → Bool)
    (hunit : ∀ c, carryTransfer (unit.eval nandInterpretation x) c = c) :
    ∀ c, carryTransfer ((Circuit.balanced carryMerge unit L).eval nandInterpretation x) c =
      L.foldl (fun c C => carryTransfer (C.eval nandInterpretation x) c) c := by
  rw [Circuit.eval_balanced]
  refine List.balancedFold_induction
    (p := fun L z => ∀ c, carryTransfer z c =
      L.foldl (fun c C => carryTransfer (C.eval nandInterpretation x) c) c)
    hunit (fun _ _ => rfl) ?_ L
  intro l₁ l₂ z₁ z₂ _ _ h₁ h₂ c
  rw [carry_merge_transfer, h₁, h₂, List.foldl_append]

private theorem carry_unit_transfer (u a b : ℕ) (c : Bool) :
    carryTransfer ((carryUnit u).eval nandInterpretation (gpValues u a b)) c = c := by
  simp [carryTransfer, carryUnit, gpValues]

private theorem carry_leaf_transfer (a b : ℕ) (i : Fin u) (c : Bool) :
    carryTransfer ((carryLeaf i).eval nandInterpretation (gpValues u a b)) c =
      (generateBit a b i || (propagateBit a b i && c)) := by
  simp only [carryTransfer, carryLeaf, Circuit.eval_wiring, Function.comp_apply, gpValues,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_left, Fin.append_right]

private theorem carry_circuit_eval (a b : ℕ) (j : Fin (u + 1)) :
    (carryCircuit j).eval nandInterpretation (gpValues u a b) 0 = carryBit a b j := by
  let tree := Circuit.balanced carryMerge (carryUnit u)
    (((List.finRange u).take j.val).map carryLeaf)
  change ((Circuit.wiring nandSignature (fun _ : Fin 1 => (0 : Fin 2))).comp tree).eval
    nandInterpretation (gpValues u a b) 0 = _
  rw [Circuit.eval_comp, Circuit.eval_wiring]
  change tree.eval nandInterpretation (gpValues u a b) 0 = _
  have hz : carryTransfer (tree.eval nandInterpretation (gpValues u a b)) false =
      tree.eval nandInterpretation (gpValues u a b) 0 := by simp [carryTransfer]
  rw [← hz]
  unfold tree
  rw [carry_tree_transfer _ _ _ (carry_unit_transfer u a b), List.foldl_map]
  simp only [carry_leaf_transfer]
  exact carry_fold u a b j (by omega)

private theorem carry_leaves_length (j : Fin (u + 1)) :
    (((List.finRange u).take j.val).map carryLeaf).length = j.val := by
  simp [Nat.min_eq_left (show j.val ≤ u by omega)]

private theorem carry_circuit_size (j : Fin (u + 1)) :
    (carryCircuit j).size = (j.val - 1) * 5 := by
  unfold carryCircuit
  rw [Circuit.size_comp, Circuit.size_wiring, Nat.add_zero]
  by_cases h : (((List.finRange u).take j.val).map carryLeaf) = []
  · have hj : j.val = 0 := by
      rw [← carry_leaves_length j, h]
      rfl
    rw [h, hj]
    simp [Circuit.balanced, carryUnit]
  · rw [Circuit.size_balanced _ _ h, carry_leaves_length, carry_merge_size]
    simp [carryLeaf, Function.comp_def]

private theorem carry_circuit_depth (j : Fin (u + 1)) :
    (carryCircuit j).program.depth ≤ 2 * Nat.clog 2 u := by
  unfold carryCircuit
  refine (program_depth_comp_le _ _).trans ?_
  simp only [program_depth_wiring, Nat.zero_add]
  have h := program_depth_balanced_le carryMerge (carryUnit u) (d := 0)
    (leaves := ((List.finRange u).take j.val).map carryLeaf)
    (fun c hc => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact Nat.zero_le 0)
    (fun _ => Nat.zero_le 0)
  rw [carry_leaves_length, carry_merge_depth, Nat.zero_add] at h
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (by omega)))

/-- Pass the propagate bits through and calculate all prefix carries, including the final carry. -/
def carryStage (u : ℕ) : Circuit nandSignature (u + u + 2) (u + (u + 1)) :=
  (Circuit.wiring nandSignature (Fin.castAdd 2 ∘ Fin.castAdd u)).append
    (Circuit.pi (fun j : Fin (u + 1) => carryCircuit j))

private theorem carry_stage_eval (u a b : ℕ) :
    (carryStage u).eval nandInterpretation (gpValues u a b) =
      Fin.append (fun i : Fin u => propagateBit a b i) (fun j : Fin (u + 1) => carryBit a b j) := by
  unfold carryStage
  rw [Circuit.eval_append, Circuit.eval_pi]
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left, Circuit.eval_wiring, Function.comp_apply, gpValues]
  | right j =>
    simp only [Fin.append_right, carry_circuit_eval]

private theorem twice_pred_sum_le (u : ℕ) :
    2 * (∑ j : Fin (u + 1), (j.val - 1)) ≤ u ^ 2 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, Nat.add_sub_cancel]
    rw [Nat.mul_add]
    nlinarith only [ih]

private theorem carry_stage_size (u : ℕ) : (carryStage u).size ≤ 3 * u ^ 2 := by
  rw [carryStage, Circuit.size_append, Circuit.size_wiring, Nat.zero_add, Circuit.size_pi]
  simp only [carry_circuit_size, ← Finset.sum_mul]
  have hs := twice_pred_sum_le u
  have hmul := Nat.mul_le_mul_left 3 hs
  rw [← Nat.mul_assoc] at hmul
  simp only [Nat.reduceMul] at hmul
  omega

private theorem carry_stage_depth (u : ℕ) : (carryStage u).program.depth ≤ 2 * Nat.clog 2 u := by
  unfold carryStage
  exact (program_depth_parallel_le _ _).trans (max_le (by simp)
    (program_depth_pi_le _ carry_circuit_depth))

/-- Pair the propagate bit of a position with its incoming carry. -/
def sumBitInputs (i : Fin u) : Fin 2 → Fin (u + (u + 1)) :=
  ![Fin.castAdd (u + 1) i, Fin.natAdd u i.castSucc]

/-- The sum bits are XORs of the propagate bits with their incoming carries.
The last output is the final carry. -/
def sumStage (u : ℕ) : Circuit nandSignature (u + (u + 1)) (u + 1) :=
  (gateLayer xorGate sumBitInputs).append
    (Circuit.wiring nandSignature (fun _ : Fin 1 => Fin.natAdd u (Fin.last u)))

private theorem sum_stage_eval (u a b : ℕ) :
    (sumStage u).eval nandInterpretation
      (Fin.append (fun i : Fin u => propagateBit a b i) (fun j : Fin (u + 1) => carryBit a b j)) =
      Fin.append (fun i : Fin u => sumBit a b i) (fun _ : Fin 1 => carryBit a b u) := by
  funext i
  unfold sumStage
  rw [Circuit.eval_append]
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left, gate_layer_eval, xor_gate_eval, Function.comp_apply, sumBitInputs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_right, sumBit, Fin.val_castSucc]
  | right i =>
    simp only [Fin.append_right, Circuit.eval_wiring, Function.comp_apply, Fin.val_last]

private theorem sum_stage_size (u : ℕ) : (sumStage u).size = 4 * u := by
  simp [sumStage, Nat.mul_comm]

private theorem sum_stage_depth (u : ℕ) : (sumStage u).program.depth ≤ 3 := by
  have hx := gate_layer_program_depth_le xorGate (sumBitInputs (u := u))
  rw [xor_gate_program_depth] at hx
  exact (program_depth_parallel_le _ _).trans (max_le hx (by simp))

/-- The carry lookahead adder, with its full-width output. -/
def adder (u : ℕ) : NandCircuit (u + u) (u + 1) :=
  (sumStage u).comp ((carryStage u).comp (generatePropagate u))

theorem adder_size_le (u : ℕ) : (adder u).size ≤ 3 * u ^ 2 + 10 * u := by
  simp only [adder, Circuit.size_comp, sum_stage_size, gp_stage_size]
  have hc := carry_stage_size u
  omega

theorem adder_depth_le (u : ℕ) : (adder u).depth ≤ 2 * Nat.clog 2 u + 6 := by
  have hgp := gp_stage_depth u
  have hcs := carry_stage_depth u
  have hss := sum_stage_depth u
  have h₁ := program_depth_comp_le (carryStage u) (generatePropagate u)
  have h₂ := program_depth_comp_le (sumStage u) ((carryStage u).comp (generatePropagate u))
  change ((sumStage u).comp ((carryStage u).comp (generatePropagate u))).program.depth ≤ _
  omega

theorem adder_eval (u a b : ℕ) (ha : a < 2 ^ u) (hb : b < 2 ^ u) :
    (adder u).eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf (u + 1) (a + b) := by
  unfold adder NandCircuit.eval
  rw [Circuit.eval_comp, Circuit.eval_comp, gp_stage_eval, carry_stage_eval, sum_stage_eval,
    sum_bits_eq a b u ha hb]

end LevelledHE.Lib.Arith

end
