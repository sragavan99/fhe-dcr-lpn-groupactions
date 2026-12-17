module

public import LevelledHE.Lib.Arith.Adder

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits Arith

/-- Nine NAND gates implement one full-adder stage. The third input is the incoming carry. -/
private def fullAdder : Circuit nandSignature 3 2 where
  program := ((((((((Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 1]⟩).gate
    ⟨NandOp.nand, ![.input 0, .gate 0]⟩).gate ⟨NandOp.nand, ![.input 1, .gate 0]⟩).gate
    ⟨NandOp.nand, ![.gate 1, .gate 2]⟩).gate ⟨NandOp.nand, ![.gate 3, .input 2]⟩).gate
    ⟨NandOp.nand, ![.gate 3, .gate 4]⟩).gate ⟨NandOp.nand, ![.input 2, .gate 4]⟩).gate
    ⟨NandOp.nand, ![.gate 5, .gate 6]⟩).gate ⟨NandOp.nand, ![.gate 0, .gate 4]⟩
  outputs := ![.gate 7, .gate 8]

private theorem fullAdder_size : fullAdder.size = 9 := rfl

private theorem fullAdder_eval (a b c : Bool) :
    fullAdder.eval nandInterpretation ![a, b, c] =
      ![(a ^^ b) ^^ c, (a && b) || ((a ^^ b) && c)] := by
  funext i
  cases a <;> cases b <;> cases c <;> fin_cases i <;> decide

/-- Keep the lower sums and use the old carry and the next two digits to produce
the new sum bit and carry. -/
private def rippleStep (j : ℕ) : Circuit nandSignature ((j + 1) + 2) (j + 2) :=
  (Circuit.wiring nandSignature (Fin.castAdd 2 ∘ Fin.castAdd 1)).append
    (fullAdder.comp (Circuit.wiring nandSignature
      ![Fin.natAdd (j + 1) 0, Fin.natAdd (j + 1) 1, Fin.castAdd 2 (Fin.last j)]))

private theorem rippleStep_size (j : ℕ) : (rippleStep j).size = 9 := by
  simp [rippleStep, fullAdder_size]

private theorem rippleStep_eval (j : ℕ) (s : Fin j → Bool) (a b c : Bool) :
    (rippleStep j).eval nandInterpretation (Fin.append (Fin.append s (fun _ : Fin 1 => c)) ![a,b]) =
      Fin.append s ![(a ^^ b) ^^ c, (a && b) || ((a ^^ b) && c)] := by
  have hlast : Fin.last j = Fin.natAdd j (0 : Fin 1) := rfl
  have hWire :
      (Fin.append (Fin.append s (fun _ : Fin 1 => c)) ![a,b]) ∘
        ![Fin.natAdd (j + 1) (0 : Fin 2), Fin.natAdd (j + 1) (1 : Fin 2), Fin.castAdd 2 (Fin.last j)] =
        ![a, b, c] := by
    funext i
    fin_cases i <;> simp [hlast]
  simp only [rippleStep, Circuit.eval_append, Circuit.eval_wiring, Circuit.eval_comp, hWire, fullAdder_eval]
  congr 1
  funext i
  simp only [Function.comp_apply, Fin.append_left]

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  exact hi.imp Fin.ext Fin.ext

/-- Linear-gate ripple prefix with all original inputs shared. -/
private def ripplePrefix (w : ℕ) : (j : ℕ) → j ≤ w → NandCircuit (w + w) (j + 1)
  | 0, _ => Circuit.wiring nandSignature (fun _ => constWire (w + w) false)
  | j + 1, h => (rippleStep j).comp
      ((ripplePrefix w j (by omega)).append (Circuit.wiring nandSignature
        ![Fin.castAdd 2 (Fin.castAdd w ⟨j, by omega⟩),
          Fin.castAdd 2 (Fin.natAdd w ⟨j, by omega⟩)]))

private theorem ripplePrefix_size (w j : ℕ) (hj : j ≤ w) :
    (ripplePrefix w j hj).size = 9 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [ripplePrefix, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      Nat.add_zero, rippleStep_size, ih]
    omega

private theorem ripplePrefix_eval (w j x y : ℕ) (hj : j ≤ w) :
    (ripplePrefix w j hj).eval (Fin.append (bitsOf w x) (bitsOf w y)) =
      Fin.append (fun i : Fin j => sumBit x y i) (fun _ : Fin 1 => carryBit x y j) := by
  induction j with
  | zero =>
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    have hz : (0 : Fin (0 + 1)) = Fin.natAdd 0 (0 : Fin 1) := rfl
    rw [hz, Fin.append_right]
    simp [NandCircuit.eval, ripplePrefix, constWire, carryBit]
  | succ j ih =>
    have ih' := ih (by omega)
    unfold NandCircuit.eval at ih' ⊢
    rw [ripplePrefix, Circuit.eval_comp, Circuit.eval_append, ih']
    have hWire :
        (Circuit.wiring nandSignature
          ![Fin.castAdd 2 (Fin.castAdd w (⟨j, by omega⟩ : Fin w)),
            Fin.castAdd 2 (Fin.natAdd w (⟨j, by omega⟩ : Fin w))]).eval nandInterpretation
          (Fin.append (Fin.append (bitsOf w x) (bitsOf w y)) ![false,true]) =
          ![x.testBit j, y.testBit j] := by
      funext i
      rcases fin_two_cases i with rfl | rfl
      · simp only [Circuit.eval_wiring, Function.comp_apply, Matrix.cons_val_zero, Fin.append_left, bitsOf]
      · simp only [Circuit.eval_wiring, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Fin.append_left, Fin.append_right, bitsOf]
    rw [hWire, rippleStep_eval]
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      have hi : Fin.castAdd 2 i = Fin.castAdd 1 (Fin.castAdd 1 i) := rfl
      rw [hi, Fin.append_left]
      rfl
    | right i =>
      rw [Fin.append_right]
      rcases fin_two_cases i with rfl | rfl
      · have hi : Fin.natAdd j (0 : Fin 2) = Fin.castAdd 1 (Fin.last j) := by
          apply Fin.ext
          simp
        rw [hi, Fin.append_left]
        rfl
      · have hi : Fin.natAdd j (1 : Fin 2) = Fin.natAdd (j + 1) (0 : Fin 1) := by
          apply Fin.ext
          simp
        rw [hi, Fin.append_right]
        rfl

/-- The ripple variant of Part I's `Arith.adder` for linear gate count. -/
@[no_expose] def rippleAdder (w : ℕ) : NandCircuit (w + w) (w + 1) :=
  ripplePrefix w w le_rfl

theorem rippleAdder_size (w : ℕ) : (rippleAdder w).size = 9 * w :=
  ripplePrefix_size w w le_rfl

theorem rippleAdder_eval (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (rippleAdder w).eval (Fin.append (bitsOf w x) (bitsOf w y)) = bitsOf (w + 1) (x + y) :=
  (ripplePrefix_eval w w x y le_rfl).trans (sum_bits_eq x y w hx hy)

end LevelledHE.Lib.SESecurity

end
