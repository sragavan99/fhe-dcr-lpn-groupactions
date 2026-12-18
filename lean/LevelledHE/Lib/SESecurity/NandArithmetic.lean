module

public import LevelledHE.Lib.SESecurity.Ripple

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits Arith

/-- Wire data and the two shared NAND constants into the next operation. -/
def nandWiring {n k : ℕ} (select : Fin k → Fin n ⊕ Bool) : NandCircuit n k :=
  Circuit.wiring nandSignature fun i => (select i).elim (Fin.castAdd 2) (constWire n)

@[simp] theorem nandWiring_size {n k : ℕ} (select : Fin k → Fin n ⊕ Bool) :
    (nandWiring select).size = 0 := rfl

@[simp] theorem nandWiring_eval {n k : ℕ} (select : Fin k → Fin n ⊕ Bool) (x : Fin n → Bool) :
    (nandWiring select).eval x = fun i => (select i).elim x id := by
  funext i
  simp only [nandWiring, NandCircuit.eval, Circuit.eval_wiring, Function.comp_apply]
  cases select i <;> simp

/-- Compose two arithmetic blocks, passing the shared constants through by wiring. -/
def nandComp {n m k : ℕ} (C : NandCircuit m k) (A : NandCircuit n m) : NandCircuit n k :=
  C.comp (A.append (Circuit.wiring nandSignature (Fin.natAdd n)))

@[simp] theorem nandComp_size {n m k : ℕ} (C : NandCircuit m k) (A : NandCircuit n m) :
    (nandComp C A).size = A.size + C.size := by simp [nandComp]

@[simp] theorem nandComp_eval {n m k : ℕ} (C : NandCircuit m k) (A : NandCircuit n m)
    (x : Fin n → Bool) : (nandComp C A).eval x = C.eval (A.eval x) := by
  simp [nandComp, NandCircuit.eval, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    Function.comp_def]

/-- Apply a wiring projection to a block's outputs. -/
def nandProject {n m k : ℕ} (C : NandCircuit n m) (select : Fin k → Fin m) : NandCircuit n k :=
  (Circuit.wiring nandSignature select).comp C

@[simp] theorem nandProject_size {n m k : ℕ} (C : NandCircuit n m) (select : Fin k → Fin m) :
    (nandProject C select).size = C.size := by simp [nandProject]

@[simp] theorem nandProject_eval {n m k : ℕ} (C : NandCircuit n m) (select : Fin k → Fin m)
    (x : Fin n → Bool) : (nandProject C select).eval x = C.eval x ∘ select := by
  simp [nandProject, NandCircuit.eval, Circuit.eval_comp]

@[simp] theorem nandAppend_eval {n m k : ℕ} (C : NandCircuit n m) (A : NandCircuit n k)
    (x : Fin n → Bool) : NandCircuit.eval (C.append A) x = Fin.append (C.eval x) (A.eval x) := by
  simp [NandCircuit.eval, Circuit.eval_append]

/-- Low-word addition via the ripple adder, with its last output discarded. -/
def lowAdder (w : ℕ) : NandCircuit (w + w) w :=
  nandProject (rippleAdder w) Fin.castSucc

@[simp] theorem lowAdder_size (w : ℕ) : (lowAdder w).size = 9 * w := by
  simp [lowAdder, rippleAdder_size]

theorem lowAdder_eval (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (lowAdder w).eval (Fin.append (bitsOf w x) (bitsOf w y)) = bitsOf w (x + y) := by
  rw [lowAdder, nandProject_eval, rippleAdder_eval _ _ _ hx hy]
  rfl

private def nandNot (w : ℕ) : NandCircuit w w :=
  gateLayer (nandGate 0 1) fun i _ => Fin.castAdd 2 i

private theorem nandNot_size (w : ℕ) : (nandNot w).size = w := by simp [nandNot]

private theorem nandNot_eval (w : ℕ) (x : Fin w → Bool) :
    (nandNot w).eval x = fun i => !(x i) := by
  funext i
  simp [nandNot, NandCircuit.eval]

private def nandConstant (n k value : ℕ) : NandCircuit n k :=
  nandWiring (fun i => Sum.inr (value.testBit i))

private theorem nandConstant_eval (n k value : ℕ) (x : Fin n → Bool) :
    (nandConstant n k value).eval x = bitsOf k value := by
  rw [nandConstant, nandWiring_eval]
  rfl

private def subtractInputs (w : ℕ) : NandCircuit (w + w) ((w + 1) + (w + 1)) :=
  let left : NandCircuit (w + w) (w + 1) :=
    nandWiring (Fin.addCases (Sum.inl ∘ Fin.castAdd w) fun _ => Sum.inr false)
  let right : NandCircuit (w + w) (w + 1) :=
    nandWiring (Fin.addCases (Sum.inl ∘ Fin.natAdd w) fun _ => Sum.inr false)
  left.append (nandComp (nandNot (w + 1)) right)

private theorem subtractInputs_eval (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (subtractInputs w).eval (Fin.append (bitsOf w x) (bitsOf w y)) =
      Fin.append (bitsOf (w + 1) x) (bitsOf (w + 1) (2 ^ (w + 1) - 1 - y)) := by
  have hExtend (a : ℕ) (ha : a < 2 ^ w) :
      Fin.append (bitsOf w a) (fun _ : Fin 1 => false) = bitsOf (w + 1) a := by
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; rfl
    | right i =>
      rw [Fin.append_right]
      have hi : i.val = 0 := by omega
      simpa only [bitsOf, Fin.val_natAdd, hi, Nat.add_zero] using (Nat.testBit_lt_two_pow ha).symm
  have hLeft : ∀ i : Fin (w + 1),
      ((show Fin (w + 1) → Fin (w + w) ⊕ Bool from
        Fin.addCases (Sum.inl ∘ Fin.castAdd w) (fun _ : Fin 1 => Sum.inr false)) i).elim
        (Fin.append (bitsOf w x) (bitsOf w y)) id = bitsOf (w + 1) x i := by
    intro i
    rw [← hExtend x hx]
    induction i using Fin.addCases with
    | left i => simp
    | right i => simp
  have hRight : ∀ i : Fin (w + 1),
      ((show Fin (w + 1) → Fin (w + w) ⊕ Bool from
        Fin.addCases (Sum.inl ∘ Fin.natAdd w) (fun _ : Fin 1 => Sum.inr false)) i).elim
        (Fin.append (bitsOf w x) (bitsOf w y)) id = bitsOf (w + 1) y i := by
    intro i
    rw [← hExtend y hy]
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left, Function.comp_apply, Sum.elim_inl, Fin.append_left, Fin.append_right]
    | right i => simp
  simp only [subtractInputs, nandAppend_eval, nandComp_eval, nandWiring_eval, nandNot_eval,
    hLeft, hRight]
  congr 1
  funext i
  have hY : y < 2 ^ (w + 1) := hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  change (!(y.testBit i)) = (2 ^ (w + 1) - 1 - y).testBit i
  rw [show 2 ^ (w + 1) - 1 - y = 2 ^ (w + 1) - (y + 1) by omega,
    Nat.testBit_two_pow_sub_succ hY, decide_eq_true i.isLt, Bool.true_and]

/-- The signed `w+1`-bit difference computed by complementing the zero-extended
subtrahend and adding one. -/
@[no_expose] def wordSubtract (w : ℕ) : NandCircuit (w + w) (w + 1) :=
  let sum :=  nandComp (lowAdder (w + 1)) (subtractInputs w)
  nandComp (lowAdder (w + 1)) (sum.append (nandConstant (w + w) (w + 1) 1))

@[simp] theorem wordSubtract_size (w : ℕ) : (wordSubtract w).size = 19 * (w + 1) := by
  simp [wordSubtract, subtractInputs, nandConstant, nandNot_size]
  omega

theorem wordSubtract_eval (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (wordSubtract w).eval (Fin.append (bitsOf w x) (bitsOf w y)) =
      bitsOf (w + 1) (x + 2 ^ (w + 1) - y) := by
  let v := w + 1
  let q := 2 ^ v - 1 - y
  let s := (x + q) % 2 ^ v
  have hv : 0 < 2 ^ v := Nat.two_pow_pos v
  have hy' : y < 2 ^ v := hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hx' : x < 2 ^ v := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : q < 2 ^ v := by dsimp only [q]; omega
  have hOne : 1 < 2 ^ v := Nat.one_lt_two_pow (by omega)
  simp only [wordSubtract, nandComp_eval, nandAppend_eval, nandConstant_eval, subtractInputs_eval w x y hx hy]
  change (lowAdder v).eval
    (Fin.append ((lowAdder v).eval (Fin.append (bitsOf v x) (bitsOf v q))) (bitsOf v 1)) = _
  rw [lowAdder_eval _ _ _ hx' hq, ← bits_of_mod_two_pow v (x + q)]
  change (lowAdder v).eval (Fin.append (bitsOf v s) (bitsOf v 1)) = _
  rw [lowAdder_eval _ _ _ (Nat.mod_lt _ hv) hOne,
    ← bits_of_mod_two_pow v (s + 1), ← bits_of_mod_two_pow v (x + 2 ^ v - y)]
  congr 1
  have hsum : x + q + 1 = x + 2 ^ v - y := by dsimp only [q]; omega
  rw [← hsum, Nat.add_mod (x + q) 1, Nat.mod_eq_of_lt hOne]

/-- The most significant bit of the extended difference is the borrow bit. -/
theorem wordSubtract_signBit (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (x + 2 ^ (w + 1) - y).testBit w = decide (x < y) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ]
  by_cases h : x < y
  · have hd : (x + 2 ^ w * 2 - y) / 2 ^ w = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [h, hd]
  · have hd : (x + 2 ^ w * 2 - y) / 2 ^ w = 2 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [h, hd]

/-- The sign bit of the extended difference compares the unsigned operands. -/
def wordCompare (w : ℕ) : NandCircuit (w + w) 1 :=
  nandProject (wordSubtract w) (fun _ => Fin.last w)

@[simp] theorem wordCompare_size (w : ℕ) : (wordCompare w).size = 19 * (w + 1) := by
  simp [wordCompare]

theorem wordCompare_eval (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (wordCompare w).eval (Fin.append (bitsOf w x) (bitsOf w y)) 0 = decide (x < y) := by
  rw [wordCompare, nandProject_eval, wordSubtract_eval _ _ _ hx hy]
  exact wordSubtract_signBit w x y hx hy

private def chooseGate : Circuit nandSignature 3 1 where
  program := (((Program.empty.gate ⟨NandOp.nand, ![.input 2, .input 2]⟩).gate
    ⟨NandOp.nand, ![.input 0, .gate 0]⟩).gate ⟨NandOp.nand, ![.input 1, .input 2]⟩).gate
    ⟨NandOp.nand, ![.gate 1, .gate 2]⟩
  outputs := ![.gate 3]

private theorem chooseGate_eval (x y b : Bool) :
    chooseGate.eval nandInterpretation ![x, y, b] 0 = if b then y else x := by
  cases x <;> cases y <;> cases b <;> decide

private def chooseInputs (w : ℕ) (i : Fin w) : Fin 3 → Fin (w + (w + 1)) ⊕ Bool :=
  ![Sum.inl (Fin.castAdd (w + 1) i), Sum.inl (Fin.natAdd w (Fin.castAdd 1 i)),
    Sum.inl (Fin.natAdd w (Fin.natAdd w (0 : Fin 1)))]

/-- Select a word with a single shared control bit. -/
@[no_expose] def wordSelect (w : ℕ) : NandCircuit (w + (w + 1)) w :=
  Circuit.pi fun i : Fin w => chooseGate.comp (nandWiring (chooseInputs w i))

@[simp] theorem wordSelect_size (w : ℕ) : (wordSelect w).size = 4 * w := by
  have h : chooseGate.size = 4 := rfl
  simp only [wordSelect, Circuit.size_pi, Circuit.size_comp, nandWiring_size, Nat.zero_add, h]
  simp [Nat.mul_comm]

theorem wordSelect_eval (w : ℕ) (x y : Fin w → Bool) (b : Bool) :
    (wordSelect w).eval (Fin.append x (Fin.append y (fun _ => b))) = if b then y else x := by
  funext i
  simp only [wordSelect, NandCircuit.eval, Circuit.eval_pi, Circuit.eval_comp]
  have hx : (nandWiring (chooseInputs w i)).eval (Fin.append x (Fin.append y (fun _ => b))) =
      ![x i, y i, b] := by
    rw [nandWiring_eval]
    funext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
      have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      exact h.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext)
    rcases hj with rfl | rfl | rfl <;> simp [chooseInputs]
  change chooseGate.eval nandInterpretation
    ((nandWiring (chooseInputs w i)).eval (Fin.append x (Fin.append y (fun _ => b)))) 0 = _
  rw [hx, chooseGate_eval]
  cases b <;> rfl

end LevelledHE.Lib.SESecurity

end
