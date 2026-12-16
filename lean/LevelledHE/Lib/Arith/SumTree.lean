module

public import LevelledHE.Lib.Arith.CircuitTools

/-! Binary addition trees with the two constant wires passed through each node. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib.Circuits
open LevelledHE.Lib.DecCircuit (program_depth_comp_le program_depth_parallel_le)

variable {u n : ℕ}

/-- Truncating a natural number to its low `u` bits leaves its bit vector unchanged. -/
@[simp] theorem bits_of_mod_two_pow (u a : ℕ) : bitsOf u (a % 2 ^ u) = bitsOf u a := by
  funext i
  simp [bitsOf, Nat.testBit_mod_two_pow, i.isLt]

/-- A width-`u` binary number followed by the two NAND constants. -/
def paddedBits (u a : ℕ) : Fin (u + 2) → Bool :=
  Fin.append (bitsOf u a) ![false, true]

@[simp] theorem padded_bits_mod_two_pow (u a : ℕ) :
    paddedBits u (a % 2 ^ u) = paddedBits u a := by
  simp [paddedBits]

/-- The input map from two padded numbers to the adder, using the left copy of the constants. -/
def paddedAddInputs (u : ℕ) : Fin (u + u + 2) → Fin ((u + 2) + (u + 2)) :=
  Fin.addCases
    (Fin.addCases (Fin.castAdd (u + 2) ∘ Fin.castAdd 2) (Fin.natAdd (u + 2) ∘ Fin.castAdd 2))
    (Fin.castAdd (u + 2) ∘ Fin.natAdd u)

/-- The low outputs of an adder followed by copies of its two constants. -/
def paddedAdd (A : NandCircuit (u + u) (u + 1)) :
    Circuit nandSignature ((u + 2) + (u + 2)) (u + 2) :=
  ((Circuit.wiring nandSignature (Fin.castAdd 1)).comp
    (A.comp (Circuit.wiring nandSignature (paddedAddInputs u)))).append
    (Circuit.wiring nandSignature (Fin.castAdd (u + 2) ∘ Fin.natAdd u))

@[simp] theorem padded_add_size (A : NandCircuit (u + u) (u + 1)) :
    (paddedAdd A).size = A.size := by
  simp [paddedAdd]

theorem padded_add_depth_le (A : NandCircuit (u + u) (u + 1)) :
    (paddedAdd A).program.depth ≤ A.depth := by
  unfold paddedAdd NandCircuit.depth
  refine (program_depth_parallel_le _ _).trans (max_le ?_ ?_)
  · apply (program_depth_comp_le _ _).trans
    simpa only [program_depth_wiring, Nat.zero_add, Nat.add_zero] using
      program_depth_comp_le A (Circuit.wiring nandSignature (paddedAddInputs u))
  · simp only [program_depth_wiring, Nat.zero_le]

private theorem padded_add_inputs_apply (a b : ℕ) :
    Fin.append (paddedBits u a) (paddedBits u b) ∘ paddedAddInputs u =
      Fin.append (Fin.append (bitsOf u a) (bitsOf u b)) ![false, true] := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply, paddedAddInputs, Fin.addCases_left, Fin.append_left,
        paddedBits]
    | right j =>
      simp only [Function.comp_apply, paddedAddInputs, Fin.addCases_left, Fin.addCases_right,
        Fin.append_left, Fin.append_right, paddedBits]
  | right j =>
    simp only [Function.comp_apply, paddedAddInputs, Fin.addCases_right, Fin.append_left,
      Fin.append_right, paddedBits]

/-- The padded adder computes the low bits of the sum, even on truncated representations. -/
theorem padded_add_eval (A : NandCircuit (u + u) (u + 1))
    (hA : ∀ a b : ℕ, a < 2 ^ u → b < 2 ^ u →
      A.eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf (u + 1) (a + b))
    (a b : ℕ) :
    (paddedAdd A).eval nandInterpretation (Fin.append (paddedBits u a) (paddedBits u b)) =
      paddedBits u (a + b) := by
  unfold paddedAdd
  simp only [Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring,
    padded_add_inputs_apply]
  have hlt : 0 < 2 ^ u := Nat.two_pow_pos u
  have hadd := hA (a % 2 ^ u) (b % 2 ^ u) (Nat.mod_lt _ hlt) (Nat.mod_lt _ hlt)
  rw [bits_of_mod_two_pow, bits_of_mod_two_pow] at hadd
  change A.eval (Fin.append (bitsOf u a) (bitsOf u b)) =
    bitsOf (u + 1) (a % 2 ^ u + b % 2 ^ u) at hadd
  rw [show Circuit.eval A nandInterpretation (Fin.append (Fin.append (bitsOf u a) (bitsOf u b))
      ![false, true]) = A.eval (Fin.append (bitsOf u a) (bitsOf u b)) from rfl, hadd]
  have hlo : bitsOf (u + 1) (a % 2 ^ u + b % 2 ^ u) ∘ Fin.castAdd 1 = bitsOf u (a + b) := by
    change bitsOf u (a % 2 ^ u + b % 2 ^ u) = _
    rw [← bits_of_mod_two_pow u (a % 2 ^ u + b % 2 ^ u), ← Nat.add_mod,
      bits_of_mod_two_pow]
  rw [hlo]
  congr 1
  funext j
  simp only [Function.comp_apply, Fin.append_left, paddedBits, Fin.append_right]

/-- The value of the constant wire among the `m + 2` physical inputs. -/
def constWire (m : ℕ) (b : Bool) : Fin (m + 2) :=
  Fin.natAdd m (if b then 1 else 0)

@[simp] theorem nand_input_const {m : ℕ} (x : Fin m → Bool) (b : Bool) :
    Fin.append x ![false, true] (constWire m b) = b := by
  cases b <;> simp [constWire]

/-- The zero number, padded with the two original constant wires. -/
def paddedZero (m u : ℕ) : Circuit nandSignature (m + 2) (u + 2) :=
  Circuit.wiring nandSignature (Fin.addCases (fun _ => constWire m false) (Fin.natAdd m))

@[simp] theorem padded_zero_eval (m u : ℕ) (x : Fin m → Bool) :
    (paddedZero m u).eval nandInterpretation (Fin.append x ![false, true]) = paddedBits u 0 := by
  funext j
  induction j using Fin.addCases with
  | left j => simp [paddedZero, paddedBits, bitsOf]
  | right j => simp [paddedZero, paddedBits]

/-- Reassemble an unsigned little-endian word from its weighted bits. -/
theorem sum_bit_weights {n : ℕ} (x : Fin n → Bool) :
    (∑ i : Fin n, (x i).toNat * 2 ^ (i : ℕ)) = Nat.ofBits x := by
  induction n with
  | zero => simp [Nat.ofBits]
  | succ n ih =>
    rw [Nat.ofBits_succ, ← ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Function.comp_apply, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl

private theorem balancedFold_map {α β γ : Type*} (op : β → β → β) (unit : β)
    (f : α → γ) (g : γ → β) (l : List α) :
    (l.map f).balancedFold op unit g = l.balancedFold op unit (g ∘ f) := by
  induction l using List.balancedFold.induct with
  | case1 => simp
  | case2 => simp
  | case3 a b l ih₁ ih₂ =>
    rw [List.balancedFold_of_two_le (l := (a :: b :: l).map f) (by simp),
      List.balancedFold_of_two_le (l := a :: b :: l) (by simp),
      List.length_map, ← List.map_take, ← List.map_drop, ih₁, ih₂]

/-- The tree of truncated adders sums its leaves modulo the word width. -/
theorem add_tree_eval {α : Type*} (A : NandCircuit (u + u) (u + 1))
    (hA : ∀ a b : ℕ, a < 2 ^ u → b < 2 ^ u →
      A.eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf (u + 1) (a + b))
    (unit : Circuit nandSignature n (u + 2)) (leaf : α → Circuit nandSignature n (u + 2))
    (l : List α) (x : Fin n → Bool) (value : α → ℕ)
    (hunit : unit.eval nandInterpretation x = paddedBits u 0)
    (hleaf : ∀ a ∈ l, (leaf a).eval nandInterpretation x = paddedBits u (value a)) :
    (Circuit.balanced (paddedAdd A) unit (l.map leaf)).eval nandInterpretation x =
      paddedBits u (l.map value).sum := by
  rw [Circuit.eval_balanced, balancedFold_map]
  refine List.balancedFold_induction
    (p := fun l z => (∀ a ∈ l, (leaf a).eval nandInterpretation x = paddedBits u (value a)) →
      z = paddedBits u (l.map value).sum) ?_ ?_ ?_ l hleaf
  · simpa using hunit
  · intro a ha
    simpa using ha a (by simp)
  · intro l₁ l₂ z₁ z₂ _ _ h₁ h₂ h
    rw [h₁ (fun a ha => h a (List.mem_append_left _ ha)),
      h₂ (fun a ha => h a (List.mem_append_right _ ha)), padded_add_eval A hA,
      List.map_append, List.sum_append]

end LevelledHE.Lib.Arith

end
