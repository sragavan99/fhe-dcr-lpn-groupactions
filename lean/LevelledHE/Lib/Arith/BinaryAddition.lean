module

public import LevelledHE.Lib.Arith.SumTree
import Mathlib.Tactic.Ring

/-! Arithmetic correctness of the generate, propagate and carry equations. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

/-- The generate bit is true when the two summands both have a one at this position. -/
def generateBit (a b i : ℕ) : Bool := a.testBit i && b.testBit i

/-- The propagate bit is true when exactly one summand has a one at this position. -/
def propagateBit (a b i : ℕ) : Bool := a.testBit i ^^ b.testBit i

/-- The incoming carry at position `i` specified by the usual ripple recurrence. -/
def carryBit (a b : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => generateBit a b i || (propagateBit a b i && carryBit a b i)

/-- An output sum bit combines the propagate bit with the incoming carry. -/
def sumBit (a b i : ℕ) : Bool := propagateBit a b i ^^ carryBit a b i

private theorem full_add (x y c : Bool) :
    x.toNat + y.toNat + c.toNat =
      ((x ^^ y) ^^ c).toNat + 2 * ((x && y) || ((x ^^ y) && c)).toNat := by
  cases x <;> cases y <;> cases c <;> decide

private theorem mod_pow_succ (a i : ℕ) :
    a % 2 ^ (i + 1) = a % 2 ^ i + (a.testBit i).toNat * 2 ^ i := by
  have hmod : a % (2 ^ i * 2) % 2 ^ i = a % 2 ^ i :=
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ 2)
  have hdiv : a % (2 ^ i * 2) / 2 ^ i = (a.testBit i).toNat := by
    rw [Nat.mod_mul_right_div_self, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h | h <;> rw [h] <;> decide
  calc
    _ = a % (2 ^ i * 2) % 2 ^ i + (a % (2 ^ i * 2) / 2 ^ i) * 2 ^ i := by
      rw [pow_succ, Nat.mod_add_div']
    _ = _ := by rw [hmod, hdiv]

private theorem sum_prefix (a b : ℕ) (n : ℕ) :
    a % 2 ^ n + b % 2 ^ n =
      (∑ i : Fin n, (sumBit a b i).toNat * 2 ^ (i : ℕ)) + (carryBit a b n).toNat * 2 ^ n := by
  induction n with
  | zero => simp [carryBit, Nat.mod_one]
  | succ n ih =>
    rw [mod_pow_succ a, mod_pow_succ b, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      _ = (a % 2 ^ n + b % 2 ^ n) +
          ((a.testBit n).toNat + (b.testBit n).toNat) * 2 ^ n := by ring
      _ = (∑ i : Fin n, (sumBit a b i).toNat * 2 ^ (i : ℕ)) +
          ((a.testBit n).toNat + (b.testBit n).toNat + (carryBit a b n).toNat) * 2 ^ n := by
        rw [ih]
        ring
      _ = _ := by
        rw [full_add (a.testBit n) (b.testBit n) (carryBit a b n)]
        change
          (∑ i : Fin n, (sumBit a b i).toNat * 2 ^ (i : ℕ)) +
            ((sumBit a b n).toNat + 2 * (carryBit a b (n + 1)).toNat) * 2 ^ n = _
        rw [pow_succ]
        ring

/-- The low sum digits and the final carry represent the full sum of the inputs. -/
theorem sum_bits_eq (a b u : ℕ) (ha : a < 2 ^ u) (hb : b < 2 ^ u) :
    Fin.append (fun i : Fin u => sumBit a b i) (fun _ : Fin 1 => carryBit a b u) =
      bitsOf (u + 1) (a + b) := by
  let digits := Fin.append (fun i : Fin u => sumBit a b i) (fun _ : Fin 1 => carryBit a b u)
  have hval : Nat.ofBits digits = a + b := by
    rw [← sum_bit_weights, Fin.sum_univ_castSucc]
    have hp := sum_prefix a b u
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hp
    simpa only [digits, show (Fin.castSucc : Fin u → Fin (u + 1)) = Fin.castAdd 1 from rfl,
      Fin.append_left, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Nat.add_zero,
      show Fin.last u = Fin.natAdd u (0 : Fin 1) from rfl, Fin.append_right] using hp.symm
  funext i
  change digits i = (a + b).testBit i
  rw [← hval, Nat.testBit_ofBits, dite_eq_left i.isLt]

end LevelledHE.Lib.Arith

end
