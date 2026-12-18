module

public import LevelledHE.Lib.SESecurity.NandArithmetic
public import LevelledHE.Lib.Arith.Multiplier
public import LevelledHE.Defs.SE.ChainSimulator

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits Arith SE

/-- Reduce a word of value less than twice the modulus with one subtraction.
The signed subtraction supplies both the candidate residue and the selection bit. -/
def reduceOnce (w : ℕ) : NandCircuit (w + w) w :=
  let fields := (wordSubtract w).append (nandWiring (Sum.inl ∘ Fin.castAdd w))
  let order : Fin (w + (w + 1)) → Fin ((w + 1) + w) :=
    Fin.addCases (Fin.castAdd w ∘ Fin.castAdd 1)
      (Fin.addCases (Fin.natAdd (w + 1)) (fun _ => Fin.castAdd w (Fin.last w)))
  nandComp (wordSelect w) (nandProject fields order)

@[simp] theorem reduceOnce_size (w : ℕ) : (reduceOnce w).size = 19 * (w + 1) + 4 * w := by
  simp [reduceOnce]

theorem reduceOnce_eval (w x m : ℕ) (hx : x < 2 ^ w) (hm : m < 2 ^ w) (hxm : x < 2 * m) :
    (reduceOnce w).eval (Fin.append (bitsOf w x) (bitsOf w m)) = bitsOf w (x % m) := by
  simp only [reduceOnce, nandComp_eval, nandProject_eval, nandAppend_eval, wordSubtract_eval w x m hx hm,
    nandWiring_eval, Function.comp_apply, Sum.elim_inl, Fin.append_left]
  have hsplit : bitsOf (w + 1) (x + 2 ^ (w + 1) - m) =
      Fin.append (bitsOf w (x + 2 ^ (w + 1) - m)) (fun _ : Fin 1 => decide (x < m)) := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i =>
      rw [Fin.append_right]
      have hi : i.val = 0 := by omega
      simpa only [bitsOf, Fin.val_natAdd, hi, Nat.add_zero] using wordSubtract_signBit w x m hx hm
  rw [hsplit]
  have hLayout (s d : Fin w → Bool) (b : Bool) :
      Fin.append (Fin.append s (fun _ : Fin 1 => b)) d ∘
        Fin.addCases (Fin.castAdd w ∘ Fin.castAdd 1)
          (Fin.addCases (Fin.natAdd (w + 1)) (fun _ : Fin 1 => Fin.castAdd w (Fin.last w))) =
        Fin.append s (Fin.append d (fun _ : Fin 1 => b)) := by
    have hlast : Fin.last w = Fin.natAdd w (0 : Fin 1) := rfl
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
    | right i =>
      induction i using Fin.addCases with
      | left i =>
        simp only [Function.comp_apply, Fin.addCases_right, Fin.addCases_left,
          Fin.append_right, Fin.append_left]
      | right i =>
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right,
          Fin.append_left, hlast]
  rw [hLayout, wordSelect_eval]
  by_cases h : x < m
  · simp only [h, decide_true, ite_true, Nat.mod_eq_of_lt h]
  · have hsub : x % m = x - m :=
      (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have hsum : x + 2 ^ (w + 1) - m = (x - m) + 2 * 2 ^ w := by rw [pow_succ]; omega
    rw [hsub, hsum]
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rw [← bits_of_mod_two_pow w ((x - m) + 2 * 2 ^ w), Nat.add_mul_mod_self_right,
      bits_of_mod_two_pow]

private def restoreInputs (w : ℕ) : Fin (w + w) → Fin ((w + w) + 1) ⊕ Bool :=
  Fin.addCases
    (fun i => if i.val = 0 then Sum.inl (Fin.natAdd (w + w) (0 : Fin 1))
      else Sum.inl (Fin.castAdd 1 (Fin.castAdd w ⟨i.val - 1, by omega⟩)))
    (Sum.inl ∘ Fin.castAdd 1 ∘ Fin.natAdd w)

private def restoreStep (w : ℕ) : NandCircuit ((w + w) + 1) w :=
  nandComp (reduceOnce w) (nandWiring (restoreInputs w))

private theorem restoreStep_size (w : ℕ) : (restoreStep w).size = 19 * (w + 1) + 4 * w := by
  simp [restoreStep]

private theorem restoreStep_eval (w r m : ℕ) (b : Bool) (hr : r < m) (hm : 2 * m ≤ 2 ^ w) :
    (restoreStep w).eval (Fin.append (Fin.append (bitsOf w r) (bitsOf w m)) (fun _ => b)) =
      bitsOf w (Nat.bit b r % m) := by
  have hInput : (nandWiring (restoreInputs w)).eval
      (Fin.append (Fin.append (bitsOf w r) (bitsOf w m)) (fun _ => b)) =
      Fin.append (bitsOf w (Nat.bit b r)) (bitsOf w m) := by
    rw [nandWiring_eval]
    funext i
    induction i using Fin.addCases with
    | left i =>
      simp only [restoreInputs, Fin.addCases_left, Fin.append_left]
      by_cases hi : i.val = 0
      · simp only [ite_eq_left hi, Sum.elim_inl, Fin.append_right]
        change b = (Nat.bit b r).testBit i.val
        rw [hi, Nat.testBit_bit_zero]
      · simp only [ite_eq_right hi, Sum.elim_inl, Fin.append_left]
        change r.testBit (i.val - 1) = (Nat.bit b r).testBit i.val
        conv_rhs => rw [show i.val = (i.val - 1) + 1 by omega, Nat.testBit_bit_succ]
    | right i =>
      simp only [restoreInputs, Fin.addCases_right, Function.comp_apply, Sum.elim_inl,
        Fin.append_left, Fin.append_right]
  have hbit : Nat.bit b r < 2 * m := by
    cases b <;> simp only [Nat.bit_true, Nat.bit_false] <;> omega
  rw [restoreStep, nandComp_eval, hInput, reduceOnce_eval _ _ _ (hbit.trans_le hm) (by omega) hbit]

private def restorePrefix (w : ℕ) : (j : ℕ) → j ≤ w → NandCircuit (w + w) w
  | 0, _ => nandWiring (fun _ => Sum.inr false)
  | j + 1, hj =>
    let prior := restorePrefix w j (by omega)
    let modulus : NandCircuit (w + w) w := nandWiring (Sum.inl ∘ Fin.natAdd w)
    let digit : NandCircuit (w + w) 1 :=
      nandWiring (fun _ => Sum.inl (Fin.castAdd w ⟨w - (j + 1), by omega⟩))
    nandComp (restoreStep w) ((prior.append modulus).append digit)

private theorem restorePrefix_size (w j : ℕ) (hj : j ≤ w) :
    (restorePrefix w j hj).size = j * (19 * (w + 1) + 4 * w) := by
  induction j with
  | zero => simp [restorePrefix]
  | succ j ih =>
    simp only [restorePrefix, nandComp_size, Circuit.size_append, nandWiring_size, Nat.add_zero,
      restoreStep_size, ih, Nat.succ_mul]

private theorem bit_div_pow (x k : ℕ) :
    Nat.bit (x.testBit k) (x / 2 ^ (k + 1)) = x / 2 ^ k := by
  have h : x / 2 ^ (k + 1) = x / 2 ^ k / 2 := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  rw [h]
  have hmod := Nat.toNat_testBit x k
  have hdiv := Nat.mod_add_div (x / 2 ^ k) 2
  cases hb : x.testBit k <;> simp only [hb, Bool.toNat_false, Bool.toNat_true] at hmod <;>
    simp only [Nat.bit_true, Nat.bit_false] <;> omega

private theorem bit_mod (b : Bool) (x m : ℕ) : Nat.bit b (x % m) % m = Nat.bit b x % m := by
  cases b
  · simp only [Nat.bit_false, Nat.mul_mod_mod]
  · simp only [Nat.bit_true]
    rw [Nat.add_mod (2 * (x % m)) 1, Nat.mul_mod_mod, ← Nat.add_mod]

private theorem restorePrefix_eval (w j x m : ℕ) (hj : j ≤ w) (hx : x < 2 ^ w) (hm : 0 < m)
    (hmw : 2 * m ≤ 2 ^ w) :
    (restorePrefix w j hj).eval (Fin.append (bitsOf w x) (bitsOf w m)) =
      bitsOf w (x / 2 ^ (w - j) % m) := by
  induction j with
  | zero =>
    simp only [restorePrefix, nandWiring_eval, Sum.elim_inr, id_eq, Nat.sub_zero,
      Nat.div_eq_of_lt hx, Nat.zero_mod]
    funext i
    exact (Nat.zero_testBit _).symm
  | succ j ih =>
    have hprev : w - j = w - (j + 1) + 1 := by omega
    have hmod : x / 2 ^ (w - j) % m < m := Nat.mod_lt _ hm
    simp only [restorePrefix, nandComp_eval, nandAppend_eval, ih (by omega), nandWiring_eval,
      Function.comp_apply, Sum.elim_inl, Fin.append_right, Fin.append_left, bitsOf]
    change (restoreStep w).eval (Fin.append
      (Fin.append (bitsOf w (x / 2 ^ (w - j) % m)) (bitsOf w m))
      (fun _ => x.testBit (w - (j + 1)))) = _
    rw [restoreStep_eval _ _ _ _ hmod hmw, hprev, bit_mod, bit_div_pow]

/-- Restoring remainder on a width-`w` dividend and modulus.
The condition `2*m ≤ 2^w` ensures each shift-and-subtract step fits in a word. -/
@[no_expose] def wordRemainder (w : ℕ) : NandCircuit (w + w) w :=
  restorePrefix w w le_rfl

@[simp] theorem wordRemainder_size (w : ℕ) :
    (wordRemainder w).size = w * (19 * (w + 1) + 4 * w) :=
  restorePrefix_size w w le_rfl

theorem wordRemainder_eval (w x m : ℕ) (hx : x < 2 ^ w) (hm : 0 < m) (hmw : 2 * m ≤ 2 ^ w) :
    (wordRemainder w).eval (Fin.append (bitsOf w x) (bitsOf w m)) = bitsOf w (x % m) := by
  simpa only [wordRemainder, Nat.sub_self, pow_zero, Nat.div_one] using
    restorePrefix_eval w w x m le_rfl hx hm hmw

/-- Part I's multiplier with a linear-gate ripple adder at each merge. -/
def wordProduct (w : ℕ) : NandCircuit (w + w) w := multiplier (rippleAdder w)

theorem wordProduct_size_le (w : ℕ) (hw : 0 < w) : (wordProduct w).size ≤ 11 * w ^ 2 := by
  have hne : (List.finRange w).map productRow ≠ [] := by simp; omega
  unfold wordProduct multiplier
  rw [Circuit.size_comp, Circuit.size_wiring, Nat.add_zero, Circuit.size_balanced _ _ hne]
  simp only [List.length_map, List.length_finRange, padded_add_size, List.map_map, rippleAdder_size]
  have hRows : ((List.finRange w).map (Circuit.size ∘ productRow)).sum ≤ w * (2 * w) := by
    calc
      _ ≤ ((List.finRange w).map fun _ => 2 * w).sum := List.sum_le_sum fun i _ => product_row_size_le i
      _ = _ := by simp
  calc
    _ ≤ w * (2 * w) + w * (9 * w) :=
      Nat.add_le_add hRows (Nat.mul_le_mul_right _ (Nat.sub_le w 1))
    _ = 11 * w ^ 2 := by ring

theorem wordProduct_eval (w x y : ℕ) (hx : x < 2 ^ w) (hxy : x * y < 2 ^ w) :
    (wordProduct w).eval (Fin.append (bitsOf w x) (bitsOf w y)) = bitsOf w (x * y) := by
  simpa only [wordProduct, Nat.mod_eq_of_lt hxy] using
    multiplier_eval (rippleAdder w) (rippleAdder_eval w) x y hx

/-- Modular multiplication with the actual modulus as a separate input word. -/
def wordMulMod (w : ℕ) : NandCircuit (w + (w + w)) w :=
  let product := nandComp (wordProduct w) (nandWiring (Sum.inl ∘ Fin.natAdd w))
  let modulus := nandWiring (Sum.inl ∘ Fin.castAdd (w + w))
  nandComp (wordRemainder w) (product.append modulus)

theorem wordMulMod_size_le (w : ℕ) (hw : 0 < w) : (wordMulMod w).size ≤ 53 * w ^ 2 := by
  simp only [wordMulMod, nandComp_size, Circuit.size_append, nandWiring_size, Nat.zero_add,
    Nat.add_zero, wordRemainder_size]
  have h := wordProduct_size_le w hw
  have hw' : w ≤ w ^ 2 := by nlinarith
  nlinarith only [h, hw']

theorem wordMulMod_eval (w m x y : ℕ) (hm : 0 < m) (hmw : 2 * m ≤ 2 ^ w)
    (hx : x < 2 ^ w) (hxy : x * y < 2 ^ w) :
    (wordMulMod w).eval (Fin.append (bitsOf w m) (Fin.append (bitsOf w x) (bitsOf w y))) =
      bitsOf w (x * y % m) := by
  simp only [wordMulMod, nandComp_eval, nandAppend_eval, nandWiring_eval, Function.comp_apply,
    Sum.elim_inl, Fin.append_left, Fin.append_right]
  exact (congrArg (fun q => (wordRemainder w).eval (Fin.append q (bitsOf w m)))
    (wordProduct_eval w x y hx hxy)).trans (wordRemainder_eval w (x * y) m hxy hm hmw)


/-- Squaring shares both input copies by wiring. -/
def wordSquare (w : ℕ) : NandCircuit w w :=
  nandComp (wordProduct w) (nandWiring (Fin.addCases Sum.inl Sum.inl))

theorem wordSquare_size_le (w : ℕ) (hw : 0 < w) : (wordSquare w).size ≤ 11 * w ^ 2 := by
  simpa [wordSquare] using wordProduct_size_le w hw

theorem wordSquare_eval (w x : ℕ) (hx : x < 2 ^ w) (hx2 : x ^ 2 < 2 ^ w) :
    (wordSquare w).eval (bitsOf w x) = bitsOf w (x ^ 2) := by
  have hInput : (nandWiring (Fin.addCases Sum.inl Sum.inl)).eval (bitsOf w x) =
      Fin.append (bitsOf w x) (bitsOf w x) := by
    rw [nandWiring_eval]
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Fin.addCases_left, Sum.elim_inl, Fin.append_left]
    | right i => simp only [Fin.addCases_right, Sum.elim_inl, Fin.append_right]
  rw [wordSquare, nandComp_eval, hInput, pow_two]
  exact wordProduct_eval w x x hx (pow_two x ▸ hx2)

theorem simModulus_bounds (t N : ℕ) (ht : 0 < t) (hN : 0 < N) (hN' : N < 2 ^ (4 * t))
    (square : Bool) :
    let w := simWordWidth t
    let m := if square then N ^ 2 else N
    0 < m ∧ 2 * m ≤ 2 ^ w ∧ m ^ 2 < 2 ^ w := by
  let m := if square then N ^ 2 else N
  have hN2 : N ^ 2 < 2 ^ (8 * t) := by
    calc
      _ < (2 ^ (4 * t)) ^ 2 := Nat.pow_lt_pow_left hN' (by decide)
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hm : 0 < m := by dsimp only [m]; split <;> positivity
  have hm8 : m < 2 ^ (8 * t) := by
    cases square
    · exact hN'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hN2
  refine ⟨hm, ?_, ?_⟩
  · calc
      2 * m ≤ 2 ^ (8 * t + 1) := by rw [pow_succ]; omega
      _ ≤ 2 ^ simWordWidth t := Nat.pow_le_pow_right (by decide) (by unfold simWordWidth; omega)
  · calc
      _ < (2 ^ (8 * t)) ^ 2 := Nat.pow_lt_pow_left hm8 (by decide)
      _ = _ := by rw [← pow_mul]; congr 1; unfold simWordWidth; omega

/-- Supply either the modulus `N` or its square to the modular product block. -/
def simMulMod (t : ℕ) (square : Bool) :
    let w := simWordWidth t
    NandCircuit (w + (w + w)) w :=
  let w := simWordWidth t
  let N : NandCircuit (w + (w + w)) w := nandWiring (Sum.inl ∘ Fin.castAdd (w + w))
  let args : NandCircuit (w + (w + w)) (w + w) := nandWiring (Sum.inl ∘ Fin.natAdd w)
  let modulus := if square then nandComp (wordSquare w) N else N
  nandComp (wordMulMod w) (modulus.append args)

theorem simMulMod_size_le (t : ℕ) (ht : 0 < t) (square : Bool) :
    (simMulMod t square).size ≤ 64 * simWordWidth t ^ 2 := by
  have hw : 0 < simWordWidth t := by unfold simWordWidth; omega
  have hMul := wordMulMod_size_le _ hw
  have hSq := wordSquare_size_le _ hw
  cases square <;>
    simp only [simMulMod, Bool.false_eq_true, ite_false, ite_true, nandComp_size,
      Circuit.size_append, nandWiring_size, Nat.zero_add, Nat.add_zero] <;> omega

theorem simMulMod_eval (t : ℕ) (ht : 0 < t) (square : Bool) (N x y : ℕ)
    (hN : 0 < N) (hN' : N < 2 ^ (4 * t)) (hx : x < if square then N ^ 2 else N)
    (hy : y < if square then N ^ 2 else N) :
    let w := simWordWidth t
    let m := if square then N ^ 2 else N
    (simMulMod t square).eval (Fin.append (bitsOf w N) (Fin.append (bitsOf w x) (bitsOf w y))) =
      bitsOf w (x * y % m) := by
  let w := simWordWidth t
  let m := if square then N ^ 2 else N
  obtain ⟨hm, hmw, hm2⟩ := simModulus_bounds t N ht hN hN' square
  have hNw : N < 2 ^ w := hN'.trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp only [w, simWordWidth]; omega))
  have hN2 : N ^ 2 < 2 ^ w := by
    have h := (simModulus_bounds t N ht hN hN' true).2.1
    change 2 * N ^ 2 ≤ 2 ^ w at h
    have hN2 : 0 < N ^ 2 := by positivity
    omega
  change 2 * m ≤ 2 ^ w at hmw
  have hm' : m < 2 ^ w := by omega
  have hxy : x * y < 2 ^ w := calc
    _ < m ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_le hx hy.le hm
    _ < _ := hm2
  cases square
  · simp only [simMulMod, nandComp_eval, nandAppend_eval, Bool.false_eq_true, ite_false,
      nandWiring_eval, Function.comp_apply, Sum.elim_inl, Fin.append_left, Fin.append_right]
    exact wordMulMod_eval w m x y hm hmw (hx.trans hm') hxy
  · simp only [simMulMod, nandComp_eval, nandAppend_eval, ite_true,
      nandWiring_eval, Function.comp_apply, Sum.elim_inl, Fin.append_left, Fin.append_right]
    rw [wordSquare_eval w N hNw hN2]
    exact wordMulMod_eval w m x y hm hmw (hx.trans hm') hxy

end LevelledHE.Lib.SESecurity

end
