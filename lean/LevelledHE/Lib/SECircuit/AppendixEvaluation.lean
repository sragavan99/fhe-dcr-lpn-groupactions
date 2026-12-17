module

public import LevelledHE.Defs.SE.AppCircuit
import LevelledHE.Lib.Arith.SumTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib.Circuits Decoder
open scoped BigOperators

private theorem constantWire_eval {m : ℕ} (x : Fin m → Bool) (b : Bool) :
    withConstants x (constantWire m b) = b :=
  Arith.nand_input_const x b

private theorem constantWord_eval {m u a : ℕ} (x : Fin m → Bool) :
    (constantWord m u a).eval nandInterpretation (withConstants x) = packedBits u a := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [constantWord, packedBits, bitsOf, withConstants,
      show constantWire = Arith.constWire by rfl]
  · simp [constantWord, packedBits, withConstants]

private theorem weightedWord_eval {m u a : ℕ} (i : Fin m) (x : Fin m → Bool) :
    (weightedWord m u i a).eval nandInterpretation (withConstants x) =
      packedBits u (if x i then a else 0) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · cases hx : x i <;> cases ha : a.testBit j <;>
      simp [weightedWord, packedBits, withConstants, bitsOf, hx, ha,
        show constantWire = Arith.constWire by rfl]
  · simp [weightedWord, packedBits, withConstants]

private theorem nand_eval (x : Fin 2 → Bool) :
    nandGate.eval nandInterpretation x 0 = !(x 0 && x 1) := rfl

private theorem not_eval (x : Fin 1 → Bool) :
    notGate.eval nandInterpretation x 0 = !x 0 := by
  change (!(x 0 && x 0)) = !x 0
  simp

private theorem or_eval (x : Fin 2 → Bool) :
    orGate.eval nandInterpretation x 0 = (x 0 || x 1) := by
  simp only [orGate, Circuit.eval_comp, Circuit.eval_append, nand_eval,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) by rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) by rfl, Fin.append_left, Fin.append_right,
    not_eval, Circuit.eval_wiring, Function.comp_apply, Bool.not_and, Bool.not_not]

private theorem andNot_eval (x : Fin 2 → Bool) :
    andNotGate.eval nandInterpretation x 0 = (x 0 && !(x 1)) := by
  simp only [andNotGate, Circuit.eval_comp, Circuit.eval_append, not_eval, nand_eval,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) by rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) by rfl, Fin.append_left, Fin.append_right,
    Circuit.eval_wiring, Function.comp_apply, Bool.not_not]

private theorem selectedWord_eval {m u a : ℕ} (i : Fin m) (x : Fin m → Bool) :
    (selectedWord m u i a).eval nandInterpretation (withConstants x) =
      packedBits u (a ^ (x i).toNat) := by
  funext j
  simp only [selectedWord, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
    Circuit.eval_append, Function.comp_id, packedBits]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left, withConstants, Fin.append_left]
    by_cases hj : (j : ℕ) = 0
    · cases hx : x i <;> cases ha : a.testBit 0 <;>
        simp [hj, hx, ha, not_eval, show constantWire = Arith.constWire by rfl, bitsOf]
    · have h1 : (1 : ℕ).testBit j = false := Bool.eq_false_iff.mpr (fun h =>
        hj (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h))
      cases hx : x i <;> cases ha : a.testBit j <;>
        simp [hj, hx, ha, h1, show constantWire = Arith.constWire by rfl, bitsOf]
  · simp [withConstants]

private theorem packedOp_eval {u : ℕ} (C : NandCircuit (u + u) u) (x y : Fin u → Bool) :
    (packedOp C).eval nandInterpretation (Fin.append (withConstants x) (withConstants y)) =
      withConstants (C.eval (Fin.append x y)) := by
  simp only [packedOp, withConstants, Circuit.eval_append, Circuit.eval_comp,
    Circuit.eval_wiring, NandCircuit.eval]
  congr 1
  · congr 1
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [wordInputs, Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
          Fin.append_left, Fin.append_right]
    · simp only [wordInputs, Function.comp_apply, Fin.addCases_right, Fin.append_left,
        Fin.append_right]
  · funext j
    simp

private theorem balancedFold_map {α β γ : Type} (op : γ → γ → γ) (e : γ)
    (f : β → γ) (g : α → β) (l : List α) :
    (l.map g).balancedFold op e f = l.balancedFold op e (f ∘ g) := by
  induction l using List.balancedFold.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b l ih₁ ih₂ =>
    rw [List.balancedFold_of_two_le (l := (a :: b :: l).map g) (by simp),
      List.balancedFold_of_two_le (l := a :: b :: l) (by simp),
      List.length_map, ← List.map_take, ← List.map_drop, ih₁, ih₂]

/-- Apply the balanced-fold homomorphism to the values carried by circuit leaves,
as in Part I's `eval_balanced_map`. -/
private theorem balanced_eval {α β : Type} {m r : ℕ}
    (op : Circuit nandSignature (r + r) r) (unit : Circuit nandSignature m r)
    (leaves : α → Circuit nandSignature m r) (l : List α) (x : Fin m → Bool)
    (repr : β → Fin r → Bool) (val : α → β) (combine : β → β → β) (e : β)
    [Std.Associative combine] [Std.LawfulIdentity combine e]
    (hop : ∀ a b, op.eval nandInterpretation (Fin.append (repr a) (repr b)) =
      repr (combine a b)) (he : unit.eval nandInterpretation x = repr e)
    (hleaf : ∀ i, (leaves i).eval nandInterpretation x = repr (val i)) :
    (Circuit.balanced op unit (l.map leaves)).eval nandInterpretation x =
      repr ((l.map val).foldr combine e) := by
  rw [Circuit.eval_balanced, balancedFold_map, he, ← List.balancedFold_eq_foldr]
  rw [List.balancedFold_hom (op := combine) (e := e) (f := val) repr
    (op' := fun a b => op.eval nandInterpretation (Fin.append a b))
    (fun a b => (hop a b).symm) l]
  congr 1
  exact funext hleaf

private theorem packed_mul_eval {u : ℕ} (a b : ℕ) :
    (packedOp (Arith.multiplier (Arith.adder u))).eval nandInterpretation
        (Fin.append (packedBits u a) (packedBits u b)) = packedBits u (a * b) := by
  have hu := Nat.two_pow_pos u
  have h := Arith.multiplier_eval (Arith.adder u) (Arith.adder_eval u)
    (a % 2 ^ u) (b % 2 ^ u) (Nat.mod_lt _ hu)
  rw [Arith.bits_of_mod_two_pow, Arith.bits_of_mod_two_pow, ← Nat.mul_mod] at h
  rw [packedBits, packedBits, packedOp_eval, h]
  exact Arith.padded_bits_mod_two_pow u (a * b)

private theorem packed_add_eval {u : ℕ} (a b : ℕ) :
    (packedOp (lowAdder (Arith.adder u))).eval nandInterpretation
        (Fin.append (packedBits u a) (packedBits u b)) = packedBits u (a + b) := by
  have hu := Nat.two_pow_pos u
  have h := Arith.adder_eval u (a % 2 ^ u) (b % 2 ^ u) (Nat.mod_lt _ hu) (Nat.mod_lt _ hu)
  rw [Arith.bits_of_mod_two_pow, Arith.bits_of_mod_two_pow] at h
  have hl :
        (lowAdder (Arith.adder u)).eval (Fin.append (bitsOf u a) (bitsOf u b)) =
          bitsOf u (a % 2 ^ u + b % 2 ^ u) := by
    unfold NandCircuit.eval lowAdder at *
    rw [Circuit.eval_comp, h]
    rfl
  rw [packedBits, packedBits, packedOp_eval, hl]
  change packedBits u (a % 2 ^ u + b % 2 ^ u) = packedBits u (a + b)
  change Arith.paddedBits u _ = Arith.paddedBits u _
  rw [← Arith.padded_bits_mod_two_pow u (a % 2 ^ u + b % 2 ^ u), ← Nat.add_mod,
    Arith.padded_bits_mod_two_pow]

private theorem product_eval (t : ℕ) (c : List ℕ) (x : Fin (4 * t) → Bool) :
    (productCircuit (fun u => Arith.multiplier (Arith.adder u)) t c).eval
      nandInterpretation (withConstants x) = packedBits (paramΛ t) (selectedProduct t c x) := by
  simpa only [productCircuit, ← List.ofFn_eq_map,
    ← List.prod_eq_foldr, List.prod_ofFn, selectedProduct] using
    balanced_eval (packedOp (Arith.multiplier (Arith.adder (paramΛ t))))
      (constantWord (4 * t) (paramΛ t) 1)
      (fun i => selectedWord (4 * t) (paramΛ t) i (c.getD i 0))
      (List.finRange (4 * t)) (withConstants x) (packedBits (paramΛ t))
      (fun i : Fin (4 * t) => c.getD i 0 ^ (x i).toNat) (· * ·) 1
      packed_mul_eval (constantWord_eval x) (fun i => selectedWord_eval i x)

private theorem reduction_eval (t N X : ℕ) :
    (reductionCircuit Arith.adder t N).eval nandInterpretation (packedBits (paramΛ t) X) =
      packedBits (reductionWidth t) (reductionValue t N X) := by
  simpa only [reductionCircuit, ← List.ofFn_eq_map,
    ← List.sum_eq_foldr, List.sum_ofFn, reductionValue, bitsOf] using
    balanced_eval (packedOp (lowAdder (Arith.adder (reductionWidth t))))
      (constantWord (paramΛ t) (reductionWidth t) 0)
      (fun i => weightedWord (paramΛ t) (reductionWidth t) i (residueWeight N i))
      (List.finRange (paramΛ t)) (packedBits (paramΛ t) X) (packedBits (reductionWidth t))
      (fun i : Fin (paramΛ t) => if X.testBit i then residueWeight N i else 0) (· + ·) 0
      packed_add_eval (constantWord_eval (bitsOf (paramΛ t) X))
      (fun i => weightedWord_eval i (bitsOf (paramΛ t) X))

private theorem reduction_lt (t N X : ℕ) (hN : 2 ≤ N) :
    reductionValue t N X < paramΛ t * N ^ 2 := by
  have hpow : 0 < N ^ 2 := Nat.pow_pos (by omega)
  calc
    _ ≤ ∑ _i : Fin (paramΛ t), (N ^ 2 - 1) := by
      apply Finset.sum_le_sum
      intro i _
      unfold residueWeight
      split
      · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ hpow)
      · exact Nat.zero_le _
    _ = paramΛ t * (N ^ 2 - 1) := by simp
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpow (by decide)) (by simp [paramΛ])

private theorem selected_lt {t N : ℕ} (hN : N ^ 2 < 2 ^ (4 * t)) (cs : List ℕ)
    (hcs : IsDecList t N cs) (x : Fin (4 * t) → Bool) :
    selectedProduct t cs x < 2 ^ paramΛ t := by
  calc
    _ ≤ (2 ^ (4 * t)) ^ (4 * t) := by
      unfold selectedProduct
      have hb (i : Fin (4 * t)) : cs.getD i 0 ^ (x i).toNat ≤ 2 ^ (4 * t) := by
        cases x i
        · simp [Nat.one_le_two_pow]
        · have hi : i.val < cs.length := hcs.1.symm ▸ i.isLt
          simp only [Bool.toNat_true, pow_one, List.getD_eq_getElem _ _ hi]
          exact ((hcs.2 _ (List.getElem_mem hi)).trans hN).le
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_pow_card Finset.univ _ _ (fun i _ => hb i)
    _ = 2 ^ (16 * t ^ 2) := by rw [← pow_mul]; congr 1; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by simp [paramΛ])

private theorem interval_eval {t N R : ℕ} (hN : 2 ≤ N) (hwidth : N ^ 2 < 2 ^ (4 * t))
    (hR : R < paramΛ t * N ^ 2) (z : Fin (paramΛ t)) :
    Circuit.eval (intervalCircuit Arith.comparator (reductionWidth t) N z)
      nandInterpretation (packedBits (reductionWidth t) R) 0 =
        decide (intervalLower N z ≤ R ∧ R < intervalUpper N z) := by
  let u := reductionWidth t
  have hcap : paramΛ t * N ^ 2 ≤ 2 ^ u := by
    change _ ≤ 2 ^ (reductionWidth t)
    rw [reductionWidth, pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul hwidth.le (Nat.le_pow_clog (by decide) _)
  have hupp : intervalUpper N z ≤ (z.val + 1) * N ^ 2 := by
    unfold intervalUpper
    rw [Nat.add_mul, Nat.one_mul, pow_two]
    have hdiv : 3 * N / 4 + 1 ≤ N := by omega
    calc
      _ ≤ z.val * (N * N) + N * (3 * N / 4 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hdiv) _
  have hupp' : intervalUpper N z ≤ 2 ^ u :=
    hupp.trans ((Nat.mul_le_mul_right _ z.isLt).trans hcap)
  have hlow : intervalLower N z ≤ intervalUpper N z := by
    have hdiv : (N + 3) / 4 ≤ 3 * N / 4 := by omega
    have := Nat.mul_le_mul_left N hdiv
    unfold intervalLower intervalUpper
    omega
  have h₁ := Arith.comparator_eval u (intervalLower N z) R
    (by unfold intervalLower; omega) (hlow.trans hupp') (hR.trans_le hcap)
  have h₂ := Arith.comparator_eval u (intervalUpper N z) R
    (by unfold intervalUpper; omega) hupp' (hR.trans_le hcap)
  simp only [intervalCircuit, Circuit.eval_comp, Circuit.eval_append, andNot_eval,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) by rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) by rfl, Fin.append_left, Fin.append_right]
  change ((Arith.comparator (u, intervalLower N z)).eval (bitsOf u R) 0 &&
    !(Arith.comparator (u, intervalUpper N z)).eval (bitsOf u R) 0) = _
  simp only [h₁, h₂, Bool.decide_and, ← decide_not, Nat.not_le]

private theorem test_eval {t N R : ℕ} (hN : 2 ≤ N) (hwidth : N ^ 2 < 2 ^ (4 * t))
    (hR : R < paramΛ t * N ^ 2) :
    Circuit.eval (testCircuit Arith.comparator t N) nandInterpretation
      (packedBits (reductionWidth t) R) 0 =
        decide (∃ z : Fin (paramΛ t), intervalLower N z ≤ R ∧ R < intervalUpper N z) := by
  let u := reductionWidth t
  let repr (b : Bool) (_ : Fin 1) := b
  let val (z : Fin (paramΛ t)) := decide (intervalLower N z ≤ R ∧ R < intervalUpper N z)
  have hop (a b : Bool) :
      orGate.eval nandInterpretation (Fin.append (repr a) (repr b)) = repr (a || b) := by
    funext i
    rw [show i = 0 from Subsingleton.elim .., or_eval]
    rfl
  have hunit :
      (Circuit.wiring nandSignature (fun _ : Fin 1 => constantWire u false)).eval
        nandInterpretation (packedBits u R) = repr false := by
    funext i
    exact constantWire_eval (bitsOf u R) false
  have hleaf (z : Fin (paramΛ t)) :
      Circuit.eval (intervalCircuit Arith.comparator u N z) nandInterpretation (packedBits u R) =
        repr (val z) := by
    funext i
    rw [show i = 0 from Subsingleton.elim ..]
    exact interval_eval hN hwidth hR z
  have h := congrFun (balanced_eval orGate _ _ (List.finRange (paramΛ t)) (packedBits u R)
    repr val (· || ·) false hop hunit hleaf) 0
  simp only [← List.ofFn_eq_map] at h
  change Circuit.eval (testCircuit Arith.comparator t N) nandInterpretation (packedBits u R) 0 =
    (List.ofFn val).foldr (· || ·) false at h
  rw [h]
  have hany (bs : List Bool) : bs.foldr (· || ·) false = bs.any id := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih]
  rw [hany]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, List.mem_ofFn, val]

/-- Correctness of the concrete Appendix B decoder for any modulus in the numeric range.
This follows `decoder_eval`, using the same product, weighted sum and interval tests. -/
theorem appendixDecoder_eval {t N : ℕ} (hN : 2 ≤ N) (hwidth : N ^ 2 < 2 ^ (4 * t))
    (cs : List ℕ) (hcs : IsDecList t N cs) (x : Fin (4 * t) → Bool) :
    (SE.appendixDecoder (t, N, cs)).eval x 0 = dec t N cs x := by
  let R := reductionValue t N (selectedProduct t cs x)
  have hR : R < paramΛ t * N ^ 2 := reduction_lt t N _ hN
  unfold SE.appendixDecoder decoder
  change ((testCircuit Arith.comparator t N).comp
      ((reductionCircuit Arith.adder t N).comp
        (productCircuit (fun u => Arith.multiplier (Arith.adder u)) t cs))).eval
    nandInterpretation (withConstants x) 0 = _
  simp only [Circuit.eval_comp, product_eval, reduction_eval]
  change Circuit.eval (testCircuit Arith.comparator t N) nandInterpretation
    (packedBits (reductionWidth t) R) 0 = _
  rw [test_eval hN hwidth hR]
  unfold dec
  rw [decide_eq_decide, exists_interval_iff hN hR,
    reductionValue_mod_eq _ _ _ (selected_lt hwidth cs hcs x)]

end LevelledHE.Lib.SECircuit

end
