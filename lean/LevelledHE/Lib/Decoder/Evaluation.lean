module

public import LevelledHE.Lib.Decoder.Construction
import Mathlib.Algebra.BigOperators.Fin

/-!
# Evaluation of the decoder

The word trees can be evaluated in the rings modulo their word widths.
This accounts for the low-bit truncation at every multiplier and adder.
The weighted sum then tests the desired remainder by a disjunction.
-/

@[expose] public section

namespace LevelledHE.Lib.Decoder

open Cslib.Circuits

private theorem eval_constantWire {m : ℕ} (x : Fin m → Bool) (b : Bool) :
    Fin.append x ![false, true] (constantWire m b) = b := by
  rw [constantWire, Fin.append_right]
  cases b <;> rfl

private theorem eval_constantWord {m u a : ℕ} (x : Fin m → Bool) :
    (constantWord m u a).eval nandInterpretation (withConstants x) = packedBits u a := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [constantWord, packedBits, withConstants, bitsOf, eval_constantWire]
  · simp [constantWord, packedBits, withConstants]

private theorem eval_weightedWord {m u a : ℕ} (i : Fin m) (x : Fin m → Bool) :
    (weightedWord m u i a).eval nandInterpretation (withConstants x) =
      packedBits u (if x i then a else 0) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [weightedWord, Circuit.eval_wiring]
    simp only [Function.comp_apply, Fin.addCases_left, packedBits,
      withConstants, Fin.append_left, bitsOf]
    cases hx : x i <;> cases ha : a.testBit j <;>
      simp [hx, ha, eval_constantWire]
  · simp [weightedWord, packedBits, withConstants]

private theorem eval_nandGate (x : Fin 2 → Bool) :
    nandGate.eval nandInterpretation x 0 = !(x 0 && x 1) := rfl

private theorem eval_notGate (x : Fin 1 → Bool) :
    notGate.eval nandInterpretation x 0 = !x 0 := by
  change (!(x 0 && x 0)) = !x 0
  simp

private theorem eval_orGate (x : Fin 2 → Bool) :
    orGate.eval nandInterpretation x 0 = (x 0 || x 1) := by
  simp only [orGate, Circuit.eval_comp, Circuit.eval_append, eval_nandGate,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) by rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) by rfl, Fin.append_left, Fin.append_right,
    eval_notGate, Circuit.eval_wiring, Function.comp_apply, Bool.not_and, Bool.not_not]

private theorem eval_andNotGate (x : Fin 2 → Bool) :
    andNotGate.eval nandInterpretation x 0 = (x 0 && !(x 1)) := by
  simp only [andNotGate, Circuit.eval_comp, Circuit.eval_append, eval_notGate, eval_nandGate,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) by rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) by rfl, Fin.append_left, Fin.append_right,
    Circuit.eval_wiring, Function.comp_apply, Bool.not_not]

private theorem eval_selectedWord {m u a : ℕ} (i : Fin m) (x : Fin m → Bool) :
    (selectedWord m u i a).eval nandInterpretation (withConstants x) =
      packedBits u (a ^ (x i).toNat) := by
  funext j
  simp only [selectedWord, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
    Circuit.eval_append, Function.comp_id, packedBits]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left, withConstants, Fin.append_left]
    by_cases hj : (j : ℕ) = 0
    · cases hx : x i <;> cases ha : a.testBit 0 <;>
        simp [hj, hx, ha, eval_notGate, eval_constantWire, bitsOf]
    · have h1 : (1 : ℕ).testBit j = false := Bool.eq_false_iff.mpr (fun h =>
        hj (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h))
      cases hx : x i <;> cases ha : a.testBit j <;>
        simp [hj, hx, ha, h1, eval_constantWire, bitsOf]
  · simp [withConstants]

private theorem eval_packedOp {u : ℕ} (C : NandCircuit (u + u) u)
    (x y : Fin u → Bool) :
    (packedOp C).eval nandInterpretation (Fin.append (withConstants x) (withConstants y)) =
      withConstants (C.eval (Fin.append x y)) := by
  simp only [packedOp, withConstants, Circuit.eval_append, Circuit.eval_comp,
    Circuit.eval_wiring, NandCircuit.eval]
  congr 1
  · congr 1
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [wordInputs, Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
          Fin.append_left, Fin.append_right]
    · simp only [wordInputs, Function.comp_apply, Fin.addCases_right, Fin.append_left,
        Fin.append_right]
  · funext j
    simp

private theorem packedBits_mod (u a : ℕ) : packedBits u (a % 2 ^ u) = packedBits u a := by
  unfold packedBits
  congr 1
  funext i
  simp [bitsOf, Nat.testBit_mod_two_pow, i.isLt]

private theorem eval_lowAdder {u a b : ℕ} {A : NandCircuit (u + u) (u + 1)}
    (h : A.eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf (u + 1) (a + b)) :
    (lowAdder A).eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf u (a + b) := by
  unfold NandCircuit.eval lowAdder at *
  rw [Circuit.eval_comp, h]
  rfl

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

private theorem eval_balanced_map {α β : Type} {n r : ℕ}
    (op : Circuit nandSignature (r + r) r) (unit : Circuit nandSignature n r)
    (leaf : α → Circuit nandSignature n r) (x : Fin n → Bool)
    (repr : β → Fin r → Bool) (val : α → β) (combine : β → β → β) (e : β)
    [Std.Associative combine] [Std.LawfulIdentity combine e]
    (hop : ∀ a b, op.eval nandInterpretation (Fin.append (repr a) (repr b)) =
      repr (combine a b)) (hunit : unit.eval nandInterpretation x = repr e)
    (l : List α) (hleaf : ∀ a ∈ l, (leaf a).eval nandInterpretation x = repr (val a)) :
    (Circuit.balanced op unit (l.map leaf)).eval nandInterpretation x =
      repr ((l.map val).foldr combine e) := by
  rw [Circuit.eval_balanced, balancedFold_map]
  refine List.balancedFold_induction (p := fun l (out : Fin r → Bool) =>
    (∀ a ∈ l, (leaf a).eval nandInterpretation x = repr (val a)) →
      out = repr ((l.map val).foldr combine e)) ?_ ?_ ?_ l hleaf
  · intro _
    exact hunit
  · intro a h
    simpa [Std.LawfulRightIdentity.right_id] using h a (by simp)
  · intro l₁ l₂ a b _ _ ha hb h
    have h₁ := ha (fun a ha => h a (List.mem_append_left _ ha))
    have h₂ := hb (fun b hb => h b (List.mem_append_right _ hb))
    rw [h₁, h₂, hop, List.map_append, List.foldr_append]
    have hfold := List.foldr_assoc (op := combine) (l := l₁.map val) (a₁ := e)
      (a₂ := (l₂.map val).foldr combine e)
    rw [Std.LawfulLeftIdentity.left_id (op := combine) (o := e)] at hfold
    rw [hfold]

private theorem packedBits_zmod (u a : ℕ) :
    packedBits u (a : ZMod (2 ^ u)).val = packedBits u a := by
  rw [ZMod.val_natCast, packedBits_mod]

private theorem eval_productCircuit (mult : MultiplierFamily)
    (hmul : ∀ u, 8 ≤ u → ∀ a b : ℕ, a < 2 ^ u → b < 2 ^ u →
      (mult u).eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf u (a * b % 2 ^ u))
    (t : ℕ) (ht : 64 ≤ t) (c : List ℕ) (x : Fin (4 * t) → Bool) :
    (productCircuit mult t c).eval nandInterpretation (withConstants x) =
      packedBits (paramΛ t) (selectedProduct t c x) := by
  let u := paramΛ t
  let Z := ZMod (2 ^ u)
  let repr (a : Z) := packedBits u a.val
  let val (i : Fin (4 * t)) : Z := (c.getD i 0 ^ (x i).toNat : ℕ)
  have hu : 8 ≤ u := by simp only [u, paramΛ]; nlinarith [Nat.mul_le_mul_left t ht]
  let : NeZero (2 ^ u) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  let : Std.Associative (fun a b : Z => a * b) := ⟨mul_assoc⟩
  let : Std.LawfulIdentity (fun a b : Z => a * b) (1 : Z) := { left_id := one_mul, right_id := mul_one }
  have hop (a b : Z) :
      (packedOp (mult u)).eval nandInterpretation (Fin.append (repr a) (repr b)) = repr (a * b) := by
    dsimp only [repr, packedBits]
    rw [eval_packedOp, hmul u hu a.val b.val (ZMod.val_lt a) (ZMod.val_lt b), ZMod.val_mul]
  have hunit : (constantWord (4 * t) u 1).eval nandInterpretation (withConstants x) = repr 1 := by
    rw [eval_constantWord]
    simpa only [repr, Nat.cast_one] using (packedBits_zmod u 1).symm
  have hleaf (i : Fin (4 * t)) :
      (selectedWord (4 * t) u i (c.getD i 0)).eval nandInterpretation (withConstants x) =
        repr (val i) := (eval_selectedWord i x).trans (packedBits_zmod ..).symm
  have h := eval_balanced_map (packedOp (mult u)) (constantWord (4 * t) u 1)
    (fun i => selectedWord (4 * t) u i (c.getD i 0)) (withConstants x)
    repr val (fun a b : Z => a * b) 1 hop hunit (List.ofFn fun i => i) (fun i _ => hleaf i)
  simp only [List.map_ofFn, Function.comp_apply, ← List.prod_eq_foldr, List.prod_ofFn] at h
  have hval : (∏ i, val i) = (selectedProduct t c x : Z) := by
    simp only [val, selectedProduct, Nat.cast_prod]
  rw [hval, show repr (selectedProduct t c x : Z) = packedBits u (selectedProduct t c x) from
    packedBits_zmod ..] at h
  exact h

private theorem eval_reductionCircuit (adder : AdderFamily)
    (hadd : ∀ u, 1 ≤ u → ∀ a b : ℕ, a < 2 ^ u → b < 2 ^ u →
      (adder u).eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf (u + 1) (a + b))
    (t N : ℕ) (ht : 1 ≤ t) (X : ℕ) :
    (reductionCircuit adder t N).eval nandInterpretation (packedBits (paramΛ t) X) =
      packedBits (reductionWidth t) (reductionValue t N X) := by
  let u := reductionWidth t
  let Z := ZMod (2 ^ u)
  let repr (a : Z) := packedBits u a.val
  let val (i : Fin (paramΛ t)) : Z := ((if X.testBit i then residueWeight N i else 0 : ℕ) : Z)
  have hu : 1 ≤ u := by simp only [u, reductionWidth]; omega
  let : NeZero (2 ^ u) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  let : Std.Associative (fun a b : Z => a + b) := ⟨add_assoc⟩
  let : Std.LawfulIdentity (fun a b : Z => a + b) (0 : Z) := { left_id := zero_add, right_id := add_zero }
  have hop (a b : Z) :
      (packedOp (lowAdder (adder u))).eval nandInterpretation (Fin.append (repr a) (repr b)) =
        repr (a + b) := by
    rw [show repr (a + b) = packedBits u (a.val + b.val) from by
          change packedBits u (a + b).val = _
          rw [ZMod.val_add, packedBits_mod]]
    dsimp only [repr, packedBits]
    rw [eval_packedOp, eval_lowAdder (hadd u hu a.val b.val (ZMod.val_lt a) (ZMod.val_lt b))]
  have hunit : (constantWord (paramΛ t) u 0).eval nandInterpretation (packedBits (paramΛ t) X) =
      repr 0 := by
    rw [packedBits, eval_constantWord]
    simpa only [repr, Nat.cast_zero] using (packedBits_zmod u 0).symm
  have hleaf (i : Fin (paramΛ t)) :
      (weightedWord (paramΛ t) u i (residueWeight N i)).eval nandInterpretation
          (packedBits (paramΛ t) X) = repr (val i) :=
    (eval_weightedWord i (bitsOf (paramΛ t) X)).trans (packedBits_zmod ..).symm
  have h := eval_balanced_map (packedOp (lowAdder (adder u))) (constantWord (paramΛ t) u 0)
    (fun i => weightedWord (paramΛ t) u i (residueWeight N i)) (packedBits (paramΛ t) X)
    repr val (fun a b : Z => a + b) 0 hop hunit (List.ofFn fun i => i) (fun i _ => hleaf i)
  simp only [List.map_ofFn, Function.comp_apply, ← List.sum_eq_foldr, List.sum_ofFn] at h
  have hval : (∑ i, val i) = (reductionValue t N X : Z) := by
    simp only [val, reductionValue, Nat.cast_sum]
  rw [hval, show repr (reductionValue t N X : Z) = packedBits u (reductionValue t N X) from
    packedBits_zmod ..] at h
  exact h

private theorem eval_intervalCircuit (cmp : ComparisonFamily)
    (hcmp : ∀ u a, 1 ≤ u → 1 ≤ a → a ≤ 2 ^ u → ∀ x : ℕ, x < 2 ^ u →
      (cmp (u, a)).eval (bitsOf u x) 0 = decide (a ≤ x))
    {t N R : ℕ} (ht : 1 ≤ t) (hN : IsModulus t N) (hR : R < 2 ^ (reductionWidth t))
    (z : Fin (paramΛ t)) :
    Circuit.eval (intervalCircuit cmp (reductionWidth t) N z) nandInterpretation
        (packedBits (reductionWidth t) R) 0 =
      decide (intervalLower N z ≤ R ∧ R < intervalUpper N z) := by
  let u := reductionWidth t
  have hu : 1 ≤ u := by simp only [u, reductionWidth]; omega
  obtain ⟨hl₁, hl₂, hh₁, hh₂⟩ := intervals_in_range ht hN z
  have h₁ := hcmp u (intervalLower N z) hu hl₁ hl₂ R hR
  have h₂ := hcmp u (intervalUpper N z) hu hh₁ hh₂ R hR
  dsimp only [u, NandCircuit.eval] at h₁ h₂
  simp only [intervalCircuit, Circuit.eval_comp, Circuit.eval_append, eval_andNotGate,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) by rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) by rfl, Fin.append_left, Fin.append_right,
    packedBits, withConstants, h₁, h₂, Bool.decide_and, ← decide_not, Nat.not_le]

private theorem foldr_or_eq_any (l : List Bool) : l.foldr (· || ·) false = l.any id := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

private theorem eval_testCircuit (cmp : ComparisonFamily)
    (hcmp : ∀ u a, 1 ≤ u → 1 ≤ a → a ≤ 2 ^ u → ∀ x : ℕ, x < 2 ^ u →
      (cmp (u, a)).eval (bitsOf u x) 0 = decide (a ≤ x))
    {t N R : ℕ} (ht : 1 ≤ t) (hN : IsModulus t N) (hR : R < 2 ^ (reductionWidth t)) :
    Circuit.eval (testCircuit cmp t N) nandInterpretation (packedBits (reductionWidth t) R) 0 =
      decide (∃ z : Fin (paramΛ t), intervalLower N z ≤ R ∧ R < intervalUpper N z) := by
  let u := reductionWidth t
  let repr (b : Bool) (_ : Fin 1) := b
  let val (z : Fin (paramΛ t)) := decide (intervalLower N z ≤ R ∧ R < intervalUpper N z)
  have hleaf (i : Fin (paramΛ t)) :
      Circuit.eval (intervalCircuit cmp u N i) nandInterpretation (packedBits u R) = repr (val i) := by
    funext j
    have hj : j = 0 := Subsingleton.elim ..
    rw [hj]
    exact eval_intervalCircuit cmp hcmp ht hN hR i
  have hop (a b : Bool) :
      orGate.eval nandInterpretation (Fin.append (repr a) (repr b)) = repr (a || b) := by
    funext j
    have hj : j = 0 := Subsingleton.elim ..
    rw [hj, eval_orGate]
    rfl
  have hunit :
      (Circuit.wiring nandSignature (fun _ : Fin 1 => constantWire u false)).eval
        nandInterpretation (packedBits u R) = repr false := by
    funext i
    exact eval_constantWire (bitsOf u R) false
  have h := eval_balanced_map orGate
    (Circuit.wiring nandSignature (fun _ => constantWire u false))
    (fun z : Fin (paramΛ t) => intervalCircuit cmp u N z) (packedBits u R)
    repr val (· || ·) false hop hunit (List.ofFn fun i => i) (fun i _ => hleaf i)
  have h0 := congrFun h 0
  simp only [List.map_ofFn, repr, foldr_or_eq_any] at h0
  change Circuit.eval (testCircuit cmp t N) nandInterpretation (packedBits u R) 0 =
    (List.ofFn val).any id at h0
  rw [h0]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, id_eq, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · rintro ⟨b, ⟨i, rfl⟩, hi⟩
    exact ⟨i, of_decide_eq_true hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨val i, ⟨i, rfl⟩, decide_eq_true hi⟩

/-- Correctness of the decoder circuit from the arithmetic gadgets' semantics. -/
theorem decoder_eval
    {adder : AdderFamily} {cmp : ComparisonFamily} {mult : MultiplierFamily}
    (hadd : ∀ u, 1 ≤ u → ∀ a b : ℕ, a < 2 ^ u → b < 2 ^ u →
      (adder u).eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf (u + 1) (a + b))
    (hcmp : ∀ u a, 1 ≤ u → 1 ≤ a → a ≤ 2 ^ u → ∀ x : ℕ, x < 2 ^ u →
      (cmp (u, a)).eval (bitsOf u x) 0 = decide (a ≤ x))
    (hmul : ∀ u, 8 ≤ u → ∀ a b : ℕ, a < 2 ^ u → b < 2 ^ u →
      (mult u).eval (Fin.append (bitsOf u a) (bitsOf u b)) = bitsOf u (a * b % 2 ^ u))
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) {c : List ℕ} (hc : IsDecList t N c)
    (x : Fin (4 * t) → Bool) :
    (decoder adder mult cmp (t, N, c)).eval x 0 = dec t N c x := by
  change ((testCircuit cmp t N).comp
      ((reductionCircuit adder t N).comp (productCircuit mult t c))).eval
        nandInterpretation (withConstants x) 0 = dec t N c x
  simp only [Circuit.eval_comp]
  have ht₁ : 1 ≤ t := by omega
  rw [eval_productCircuit mult hmul t ht, eval_reductionCircuit adder hadd t N ht₁,
    eval_testCircuit cmp hcmp ht₁ hN (reductionValue_lt ht₁ hN _)]
  exact decoder_interval_eq ht₁ hN hc x

end LevelledHE.Lib.Decoder

end
