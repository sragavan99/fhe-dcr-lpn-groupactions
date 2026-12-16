module

public import LevelledHE.Defs.Gates
public import LevelledHE.Statements.lem_bounded_lift
public import LevelledHE.Lib.Transition.DictionaryEval
public import Mathlib.Tactic.Ring

/-! A slot polynomial agrees at the true point with its dictionary terms.

Adapted from the first version's `LevelledHE.Lib.Slots.SlotPolynomial`. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

open MvPolynomial

variable {π : TransitionParams}

private theorem boolEval_map_intCast {σ : Type*} (p : MvPolynomial σ ℤ) (z : σ → Bool) :
    boolEval z (map (Int.castRingHom ℚ) p) = ((boolEval z p : ℤ) : ℚ) := by
  change eval (fun v => if z v then (1 : ℚ) else 0) (map (Int.castRingHom ℚ) p) =
    (Int.castRingHom ℚ) (eval (fun v => if z v then (1 : ℤ) else 0) p)
  rw [eval_map, eval₂_comp]
  refine congrArg (fun f => eval₂ (Int.castRingHom ℚ) f p) ?_
  funext v
  cases hz : z v <;> simp [hz]

private noncomputable def decPolyRat (pub : TransitionPublic π) (c : ℕ) (coins : DecCoins π) :
    MvPolynomial (Var π) ℚ :=
  map (Int.castRingHom ℚ) (decPoly pub (c : ZMod (pub.N ^ 2)) coins)

private noncomputable def slotPoly (pub : TransitionPublic π) (coins : SlotCoins π) :
    SlotGate → MvPolynomial (Var π) ℚ
  | .nand c₁ c₂ => C (1 / 2) - C (2 / (pub.N : ℚ) ^ 4) *
      decPolyRat pub c₁ (coins 0) * decPolyRat pub c₂ (coins 1)
  | .id c => C (((pub.N : ℚ) ^ 2)⁻¹) * decPolyRat pub c (coins 0)
  | .const b => C (if b then 1 / 2 else 0)

private theorem boolEval_slotPoly (pub : TransitionPublic π) (coins : SlotCoins π)
    (gate : SlotGate) (z : Var π → Bool) : boolEval z (slotPoly pub coins gate) =
      slotPsi pub coins gate z := by
  have h (c : ℕ) (coins' : DecCoins π) :
      boolEval z (decPolyRat pub c coins') = decValue pub c coins' z :=
    boolEval_map_intCast _ _
  cases gate with
  | nand c₁ c₂ =>
    simp only [slotPoly, slotPsi, boolEval, map_sub, map_mul, eval_C]
    change 1 / 2 - (2 / (pub.N : ℚ) ^ 4) * boolEval z (decPolyRat pub c₁ (coins 0)) *
      boolEval z (decPolyRat pub c₂ (coins 1)) = _
    rw [h, h]
    ring
  | id c =>
    simp only [slotPoly, slotPsi, boolEval, map_mul, eval_C]
    change ((pub.N : ℚ) ^ 2)⁻¹ * boolEval z (decPolyRat pub c (coins 0)) = _
    rw [h, div_eq_mul_inv, mul_comm]
  | const b => simp only [slotPoly, slotPsi, boolEval, eval_C]

private theorem slotPoly_fieldDegree_le (lift : Statements.lem_bounded_lift)
    (hπ : π.Admissible) {key : TransitionKey π} (hk : key.Valid)
    (coins : SlotCoins π) (gate : SlotGate) (hu : gate.OperandsUnits key.pub.N)
    (r : ℕ) (hr : r ∈ π.R) :
    fieldDegree (slotPoly key.pub coins gate) r ≤ 4 * π.W r := by
  have hdec (c : ℕ) (hc : IsUnit (c : ZMod (key.pub.N ^ 2))) (u : DecCoins π) :
      fieldDegree (decPolyRat key.pub c u) r ≤ 2 * π.W r :=
    (fieldDegree_map_le (Int.castRingHom ℚ) _ r).trans
      ((lift π hπ key hk (c : ZMod (key.pub.N ^ 2)) hc u).1 r hr)
  have hscale (a : ℚ) (p : MvPolynomial (Var π) ℚ) :
      fieldDegree (C a * p) r ≤ fieldDegree p r := by
    simpa only [fieldDegree_C, zero_add] using fieldDegree_mul (C a) p r
  cases gate with
  | nand c₁ c₂ =>
    unfold slotPoly
    refine (fieldDegree_sub _ _ r).trans ?_
    rw [fieldDegree_C, zero_max]
    refine (fieldDegree_mul _ _ r).trans ?_
    have h₁ := (hscale (2 / (key.pub.N : ℚ) ^ 4) (decPolyRat key.pub c₁ (coins 0))).trans
      (hdec c₁ hu.1 (coins 0))
    have h₂ := hdec c₂ hu.2 (coins 1)
    exact (Nat.add_le_add h₁ h₂).trans (by omega)
  | id c =>
    exact (hscale _ _).trans ((hdec c hu (coins 0)).trans (by omega))
  | const b =>
    simp only [slotPoly, fieldDegree_C, Nat.zero_le]

/-- The degree bound lets the slot omit all terms outside the dictionary at an admissible mask. -/
theorem slotPsi_eq_sum (lift : Statements.lem_bounded_lift) (hπ : π.Admissible)
    {key : TransitionKey π} (hk : key.Valid) (coins : SlotCoins π) (gate : SlotGate)
    (hu : gate.OperandsUnits key.pub.N) :
    slotPsi key.pub coins gate (truePoint key.mask) =
      ∑ I ∈ dictionary π, mobiusCoeff (slotPsi key.pub coins gate) I *
        (if ∀ v ∈ I, truePoint key.mask v then 1 else 0) := by
  let p := slotPoly key.pub coins gate
  have hp : (fun z => boolEval z p) = slotPsi key.pub coins gate :=
    funext (boolEval_slotPoly key.pub coins gate)
  have hdeg := slotPoly_fieldDegree_le lift hπ hk coins gate hu
  have he := boolEval_eq_dictionaryPoly p hdeg key.mask hk.weight_le
  change (fun z => boolEval z p) (truePoint key.mask) = _ at he
  rw [hp] at he
  rw [he]
  simp only [dictionaryPoly, boolEval, map_sum, map_mul, eval_C]
  apply Finset.sum_congr rfl
  intro I _
  rw [← boolEval, boolEval_monomialOf_eq_ite]
  split_ifs <;> rfl

end LevelledHE.Lib.Transition

end
