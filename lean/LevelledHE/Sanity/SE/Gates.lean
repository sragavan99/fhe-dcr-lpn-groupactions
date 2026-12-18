module

public import LevelledHE.Defs.SE.Gates
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-! Toy slots at `t = 20`, `ell = 6`, `N = 35`. The zero-degree example exercises the empty
monomial and ties-to-down rounding. The one-prime read exercises different lift tapes. -/

@[expose] public section

namespace LevelledHE.Sanity.SE

def slotToy : SE.TransitionParams :=
  { t := 20, ell := 6, Kstar := 8, T := 0, P := ∅, R := ∅, W := fun _ => 1, d := 0 }

def slotToyPub : SE.TransitionPublic slotToy := ⟨35, fun _ => (2, 144)⟩

theorem slotToy_dict : SE.dictionary slotToy = {∅} := by
  decide +kernel

theorem slotToy_poly (c : SE.Pair) (coins : SE.DecCoins slotToy) (z : SE.Var slotToy → Bool) :
    SE.decPolyValue slotToyPub c coins z = -1 := by
  let : IsEmpty (slotToy.P : Type) := ⟨fun P => by simpa [slotToy] using P.property⟩
  have hInv : SE.inverseResidue slotToyPub.N slotToy.Q = 1 := by decide +kernel
  simp [SE.decPolyValue, Finset.univ_eq_empty, hInv]

/-- The identity normalizes by `N²` and NAND subtracts the product normalized by `N⁴`. -/
example (coins : SE.SlotCoins slotToy) :
    SE.slotPsi slotToyPub coins (.id (1, 1)) (SE.truePoint 0) = -1 / (35 : ℚ) ^ 2 ∧
    SE.slotPsi slotToyPub coins (.nand (1, 1) (1, 1)) (SE.truePoint 0) =
      1 / 2 - 2 / (35 : ℚ) ^ 4 := by
  simp only [SE.slotPsi, slotToy_poly]
  norm_num [slotToyPub]

example : (1 / 2 - 2 / (35 : ℚ) ^ 4) ≠ 1 / 2 + 2 / (35 : ℚ) ^ 4 := by norm_num

theorem slotToy_coeff (coins : SE.SlotCoins slotToy) (b : Bool) :
    SE.slotCoeff slotToyPub (.const b) coins ∅ = if b then 1 / 2 else 0 := by
  simp [SE.slotCoeff, slotToy_dict, mobiusCoeff, SE.slotPsi]

example (coins : SE.SlotCoins slotToy) :
    SE.slotCoeff slotToyPub (.const true) coins ({⟨0, by decide⟩} : Finset (SE.Var slotToy)) = 0 := by
  simp [SE.slotCoeff, slotToy_dict]

/-- The constant-one pair is `(2,144)^17` under the toy modulus. Ties up would use 18. -/
theorem slotToy_true (coins : SE.SlotCoins slotToy) :
    SE.slotOutput slotToyPub (.const true) coins = (1222, 464) := by
  have hExp : res (roundDown ((35 : ℚ) * (1 / 2))) 35 = 17 := by norm_num [roundDown, res]
  unfold SE.slotOutput SE.evalMonomials
  rw [slotToy_dict]
  simp only [Finset.prod_singleton, slotToy_coeff, ↓reduceIte]
  change (((2 : ZMod (35 ^ 2)) ^ res (roundDown ((35 : ℚ) * (1 / 2))) 35).val,
    ((144 : ZMod (35 ^ 2)) ^ res (roundDown ((35 : ℚ) * (1 / 2))) 35).val) = _
  rw [hExp]
  decide +kernel

theorem slotToy_false (coins : SE.SlotCoins slotToy) :
    SE.slotOutput slotToyPub (.const false) coins = (1, 1) := by
  have hExp : res (roundDown ((35 : ℚ) * 0)) 35 = 0 := by norm_num [roundDown, res]
  unfold SE.slotOutput SE.evalMonomials
  rw [slotToy_dict]
  simp only [Finset.prod_singleton, slotToy_coeff]
  change (((2 : ZMod (35 ^ 2)) ^ res (roundDown ((35 : ℚ) * 0)) 35).val,
    ((144 : ZMod (35 ^ 2)) ^ res (roundDown ((35 : ℚ) * 0)) 35).val) = _
  rw [hExp]
  decide +kernel

example : SE.IsPairPlaintext 35 2 (1222, 464) 17 ∧
    SE.pairPow 35 (2, 144) 18 = (1219, 666) := by decide +kernel

example : SE.slotOfGate [(2, 144), (8, 323)] (.nand 1 0) = .nand (8, 323) (2, 144) := rfl

example : SE.slotOfGate [(2, 144), (8, 323)] (.id 1) = .id (8, 323) := rfl

example : SE.slotOfGate [(2, 144)] (.id 1) = .id (1, 1) := rfl

def constantLayer : LeveledCircuit := ⟨0, [[.const false, .const true]]⟩

example (coins : ℕ → ℕ → SE.SlotCoins slotToy) :
    SE.runSlots (fun _ => slotToyPub) ⟨1, []⟩ [(8, 323)] coins 0 = [(8, 323)] := rfl

example (coins : ℕ → ℕ → SE.SlotCoins slotToy) :
    SE.runSlots (fun _ => slotToyPub) constantLayer [] coins 1 = [(1, 1), (1222, 464)] := by
  change [SE.slotOutput slotToyPub (.const false) (coins 0 0),
    SE.slotOutput slotToyPub (.const true) (coins 0 1)] = _
  rw [slotToy_false, slotToy_true]

def oneConstant : LeveledCircuit := ⟨0, [[.const true]]⟩

example : SE.laneRun slotToy 1 (fun _ => slotToyPub) oneConstant [] = pure (1222, 464) := by
  have h (coins : ℕ → ℕ → SE.SlotCoins slotToy) :
      (SE.runSlots (fun _ => slotToyPub) oneConstant [] coins 1).getD 0 (1, 1) = (1222, 464) := by
    change SE.slotOutput slotToyPub (.const true) (coins 0 0) = _
    exact slotToy_true _
  simp only [SE.laneRun, h]
  simp [SE.drawRunCoins, oneConstant, SE.drawSlotCoins]

def liftToy : SE.TransitionParams :=
  { slotToy with P := {3}, R := {3}, T := 7, d := 1 }

def liftToyKey : SE.TransitionKey liftToy := ⟨⟨35, fun _ => (1, 1)⟩, 1, 0⟩

def firstPrime : liftToy.P := ⟨3, by decide⟩

def secondPrime : liftToy.R := ⟨3, by decide⟩

def goodLiftTape : SE.DecCoins liftToy := fun _ r _ =>
  ⟨1, by
    have hr : r.val = 3 := by simpa [liftToy] using r.property
    rw [hr]
    decide⟩

private theorem liftToy_eval (pub : SE.TransitionPublic liftToy) (c : SE.Pair) (x : ℕ)
    (P : liftToy.P) (r : liftToy.R) (coins : SE.DecCoins liftToy) :
    boolEval (SE.truePoint x) (SE.decRead pub c P r coins) =
      SE.liftedValue r (SE.checksumWeights liftToy pub.N c P) (coins P r) (SE.truePoint x) := by
  simp only [SE.decRead, SE.liftedRead, SE.liftedValue, boolEval, map_add, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, mul_ite, mul_one, mul_zero]

/-- At the bits of `x = 1`, the first lift coin 1 gives `Y = 1` within the interval. -/
theorem goodLift (P : liftToy.P) (r : liftToy.R) :
    SE.IntervalEvent (π := liftToy) 1 r (SE.decRead liftToyKey.pub (8, 1) P r goodLiftTape) := by
  have hP : P = firstPrime := Subtype.ext (by simpa [liftToy, firstPrime] using P.property)
  have hr : r = secondPrime := Subtype.ext (by simpa [liftToy, secondPrime] using r.property)
  subst P
  subst r
  rw [SE.IntervalEvent, liftToy_eval]
  decide +kernel

/-- The first lift coin 0 gives `Y = -2`, beyond the toy half-width of 1. -/
theorem badLift :
    ¬ SE.IntervalEvent (π := liftToy) 1 secondPrime
      (SE.decRead liftToyKey.pub (8, 1) firstPrime secondPrime (SE.zeroDecCoins liftToy)) := by
  rw [SE.IntervalEvent, liftToy_eval]
  decide +kernel

def goodSlotTape : SE.SlotCoins liftToy := fun _ => goodLiftTape

def mixedSlotTape : SE.SlotCoins liftToy := ![goodLiftTape, SE.zeroDecCoins liftToy]

/-- The singleton coefficient subtracts the value at the empty point. -/
example : SE.slotCoeff liftToyKey.pub (.id (8, 1)) goodSlotTape
    ({⟨0, by decide⟩} : Finset (SE.Var liftToy)) = -(408 : ℚ) / 35 ^ 2 := by
  decide +kernel

example : SE.SlotReadsInInterval liftToyKey goodSlotTape (.nand (8, 1) (8, 1)) :=
  ⟨goodLift, goodLift⟩

example : SE.SlotReadsInInterval liftToyKey mixedSlotTape (.id (8, 1)) := goodLift

private theorem nandReads {π : SE.TransitionParams} (key : SE.TransitionKey π)
    (coins : SE.SlotCoins π) (c₁ c₂ : SE.Pair) :
    SE.SlotReadsInInterval key coins (.nand c₁ c₂) ↔
      SE.SlotReadsInInterval key coins (.id c₁) ∧
        SE.SlotReadsInInterval key (fun _ => coins 1) (.id c₂) := by
  simp only [SE.SlotReadsInInterval]

/-- Equal operands in a NAND slot still require a successful read on both tapes. -/
example : ¬ SE.SlotReadsInInterval liftToyKey mixedSlotTape (.nand (8, 1) (8, 1)) := by
  rw [nandReads]
  exact fun h => badLift (h.2 firstPrime secondPrime)

def twoCopies : LeveledCircuit := ⟨1, [[.id 0, .id 0]]⟩

example : SE.RunReadsInInterval (fun _ => liftToyKey) twoCopies [(8, 1)]
    (fun _ _ => goodSlotTape) := by
  intro h hh k hk
  change h < 1 at hh
  interval_cases h
  change k < 2 at hk
  interval_cases k <;> exact goodLift

/-- The second gate's tape can fail even when the first gate on the same input succeeds. -/
example : ¬ SE.RunReadsInInterval (fun _ => liftToyKey) twoCopies [(8, 1)]
    (fun _ k => if k = 0 then goodSlotTape else fun _ => SE.zeroDecCoins liftToy) := by
  intro h
  have hSecond := h 0 (by decide) 1 (by decide)
  exact badLift (hSecond firstPrime secondPrime)

private def twoLevelCircuit : LeveledCircuit := ⟨1, [[.id 0], [.id 0]]⟩

private def twoLevelKeys (h : ℕ) : SE.TransitionKey liftToy :=
  if h = 0 then
    ⟨⟨35, fun I => if I = {⟨0, by decide⟩} then (884, 1) else (1, 1)⟩, 1, 2⟩
  else ⟨liftToyKey.pub, 2, 0⟩

private def twoLevelTape (h _ : ℕ) : SE.SlotCoins liftToy := fun _ P r i =>
  if i.val = h then goodLiftTape P r i else SE.zeroDecCoins liftToy P r i

/-- The first identity's singleton row contributes `(884,1)^23 = (4,1)` modulo `35²`.
This output is the second identity's operand. -/
private theorem twoLevelFirstOutput :
    SE.runSlots (fun h => (twoLevelKeys h).pub) twoLevelCircuit [(4, 1)] twoLevelTape 1 =
      [(4, 1)] := by
  decide +kernel

example : SE.runSlots (fun h => (twoLevelKeys h).pub) twoLevelCircuit
    [(4, 1)] twoLevelTape 2 = [(1, 1)] := by
  decide +kernel

private theorem twoLevelRead (h : ℕ) (hh : h < 2) (P : liftToy.P) (r : liftToy.R) :
    SE.IntervalEvent (π := liftToy) (twoLevelKeys h).src r
      (SE.decRead (twoLevelKeys h).pub (4, 1) P r (twoLevelTape h 0 0)) := by
  have hP : P = firstPrime := Subtype.ext (by simpa [liftToy, firstPrime] using P.property)
  have hr : r = secondPrime := Subtype.ext (by simpa [liftToy, secondPrime] using r.property)
  subst P
  subst r
  rw [SE.IntervalEvent, liftToy_eval]
  interval_cases h <;> decide +kernel

/-- The two reads use exponents 1 and 2, selecting different lift coins for the same pair. -/
example : SE.RunReadsInInterval twoLevelKeys twoLevelCircuit [(4, 1)] twoLevelTape := by
  intro h hh k hk
  change h < 2 at hh
  interval_cases h
  · change k < 1 at hk
    interval_cases k
    exact twoLevelRead 0 (by decide)
  · change k < 1 at hk
    interval_cases k
    change SE.SlotReadsInInterval (twoLevelKeys 1) (twoLevelTape 1 0)
      (SE.slotOfGate
        (SE.runSlots (fun h => (twoLevelKeys h).pub) twoLevelCircuit [(4, 1)] twoLevelTape 1)
        (.id 0))
    rw [twoLevelFirstOutput]
    exact twoLevelRead 1 (by decide)

/-- Advancing the table index switches the first read to exponent 2 and yields `Y = -2`. -/
example : ¬ SE.RunReadsInInterval (fun h => twoLevelKeys (h + 1))
    twoLevelCircuit [(4, 1)] twoLevelTape := by
  intro h
  have first := h 0 (by decide) 0 (by decide) firstPrime secondPrime
  change SE.IntervalEvent (π := liftToy) 2 secondPrime
    (SE.decRead (twoLevelKeys 1).pub (4, 1) firstPrime secondPrime (twoLevelTape 0 0 0)) at first
  rw [SE.IntervalEvent, liftToy_eval] at first
  exact (by decide +kernel : ¬ _) first

example : SE.drawSlotCoins liftToy (.nand 0 0) = (do
    let first ← SE.drawDecCoins liftToy
    let second ← SE.drawDecCoins liftToy
    pure ![first, second]) := rfl

example : SE.drawSlotCoins liftToy (.const true) = pure (fun _ => SE.zeroDecCoins liftToy) := rfl

/-- Projecting a response from the second wire uses the second draw program. -/
example : (do
    let tape ← SE.drawRunCoins liftToy twoCopies
    pure (tape 0 1 0 firstPrime secondPrime ⟨0, by decide⟩).val) = (do
    let _ ← SE.drawDecCoins liftToy
    let second ← SE.drawDecCoins liftToy
    pure (second firstPrime secondPrime ⟨0, by decide⟩).val) := by
  simp [SE.drawRunCoins, twoCopies, SE.drawSlotCoins, List.mapM, List.mapM.loop]

end LevelledHE.Sanity.SE

end
