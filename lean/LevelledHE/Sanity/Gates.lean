module

public import LevelledHE.Defs.Gates
public import LevelledHE.Sanity.Transition
public import LevelledHE.Sanity.Moduli
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sanity checks for `Defs/Gates.lean`

Paper: section "Gates and the error recurrence": `def:slot`, "Numbers" (`⌊x⌉` rounds ties down),
and `B₀`, `E_h` of "The error recurrence".

Small instances: `π₀` has no CRT primes and no small primes, so there are no indicator variables,
`Q = 1`, `J = 1` and every decryption polynomial is the constant `-[Q^{-1}]_{N²} = -1`; `π₁` has
`ℛ = {3}`, `d_3 = 1`, so the dictionary contains the empty term and the two singleton terms
`{z_{3,0,1}}`, `{z_{3,0,2}}`. The
parameters are not admissible (no small instance is); the definitions make sense for all of them.

Slots are checked with a source modulus different from the target (`77 → 5`, with the randomized
`Enc_5(1) = 17` as `Enc_{N'}(z_∅)`), so that `Ψ` must use `N` and the exponents must use `N'`; NAND and
identity slots are computed at `π₀` next to mutants of `Ψ`. One slot has a negative rounded
coefficient (the identity slot on the key `5 → 35`, exponent `[-1]_35 = 34`), which separates the
reduction `[·]_{N'}` of the exponents from a clamp at `0` and from a reduction modulo the source
`N`. The decryption polynomial of `πex` depends on the two indicators for a single coordinate.
The identity slot retains both singleton terms. In a NAND slot the conflicting pair is dropped.
A NAND on two equal operands reads them with two different tapes, and a level of two gates on the same
wire separates `RunReadsInInterval` (each gate with its own tape) from reading every gate with the
first gate's tape. The last section shows that the error bound `E_Γ ≤ 1/32` of `lem:recurrence` is
met at admissible parameters (`π128`, `Γ = 0, 1`).
-/

@[expose] public section

namespace LevelledHE.Sanity.Gates

open LevelledHE MvPolynomial
open scoped Matrix

/-! ### `roundDown` -/

/-- Ties are rounded down: `⌊1/2⌉ = 0`, `⌊-1/2⌉ = -1`, `⌊35/2⌉ = 17`. -/
theorem roundDown_ties : roundDown (1 / 2) = 0 ∧ roundDown (-1 / 2) = -1 ∧ roundDown (35 / 2) = 17 ∧
    roundDown (3 / 2) = 1 := by norm_num [roundDown]

/-- Away from ties it is the nearest integer. -/
theorem roundDown_near : roundDown (7 / 10) = 1 ∧ roundDown (3 / 10) = 0 ∧ roundDown (-7 / 10) = -1 ∧
    roundDown 2 = 2 := by norm_num [roundDown]

/-- Mutant: Mathlib's `round`, which rounds ties up. -/
theorem mutant_round : round (1 / 2 : ℚ) ≠ roundDown (1 / 2) ∧ round (35 / 2 : ℚ) ≠ roundDown (35 / 2) := by
  norm_num [roundDown, round_eq]

/-- Mutant: `⌊x + 1/2⌋`, which also rounds ties up. -/
def roundFloorMutant (x : ℚ) : ℤ := ⌊x + 1 / 2⌋

theorem mutant_roundFloor : roundFloorMutant (1 / 2) ≠ roundDown (1 / 2) := by
  norm_num [roundFloorMutant, roundDown]

/-- **`lem:one-slot`(c) at `N' = 35`**: the exponent of `Enc_{N'}(z_∅)` in a constant slot for `1`
is `[⌊N'/2⌉]_{N'} = ⌊N'/2⌋ = 17`, because ties are rounded down. With ties up it would be `18`. -/
theorem constSlot_exponent : res (roundDown ((35 : ℚ) * (1 / 2))) 35 = 17 ∧
    res (round ((35 : ℚ) * (1 / 2))) 35 = 18 := by
  norm_num [roundDown, round_eq, res]

/-! ### Two small parameter sets -/

/-- No primes at all: no indicator variables, `Q = 1`, `t = 3` (`N_* = 16`), `K_* = 4`. -/
def π₀ : TransitionParams where
  t := 3
  Kstar := 4
  T := 0
  w := fun _ => 1
  P := ∅
  R := ∅
  d := fun _ => 1
  W := fun _ => 3

/-- `ℛ = {3}` and `d_3 = 1`: two indicators of the same coordinate. -/
def π₁ : TransitionParams where
  t := 3
  Kstar := 4
  T := 0
  w := fun _ => 1
  P := ∅
  R := {3}
  d := fun _ => 1
  W := fun _ => 3

/-- A public part from `35` to `N'`, whose encrypted monomials are all `m`. -/
def pubTo {π : TransitionParams} (N' m : ℕ) : TransitionPublic π where
  N := 35
  N' := N'
  A := fun _ _ _ => 0
  y := fun _ _ => 0
  monomials := fun _ => m

theorem isEmpty_var_π₀ : IsEmpty (Var π₀) :=
  ⟨fun v => by simpa [π₀, TransitionParams.mem_varSet] using v.2⟩

/-! ### Slots -/

theorem univ_finset_var_π₀ : (Finset.univ : Finset (Finset (Var π₀))) = {∅} := by
  have := isEmpty_var_π₀
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_univ _, fun I _ => Finset.eq_empty_of_isEmpty I⟩

theorem dictionary_π₀ : dictionary π₀ = {∅} := by
  unfold dictionary
  rw [univ_finset_var_π₀, Finset.filter_singleton]
  simp

/-- The output formula of `def:slot` for an arbitrary function `Ψ` in place of `slotPsi`, to compute
the outputs of mutants of `Ψ`. -/
noncomputable def slotOutputOfPsi {π : TransitionParams} (pub : TransitionPublic π)
    (Ψ : (Var π → Bool) → ℚ) : ℕ :=
  (∏ I ∈ dictionary π,
    ((pub.monomials I : ℕ) : ZMod (pub.N' ^ 2)) ^
      res (roundDown ((pub.N' : ℚ) * mobiusCoeff Ψ I)) pub.N').val

/-- `slotOutput` is the output formula applied to the slot's `Ψ`. -/
theorem slotOutput_eq_ofPsi {π : TransitionParams} (pub : TransitionPublic π) (gate : SlotGate)
    (coins : SlotCoins π) : slotOutput pub gate coins = slotOutputOfPsi pub (slotPsi pub coins gate) := by
  simp only [slotOutput, slotOutputOfPsi, evalMonomials]
  congr 1
  exact Finset.prod_congr rfl (fun I hI => by rw [slotCoeff, ite_eq_left hI])

/-- Without indicator variables, a slot outputs `Enc_{N'}(z_∅)^{[⌊N' Ψ⌉]_{N'}}`. -/
theorem slotOutput_π₀ (pub : TransitionPublic π₀) (gate : SlotGate) (coins : SlotCoins π₀) :
    slotOutput pub gate coins = (((pub.monomials ∅ : ℕ) : ZMod (pub.N' ^ 2)) ^
      res (roundDown ((pub.N' : ℚ) * slotPsi pub coins gate (indicatorPoint ∅))) pub.N').val := by
  rw [slotOutput_eq_ofPsi, slotOutputOfPsi, dictionary_π₀]
  simp only [Finset.prod_singleton, mobiusCoeff,
    Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul]

/-- **The constant slot for `1`**, with `Enc_35(z_∅) = 36` (plaintext `1`): the output is
`36^17 = 1 + 17 · 35`, the clean bit encryption of `1` (`lem:one-slot`(c)). -/
theorem constSlot_π₀ (coins : SlotCoins π₀) :
    slotOutput (pubTo (π := π₀) 35 36) (.const true) coins = 596 := by
  rw [slotOutput_π₀]
  simp only [slotPsi, pubTo, ↓reduceIte]
  norm_num [roundDown, res]
  decide

/-- The constant slot for `0` outputs `1`, the clean bit encryption of `0`. -/
theorem constSlot_π₀_false (coins : SlotCoins π₀) :
    slotOutput (pubTo (π := π₀) 35 36) (.const false) coins = 1 := by
  rw [slotOutput_π₀]
  simp only [slotPsi, pubTo]
  norm_num [roundDown, res]
  decide

/-- With no primes, `Φ_c = -[Q^{-1}]_{N²} = -1` at every point (here `Q = 1`). -/
theorem decValue_π₀ (c : ℕ) (coins : DecCoins π₀) (z : Var π₀ → Bool) :
    decValue (pubTo (π := π₀) 35 36) c coins z = -1 := by
  have hP : IsEmpty π₀.P := ⟨fun P => by simpa [π₀] using P.2⟩
  have hQ : ((((π₀.Q : ℕ) : ZMod ((pubTo (π := π₀) 35 36).N ^ 2))⁻¹).val : ℤ) = 1 := by
    have : Fact (1 < 35 ^ 2) := ⟨by norm_num⟩
    show ((((1 : ℕ) : ZMod (35 ^ 2))⁻¹).val : ℤ) = 1
    rw [Nat.cast_one, ZMod.inv_one, ZMod.val_one, Nat.cast_one]
  rw [decValue, decPoly, Finset.univ_eq_empty, Finset.sum_empty, hQ]
  simp [boolEval]

/-- `Ψ` of a NAND slot is `1/2 - 2 Φ_{c₁} Φ_{c₂} / N⁴`, of an identity slot `Φ_c / N²`, of a constant
slot `b/2`: here with `Φ = -1` and `N = 35`. -/
theorem slotPsi_π₀ (coins : SlotCoins π₀) (z : Var π₀ → Bool) (c₁ c₂ : ℕ) :
    slotPsi (pubTo (π := π₀) 35 36) coins (.nand c₁ c₂) z = 1 / 2 - 2 / 35 ^ 4 ∧
    slotPsi (pubTo (π := π₀) 35 36) coins (.id c₁) z = -1 / 35 ^ 2 ∧
    slotPsi (pubTo (π := π₀) 35 36) coins (.const true) z = 1 / 2 := by
  simp only [slotPsi, decValue_π₀]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [pubTo]

/-- Mutant: the NAND slot with `+` instead of `-` (`Ψ = 1/2 + 2 Φ₁ Φ₂ / N⁴`). -/
noncomputable def slotPsiNandPlus {π : TransitionParams} (pub : TransitionPublic π)
    (coins : SlotCoins π) (c₁ c₂ : ℕ) (z : Var π → Bool) : ℚ :=
  1 / 2 + 2 * decValue pub c₁ (coins 0) z * decValue pub c₂ (coins 1) z / (pub.N : ℚ) ^ 4

theorem mutant_slotPsiNandPlus (coins : SlotCoins π₀) (z : Var π₀ → Bool) :
    slotPsiNandPlus (pubTo (π := π₀) 35 36) coins 0 0 z ≠
      slotPsi (pubTo (π := π₀) 35 36) coins (.nand 0 0) z := by
  rw [(slotPsi_π₀ coins z 0 0).1]
  simp only [slotPsiNandPlus, decValue_π₀]
  norm_num [pubTo]

/-! ### NAND and identity slots, and a source modulus different from the target -/

/-- Without indicator variables the output formula is `Enc_{N'}(z_∅)^{[⌊N' Ψ⌉]_{N'}}`. -/
theorem slotOutputOfPsi_π₀ (pub : TransitionPublic π₀) (Ψ : (Var π₀ → Bool) → ℚ) :
    slotOutputOfPsi pub Ψ = (((pub.monomials ∅ : ℕ) : ZMod (pub.N' ^ 2)) ^
      res (roundDown ((pub.N' : ℚ) * Ψ (indicatorPoint ∅))) pub.N').val := by
  rw [slotOutputOfPsi, dictionary_π₀]
  simp only [Finset.prod_singleton, mobiusCoeff,
    Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul]

/-- **A NAND slot at `π₀`** (`Φ = -1`, `N = N' = 35`, `Enc_35(z_∅) = 36`): `N' Ψ = 35/2 - 70/35⁴` rounds
to `17`, so the output is `36^17 = 596` (plaintext `17`). -/
theorem nandSlot_π₀ (coins : SlotCoins π₀) (c₁ c₂ : ℕ) :
    slotOutput (pubTo (π := π₀) 35 36) (.nand c₁ c₂) coins = 596 := by
  rw [slotOutput_π₀, (slotPsi_π₀ coins _ c₁ c₂).1]
  norm_num [roundDown, res, pubTo]
  decide

/-- Mutant check: with the NAND slot's `Ψ = 1/2 + 2 Φ₁ Φ₂ / N⁴` (`slotPsiNandPlus`), `N' Ψ` rounds to
`18` and the output would be `36^18 = 631`, not `596`. -/
theorem mutant_slotPsiNandPlus_output (coins : SlotCoins π₀) (c₁ c₂ : ℕ) :
    slotOutputOfPsi (pubTo (π := π₀) 35 36)
      (slotPsiNandPlus (pubTo (π := π₀) 35 36) coins c₁ c₂) = 631 ∧
    slotOutput (pubTo (π := π₀) 35 36) (.nand c₁ c₂) coins = 596 := by
  refine ⟨?_, nandSlot_π₀ coins c₁ c₂⟩
  rw [slotOutputOfPsi_π₀]
  simp only [slotPsiNandPlus, decValue_π₀]
  norm_num [roundDown, res, pubTo]
  decide

/-- **An identity slot at `π₀`**: `N' Ψ = 35 · (-1/35²) = -1/35` rounds to `0`, so the output is
`36^0 = 1` (plaintext `0`). -/
theorem idSlot_π₀ (coins : SlotCoins π₀) (c : ℕ) :
    slotOutput (pubTo (π := π₀) 35 36) (.id c) coins = 1 := by
  rw [slotOutput_π₀, (slotPsi_π₀ coins _ c c).2.1]
  norm_num [roundDown, res, pubTo]
  decide

/-- Mutant: the identity slot's `Ψ = Φ_c / N` (in place of `Φ_c / N²`). -/
noncomputable def slotPsiIdN {π : TransitionParams} (pub : TransitionPublic π) (coins : SlotCoins π)
    (c : ℕ) (z : Var π → Bool) : ℚ :=
  decValue pub c (coins 0) z / (pub.N : ℚ)

/-- Mutant check: with `Ψ = Φ_c / N` the identity slot at `π₀` would output `36^{[-1]_35} = 36^34 =
1191`, not `1`. -/
theorem mutant_slotPsiIdN_output (coins : SlotCoins π₀) (c : ℕ) :
    slotOutputOfPsi (pubTo (π := π₀) 35 36) (slotPsiIdN (pubTo (π := π₀) 35 36) coins c) = 1191 ∧
    slotOutput (pubTo (π := π₀) 35 36) (.id c) coins = 1 := by
  refine ⟨?_, idSlot_π₀ coins c⟩
  rw [slotOutputOfPsi_π₀]
  simp only [slotPsiIdN, decValue_π₀]
  norm_num [roundDown, res, pubTo]
  decide

/-- A public part from `N` to `N'`, whose encrypted monomials are all `m`. -/
def pubNN {π : TransitionParams} (N N' m : ℕ) : TransitionPublic π where
  N := N
  N' := N'
  A := fun _ _ _ => 0
  y := fun _ _ => 0
  monomials := fun _ => m

/-- With no primes, `Φ_c = -1` under every source modulus `N ≥ 2`. -/
theorem decValue_π₀_pub (pub : TransitionPublic π₀) (hN : 1 < pub.N ^ 2) (c : ℕ)
    (coins : DecCoins π₀) (z : Var π₀ → Bool) : decValue pub c coins z = -1 := by
  have hP : IsEmpty π₀.P := ⟨fun P => by simpa [π₀] using P.2⟩
  have : Fact (1 < pub.N ^ 2) := ⟨hN⟩
  have hQ : ((((π₀.Q : ℕ) : ZMod (pub.N ^ 2))⁻¹).val : ℤ) = 1 := by
    show ((((1 : ℕ) : ZMod (pub.N ^ 2))⁻¹).val : ℤ) = 1
    rw [Nat.cast_one, ZMod.inv_one, ZMod.val_one, Nat.cast_one]
  rw [decValue, decPoly, Finset.univ_eq_empty, Finset.sum_empty, hQ]
  simp [boolEval]

/-- `17 = Enc_5(1)` with the randomizer `2` (`6 · 2^5 = 192 ≡ 17 mod 25`): a randomized encryption of
`z_∅ = 1` under `N' = 5`. -/
theorem encrypt_5_1_2 : encrypt 5 1 2 = 17 := by decide

/-- **`Ψ` uses the source modulus `N`**: on the key `77 → 5`, `Ψ = 1/2 - 2/77⁴` for a NAND slot and
`Ψ = -1/77²` for an identity slot (`Φ = -1`). -/
theorem slotPsi_77_5 (coins : SlotCoins π₀) (z : Var π₀ → Bool) (c₁ c₂ : ℕ) :
    slotPsi (pubNN (π := π₀) 77 5 17) coins (.nand c₁ c₂) z = 1 / 2 - 2 / 77 ^ 4 ∧
    slotPsi (pubNN (π := π₀) 77 5 17) coins (.id c₁) z = -1 / 77 ^ 2 := by
  simp only [slotPsi, decValue_π₀_pub (pubNN (π := π₀) 77 5 17) (by decide)]
  refine ⟨?_, ?_⟩ <;> norm_num [pubNN]

/-- Mutant: `Ψ` with the target modulus `N'` in place of `N` (`Φ / N'²`, `Φ₁Φ₂ / N'⁴`). -/
noncomputable def slotPsiTarget {π : TransitionParams} (pub : TransitionPublic π)
    (coins : SlotCoins π) : SlotGate → (Var π → Bool) → ℚ
  | .nand c₁ c₂ => fun z =>
      1 / 2 - 2 * decValue pub c₁ (coins 0) z * decValue pub c₂ (coins 1) z / (pub.N' : ℚ) ^ 4
  | .id c => fun z => decValue pub c (coins 0) z / (pub.N' : ℚ) ^ 2
  | .const b => fun _ => if b then 1 / 2 else 0

/-- Mutant check: on the key `77 → 5` the identity slot's `Ψ` of the mutant is `-1/25`, not `-1/77²`.
(On every key with `N = N'`, such as those of `π₀` above, the two agree.) -/
theorem mutant_slotPsiTarget (coins : SlotCoins π₀) (z : Var π₀ → Bool) (c : ℕ) :
    slotPsiTarget (pubNN (π := π₀) 77 5 17) coins (.id c) z ≠
      slotPsi (pubNN (π := π₀) 77 5 17) coins (.id c) z := by
  rw [(slotPsi_77_5 coins z c c).2]
  simp only [slotPsiTarget, decValue_π₀_pub (pubNN (π := π₀) 77 5 17) (by decide)]
  norm_num [pubNN]

/-- **The constant slot for `1` on the key `77 → 5`** outputs `17^{[⌊5/2⌉]_5} = 17^2 = 14` modulo
`25`: the exponent is computed with the target modulus `N' = 5`. -/
theorem constSlot_77_5 (coins : SlotCoins π₀) :
    slotOutput (pubNN (π := π₀) 77 5 17) (.const true) coins = 14 := by
  rw [slotOutput_π₀]
  simp only [slotPsi, pubNN, ↓reduceIte]
  norm_num [roundDown, res]
  decide

/-- The NAND slot on the key `77 → 5`: `5 Ψ = 5/2 - 10/77⁴` rounds to `2`, so the output is `17² = 14`. -/
theorem nandSlot_77_5 (coins : SlotCoins π₀) (c₁ c₂ : ℕ) :
    slotOutput (pubNN (π := π₀) 77 5 17) (.nand c₁ c₂) coins = 14 := by
  rw [slotOutput_π₀, (slotPsi_77_5 coins _ c₁ c₂).1]
  norm_num [roundDown, res, pubNN]
  decide

/-- Mutant: the slot's exponents `[⌊N ψ_I⌉]_{N'}`, scaled by the source modulus `N` in place of
`N'`. -/
noncomputable def slotOutputNScale {π : TransitionParams} (pub : TransitionPublic π) (gate : SlotGate)
    (coins : SlotCoins π) : ℕ :=
  (∏ I ∈ dictionary π,
    ((pub.monomials I : ℕ) : ZMod (pub.N' ^ 2)) ^
      res (roundDown ((pub.N : ℚ) * mobiusCoeff (slotPsi pub coins gate) I)) pub.N').val

/-- The scaling mutant is invisible on the key `35 → 5` of `runSlots_constChain`:
`[⌊35/2⌉]_5 = [17]_5 = 2 = ⌊5/2⌉`. -/
theorem mutant_slotOutputNScale_agrees_35 (coins : SlotCoins π₀) :
    slotOutputNScale (pubTo (π := π₀) 5 6) (.const true) coins =
      slotOutput (pubTo (π := π₀) 5 6) (.const true) coins := by
  have h1 : slotOutputNScale (pubTo (π := π₀) 5 6) (.const true) coins = 11 := by
    rw [slotOutputNScale, dictionary_π₀]
    simp only [Finset.prod_singleton, mobiusCoeff,
      Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul]
    simp only [slotPsi, pubTo, ↓reduceIte]
    norm_num [roundDown, res]
    decide
  have h2 : slotOutput (pubTo (π := π₀) 5 6) (.const true) coins = 11 := by
    rw [slotOutput_π₀]
    simp only [slotPsi, pubTo, ↓reduceIte]
    norm_num [roundDown, res]
    decide
  rw [h1, h2]

/-- **The scaling mutant is told apart on the key `77 → 5`**: `[⌊77/2⌉]_5 = [38]_5 = 3 ≠ 2`, so it would
output `17^3 = 13`, not `14`. -/
theorem mutant_slotOutputNScale (coins : SlotCoins π₀) :
    slotOutputNScale (pubNN (π := π₀) 77 5 17) (.const true) coins = 13 ∧
      slotOutput (pubNN (π := π₀) 77 5 17) (.const true) coins = 14 := by
  refine ⟨?_, constSlot_77_5 coins⟩
  rw [slotOutputNScale, dictionary_π₀]
  simp only [Finset.prod_singleton, mobiusCoeff,
    Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul]
  simp only [slotPsi, pubNN, ↓reduceIte]
  norm_num [roundDown, res]
  decide

/-! ### A negative rounded coefficient -/

/-- On the key `5 → 35` (source `N = 5`, target `N' = 35`), the identity slot has
`Ψ = Φ_c / N² = -1/25` (`Φ = -1`). -/
theorem slotPsi_5_35 (coins : SlotCoins π₀) (z : Var π₀ → Bool) (c : ℕ) :
    slotPsi (pubNN (π := π₀) 5 35 36) coins (.id c) z = -1 / 25 := by
  simp only [slotPsi, decValue_π₀_pub (pubNN (π := π₀) 5 35 36) (by decide)]
  norm_num [pubNN]

/-- **An identity slot with a negative rounded coefficient** (gate 1a pre-pass, round 2): on the key
`5 → 35` with `Enc_35(z_∅) = 36`, `N' Ψ = 35 · (-1/25) = -7/5` rounds to `⌊-7/5⌉ = -1`, the exponent
is `[-1]_35 = 34`, and the output is `36^34 = 1 + 34 · 35 = 1191` modulo `35²`. Every other slot
checked here has a rounded coefficient in `[0, N')`, where the reduction `[·]_{N'}` of `def:slot` is
invisible; this one separates it from the two mutants below. -/
theorem idSlot_5_35 (coins : SlotCoins π₀) (c : ℕ) :
    slotOutput (pubNN (π := π₀) 5 35 36) (.id c) coins = 1191 := by
  rw [slotOutput_π₀, slotPsi_5_35]
  norm_num [roundDown, res, pubNN]
  decide

/-- Mutant: the exponents `⌊N' ψ_I⌉` clamped at `0` by `Int.toNat` in place of reduced to
`[⌊N' ψ_I⌉]_{N'}`. -/
noncomputable def slotOutputToNat {π : TransitionParams} (pub : TransitionPublic π) (gate : SlotGate)
    (coins : SlotCoins π) : ℕ :=
  (∏ I ∈ dictionary π,
    ((pub.monomials I : ℕ) : ZMod (pub.N' ^ 2)) ^
      (roundDown ((pub.N' : ℚ) * mobiusCoeff (slotPsi pub coins gate) I)).toNat).val

/-- **The clamping mutant is told apart by the negative coefficient**: it gives the exponent
`(-1).toNat = 0` and the output `36^0 = 1` (plaintext `0`), where the slot outputs `1191` (plaintext
`34 ≡ -1`). -/
theorem mutant_slotOutputToNat (coins : SlotCoins π₀) (c : ℕ) :
    slotOutputToNat (pubNN (π := π₀) 5 35 36) (.id c) coins = 1 ∧
      slotOutput (pubNN (π := π₀) 5 35 36) (.id c) coins = 1191 := by
  refine ⟨?_, idSlot_5_35 coins c⟩
  rw [slotOutputToNat, dictionary_π₀]
  simp only [Finset.prod_singleton, mobiusCoeff,
    Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul]
  rw [slotPsi_5_35]
  norm_num [roundDown, pubNN]
  rfl

/-- Mutant: the exponents reduced modulo the source modulus `N` (`[⌊N' ψ_I⌉]_N`) in place of the
target `N'`. -/
noncomputable def slotOutputModSource {π : TransitionParams} (pub : TransitionPublic π)
    (gate : SlotGate) (coins : SlotCoins π) : ℕ :=
  (∏ I ∈ dictionary π,
    ((pub.monomials I : ℕ) : ZMod (pub.N' ^ 2)) ^
      res (roundDown ((pub.N' : ℚ) * mobiusCoeff (slotPsi pub coins gate) I)) pub.N).val

/-- **The mutant reducing modulo the source is told apart by the negative coefficient**: it gives
the exponent `[-1]_5 = 4` and the output `36^4 = 1 + 4 · 35 = 141`, where the slot outputs `1191`.
(On keys with `N = N'` the two agree, and a non-negative coefficient below `min(N, N')` is reduced
to itself by both.) -/
theorem mutant_slotOutputModSource (coins : SlotCoins π₀) (c : ℕ) :
    slotOutputModSource (pubNN (π := π₀) 5 35 36) (.id c) coins = 141 ∧
      slotOutput (pubNN (π := π₀) 5 35 36) (.id c) coins = 1191 := by
  refine ⟨?_, idSlot_5_35 coins c⟩
  rw [slotOutputModSource, dictionary_π₀]
  simp only [Finset.prod_singleton, mobiusCoeff,
    Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul]
  rw [slotPsi_5_35]
  norm_num [roundDown, res, pubNN]
  decide

/-- **The two operands of a NAND slot read the two coordinates `coins 0` and `coins 1` of the slot's
coins**: changing the coins of index `1` changes only the decryption polynomial of the second
operand, and an identity slot does not read them. This checks which coordinate each operand reads,
not the law of the coins (their independence is a property of the sampler). It is checked
symbolically (at `π₀` the decryption polynomials do not depend on the coins): a slot that read both
operands with `coins 0` would fail it. `nandSlot_ex_two_tapes` checks it numerically, with two
different tapes on equal operands. -/
theorem slotPsi_update_coins {π : TransitionParams} (pub : TransitionPublic π) (coins : SlotCoins π)
    (u : DecCoins π) (c₁ c₂ : ℕ) (z : Var π → Bool) :
    slotPsi pub (Function.update coins 1 u) (.nand c₁ c₂) z =
      1 / 2 - 2 * decValue pub c₁ (coins 0) z * decValue pub c₂ u z / (pub.N : ℚ) ^ 4 ∧
    slotPsi pub (Function.update coins 1 u) (.id c₁) z = slotPsi pub coins (.id c₁) z := by
  simp [slotPsi, Function.update]

/-- The interval events of a NAND slot are those of the reads of `c₁` with `coins 0` and of `c₂` with
`coins 1`. -/
theorem slotReadsInInterval_nand {π : TransitionParams} (key : TransitionKey π)
    (coins : SlotCoins π) (u : DecCoins π) (c₁ c₂ : ℕ) :
    SlotReadsInInterval key (Function.update coins 1 u) (.nand c₁ c₂) ↔
      (∀ (P : π.P) (r : π.R),
        IntervalEvent key r (decRead key.pub (c₁ : ZMod (key.pub.N ^ 2)) P r (coins 0))) ∧
      (∀ (P : π.P) (r : π.R),
        IntervalEvent key r (decRead key.pub (c₂ : ZMod (key.pub.N ^ 2)) P r u)) := by
  simp [SlotReadsInInterval, Function.update]

/-! ### Constant slots with indicator variables (`π₁`) -/

theorem var_π₁_card : Fintype.card (Var π₁) = 2 := by
  rw [Fintype.card_coe]; decide

/-- The Möbius coefficients of a constant function vanish except at `∅`. -/
theorem mobiusCoeff_const {σ : Type*} [DecidableEq σ] (q : ℚ) (I : Finset σ) :
    mobiusCoeff (fun _ : σ → Bool => q) I = if I = ∅ then q else 0 := by
  rw [mobiusCoeff, ← Finset.sum_mul]
  have key : ∀ I' ∈ I.powerset, (-1 : ℚ) ^ (I \ I').card = (-1) ^ I.card * (-1) ^ I'.card := by
    intro I' hI'
    have hsub := Finset.mem_powerset.mp hI'
    have hcard : (I \ I').card + I'.card = I.card := Finset.card_sdiff_add_card_eq_card hsub
    rw [← hcard, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hz := congrArg (Int.cast : ℤ → ℚ) (Finset.sum_powerset_neg_one_pow_card (x := I))
  push_cast at hz
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hz]
  split_ifs <;> simp [*]

/-- **The constant slot for `1` with two indicator variables** outputs `Enc_35(z_∅)^17 = 36^17 = 596`,
whatever the other encrypted monomials (and the matrices, the masked vectors, the source modulus
and the coins): for every public part with `N' = 35` and `Enc_{N'}(z_∅) = 36`. -/
theorem constSlot_π₁_any (pub : TransitionPublic π₁) (hN' : pub.N' = 35)
    (hm : pub.monomials ∅ = 36) (coins : SlotCoins π₁) :
    slotOutput pub (.const true) coins = 596 := by
  have hpsi : slotPsi pub coins (.const true) = fun _ => (1 / 2 : ℚ) := rfl
  rw [slotOutput_eq_ofPsi, slotOutputOfPsi, hpsi]
  have hexp : ∀ I : Finset (Var π₁), res (roundDown ((pub.N' : ℚ) *
      mobiusCoeff (fun _ => (1 / 2 : ℚ)) I)) pub.N' = if I = ∅ then 17 else 0 := by
    intro I
    rw [mobiusCoeff_const, hN']
    split_ifs <;> norm_num [roundDown, res]
  simp only [hexp, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq_of_mem' _ _ _ (by simp [dictionary]), hm, hN']
  decide

/-- The constant slot for `1` at the public part whose encrypted monomials are all `36`. -/
theorem constSlot_π₁ (coins : SlotCoins π₁) :
    slotOutput (pubTo (π := π₁) 35 36) (.const true) coins = 596 :=
  constSlot_π₁_any _ rfl rfl coins

/-! ### Running a circuit slot by slot -/

/-- A NAND gate at level `h + 1` reads the residues of level `h` at its two positions. -/
theorem toSlot_reads : LevelGate.toSlot [5, 7] (.nand 1 0) = .nand 7 5 ∧
    LevelGate.toSlot [5, 7] (.id 1) = .id 7 := ⟨rfl, rfl⟩

/-- Two levels of constant gates along two keys: `35 → 35` (monomials `36`) and `35 → 5` (monomials
`6`). Level `1` is the constant slot for `1` under the first key, `36^17 = 596` modulo `35²`; level `2`
the constant slot for `1` under the second key, `6^2 = 11` modulo `5²`. -/
def keys₀ : ℕ → TransitionPublic π₀
  | 0 => pubTo 35 36
  | _ => pubTo 5 6

def constChain : LeveledCircuit := ⟨0, [[.const true], [.const true]]⟩

theorem runSlots_constChain (coins : ℕ → ℕ → SlotCoins π₀) :
    runSlots keys₀ constChain [] coins 1 = [596] ∧ runSlots keys₀ constChain [] coins 2 = [11] := by
  refine ⟨?_, ?_⟩
  · simp only [runSlots, constChain, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      Option.getD_some, List.mapIdx_cons, List.mapIdx_nil, LevelGate.toSlot, keys₀]
    rw [constSlot_π₀]
  · simp only [runSlots, constChain, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, List.mapIdx_cons, List.mapIdx_nil,
      LevelGate.toSlot, keys₀, List.cons.injEq, and_true]
    rw [slotOutput_π₀]
    simp only [slotPsi, pubTo, ↓reduceIte]
    norm_num [roundDown, res]
    decide

/-- Mutant: running level `h + 1` with the key of index `h + 1` (an off-by-one in the chain). Its
first level would be the slot under the second key, `11`, not `596`. -/
noncomputable def runSlotsShifted {π : TransitionParams} (keys : ℕ → TransitionPublic π)
    (C : LeveledCircuit) (inputs : List ℕ) (coins : ℕ → ℕ → SlotCoins π) : ℕ → List ℕ
  | 0 => inputs
  | h + 1 => (C.layers.getD h []).mapIdx fun k g =>
      slotOutput (keys (h + 1)) (g.toSlot (runSlotsShifted keys C inputs coins h)) (coins h k)

theorem mutant_runSlotsShifted (coins : ℕ → ℕ → SlotCoins π₀) :
    runSlotsShifted keys₀ constChain [] coins 1 ≠ runSlots keys₀ constChain [] coins 1 := by
  rw [(runSlots_constChain coins).1]
  simp only [runSlotsShifted, constChain, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    Option.getD_some, List.mapIdx_cons, List.mapIdx_nil, LevelGate.toSlot, keys₀, ne_eq,
    List.cons.injEq, and_true]
  rw [slotOutput_π₀]
  simp only [slotPsi, pubTo, ↓reduceIte]
  norm_num [roundDown, res]
  decide

/-- A constant slot makes no reads, so its interval condition is trivial. -/
theorem slotReadsInInterval_const (key : TransitionKey π₀) (coins : SlotCoins π₀) (b : Bool) :
    SlotReadsInInterval key coins (.const b) := trivial

/-! ### A slot with nonzero coefficients on nonempty sets, and a level read with two tapes

The example uses `P = 3`, `N = 5` and `c = 2`. Only the first representative has discrete
logarithm one. The decryption polynomial retains a term for two conflicting indicators.
The slot discards its own coefficient at that index. -/

def πex : TransitionParams where
  t := 1
  Kstar := 4
  T := 0
  w := fun _ => 1
  P := {3}
  R := {3}
  d := fun _ => 1
  W := fun _ => 1

def pubEx : TransitionPublic πex where
  N := 5
  N' := 35
  A := fun _ i _ => if (i : ℕ) = 0 then 2 else 0
  y := fun _ _ => 0
  monomials := fun _ => 36

/-- The two indicator variables `z_{3,0,1}`, `z_{3,0,2}`. -/
def z1 : Var πex := ⟨(3, 0, 1), by decide⟩
def z2 : Var πex := ⟨(3, 0, 2), by decide⟩

theorem univ_var_ex : (Finset.univ : Finset (Var πex)) = {z1, z2} := by decide

def Pex : πex.P := ⟨3, by decide⟩
def rex : πex.R := ⟨3, by decide⟩

theorem univ_P_ex : (Finset.univ : Finset πex.P) = {Pex} := by decide
theorem univ_R_ex : (Finset.univ : Finset πex.R) = {rex} := by decide

/-- The tape of a decryption polynomial with the digit `a` for `z₁` and `b` for `z₂`. -/
def tapeEx (a b : ℕ) : DecCoins πex := fun _ _ v => if v = z1 then Fin.ofNat _ a else Fin.ofNat _ b

private theorem leastGenerator_three : leastGenerator 3 = 2 := by
  apply Sanity.Transition.leastGenerator_eq (by decide) (by decide) ?_ ?_
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m
    decide
  · rintro g' hg' ⟨h0, -, hord⟩
    interval_cases g'
    rw [Nat.cast_one, orderOf_one] at hord
    norm_num at hord

/-- The checksum uses the first square, and lifts the formerly nonunit square `6` to `31`. -/
theorem checksumWeights_ex (i : Fin (4 * πex.t)) :
    checksumWeights πex pubEx.N 2 3 i = if i.val = 0 then 1 else 0 := by
  have hrep : ∀ j : Fin 4, representative πex.P 5 (squarings 5 2 j) = [2, 4, 16, 31].getD j 0 := by decide
  change dlog 3 (representative πex.P 5 (squarings 5 2 i)) = _
  rw [hrep i]
  obtain ⟨i, hi⟩ := i
  change i < 4 at hi
  interval_cases i <;> simp only [Nat.reduceEqDiff, ite_true, ite_false]
  · exact Sanity.Transition.dlog_eq (by decide) (by rw [leastGenerator_three]; decide)
      (by decide) (by intro e he; interval_cases e; rw [leastGenerator_three]; decide)
  · exact Sanity.Transition.dlog_eq (by decide) (by rw [leastGenerator_three]; decide)
      (by decide) (by omega)
  · exact Sanity.Transition.dlog_eq (by decide) (by rw [leastGenerator_three]; decide)
      (by decide) (by omega)
  · exact Sanity.Transition.dlog_eq (by decide) (by rw [leastGenerator_three]; decide)
      (by decide) (by omega)

/-- Evaluating with distinct tapes exercises both lift thresholds. -/
theorem boolEval_decRead_ex (a b : ℕ) (z : Var πex → Bool) :
    boolEval z (decRead pubEx 2 Pex rex (tapeEx a b)) =
      liftCoeff 3 1 (a % 3) * (if z z1 then 1 else 0) +
        liftCoeff 3 2 (b % 3) * (if z z2 then 1 else 0) := by
  let ω : Fin (4 * πex.t) → ZMod (rex : ℕ) := fun i => if i.val = 0 then 1 else 0
  have hω : (fun i => ((checksumWeights πex pubEx.N 2 Pex i : ℕ) : ZMod rex)) = ω :=
    funext fun i => by rw [show (Pex : ℕ) = 3 from rfl, checksumWeights_ex]; split <;> simp [ω, *]
  unfold decRead
  rw [hω, Sanity.Transition.boolEval_liftedRead, univ_var_ex, Finset.sum_pair (by decide)]
  have hk1 : kappa pubEx 3 ω z1 rfl = 1 := by decide
  have hk2 : kappa pubEx 3 ω z2 rfl = 2 := by decide
  have hy : (ω ⬝ᵥ pubEx.y 3).valMinAbs = 0 := by decide
  rw [dite_eq_left (show z1.r = (rex : ℕ) from rfl), dite_eq_left (show z2.r = (rex : ℕ) from rfl)]
  erw [hk1, hk2, hy]
  simp [tapeEx, show z2 ≠ z1 by decide]
  rfl

def phiRaw (a b : ℕ) (z : Var πex → Bool) : ℤ :=
  17 * residueValue 3 0 1 (liftCoeff 3 1 (a % 3) * (if z z1 then 1 else 0) +
    liftCoeff 3 2 (b % 3) * (if z z2 then 1 else 0)) - 17

/-- The result of prematurely applying the dictionary cutoff to the decryption polynomial. -/
def phiEx (a b : ℕ) (z : Var πex → Bool) : ℤ :=
  (if z z1 then phiRaw a b (indicatorPoint {z1}) else 0) +
    (if z z2 then phiRaw a b (indicatorPoint {z2}) else 0)

theorem tab_ex : tab πex pubEx.N 3 0 = 17 := by
  have hQ : πex.Q / 3 = 1 := by decide
  have h3 : ((3 : ℕ) : ZMod (5 ^ 2))⁻¹ = 17 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have h1 : ((1 : ℕ) : ZMod 3)⁻¹ = 1 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  show tab πex 5 3 0 = 17
  rw [tab, pow_zero, hQ, h1, h3]; decide

private theorem dictionary_ex : dictionary πex = {∅, {z1}, {z2}} := by decide

theorem decValue_ex (a b : ℕ) (z : Var πex → Bool) :
    decValue pubEx 2 (tapeEx a b) z = (phiRaw a b z : ℚ) := by
  have hQ : ((((πex.Q : ℕ) : ZMod (pubEx.N ^ 2))⁻¹).val : ℤ) = 17 := by
    have : ((3 : ℕ) : ZMod (5 ^ 2))⁻¹ = 17 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
    show ((((3 : ℕ) : ZMod (5 ^ 2))⁻¹).val : ℤ) = 17
    rw [this]; rfl
  have hr :
      boolEval z ((∑ P : πex.P, betaP pubEx ((2 : ℕ) : ZMod (pubEx.N ^ 2)) P (tapeEx a b)) -
        C ((((πex.Q : ℕ) : ZMod (pubEx.N ^ 2))⁻¹).val : ℤ)) = phiRaw a b z := by
    have hread : boolEval z (decRead pubEx ((2 : ℕ) : ZMod (pubEx.N ^ 2)) Pex rex (tapeEx a b)) =
        liftCoeff 3 1 (a % 3) * (if z z1 then 1 else 0) +
          liftCoeff 3 2 (b % 3) * (if z z2 then 1 else 0) := boolEval_decRead_ex a b z
    have hres := Sanity.Transition.boolEval_residuePoly πex rex (0 % rex)
      (decRead pubEx ((2 : ℕ) : ZMod (pubEx.N ^ 2)) Pex rex (tapeEx a b)) z
    unfold betaP
    rw [univ_P_ex, Finset.sum_singleton]
    simp only [boolEval] at hread hres ⊢
    simp only [map_sub, map_mul, eval_C, univ_R_ex, Finset.prod_singleton, hQ,
      show πex.T = 0 from rfl, zero_add, Finset.range_one, Finset.sum_singleton]
    rw [hres, hread, show (Pex : ℕ) = 3 from rfl, tab_ex]
    rfl
  simpa only [decValue, decPoly] using congrArg (Int.cast : ℤ → ℚ) hr

/-- At the conflicting point the full polynomial gives `0`; a dictionary cutoff here gives `-34`. -/
theorem decValue_conflicting_indicators :
    decValue pubEx 2 (tapeEx 2 0) (fun _ => true) = 0 ∧
    phiEx 2 0 (fun _ => true) = -34 := by
  rw [decValue_ex]
  decide +kernel

theorem univ_finset_var_ex :
    (Finset.univ : Finset (Finset (Var πex))) = {∅, {z1}, {z2}, {z1, z2}} := by decide

theorem slotPsi_ex : slotPsi pubEx (fun _ => tapeEx 2 0) (.id 2) =
    fun z => (phiRaw 2 0 z : ℚ) / 25 := by
  funext z
  simp only [slotPsi, decValue_ex]
  norm_num [pubEx]

/-- Rounding the two remaining coefficients gives `-24`, with residue eleven modulo `35`. -/
theorem exps_ex :
    res (roundDown ((35 : ℚ) * mobiusCoeff (fun z => (phiRaw 2 0 z : ℚ) / 25) ∅)) 35 = 0 ∧
    res (roundDown ((35 : ℚ) * mobiusCoeff (fun z => (phiRaw 2 0 z : ℚ) / 25) {z1})) 35 = 11 ∧
    res (roundDown ((35 : ℚ) * mobiusCoeff (fun z => (phiRaw 2 0 z : ℚ) / 25) {z2})) 35 = 11 := by
  decide +kernel

theorem idSlot_ex : slotOutput pubEx (.id 2) (fun _ => tapeEx 2 0) = 771 := by
  rw [slotOutput_eq_ofPsi, slotOutputOfPsi, slotPsi_ex, dictionary_ex]
  decide +kernel

/-- A NAND on the same two reads introduces a product of conflicting indicators. -/
theorem slotPsi_nand_ex : slotPsi pubEx (fun _ => tapeEx 2 0) (.nand 2 2) =
    fun z => 1 / 2 - 2 * (phiRaw 2 0 z : ℚ) * (phiRaw 2 0 z : ℚ) / 625 := by
  funext z
  simp only [slotPsi, decValue_ex]
  norm_num [pubEx]

theorem excluded_slot_coefficient :
    slotCoeff pubEx (.nand 2 2) (fun _ => tapeEx 2 0) {z1, z2} = 0 := by
  rw [slotCoeff, ite_eq_right (by decide)]

/-- Mutant: include all terms, disregarding both the cap and the conflicting indicators. -/
noncomputable def slotOutputAllSets {π : TransitionParams} (pub : TransitionPublic π)
    (gate : SlotGate) (coins : SlotCoins π) : ℕ :=
  (∏ I : Finset (Var π), ((pub.monomials I : ℕ) : ZMod (pub.N' ^ 2)) ^
      res (roundDown ((pub.N' : ℚ) * mobiusCoeff (slotPsi pub coins gate) I)) pub.N').val

/-- Mutant: require a strict bound in each field. -/
noncomputable def slotOutputStrict {π : TransitionParams} (pub : TransitionPublic π)
    (gate : SlotGate) (coins : SlotCoins π) : ℕ :=
  (∏ I ∈ (dictionary π).filter (fun I => ∀ r ∈ π.R, (I.filter fun v => v.r = r).card < π.g r),
    ((pub.monomials I : ℕ) : ZMod (pub.N' ^ 2)) ^
      res (roundDown ((pub.N' : ℚ) * mobiusCoeff (slotPsi pub coins gate) I)) pub.N').val

theorem mutant_slotOutput_cutoff :
    slotOutputAllSets pubEx (.nand 2 2) (fun _ => tapeEx 2 0) = 631 ∧
    slotOutputStrict pubEx (.nand 2 2) (fun _ => tapeEx 2 0) = 596 ∧
    slotOutput pubEx (.nand 2 2) (fun _ => tapeEx 2 0) = 806 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [slotOutputAllSets, slotPsi_nand_ex, univ_finset_var_ex]; decide +kernel
  · rw [slotOutputStrict, slotPsi_nand_ex, dictionary_ex]; decide +kernel
  · rw [slotOutput_eq_ofPsi, slotOutputOfPsi, slotPsi_nand_ex, dictionary_ex]; decide +kernel

/-- The point `(z₁, z₂) = (0, 1)`. -/
def zt : Var πex → Bool := fun v => v = z2

/-- At `(z₁, z₂) = (0, 1)`, the tape `(2, 0)` gives `Y = -1` and `Φ = -17`.
The tape `(2, 2)` gives `Y = 2` and `Φ = -68`, so using both tapes gives
`Ψ = 1/2 - 2 · 17 · 68 / 5⁴`. Reusing `(2, 0)` gives `1/2 - 2 · 17² / 5⁴`. -/
theorem nandSlot_ex_two_tapes :
    slotPsi pubEx ![tapeEx 2 0, tapeEx 2 2] (.nand 2 2) zt = 1 / 2 - 2 * (-17) * (-68) / 5 ^ 4 ∧
    slotPsi pubEx ![tapeEx 2 0, tapeEx 2 0] (.nand 2 2) zt = 1 / 2 - 2 * (-17) * (-17) / 5 ^ 4 := by
  simp only [slotPsi, Matrix.cons_val_zero, Matrix.cons_val_one, decValue_ex]
  refine ⟨?_, ?_⟩ <;> norm_num [pubEx] <;> decide +kernel

/-- The mask `𝐟_3 = (2)`: at the true point `z₁ = 0`, `z₂ = 1`. -/
def fEx : Mask πex := fun _ _ => 2

def keyEx : TransitionKey πex := ⟨pubEx, fEx⟩

theorem truePoint_fEx : truePoint fEx = zt := by
  funext v
  have : ∀ v : Var πex, truePoint fEx v = zt v := by decide
  exact this v

/-- The interval event of the read of `c = 2` with the tape `(a, b)` (`W_3 = 1`): `|κ̃_{0,2}| ≤ 1`. -/
theorem intervalEvent_ex (a b : ℕ) :
    IntervalEvent keyEx 3 (decRead pubEx 2 Pex rex (tapeEx a b)) ↔
      |liftCoeff 3 2 (b % 3)| ≤ 1 := by
  rw [IntervalEvent, show keyEx.mask = fEx from rfl, truePoint_fEx, boolEval_decRead_ex]
  simp [zt, show z1 ≠ z2 by decide]
  rfl

/-- One level of two identity gates on the same wire. -/
def layerEx : LeveledCircuit := ⟨1, [[.id 0, .id 0]]⟩

/-- The first gate gets the tape `(2, 0)`, the second the tape `(2, 2)`. -/
def coinsEx : ℕ → ℕ → SlotCoins πex :=
  fun _ k => if k = 0 then fun _ => tapeEx 2 0 else fun _ => tapeEx 2 2

/-- Level zero keeps `[2, 1]`, and the identity gate on wire zero selects `2`, giving `[771]`.
Reversing the level-zero inputs selects `1` and gives `[1]`. -/
theorem runSlots_input_order :
    let C : LeveledCircuit := ⟨2, [[.id 0]]⟩
    runSlots (fun _ => pubEx) C [2, 1] coinsEx 0 = [2, 1] ∧
      runSlots (fun _ => pubEx) C [2, 1] coinsEx 1 = [771] := by
  intro C
  constructor
  · rfl
  · let previous := runSlots (fun _ => pubEx) C [2, 1] coinsEx 0
    have hgate : LevelGate.toSlot previous (.id 0) = .id 2 := rfl
    change [slotOutput pubEx (LevelGate.toSlot previous (.id 0)) (fun _ => tapeEx 2 0)] = [771]
    rw [hgate, idSlot_ex]

/-- **`RunReadsInInterval` reads each gate with its own tape**: on the input `[2]`, both gates read
the same ciphertext; the first gate's read (`Y = -1` at the true point) satisfies its interval
event, the second gate's (`Y = 2 > W_3`) does not, so the run fails the condition. -/
theorem not_runReadsInInterval_ex :
    ¬ RunReadsInInterval (fun _ => keyEx) layerEx [2] coinsEx := by
  intro h
  have h2 : IntervalEvent keyEx rex (decRead pubEx 2 Pex rex (tapeEx 2 2)) :=
    h 0 (by decide) 1 (by decide) Pex rex
  rw [show (rex : ℕ) = 3 from rfl, intervalEvent_ex] at h2
  revert h2; decide

/-- Mutant: every gate of a level read with the coins of the first gate. -/
def RunReadsFirstTape {π : TransitionParams} (keys : ℕ → TransitionKey π) (C : LeveledCircuit)
    (inputs : List ℕ) (coins : ℕ → ℕ → SlotCoins π) : Prop :=
  ∀ h < C.levels, ∀ k < (C.layers.getD h []).length,
    SlotReadsInInterval (keys h) (coins h 0)
      (((C.layers.getD h []).getD k (.const false)).toSlot
        (runSlots (fun h => (keys h).pub) C inputs coins h))

/-- **The mutant is told apart**: reading the second gate with the first gate's tape, the run
passes. -/
theorem mutant_runReadsFirstTape : RunReadsFirstTape (fun _ => keyEx) layerEx [2] coinsEx := by
  intro h hh k hk
  have hP : ∀ P : πex.P, P = Pex := by decide
  have hr : ∀ r : πex.R, r = rex := by decide
  have h0 : h = 0 := by simp [layerEx, LeveledCircuit.levels] at hh; omega
  subst h0
  have hk2 : k < 2 := by simpa [layerEx] using hk
  have key : ∀ (P : πex.P) (r : πex.R),
      IntervalEvent keyEx r (decRead pubEx 2 P r (tapeEx 2 0)) := by
    intro P r
    rw [hP P, hr r, show (rex : ℕ) = 3 from rfl, intervalEvent_ex]
    decide
  interval_cases k <;> exact key

/-! ### `B₀` and `E_h` -/

theorem b0_π₀ : B0 π₀ = 128 := rfl

/-- `J = 1` for `π₀` and `J = 3` for `π₁`, whose indicators share a coordinate. -/
theorem numMonomials_π : numMonomials π₀ = 1 ∧ numMonomials π₁ = 3 := by decide

/-- `E_0 = (B₀ + 1)(J + K_*² + 2)/N_* = 129 · 19 / 16` and `E_1 = 129² · 19 / 16` for `π₀`. -/
theorem errorBound_π₀ : errorBound π₀ 0 = 129 * 19 / 16 ∧ errorBound π₀ 1 = 129 ^ 2 * 19 / 16 := by
  simp only [errorBound, numMonomials_π.1, b0_π₀, Nstar]
  norm_num [π₀]

/-- Mutant: `E_h` with the exponent `h` instead of `h + 1`. -/
noncomputable def errorBoundExpH (π : TransitionParams) (h : ℕ) : ℝ :=
  ((B0 π + 1 : ℕ) : ℝ) ^ h * ((numMonomials π + π.Kstar ^ 2 + 2 : ℕ) : ℝ) / (Nstar π.t : ℝ)

theorem mutant_errorBoundExpH : errorBoundExpH π₀ 0 ≠ errorBound π₀ 0 := by
  rw [errorBound_π₀.1]
  simp only [errorBoundExpH, numMonomials_π.1, b0_π₀, Nstar]
  norm_num [π₀]

/-- Mutant: `B₀ = 16 K_* + 4`. -/
def B0Mutant (π : TransitionParams) : ℕ := 16 * π.Kstar + 4

theorem mutant_b0 : B0Mutant π₀ ≠ B0 π₀ := by decide

/-- The paper's equivalent form of `E_Γ ≤ 1/32`: `(Γ+1) log(B₀+1) + log(J+K_*²+2) + 5 ≤ 2t-2`, in
exponential form, at `π₀` with `Γ = 0` (`t = 3`): `129 · 19 · 32 ≤ 16` fails, and so does
`E_0 ≤ 1/32`. -/
theorem errorBound_π₀_large : ¬ errorBound π₀ 0 ≤ 1 / 32 := by
  rw [errorBound_π₀.1]; norm_num

/-! ### The error bound is met at admissible parameters -/

/-- The cardinality bound for the dictionary suffices to verify both levels. -/
private theorem errorBound_π128_le (h : ℕ) (hh : h ≤ 1) :
    errorBound Sanity.Transition.π128 h ≤ 1 / 32 := by
  have hJ := Sanity.Transition.numMonomials128
  unfold errorBound
  calc _ ≤ ((B0 Sanity.Transition.π128 + 1 : ℕ) : ℝ) ^ (h + 1) *
      ((2 ^ 184 + Sanity.Transition.π128.Kstar ^ 2 + 2 : ℕ) : ℝ) /
        (Nstar Sanity.Transition.π128.t : ℝ) := by gcongr
       _ ≤ 1 / 32 := by
        interval_cases h <;> simp only [B0, Nstar, Sanity.Transition.π128] <;> norm_num

theorem errorBound_π128_zero : errorBound Sanity.Transition.π128 0 ≤ 1 / 32 :=
  errorBound_π128_le 0 (by decide)

theorem errorBound_π128_one : errorBound Sanity.Transition.π128 1 ≤ 1 / 32 :=
  errorBound_π128_le 1 (by decide)

/-- The hypotheses of `lem:recurrence` on the parameters, together: admissible and `E_Γ ≤ 1/32` for
`Γ = 0, 1`. -/
theorem admissible_and_errorBound :
    Sanity.Transition.π128.Admissible ∧ errorBound Sanity.Transition.π128 0 ≤ 1 / 32 ∧
      errorBound Sanity.Transition.π128 1 ≤ 1 / 32 :=
  ⟨Sanity.Transition.admissible128, errorBound_π128_zero, errorBound_π128_one⟩

/-- With the modulus hypothesis of `lem:recurrence` (`IsModulus π.t (N 0)`, added after the gate 1a
pre-pass): at `π128` (`t = 128`) a modulus exists (`Sanity/Moduli.lean`), so the parameter and
modulus hypotheses of `lem:recurrence` hold together. -/
theorem admissible_errorBound_modulus :
    Sanity.Transition.π128.Admissible ∧ errorBound Sanity.Transition.π128 0 ≤ 1 / 32 ∧
      IsModulus Sanity.Transition.π128.t (Sanity.Moduli.q₁ * Sanity.Moduli.q₂) :=
  ⟨Sanity.Transition.admissible128, errorBound_π128_zero, Sanity.Moduli.isModulus_128⟩

end LevelledHE.Sanity.Gates

end
