module

public import LevelledHE.Defs.LevelledMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-! The rounded exponent and ciphertext product of a slot, given its rational coefficients. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Turing.MultiTapeTM
open ComputableInPolyTime

/-- A ciphertext base, signed coefficient numerator and natural coefficient denominator. -/
abbrev SlotKernelRow := ℕ × ℤ × ℕ

abbrev encSlotKernelRow : SlotKernelRow ↪ List Bool :=
  encProd encNat (encProd encIntBin encNat)

/-- The next modulus and the ciphertext bases with their corresponding coefficients. -/
abbrev SlotKernelInput := ℕ × List SlotKernelRow

abbrev encSlotKernelInput : SlotKernelInput ↪ List Bool :=
  encProd encNat (encList encSlotKernelRow)

/-- Scale a rational slot coefficient by the next modulus, round ties down, and reduce. -/
def slotKernelExponent (N : ℕ) (num : ℤ) (den : ℕ) : ℕ :=
  res (roundDown ((N : ℚ) * (num : ℚ) / (den : ℚ))) N

/-- Multiply the slot's ciphertext powers in the ring for the next modulus. -/
def slotKernelOutput (a : SlotKernelInput) : ℕ :=
  ((a.2.map fun p : SlotKernelRow =>
    ((p.1 : ℕ) : ZMod (a.1 ^ 2)) ^ slotKernelExponent a.1 p.2.1 p.2.2).prod).val

private theorem polyTime_roundDown : ComputableInPolyTime roundDown encRat encIntBin := by
  have hsub : ComputableInPolyTime (fun q : ℚ => 1 / 2 - q) encRat encRat :=
    rat_sub' (.const (1 / 2)) id'
  refine (intBin_neg.comp (rat_floor' hsub)).of_enc_eq fun q => congrArg encIntBin ?_
  change ⌈q - 1 / 2⌉ = -⌊(1 / 2 : ℚ) - q⌋
  rw [← Int.ceil_neg, neg_sub]

theorem polyTime_slotKernelExponent :
    ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => slotKernelExponent p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encIntBin encNat)) encNat := by
  have hN := fst encNat (encProd encIntBin encNat)
  have htail := snd encNat (encProd encIntBin encNat)
  have hnum := rat_intCast.comp htail.fst'
  have hden := rat_natCast.comp htail.snd'
  have hscaled := rat_mul' (rat_natCast.comp hN) hnum
  have hdiv := rat_div' hscaled hden
  exact intBin_emodNat' (polyTime_roundDown.comp hdiv) hN

private theorem cast_powMod_slotKernelExponent (N : ℕ) (p : SlotKernelRow) :
    ((powMod (N ^ 2) p.1 (slotKernelExponent N p.2.1 p.2.2) : ℕ) : ZMod (N ^ 2)) =
      (p.1 : ZMod (N ^ 2)) ^ slotKernelExponent N p.2.1 p.2.2 := by
  by_cases h : N = 0
  · subst N
    have hr : roundDown 0 = 0 := by norm_num [roundDown, Int.ceil_eq_iff]
    simp [slotKernelExponent, hr, res, powMod]
  · exact natCast_powMod (pow_ne_zero 2 h) _ _

private theorem polyTime_slotKernelFactor :
    ComputableInPolyTime
      (fun p : SlotKernelInput × SlotKernelRow =>
        powMod (p.1.1 ^ 2) p.2.1 (slotKernelExponent p.1.1 p.2.2.1 p.2.2.2))
      (encProd encSlotKernelInput encSlotKernelRow) encNat := by
  have hN := (fst encSlotKernelInput encSlotKernelRow).fst'
  have hrow := snd encSlotKernelInput encSlotKernelRow
  have hcoeff := polyTime_slotKernelExponent.comp (hN.prod hrow.snd')
  exact (computableInPolyTime_powMod (binary_mul' hN hN) hrow.fst' hcoeff).of_enc_eq
    fun p => by simp only [pow_two, Function.comp_apply]

/-- A uniform deterministic polynomial-time machine for the slot arithmetic on every encoded
modulus and coefficient list. -/
theorem polyTime_slotKernelOutput :
    ComputableInPolyTime slotKernelOutput encSlotKernelInput encNat := by
  have hN := fst encNat (encList encSlotKernelRow)
  have hterms := mapWithInput
    (f := fun a p => powMod (a.1 ^ 2) p.1 (slotKernelExponent a.1 p.2.1 p.2.2))
    (snd encNat (encList encSlotKernelRow)) polyTime_slotKernelFactor
  have h := binary_mod' (binary_prod.comp hterms) (binary_mul' hN hN)
  refine h.of_enc_eq fun a => congrArg encNat ?_
  dsimp only [Function.comp_apply]
  rw [← pow_two, ← ZMod.val_natCast, Nat.cast_list_prod, List.map_map]
  simp only [slotKernelOutput, Function.comp_def, cast_powMod_slotKernelExponent]

end LevelledHE.Lib.EfficiencyAlt

end
