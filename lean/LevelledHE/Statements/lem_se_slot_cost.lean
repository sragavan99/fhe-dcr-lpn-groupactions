module

public import LevelledHE.Defs.SE.SlotMachines

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Encoding Turing.MultiTapeTM
open LevelledHE.SE

/-- `lem:se-slot-cost`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
One polynomial in `λ` bounds machine computations of an affine lifted read, the decryption
polynomial's values at the dictionary points, and the slot's coefficients and output pair.
Each of the three computations has both a given-coin and a capped-range-draw implementation.
Stronger than the write-up. At a key modulus the slot clocks cover any width-correct table
whose rows have both components below `N²`, as used by the proof of `lem:se-lane-cost`. -/
def lem_se_slot_cost : Prop :=
  ∃ p : Polynomial ℕ,
    DetTimedOn (encProd encSEReadInput encSECoins) (encList encIntBin) SE.readComputation
      (fun _ : Unit => {a | ReadSupported a}) (fun _ a => p.eval a.1.lam) ∧
    DetTimedOn (encProd encSEDecPolyInput encSECoins) (encList encIntBin) SE.decPolyComputation
      (fun _ : Unit => {a | DecPolySupported a}) (fun _ a => p.eval a.1.lam) ∧
    DetTimedOn (encProd encSESlotInput (encProd encSECoins encSECoins)) encSESlotOutput
      SE.slotComputation (fun _ : Unit => {a | SlotSupported a}) (fun _ a => p.eval a.1.lam) ∧
    TimedOn encSEReadInput (encList encIntBin) SE.readDrawn
      (fun _ : Unit => {a | ReadDrawnSupported a}) (fun _ a => p.eval a.lam) ∧
    TimedOn encSEDecPolyInput (encList encIntBin) SE.decPolyDrawn
      (fun _ : Unit => {a | DecPolyDrawnSupported a}) (fun _ a => p.eval a.lam) ∧
    TimedOn encSESlotInput encSESlotOutput SE.slotDrawn
      (fun _ : Unit => {a | SlotDrawnSupported a}) (fun _ a => p.eval a.lam)

end LevelledHE.Statements

end
