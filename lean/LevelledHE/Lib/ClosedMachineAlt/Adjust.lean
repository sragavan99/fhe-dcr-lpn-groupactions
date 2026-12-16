module

public import LevelledHE.Defs.Closed
public import LevelledHE.Lib.EfficiencyAlt.DecMachineInverse
public import LevelledHE.Lib.EfficiencyAlt.LaneMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Modular adjustment and the input encoding of a closed-lane machine. -/

@[expose] public section

namespace LevelledHE.Lib.ClosedMachineAlt

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime

def nodeIsNand : NodeType → Bool
  | .nand => true
  | .ident => false

/-- The single bit distinguishing NAND and identity lanes. -/
def encClosedNodeType : NodeType ↪ List Bool :=
  (⟨nodeIsNand, by intro a b hab; cases a <;> cases b <;> simp_all [nodeIsNand]⟩ : NodeType ↪ Bool).trans encBool

abbrev ClosedLaneInput := ℕ × TransitionData × NodeType × List (List ℕ)

abbrev encClosedLaneInput : ClosedLaneInput ↪ List Bool :=
  encProd encUnary (encProd encTransitionData (encProd encClosedNodeType (encList (encList encNat))))

/-- This is the natural-number calculation of the adjusted representative in the frozen lane. -/
def adjustCiphertext (N Q c : ℕ) : ℕ :=
  powMod (N ^ 2) c (BinaryGcd.modInv (Q % N) N)

theorem adjust_ciphertext_polyTime {α : Type} {encIn : α ↪ List Bool} {N Q c : α → ℕ}
    (hN : ComputableInPolyTime N encIn encNat) (hQ : ComputableInPolyTime Q encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun a => adjustCiphertext (N a) (Q a) (c a)) encIn encNat := by
  have hm := binary_mul' hN hN
  have hi := binary_modInv' (binary_mod' hQ hN) hN
  exact (computableInPolyTime_powMod hm hc hi).of_enc_eq (fun a => by rw [adjustCiphertext, sq])

/-- The modular powering machine computes the same residue as the adjusted operand. -/
theorem adjust_ciphertext_eq (N Q c : ℕ) (hN : 0 < N) :
    (adjustCiphertext N Q c : ZMod (N ^ 2)) = closedDecodeOperand N Q c := by
  rw [adjustCiphertext, EfficiencyAlt.modInv_mod_eq_zmod_inv_val Q hN,
    natCast_powMod (pow_ne_zero _ hN.ne')]
  rfl

/-- Adjust the operand before drawing from it. The empty case represents the adjusted default. -/
def adjustBundle (N Q : ℕ) (B : List ℕ) : List ℕ :=
  if B.isEmpty then [adjustCiphertext N Q 0] else B.map (adjustCiphertext N Q)

def adjustOperands (N Q : ℕ) (B : List (List ℕ)) : List (List ℕ) :=
  B.map (adjustBundle N Q)

private def encAdjustment : (ℕ × ℕ) ↪ List Bool := encProd encNat encNat

private theorem adjust_bundle_polyTime :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × List ℕ => adjustBundle a.1.1 a.1.2 a.2)
      (encProd encAdjustment (encList encNat)) (encList encNat) := by
  let encIn := encProd encAdjustment (encList encNat)
  have ha := fst encAdjustment (encList encNat)
  have hB := snd encAdjustment (encList encNat)
  have he := (listIsEmpty' encNat).comp hB
  have hz := (cons encNat).comp ((adjust_ciphertext_polyTime ha.fst' ha.snd' (const 0)).prod (const []))
  have hmap : ComputableInPolyTime
      (fun v : ((ℕ × ℕ) × List ℕ) × ℕ => adjustCiphertext v.1.1.1 v.1.1.2 v.2)
      (encProd encIn encNat) encNat := by
    have hx := ha.comp (fst encIn encNat)
    exact adjust_ciphertext_polyTime hx.fst' hx.snd' (snd encIn encNat)
  exact ite he hz (mapWithInput hB hmap)

theorem adjust_operands_polyTime {α : Type} {encIn : α ↪ List Bool}
    {N Q : α → ℕ} {B : α → List (List ℕ)}
    (hN : ComputableInPolyTime N encIn encNat) (hQ : ComputableInPolyTime Q encIn encNat)
    (hB : ComputableInPolyTime B encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun a => adjustOperands (N a) (Q a) (B a)) encIn (encList (encList encNat)) := by
  have ha := (hN.prod hQ).comp (fst encIn (encList encNat))
  have hrow := adjust_bundle_polyTime.comp (ha.prod (snd encIn (encList encNat)))
  exact mapWithInput hB hrow

end LevelledHE.Lib.ClosedMachineAlt

end
