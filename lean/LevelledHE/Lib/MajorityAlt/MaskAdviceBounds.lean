module

public import LevelledHE.Lib.SecurityFill.MaskMachine
public import LevelledHE.Lib.SecurityAlt.PaillierAdvice
import LevelledHE.Proofs.lem_admissible
import LevelledHE.Proofs.lem_param_asymptotics
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Turing.MultiTapeTM
open Lib.Security Lib.SecurityAlt Lib.SecurityFill Lib.Secure

private theorem length_encList_map_congr {α β : Type} (enc : β ↪ List Bool)
    (xs : List α) (f g : α → β) (he : ∀ a, (enc (f a)).length = (enc (g a)).length) :
    (encList enc (xs.map f)).length = (encList enc (xs.map g)).length := by
  simp only [length_encList, List.map_map, Function.comp_def, he]

private theorem length_maskTransitionPlan (P : SchemeParams) (i h : ℕ) (s : MaskSlot) :
    (encPaillierTransitionPlan (maskTransitionPlan P i h s)).length =
      (encPaillierTransitionPlan (paillierTransitionPlan P i h .challenge)).length := by
  unfold maskTransitionPlan paillierTransitionPlan
  simp only [encPaillierTransitionPlan_apply, encPaillierTransitionPlanFields, length_encProd]
  congr 1
  · congr 1
    congr 1
    apply length_encList_map_congr
    intro r
    simp only [encPaillierTransitionRowPlan_apply, encPaillierTransitionRowPlanFields,
      paillierTransitionRowPlan, length_encProd, encBool_apply, List.length_singleton]
  · apply length_encList_map_congr
    intro m
    simp only [encPaillierTransitionMonomialPlan_apply, encPaillierTransitionMonomialPlanFields,
      length_encProd, encBool_apply, List.length_singleton]

private theorem length_maskMachinePlans (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot) :
    (encPaillierMachinePlans (maskMachinePlan P v L b s).2).length =
      (encPaillierMachinePlans (paillierMachineAdvice P v L b .challenge).2.1).length := by
  unfold maskMachinePlan paillierMachineAdvice
  apply length_encList_map_congr
  intro i
  exact length_encList_map_congr _ _ _ _ (fun h => length_maskTransitionPlan P i h s)

private theorem length_maskMachineKeys (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot) :
    (encList (encList encPaillierCipherMode) (maskMachinePlan P v L b s).1.keyModes).length =
      (encList (encList encPaillierCipherMode) (paillierMachineShape P v L b .challenge).keyModes).length := by
  unfold maskMachinePlan paillierMachineShape
  apply length_encList_map_congr
  intro i
  apply length_encList_map_congr
  intro j
  simp only [encPaillierCipherMode, length_encProd, encBool_apply, List.length_singleton]

private theorem length_maskPlan_le (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot) :
    (encMaskPlan (maskMachinePlan P v L b s)).length ≤
      (encPaillierMachineAdvice (paillierMachineAdvice P v L b .challenge)).length + 8 * (L + 1) := by
  have hk := length_maskMachineKeys P v L b s
  have hp := length_maskMachinePlans P v L b s
  have hsize : (encNat (L + 1)).length ≤ L + 1 :=
    (length_encNat_eq_size _).trans_le (Nat.size_le_self _)
  have hzero : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; rfl
  simp only [encMaskPlan, encPaillierMachineAdvice, length_encProd, hp, paillierMachineAdvice]
  simp only [encPaillierMachineShape_apply, encPaillierMachineShapeFields, length_encProd]
  simp only [maskMachinePlan, paillierMachineShape] at hk ⊢
  rw [hk]
  simp only [encPaillierCipherMode, paillierModulusPlace, paillierPlaceCode,
    encUnary_apply, List.length_replicate, encBool_apply, List.length_singleton, hzero]
  omega

private theorem maskSlot_coordinates_le_budget {P : SchemeParams} {L : ℕ} {s : MaskSlot}
    (hs : s.Valid P L) :
    s.layer ≤ chainDrawBudget P L ∧ s.transition ≤ chainDrawBudget P L ∧
      s.primeIndex ≤ chainDrawBudget P L := by
  have hidx := (MaskSlot.index_lt hs).le.trans (chainSlots_le_chainDrawBudget P L)
  obtain ⟨hi, hh, hj⟩ := hs
  have ht : 0 < transitionSlots P := by unfold transitionSlots; omega
  have hl : 0 < layerSlots P := by
    have hpos := Nat.mul_pos (by omega : 0 < P.Gamma) ht
    unfold layerSlots
    omega
  have hil := Nat.le_mul_of_pos_right s.layer hl
  have hht := Nat.le_mul_of_pos_right s.transition ht
  simp only [MaskSlot.index, maskSlot, transitionStart] at hidx
  exact ⟨by omega, by omega, by omega⟩

private theorem length_maskAdvice_le (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot)
    (hs : s.Valid P L) :
    (encMaskTestAdvice (maskCoordinates s, encMaskPlan (maskMachinePlan P v L b s))).length ≤
      (encPaillierMachineAdvice (paillierMachineAdvice P v L b .challenge)).length +
        8 * (L + 1) + 10 * chainDrawBudget P L + 7 := by
  obtain ⟨hi, hh, hj⟩ := maskSlot_coordinates_le_budget hs
  have hsize (i : ℕ) : (encNat i).length ≤ i :=
    (length_encNat_eq_size _).trans_le (Nat.size_le_self _)
  have hi' := (hsize _).trans hi
  have hh' := (hsize _).trans hh
  have hj' := (hsize _).trans hj
  have hplan := length_maskPlan_le P v L b s
  simp only [encMaskPlan, encPaillierMachineAdvice, length_encProd] at hplan
  simp only [encMaskTestAdvice, encMaskCoordinates, length_encProd, encBits_apply, maskCoordinates]
  omega

/-- Advice bounds hold uniformly in the selected mask location and bit. -/
theorem exists_polynomiallyBounded_maskAdvice_uniform (S : LevelledSetup)
    {εD δ εL : ℝ} (hT : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) :
    ∃ bound : ℕ → ℕ, PolynomiallyBounded bound ∧ ∀ lam s b,
      s.Valid (S.prm lam) (L lam) →
      (encMaskTestAdvice (maskCoordinates s, encMaskPlan
        (maskMachinePlan (S.prm lam) (logLam lam) (L lam) b s))).length ≤ bound lam := by
  let value lam b := (encPaillierMachineAdvice
    (paillierMachineAdvice (S.prm lam) (logLam lam) (L lam) b .challenge)).length
  have h0 : PolynomiallyBounded (fun lam => value lam false) :=
    polynomiallyBounded_paillierMachineAdvice_length lem_samplers lem_admissible
      lem_param_asymptotics S hT L hL false (fun _ => .challenge) (fun _ => trivial)
  have h1 : PolynomiallyBounded (fun lam => value lam true) :=
    polynomiallyBounded_paillierMachineAdvice_length lem_samplers lem_admissible
      lem_param_asymptotics S hT L hL true (fun _ => .challenge) (fun _ => trivial)
  let budget lam := chainDrawBudget (S.prm lam) (L lam)
  have hbudget : PolynomiallyBounded budget :=
    chainDrawBudget_polynomiallyBounded lem_admissible lem_param_asymptotics S hT L hL
  let bound lam := value lam false + value lam true + 8 * (L lam + 1) + 10 * budget lam + 7
  have hpad := (PolynomiallyBounded.const 8).mul (hL.add (PolynomiallyBounded.const 1))
  have hpos := (PolynomiallyBounded.const 10).mul hbudget
  have hb : PolynomiallyBounded bound :=
    ((((h0.add h1).add hpad).add hpos).add (PolynomiallyBounded.const 7))
  refine ⟨bound, hb, ?_⟩
  intro lam s b hs
  have hplan := length_maskAdvice_le (S.prm lam) (logLam lam) (L lam) b s hs
  change _ ≤ value lam b + 8 * (L lam + 1) + 10 * budget lam + 7 at hplan
  dsimp only [bound]
  cases b <;> omega

end LevelledHE.Lib.MajorityAlt

end
