module

public import LevelledHE.Lib.SEInfraAlt.SlotProduct
public import LevelledHE.Lib.SEInfraAlt.DecPolyTiming
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Polynomial Turing.MultiTapeTM ComputableInPolyTime

private theorem sePair_length_le {π : SE.TransitionParams} {N B : ℕ} {c : SE.Pair}
    (hN : SE.IsKeyModulus π N) (hc : SE.PairInRange N c) (ht : 4 * π.t ≤ B) :
    (SE.encSEPair c).length ≤ 3 * B + 1 := by
  have h₁ := (seKeyResidue_length_le hN hc.1).trans ht
  have h₂ := (seKeyResidue_length_le hN hc.2).trans ht
  simp only [SE.encSEPair, length_encProd]
  omega

private theorem seSlotGate_length_le {N B : ℕ} {gate : SE.SlotGate}
    (h : gate.OperandsInRange N) (hp : ∀ c, SE.PairInRange N c → (SE.encSEPair c).length ≤ B) :
    (SE.encSESlotGate gate).length ≤ 3 * B + 4 := by
  cases gate with
  | nand c₁ c₂ =>
    have h₁ := hp c₁ h.1
    have h₂ := hp c₂ h.2
    simp only [SE.encSEPair, length_encProd] at h₁ h₂
    enc_len [SE.encSESlotGate_apply, SE.encSESlotGate_toSum]
  | id c =>
    have h₁ := hp c h
    simp only [SE.encSEPair, length_encProd] at h₁
    enc_len [SE.encSESlotGate_apply, SE.encSESlotGate_toSum]
  | const b =>
    enc_len [SE.encSESlotGate_apply, SE.encSESlotGate_toSum]

/-- Encoded length of a width-correct slot and arbitrary residue operands. -/
theorem exists_seSlotDrawn_length_le :
    ∃ p : Polynomial ℕ, ∀ a : SE.SlotInput, SE.SlotDrawnSupported a →
      (SE.encSESlotInput a).length ≤ p.eval a.lam := by
  obtain ⟨B, hB⟩ := exists_readWidthBounds
  let J : Polynomial ℕ := 2 * (X + 2)
  let W : Polynomial ℕ := 3 * B + 1
  refine ⟨2 * X + 4 * B + 2 * (J * (2 * W + 1)) + 3 * W + 9, fun a ha => ?_⟩
  obtain ⟨ht, hN, hrows, hrange, hgate⟩ := ha
  have hT := (hB a.lam).1
  have hNlen := (length_encNat_le_of_lt_two_pow hN.2.2.1).trans (show 2 * (SE.params a.lam).t ≤ B.eval a.lam by omega)
  have hpair (c : SE.Pair) (hc : SE.PairInRange a.table.N c) : (SE.encSEPair c).length ≤ W.eval a.lam := by
    simp only [W, eval_add, eval_mul, eval_ofNat, eval_one]
    exact sePair_length_le hN hc hT
  have hlen : a.table.monomials.length ≤ J.eval a.lam := by
    rw [hrows]
    simpa only [J, eval_add, eval_mul, eval_X, eval_ofNat] using seDictionaryBudget_le ht
  have htable : (encList SE.encSEPair a.table.monomials).length ≤
      J.eval a.lam * (2 * W.eval a.lam + 1) :=
    (length_encList_le SE.encSEPair _ fun c hc => hpair c (hrange c hc)).trans
      (Nat.mul_le_mul_right _ hlen)
  have hg := seSlotGate_length_le hgate hpair
  simp only [SE.encSESlotInput_apply, SE.encSESlotInputFields, SE.encSETransitionData_apply,
    SE.encSETransitionDataFields, length_encProd, encUnary_apply, List.length_replicate]
  simp only [eval_add, eval_mul, eval_ofNat, eval_one, eval_X]
  omega

private abbrev SlotKernelInput := SESlotGiven × ℕ
private abbrev encSlotKernelInput : SlotKernelInput ↪ List Bool := encProd encSESlotGiven encUnary

private def slotKernel (a : SlotKernelInput) : List ℚ × SE.Pair :=
  let masks := seDictionaryMasks a.1.1.lam a.2
  let coeff := seSlotCoefficients a.1 masks
  (coeff, seSlotProduct (a.1.1.table, masks, coeff))

private theorem slotKernel_polyTime :
    ComputableInPolyTime slotKernel encSlotKernelInput SE.encSESlotOutput := by
  have hp := id' (encIn := encSlotKernelInput)
  have hlam := SE.encSESlotInput_lam_polyTime hp.fst'.fst'
  have hm := seDictionaryMasks_polyTime.comp (hlam.prod hp.snd')
  have hc := seSlotCoefficients_polyTime.comp (hp.fst'.prod hm)
  have htable := SE.encSESlotInput_table_polyTime hp.fst'.fst'
  exact hc.prod (seSlotProduct_polyTime.comp (htable.prod (hm.prod hc)))

private theorem slotKernel_eq (a : SESlotGiven) :
    slotKernel (a, (SE.params a.1.lam).J) = SE.slotComputation a := by
  simp only [slotKernel, seDictionaryMasks_eq a.1.lam _ le_rfl, seSlotCoefficients_eq,
    seSlotProduct_eq, SE.slotComputation, SE.slotResult, SE.slotOutput, SE.TransitionData.toPublic]

/-- The exact dictionary budget bounds the given-coin kernel on the slot support. -/
theorem slotComputation_timed :
    ∃ p : Polynomial ℕ, DetTimedOn encSESlotGiven SE.encSESlotOutput SE.slotComputation
      (fun _ : Unit => {a | SE.SlotSupported a}) (fun _ a => p.eval a.1.lam) := by
  obtain ⟨P, hP⟩ := exists_seSlotDrawn_length_le
  obtain ⟨C, hC⟩ := exists_seDecTape_length_le
  refine EfficiencyAlt.detTimedOn_with_unary_budget (fun a => a.1.lam)
    (seParamsJ_binary.comp (SE.encSESlotInput_lam_polyTime (fst _ _))) slotKernel_polyTime
    ([], (1, 1)) slotKernel_eq (2 * P + 2 + 3 * C + 2 * (X + 2)) ?_
  intro _ a ha
  obtain ⟨hd, hc⟩ := ha
  have h1 := hP a.1 hd
  have hJ := seDictionaryBudget_le hd.1
  have ht :
      (SE.encSECoins a.2.1).length ≤ C.eval a.1.lam ∧ (SE.encSECoins a.2.2).length ≤ C.eval a.1.lam := by
    revert hc
    cases a.1.gate <;> intro hc
    · exact ⟨hC _ _ hc.1, hC _ _ hc.2⟩
    · exact ⟨hC _ _ hc.1, by simp [hc.2, SE.encSECoins, encList_nil]⟩
    · exact ⟨by simp [hc.1, SE.encSECoins, encList_nil], by simp [hc.2, SE.encSECoins, encList_nil]⟩
  simp only [length_encProd, eval_add, eval_mul, eval_ofNat, eval_X, Function.comp_apply]
  omega

end LevelledHE.Lib.SEInfraAlt

end
