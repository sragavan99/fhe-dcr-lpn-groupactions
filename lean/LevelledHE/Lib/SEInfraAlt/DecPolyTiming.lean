module

public import LevelledHE.Lib.SEInfraAlt.DecPoint
public import LevelledHE.Lib.SEInfraAlt.DecDictionary
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Polynomial Turing.MultiTapeTM ComputableInPolyTime

abbrev encGivenDecPoly : SE.DecPolyInput × List ℕ ↪ List Bool :=
  encProd SE.encSEDecPolyInput SE.encSECoins

/-- The actual dictionary count fits a linear unary budget on the passing support. -/
theorem seDictionaryBudget_le {lam : ℕ} (ha : SE.SetupTests lam) :
    (SE.params lam).J ≤ 2 * (lam + 2) := by
  refine ha.dictionary_budget.trans ?_
  change 2 ^ Nat.clog 2 (lam + 2) ≤ _
  exact (SEParams.pow_clog_two_lt (by omega : 1 < lam + 2)).le

theorem seParamsJ_binary :
    ComputableInPolyTime (fun lam => (SE.params lam).J) encUnary encNat :=
  SECircuit.paramJ_binary.comp Efficiency.unary_logLam

/-- Both the tape width and each binary coin are polynomial in the unary security parameter. -/
theorem exists_seDecTape_length_le :
    ∃ p : Polynomial ℕ, ∀ lam coins, SE.DecCoinsInRange (SE.params lam).toTransitionParams coins →
      (SE.encSECoins coins).length ≤ p.eval lam := by
  obtain ⟨J, hJ⟩ := seDecCoinKeys_polyTime.exists_polynomial_eval_length_le X
  obtain ⟨B, hB⟩ := exists_readWidthBounds
  refine ⟨J * (2 * B + 1), fun lam coins hc => ?_⟩
  let ks := SE.decCoinKeys (SE.params lam).toTransitionParams
  have hlen : coins.length ≤ J.eval lam := by
    rw [hc.1]
    exact (length_le_length_encList encSEDecCoinKey ks).trans (by
      simpa only [ks, eval_X, encUnary_apply, List.length_replicate] using hJ lam)
  have hcoin (c : ℕ) (hm : c ∈ coins) : (encNat c).length ≤ B.eval lam := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ks.length := hc.1 ▸ hi
    have hh := hc.2 i hi'
    rw [List.getD_eq_getElem _ _ hi] at hh
    have hr := (hB lam).2.2.2 _ (seDecCoinKeys_R_mem (List.getElem_mem hi'))
    exact ((length_encNat_eq_size _).le.trans (Nat.size_le_self _)).trans (hh.le.trans hr)
  simp only [eval_mul, eval_add, eval_ofNat, eval_one]
  exact (length_encList_le encNat coins hcoin).trans (Nat.mul_le_mul_right _ hlen)

/-- Input length bound for the drawn and given decryption-polynomial machines. -/
theorem exists_seDecPolyDrawn_length_le :
    ∃ p : Polynomial ℕ, ∀ a : SE.DecPolyInput, SE.DecPolyDrawnSupported a →
      (SE.encSEDecPolyInput a).length ≤ p.eval a.lam := by
  obtain ⟨B, hB⟩ := exists_readWidthBounds
  refine ⟨2 * X + 8 * B + 4, fun a ha => ?_⟩
  obtain ⟨_, hN, hpair⟩ := ha
  have ht := (hB a.lam).1
  have hNlen := (length_encNat_le_of_lt_two_pow hN.2.2.1).trans (show 2 * (SE.params a.lam).t ≤ B.eval a.lam by omega)
  have hleft := (seKeyResidue_length_le hN hpair.1).trans ht
  have hright := (seKeyResidue_length_le hN hpair.2).trans ht
  simp only [SE.encSEDecPolyInput_apply, SE.encSEDecPolyInputFields, SE.encSEPair,
    length_encProd, encUnary_apply, List.length_replicate, eval_add, eval_mul, eval_X, eval_ofNat]
  omega

private abbrev DecPolyKernelInput := (SE.DecPolyInput × List ℕ) × ℕ
private abbrev encDecPolyKernelInput : DecPolyKernelInput ↪ List Bool :=
  encProd encGivenDecPoly encUnary

private def decPolyKernel (a : DecPolyKernelInput) : List ℤ :=
  (seDictionaryMasks a.1.1.lam a.2).map fun mask => seDecPointValue (a.1.1, a.1.2, mask)

private theorem decPolyKernel_polyTime :
    ComputableInPolyTime decPolyKernel encDecPolyKernelInput (encList encIntBin) := by
  have hp := id' (encIn := encDecPolyKernelInput)
  have hlam := SE.encSEDecPolyInput_lam_polyTime hp.fst'.fst'
  have hm := seDictionaryMasks_polyTime.comp (hlam.prod hp.snd')
  have hi := id' (encIn := encProd encDecPolyKernelInput encNat)
  have hvalue := seDecPointValue_polyTime.comp
    (hi.fst'.fst'.fst'.prod (hi.fst'.fst'.snd'.prod hi.snd'))
  exact mapWithInput hm hvalue

private theorem decPolyKernel_eq (a : SE.DecPolyInput × List ℕ) :
    decPolyKernel (a, (SE.params a.1.lam).J) = SE.decPolyComputation a := by
  let π := (SE.params a.1.lam).toTransitionParams
  change (_ : List ℤ) = SE.decPolyValues π a.1 (SE.decCoinsOf π a.2)
  simp only [decPolyKernel, seDictionaryMasks_eq a.1.lam _ le_rfl, List.map_map, SE.decPolyValues, π]
  apply List.map_congr_left
  intro I _
  change seDecPointValue (a.1, a.2, G.monomialMask I) = _
  rw [seDecPointValue_eq _ ⟨a.1.N, fun _ => (1, 1)⟩ rfl]
  congr 1
  funext i
  exact seMonomialMask_testBit I i

/-- The supplied-coin machine uses the exact dictionary size as its unary loop budget. -/
theorem decPolyComputation_timed :
    ∃ p : Polynomial ℕ, DetTimedOn encGivenDecPoly (encList encIntBin) SE.decPolyComputation
      (fun _ : Unit => {a | SE.DecPolySupported a}) (fun _ a => p.eval a.1.lam) := by
  obtain ⟨P, hP⟩ := exists_seDecPolyDrawn_length_le
  obtain ⟨C, hC⟩ := exists_seDecTape_length_le
  refine EfficiencyAlt.detTimedOn_with_unary_budget (fun a => a.1.lam)
    (seParamsJ_binary.comp (SE.encSEDecPolyInput_lam_polyTime (fst _ _)))
    decPolyKernel_polyTime [] decPolyKernel_eq (2 * P + 1 + C + 2 * (X + 2)) ?_
  intro _ a ha
  have h1 := hP a.1 ha.1
  have h2 := hC a.1.lam a.2 ha.2
  have h3 := seDictionaryBudget_le ha.1.1
  simp only [length_encProd, eval_add, eval_mul, eval_ofNat, eval_one, eval_X, Function.comp_apply]
  omega

end LevelledHE.Lib.SEInfraAlt

end
