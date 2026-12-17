module

public import LevelledHE.Lib.SEInfraAlt.SlotPoint
public import LevelledHE.Lib.SEInfraAlt.DecDictionary
import LevelledHE.Lib.GRead.MultilinearSupport
import LevelledHE.Lib.GClosed.Selection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

theorem seDictionaryList_nodup (π : SE.TransitionParams) : (SE.dictionaryList π).Nodup :=
  Finset.sort_nodup _ _

theorem seDictionaryList_toFinset (π : SE.TransitionParams) :
    (SE.dictionaryList π).toFinset = SE.dictionary π := Finset.sort_toFinset _ _

theorem seMonomialMask_injective (π : SE.TransitionParams) :
    Function.Injective (G.monomialMask (b := π.ell)) := by
  intro I J h
  ext i
  have hi := congrArg (fun n : ℕ => n.testBit i.val) h
  simp only [seMonomialMask_testBit, indicatorPoint, decide_eq_decide] at hi
  exact hi

private theorem seMask_subset {π : SE.TransitionParams} (I J : Finset (SE.Var π)) :
    G.monomialMask J &&& G.monomialMask I = G.monomialMask J ↔ J ⊆ I := by
  rw [GClosed.and_monomialMask, G.monomialBit, decide_eq_true_eq]
  simp only [seMonomialMask_testBit, indicatorPoint, decide_eq_true_eq, Finset.subset_iff]

private def maskWeight (m : ℕ) : ℕ := (List.range (m.log2 + 1)).countP m.testBit

private theorem maskWeight_unary : ComputableInPolyTime maskWeight encNat encUnary := by
  have hbound := unary_add' binary_log_two (const 1)
  have h := filterWithInput (range.comp hbound)
    (binary_testBit (fst encNat encUnary) (snd encNat encUnary))
  refine (length_list' h).of_enc_eq fun m => ?_
  simp only [maskWeight, List.countP_eq_length_filter, Nat.log2_eq_log_two, Function.comp_apply]

private theorem maskWeight_monomial {π : SE.TransitionParams} (I : Finset (SE.Var π)) :
    maskWeight (G.monomialMask I) = I.card := by
  have h : (G.monomialMask I).bitIndices.toFinset = I.map Fin.valEmbedding := by
    ext i
    simp only [List.mem_toFinset, Nat.mem_bitIndices, GClosed.testBit_monomialMask,
      Finset.mem_map, Fin.valEmbedding_apply]
  rw [maskWeight, GRead.mask_degree_eq, h, Finset.card_map]

private abbrev encPointValue : ℕ × ℚ ↪ List Bool := encProd encNat encRat

private def mobiusTerm (mask : ℕ) (entry : ℕ × ℚ) : ℚ :=
  if entry.1 &&& mask = entry.1 then (-1 : ℚ) ^ (maskWeight mask - maskWeight entry.1) * entry.2 else 0

private theorem mobiusTerm_polyTime :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℚ) => mobiusTerm p.1 p.2)
      (encProd encNat encPointValue) encRat := by
  have hp := id' (encIn := encProd encNat encPointValue)
  have hm := hp.fst'
  have hj := hp.snd'.fst'
  have hs := decide_eq' (binary_and' hj hm) hj
  have hw := unary_sub' (maskWeight_unary.comp hm) (maskWeight_unary.comp hj)
  have hterm := rat_mul' (rat_pow' (const (-1)) hw) hp.snd'.snd'
  exact (hs.ite hterm (const 0)).of_enc_eq fun p => by
    simp only [mobiusTerm, Function.comp_apply, decide_eq_true_eq]

private def mobiusSum (values : List (ℕ × ℚ)) (mask : ℕ) : ℚ :=
  (values.map (mobiusTerm mask)).sum

private theorem mobiusSum_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℚ) => mobiusSum p.2 p.1)
      (encProd encNat (encList encPointValue)) encRat :=
  rat_sum.comp (mapWith mobiusTerm_polyTime (fst _ _) (snd _ _))

/-- Evaluate the slot at each dictionary point, then compute each Möbius coefficient
by summing over its submasks in that same dictionary. -/
@[no_expose] def seSlotCoefficients (a : SESlotGiven) (masks : List ℕ) : List ℚ :=
  let values := masks.map fun m => (m, seSlotPointValue a m)
  masks.map (mobiusSum values)

theorem seSlotCoefficients_polyTime :
    ComputableInPolyTime (fun p : SESlotGiven × List ℕ => seSlotCoefficients p.1 p.2)
      (encProd encSESlotGiven (encList encNat)) (encList encRat) := by
  let e := encProd encSESlotGiven (encList encNat)
  have hp := id' (encIn := e)
  have hi := id' (encIn := encProd e encNat)
  have hvalue := seSlotPointValue_polyTime.comp (hi.fst'.fst'.prod hi.snd')
  have hvalues := mapWithInput (f := fun (a : SESlotGiven × List ℕ) m =>
    (m, seSlotPointValue a.1 m)) hp.snd' (hi.snd'.prod hvalue)
  have hterm := mobiusSum_polyTime.comp ((snd (encList encPointValue) encNat).prod (fst _ _))
  exact mapWith hterm hvalues hp.snd'

private theorem seSlot_mobiusTerm_eq (a : SESlotGiven)
    (I J : Finset (SE.Var (SE.params a.1.lam).toTransitionParams)) :
    let π := (SE.params a.1.lam).toTransitionParams
    let pub := a.1.table.toPublic π
    let u : SE.SlotCoins π := ![SE.decCoinsOf π a.2.1, SE.decCoinsOf π a.2.2]
    mobiusTerm (G.monomialMask I) (G.monomialMask J, seSlotPointValue a (G.monomialMask J)) =
      if J ⊆ I then (-1 : ℚ) ^ (I \ J).card * SE.slotPsi pub u a.1.gate (indicatorPoint J) else 0 := by
  dsimp only
  rw [mobiusTerm]
  simp only [seMask_subset, maskWeight_monomial]
  by_cases h : J ⊆ I
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_sdiff_of_subset h, seSlotPointValue_eq]
    congr 2
    exact funext (seMonomialMask_testBit J)
  · simp only [ite_eq_right h]

attribute [local irreducible] SE.paramsAtV SE.slotCoeff

/-- Exact dictionary-ordered coefficients, for arbitrary supplied rows and residues. -/
theorem seSlotCoefficients_eq (a : SESlotGiven) :
    let π := (SE.params a.1.lam).toTransitionParams
    let pub := a.1.table.toPublic π
    let u : SE.SlotCoins π := ![SE.decCoinsOf π a.2.1, SE.decCoinsOf π a.2.2]
    seSlotCoefficients a ((SE.dictionaryList π).map G.monomialMask) =
      (SE.dictionaryList π).map (SE.slotCoeff pub a.1.gate u) := by
  let π := (SE.params a.1.lam).toTransitionParams
  let pub := a.1.table.toPublic π
  let u : SE.SlotCoins π := ![SE.decCoinsOf π a.2.1, SE.decCoinsOf π a.2.2]
  change seSlotCoefficients a ((SE.dictionaryList π).map G.monomialMask) =
    (SE.dictionaryList π).map (SE.slotCoeff pub a.1.gate u)
  simp only [seSlotCoefficients, List.map_map]
  apply List.map_congr_left
  intro I hI
  have hId : I ∈ SE.dictionary π := (Finset.mem_sort _).mp hI
  have hsub : (SE.dictionary π).filter (fun J => J ⊆ I) = I.powerset := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    intro hJI
    exact GRead.mem_monomialDictionary.mpr
      ((Finset.card_le_card hJI).trans (GRead.mem_monomialDictionary.mp hId))
  simp only [Function.comp_def, mobiusSum, List.map_map, seSlot_mobiusTerm_eq,
    SE.slotCoeff, ite_eq_left hId, mobiusCoeff]
  rw [← List.sum_toFinset _ (seDictionaryList_nodup π), seDictionaryList_toFinset,
    ← Finset.sum_filter, hsub]

end LevelledHE.Lib.SEInfraAlt

end
