module

public import LevelledHE.Lib.SEInfraAlt.SlotCoefficients
import LevelledHE.Lib.EfficiencyAlt.SlotKernel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open EfficiencyAlt (SlotKernelRow encSlotKernelRow slotKernelExponent slotKernelOutput
  polyTime_slotKernelOutput)
open scoped BigOperators

abbrev SlotProductInput := SE.TransitionData × List ℕ × List ℚ
abbrev encSlotProductInput : SlotProductInput ↪ List Bool :=
  encProd SE.encSETransitionData (encProd (encList encNat) (encList encRat))

private def slotProductRow (a : SlotProductInput) (right : Bool) (mask : ℕ) : SlotKernelRow :=
  let i := a.2.1.idxOf mask
  let c := SE.canonicalPair a.1.N (a.1.monomials.getD i (1, 1))
  let q := a.2.2.getD i 0
  (if right then c.2 else c.1, q.num, q.den)

private theorem slotProductRow_polyTime :
    ComputableInPolyTime (fun p : (SlotProductInput × Bool) × ℕ =>
      slotProductRow p.1.1 p.1.2 p.2)
      (encProd (encProd encSlotProductInput encBool) encNat) encSlotKernelRow := by
  have hp := id' (encIn := encProd (encProd encSlotProductInput encBool) encNat)
  have ha := hp.fst'.fst'
  have hN := SE.encSETransitionData_N_polyTime ha.fst'
  have hN2 := binary_mul' hN hN
  have hrows := SE.encSETransitionData_monomials_polyTime ha.fst'
  have hi := idxOfWithInput ha.snd'.fst' hp.snd'
  have hpair := listGetDWithInput hrows hi (1, 1)
  have hq := listGetDWithInput ha.snd'.snd' hi 0
  have hc := binary_mod' (hp.fst'.snd'.ite hpair.snd' hpair.fst') hN2
  refine (hc.prod ((rat_num.comp hq).prod (rat_den.comp hq))).of_enc_eq fun p => ?_
  cases p.1.2 <;> simp only [slotProductRow, Function.comp_apply, SE.canonicalPair, pow_two,
    Bool.false_eq_true, ite_false, ite_true]

private def slotProductComponent (a : SlotProductInput) (right : Bool) : ℕ :=
  slotKernelOutput (a.1.N, a.2.1.map (slotProductRow a right))

private theorem slotProductComponent_polyTime :
    ComputableInPolyTime (fun p : SlotProductInput × Bool => slotProductComponent p.1 p.2)
      (encProd encSlotProductInput encBool) encNat := by
  have hp := id' (encIn := encProd encSlotProductInput encBool)
  have hN := SE.encSETransitionData_N_polyTime hp.fst'.fst'
  have hterms := mapWithInput (f := fun (p : SlotProductInput × Bool) m =>
    slotProductRow p.1 p.2 m) hp.fst'.snd'.fst' slotProductRow_polyTime
  exact polyTime_slotKernelOutput.comp (hN.prod hterms)

attribute [local irreducible] slotProductComponent

/-- Use Part I's exact rounded-exponent kernel separately on both pair components. -/
@[no_expose] def seSlotProduct (a : SlotProductInput) : SE.Pair :=
  (slotProductComponent a false, slotProductComponent a true)

theorem seSlotProduct_polyTime : ComputableInPolyTime seSlotProduct encSlotProductInput SE.encSEPair := by
  have hp := id' (encIn := encSlotProductInput)
  have hf : ComputableInPolyTime (fun a => slotProductComponent a false) encSlotProductInput encNat :=
    (slotProductComponent_polyTime.comp (hp.prod (const false))).of_enc_eq (fun _ => rfl)
  have ht : ComputableInPolyTime (fun a => slotProductComponent a true) encSlotProductInput encNat :=
    (slotProductComponent_polyTime.comp (hp.prod (const true))).of_enc_eq (fun _ => rfl)
  exact (hf.prod ht).of_enc_eq (fun _ => rfl)

private theorem slotProduct_idxOf {π : SE.TransitionParams} {I : Finset (SE.Var π)}
    (hI : I ∈ SE.dictionaryList π) :
    ((SE.dictionaryList π).map G.monomialMask).idxOf (G.monomialMask I) =
      (SE.dictionaryList π).idxOf I := by
  have hi := List.idxOf_lt_length_of_mem hI
  have hi' : (SE.dictionaryList π).idxOf I < ((SE.dictionaryList π).map G.monomialMask).length := by
    simpa only [List.length_map] using hi
  have hn := (seDictionaryList_nodup π).map (seMonomialMask_injective π)
  simpa only [List.getElem_map, List.getElem_idxOf hi] using hn.idxOf_getElem _ hi'

private theorem slotProductRow_eq {π : SE.TransitionParams} (table : SE.TransitionData)
    (coeff : Finset (SE.Var π) → ℚ) (right : Bool) {I : Finset (SE.Var π)}
    (hI : I ∈ SE.dictionaryList π) :
    slotProductRow (table, (SE.dictionaryList π).map G.monomialMask, (SE.dictionaryList π).map coeff)
      right (G.monomialMask I) =
      (if right then ((table.toPublic π).monomials I).2 else ((table.toPublic π).monomials I).1,
        (coeff I).num, (coeff I).den) := by
  have hi := List.idxOf_lt_length_of_mem hI
  have hi' : (SE.dictionaryList π).idxOf I < ((SE.dictionaryList π).map coeff).length := by
    simpa only [List.length_map] using hi
  simp only [slotProductRow, slotProduct_idxOf hI, List.getD_eq_getElem _ _ hi',
    List.getElem_map, List.getElem_idxOf hi, SE.TransitionData.toPublic]

private theorem slotKernelExponent_eq (N : ℕ) (q : ℚ) :
    slotKernelExponent N q.num q.den = res (roundDown ((N : ℚ) * q)) N := by
  unfold slotKernelExponent
  have h : (q.num : ℚ) / (q.den : ℚ) = q := by
    simpa only [Rat.divInt_eq_div, Rat.intCast_natCast] using Rat.num_divInt_den q
  rw [mul_div_assoc, h]

private theorem slotProductComponent_eq {π : SE.TransitionParams} (table : SE.TransitionData)
    (coeff : Finset (SE.Var π) → ℚ) (right : Bool) :
    slotProductComponent
        (table, (SE.dictionaryList π).map G.monomialMask, (SE.dictionaryList π).map coeff) right =
      (∏ I ∈ SE.dictionary π,
        ((if right then ((table.toPublic π).monomials I).2 else ((table.toPublic π).monomials I).1 :
          ℕ) : ZMod (table.N ^ 2)) ^ res (roundDown ((table.N : ℚ) * coeff I)) table.N).val := by
  unfold slotProductComponent slotKernelOutput
  simp only [List.map_map, Function.comp_def]
  refine congrArg (ZMod.val : ZMod (table.N ^ 2) → ℕ) ?_
  rw [← List.prod_toFinset _ (seDictionaryList_nodup π), seDictionaryList_toFinset]
  refine Finset.prod_congr rfl fun I hI => ?_
  have hi : I ∈ SE.dictionaryList π := (Finset.mem_sort _).mpr hI
  rw [slotProductRow_eq table coeff right hi]
  simp only [slotKernelExponent_eq]

/-- Exact componentwise power product of the table, on all typed inputs. -/
theorem seSlotProduct_eq {π : SE.TransitionParams} (table : SE.TransitionData)
    (coeff : Finset (SE.Var π) → ℚ) :
    seSlotProduct (table, (SE.dictionaryList π).map G.monomialMask, (SE.dictionaryList π).map coeff) =
      SE.evalMonomials (table.toPublic π) (fun I => roundDown ((table.N : ℚ) * coeff I)) := by
  unfold seSlotProduct SE.evalMonomials
  rw [slotProductComponent_eq, slotProductComponent_eq]
  rfl

end LevelledHE.Lib.SEInfraAlt

end
