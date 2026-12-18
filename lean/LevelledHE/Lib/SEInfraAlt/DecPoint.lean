module

public import LevelledHE.Lib.SEInfraAlt.DecCoinKeys
public import LevelledHE.Lib.SECircuit.ParamTable
import LevelledHE.Lib.ReadMachineAlt.Residue
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators


attribute [local irreducible] SE.paramsAtV

/-- A decryption-polynomial request with its common lift tape and Boolean point mask. -/
abbrev SEDecPoint := SE.DecPolyInput × List ℕ × ℕ
abbrev encSEDecPoint : SEDecPoint ↪ List Bool :=
  encProd SE.encSEDecPolyInput (encProd SE.encSECoins encNat)

private abbrev DecRead := SEDecPoint × ℕ × ℕ
private abbrev encDecRead : DecRead ↪ List Bool :=
  encProd encSEDecPoint (encProd encUnary encUnary)

private def decReadWeight (a : SE.DecPolyInput) (P i : ℕ) : ℕ :=
  let p := SE.params a.lam
  seChecksumWeightNat p.Plist p.Q a.N a.pair P i

private theorem decReadWeight_polyTime :
    ComputableInPolyTime (fun p : SE.DecPolyInput × ℕ × ℕ => decReadWeight p.1 p.2.1 p.2.2)
      (encProd SE.encSEDecPolyInput (encProd encUnary encUnary)) encNat := by
  have hp := id' (encIn := encProd SE.encSEDecPolyInput (encProd encUnary encUnary))
  have hlam := SE.encSEDecPolyInput_lam_polyTime hp.fst'
  have hQ := (SECircuit.paramQ_binary.comp Efficiency.unary_logLam).comp hlam
  have hPs := (reencodeList seParams_Plist_unary unary_to_binary).comp hlam
  have hN := SE.encSEDecPolyInput_N_polyTime hp.fst'
  have hc := SE.encSEDecPolyInput_pair_polyTime hp.fst'
  refine (seChecksumWeightNat_polyTime.comp (hPs.prod (hQ.prod (hN.prod
    (hc.prod hp.snd'))))).of_enc_eq fun p => ?_
  simp only [decReadWeight, SE.params, Function.comp_apply]

private def decPointCoeff (a : SEDecPoint) (P r i : ℕ) : ℤ :=
  if a.2.2.testBit i then
    let π := (SE.params a.1.lam).toTransitionParams
    let c := a.2.1.getD ((SE.decCoinKeys π).idxOf (P, r, i)) 0
    linearReadCoeff r (decReadWeight a.1 P (i + 1)) c
  else 0

private theorem decPointCoeff_polyTime :
    ComputableInPolyTime (fun p : DecRead × ℕ => decPointCoeff p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd encDecRead encUnary) encIntBin := by
  have hp := id' (encIn := encProd encDecRead encUnary)
  have ha := hp.fst'.fst'
  have hP := hp.fst'.snd'.fst'
  have hr := hp.fst'.snd'.snd'
  have hi := hp.snd'
  have hkeys := seDecCoinKeys_polyTime.comp (SE.encSEDecPolyInput_lam_polyTime ha.fst')
  have hkey := (unary_to_binary.comp hP).prod
    ((unary_to_binary.comp hr).prod (unary_to_binary.comp hi))
  have hcoin := listGetDWithInput ha.snd'.fst' (idxOfWithInput hkeys hkey) 0
  have hweight := decReadWeight_polyTime.comp (ha.fst'.prod (hP.prod (unary_add' hi (const 1))))
  have hterm := linearReadCoeff_polyTime.comp ((unary_to_binary.comp hr).prod (hweight.prod hcoin))
  refine ((binary_testBit ha.snd'.snd' hi).ite hterm (const 0)).of_enc_eq fun p => ?_
  simp only [decPointCoeff, Function.comp_apply]

attribute [local irreducible] decPointCoeff

private def decPointRead (a : SEDecPoint) (P r : ℕ) : ℤ :=
  centeredReadCoeff r (decReadWeight a.1 P 0) +
    ((List.range (SE.params a.1.lam).ell).map (decPointCoeff a P r)).sum

private theorem decPointRead_polyTime :
    ComputableInPolyTime (fun p : DecRead => decPointRead p.1 p.2.1 p.2.2)
      encDecRead encIntBin := by
  have hp := id' (encIn := encDecRead)
  have hEll := readParamsEll_unary.comp (SE.encSEDecPolyInput_lam_polyTime hp.fst'.fst')
  have hweight := decReadWeight_polyTime.comp (hp.fst'.fst'.prod (hp.snd'.fst'.prod (const 0)))
  have hc := centeredReadCoeff_polyTime.comp ((unary_to_binary.comp hp.snd'.snd').prod hweight)
  have hsum := intBin_sum.comp (mapWithInput
    (f := fun (p : DecRead) i => decPointCoeff p.1 p.2.1 p.2.2 i)
    (range.comp hEll) decPointCoeff_polyTime)
  exact intBin_add' hc hsum

private theorem decReadWeight_eq (a : SE.DecPolyInput) (P : ℕ)
    (i : Fin ((SE.params a.lam).ell + 1)) :
    decReadWeight a P i.val = SE.checksumWeights (SE.params a.lam).toTransitionParams a.N a.pair P i :=
  seChecksumWeightNat_eq _ _ _ _ _
    ((SEParams.canonical_lists_sorted (logLam a.lam)).1.imp ne_of_lt) rfl

private theorem decPointRead_eq (a : SEDecPoint)
    (P : (SE.params a.1.lam).toTransitionParams.P) (r : (SE.params a.1.lam).toTransitionParams.R) :
    decPointRead a P r =
      SE.liftedValue r (SE.checksumWeights (SE.params a.1.lam).toTransitionParams a.1.N a.1.pair P)
        (SE.decCoinsOf (SE.params a.1.lam).toTransitionParams a.2.1 P r)
        (fun i => a.2.2.testBit i.val) := by
  simp only [decPointRead, SE.liftedValue, centeredReadCoeff_eq]
  have h0 := decReadWeight_eq a.1 P 0
  change decReadWeight a.1 P 0 = _ at h0
  rw [h0]
  apply congrArg (fun z : ℤ => (SE.checksumWeights (SE.params a.1.lam).toTransitionParams
    a.1.N a.1.pair P 0 : ZMod r.val).valMinAbs + z)
  rw [← List.sum_toFinset (decPointCoeff a P r) List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range (decPointCoeff a P r)]
  apply Finset.sum_congr rfl
  intro i _
  have hi := decReadWeight_eq a.1 P i.succ
  change decReadWeight a.1 P (i.val + 1) = _ at hi
  simp only [decPointCoeff, hi, SE.decCoinsOf, linearReadCoeff, Fin.val_mk]
  rfl

attribute [local irreducible] decPointRead

private def decResidue (a : SEDecPoint) (P r s W : ℕ) : ℤ :=
  ReadMachineAlt.boundedResidueValue r (s % r) W (decPointRead a P r) (2 * W + 1)

private theorem decResidue_polyTime :
    ComputableInPolyTime
      (fun p : (DecRead × ℕ) × ℕ => decResidue p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd encDecRead encNat) encUnary) encIntBin := by
  have hp := id' (encIn := encProd (encProd encDecRead encNat) encUnary)
  have hr := unary_to_binary.comp hp.fst'.fst'.snd'.snd'
  have hW := hp.snd'
  have hcap := unary_add' (unary_mul' (const 2) hW) (const 1)
  have hread := decPointRead_polyTime.comp hp.fst'.fst'
  exact ReadMachineAlt.polytime_boundedResidueValue.comp
    (hr.prod ((binary_mod' hp.fst'.snd' hr).prod
      ((unary_to_binary.comp hW).prod (hread.prod hcap))))

attribute [local irreducible] decResidue

private def decChecksumTerm (a : SEDecPoint) (P s : ℕ) : ℤ :=
  let p := SE.params a.1.lam
  (TransitionAlt.tabNat p.Q a.1.N P s : ℤ) * (p.Rlist.map fun r => decResidue a P r s (p.W r)).prod

private abbrev encDecTerm : (SEDecPoint × ℕ) × ℕ ↪ List Bool :=
  encProd (encProd encSEDecPoint encUnary) encNat

private theorem decChecksumTerm_polyTime :
    ComputableInPolyTime (fun p : (SEDecPoint × ℕ) × ℕ => decChecksumTerm p.1.1 p.1.2 p.2)
      encDecTerm encIntBin := by
  have hp := id' (encIn := encDecTerm)
  have hlam := SE.encSEDecPolyInput_lam_polyTime hp.fst'.fst'.fst'
  have hN := SE.encSEDecPolyInput_N_polyTime hp.fst'.fst'.fst'
  have hQ := (SECircuit.paramQ_binary.comp Efficiency.unary_logLam).comp hlam
  have htab := TransitionAlt.tabNat_polytime.comp (hQ.prod (hN.prod (hp.fst'.snd'.prod hp.snd')))
  have hR := seParams_Rlist_unary.comp hlam
  have hi := id' (encIn := encProd encDecTerm encUnary)
  have hv := (Efficiency.unary_logLam.comp hlam).comp hi.fst'
  have hW : ComputableInPolyTime (fun p : ((SEDecPoint × ℕ) × ℕ) × ℕ =>
      (SE.params p.1.1.1.1.lam).W p.2) (encProd encDecTerm encUnary) encUnary :=
    SECircuit.paramW_unary.comp (hv.prod hi.snd')
  have hres := decResidue_polyTime.comp
    (((hi.fst'.fst'.fst'.prod (hi.fst'.fst'.snd'.prod hi.snd')).prod hi.fst'.snd').prod hW)
  have hprod := intBin_prod.comp (mapWithInput
    (f := fun (p : (SEDecPoint × ℕ) × ℕ) r => decResidue p.1.1 p.1.2 r p.2
      ((SE.params p.1.1.1.lam).W r)) hR hres)
  refine (intBin_mul' (intBin_natCast.comp htab) hprod).of_enc_eq fun p => ?_
  simp only [decChecksumTerm, SE.params, Function.comp_apply]

attribute [local irreducible] decChecksumTerm

private def decPrimeTerm (a : SEDecPoint) (P : ℕ) : ℤ :=
  ((List.range ((SE.params a.1.lam).T + 1)).map (decChecksumTerm a P)).sum

private theorem decPrimeTerm_polyTime :
    ComputableInPolyTime (fun p : SEDecPoint × ℕ => decPrimeTerm p.1 p.2)
      (encProd encSEDecPoint encUnary) encIntBin := by
  have hp := id' (encIn := encProd encSEDecPoint encUnary)
  have hlam := SE.encSEDecPolyInput_lam_polyTime hp.fst'.fst'
  have ht := (SECircuit.paramThreshold_unary.comp Efficiency.unary_logLam).comp hlam
  refine (intBin_sum.comp (mapWithInput
    (f := fun (p : SEDecPoint × ℕ) s => decChecksumTerm p.1 p.2 s)
    (range_binary.comp (unary_add' ht (const 1))) decChecksumTerm_polyTime)).of_enc_eq fun p => ?_
  simp only [decPrimeTerm, SE.params, Function.comp_apply]

attribute [local irreducible] decPrimeTerm

/-- Boolean evaluation of one SE decryption polynomial, with one tape common to
all terms of the checksum interpolation. -/
@[no_expose] def seDecPointValue (a : SEDecPoint) : ℤ :=
  let p := SE.params a.1.lam
  (p.Plist.map (decPrimeTerm a)).sum - (SE.inverseResidue a.1.N p.Q : ℤ)

theorem seDecPointValue_polyTime : ComputableInPolyTime seDecPointValue encSEDecPoint encIntBin := by
  have hp := id' (encIn := encSEDecPoint)
  have hlam := SE.encSEDecPolyInput_lam_polyTime hp.fst'
  have hN := SE.encSEDecPolyInput_N_polyTime hp.fst'
  have hQ := (SECircuit.paramQ_binary.comp Efficiency.unary_logLam).comp hlam
  have hInv := inverseResidue_polyTime.comp (hN.prod hQ)
  have hP := seParams_Plist_unary.comp hlam
  have hsum := intBin_sum.comp (mapWithInput (f := decPrimeTerm) hP decPrimeTerm_polyTime)
  refine (intBin_sub' hsum (intBin_natCast.comp hInv)).of_enc_eq fun p => ?_
  simp only [seDecPointValue, SE.params, Function.comp_apply]

private theorem decChecksumTerm_eq (a : SEDecPoint)
    (P : (SE.params a.1.lam).toTransitionParams.P) (s : ℕ) :
    decChecksumTerm a P s = (SE.tab (SE.params a.1.lam).toTransitionParams a.1.N P s : ℤ) *
      ∏ r : (SE.params a.1.lam).toTransitionParams.R,
        residueValue r (s % r) ((SE.params a.1.lam).W r)
          (SE.liftedValue r (SE.checksumWeights (SE.params a.1.lam).toTransitionParams a.1.N a.1.pair P)
            (SE.decCoinsOf (SE.params a.1.lam).toTransitionParams a.2.1 P r)
            (fun i => a.2.2.testBit i.val)) := by
  let π := (SE.params a.1.lam).toTransitionParams
  unfold decChecksumTerm
  refine congrArg (fun x : ℤ => (SE.tab π a.1.N P s : ℤ) * x) ?_
  rw [← seParams_R_sort, ← List.prod_toFinset _ (Finset.sort_nodup π.R (· ≤ ·)),
    Finset.sort_toFinset, ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun r _ => by
    rw [decResidue, ReadMachineAlt.boundedResidueValue_eq _ _ _ _ le_rfl, decPointRead_eq]

/-- Correctness on all typed inputs, including moduli outside the key support. -/
theorem seDecPointValue_eq (a : SEDecPoint)
    (pub : SE.TransitionPublic (SE.params a.1.lam).toTransitionParams) (hN : pub.N = a.1.N) :
    seDecPointValue a = SE.decPolyValue pub a.1.pair
      (SE.decCoinsOf (SE.params a.1.lam).toTransitionParams a.2.1) (fun i => a.2.2.testBit i.val) := by
  let π := (SE.params a.1.lam).toTransitionParams
  simp only [seDecPointValue, SE.decPolyValue, hN]
  refine congrArg (fun x : ℤ => x - (SE.inverseResidue a.1.N π.Q : ℤ)) ?_
  rw [← seParams_P_sort, ← List.sum_toFinset _ (Finset.sort_nodup π.P (· ≤ ·)),
    Finset.sort_toFinset, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro P _
  rw [decPrimeTerm, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact Finset.sum_congr rfl fun s _ => decChecksumTerm_eq a P s

end LevelledHE.Lib.SEInfraAlt

end
