module

public import LevelledHE.Lib.SEInfraAlt.DecDictionary
public import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Lib.GClosed.Selection
import LevelledHE.Lib.Params.Growth
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.SEInfraAlt.RangeMachine
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.SEInfraAlt Lib.SECircuit

abbrev TableInput := ℕ × (ℕ × ℕ × ℕ) × ℕ

abbrev encTableInput : TableInput ↪ List Bool :=
  encProd encUnary (encProd (encProd encNat (encProd encNat encNat)) encNat)

private theorem monomialValue_eq_mask {n : ℕ} (I : Finset (Fin n)) (x : ℕ) :
    SE.monomialValue x I = (decide (G.monomialMask I &&& x = G.monomialMask I)).toNat := by
  have h : decide (G.monomialMask I &&& x = G.monomialMask I) = G.monomialBit x I := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Lib.GClosed.and_monomialMask]
  rw [h]
  unfold SE.monomialValue G.monomialBit
  by_cases hbits : ∀ i ∈ I, x.testBit i.val = true
  · rw [decide_eq_true hbits, Bool.toNat_true]
    exact Finset.prod_eq_one fun i hi => by rw [SE.truePoint, hbits i hi, Bool.toNat_true]
  · rw [decide_eq_false hbits, Bool.toNat_false]
    simp only [not_forall] at hbits
    obtain ⟨i, hi, hf⟩ := hbits
    have hz : x.testBit i.val = false := by
      cases he : x.testBit i.val
      · rfl
      · exact False.elim (hf he)
    exact Finset.prod_eq_zero hi (by rw [SE.truePoint, hz, Bool.toNat_false])

def tableMaskCap (lam : ℕ) : ℕ := 2 * (lam + 2)
def tableRow (a : TableInput) (mask ρ : ℕ) : SE.Pair :=
  let (N, g, h) := a.2.1
  let μ := (decide (mask &&& a.2.2 = mask)).toNat
  encryptPairNat N g h μ ρ

/-- A capped enumeration computes exactly the table rows at passing parameters.
The randomizer for each row is the existing capped SE range sampler. -/
noncomputable def tableProgram (a : TableInput) : ProbComp (List SE.Pair) :=
  (seDictionaryMasks a.1 (tableMaskCap a.1)).mapM fun mask =>
    tableRow a mask <$> (SE.drawRange (SE.params a.1).t (a.2.1.1 ^ 2)).run

private theorem tableRow_polyTime :
    ComputableInPolyTime (fun a : (TableInput × ℕ) × ℕ => tableRow a.1.1 a.1.2 a.2)
      (encProd (encProd encTableInput encNat) encNat) SE.encSEPair := by
  have h := id' (encIn := encProd (encProd encTableInput encNat) encNat)
  have hm := h.fst'.snd'
  have hx := h.fst'.fst'.snd'.snd'
  have hμ := (binary_and' hm hx).decide_eq' hm
  have hb : ComputableInPolyTime Bool.toNat encBool encNat := of_finite _
  exact encryptPairNat_polyTime.comp (h.fst'.fst'.snd'.fst'.prod ((hb.comp hμ).prod h.snd'))

theorem tableProgram_ppt : IsPPTOn encTableInput (encList SE.encSEPair) tableProgram := by
  have h := id' (encIn := encProd encTableInput encNat)
  have ht := (paramT_unary.comp Efficiency.unary_logLam).comp h.fst'.fst'
  have hN := h.fst'.snd'.fst'.fst'
  have hr : IsPPTOn (encProd encTableInput encNat) encNat
      (fun a => (SE.drawRange (SE.params a.1.1).t (a.1.2.1.1 ^ 2)).run) :=
    isPPTOn_seDrawRange.preprocess (ht.prod (binary_pow' hN (const 2)))
  let draw (a : TableInput) (mask : ℕ) :=
    tableRow a mask <$> (SE.drawRange (SE.params a.1).t (a.2.1.1 ^ 2)).run
  have hdraw : IsPPTOn (encProd encTableInput encNat) SE.encSEPair (fun a => draw a.1 a.2) :=
    hr.map_with (f := fun a => tableRow a.1 a.2) tableRow_polyTime
  have hlam := fst encUnary (encProd (encProd encNat (encProd encNat encNat)) encNat)
  have hcap := unary_mul' (const 2) (unary_add' hlam (const 2))
  have hlist : ComputableInPolyTime (fun a : TableInput => seDictionaryMasks a.1 (tableMaskCap a.1))
      encTableInput (encList encNat) :=
    (seDictionaryMasks_polyTime.comp (hlam.prod hcap)).of_enc_eq (fun _ => rfl)
  unfold tableProgram
  exact IsPPTOn.mapMWith (program := draw) (element := encNat) (output := SE.encSEPair)
    (input := encTableInput) (list := fun a => seDictionaryMasks a.1 (tableMaskCap a.1)) hdraw hlist

set_option maxHeartbeats 500000 in
/-- On passing parameters and a nonzero modulus, the numeric machine preserves the exact
dictionary order, monomial plaintext and cap in `drawTransition`. -/
theorem tableProgram_eq {lam N g h x : ℕ} (ht : SE.SetupTests lam) (hN : N ≠ 0) :
    tableProgram (lam, (N, g, h), x) =
      (fun d => d.monomials) <$> (SE.drawTransition (SE.params lam).toTransitionParams N g h x).run := by
  have hcap : (SE.params lam).J ≤ tableMaskCap lam :=
    ht.dictionary_budget.trans (Lib.Params.pow_clog_le_two_mul (n := lam + 2) (by omega))
  simp only [tableProgram, seDictionaryMasks_eq _ _ hcap, List.mapM_map, SE.drawTransition,
    seDrawRun_bind, seDrawRun_pure, map_bind, map_pure, bind_pure, SE.sampleTable, seDrawRun_mapM,
    seDrawRun_map]
  apply congrArg (fun f => (SE.dictionaryList (SE.params lam).toTransitionParams).mapM f)
  funext I
  change (tableRow (lam, (N, g, h), x) (G.monomialMask I) <$>
      (SE.drawRange (SE.params lam).t (N ^ 2)).run) = _
  unfold tableRow
  rw [← monomialValue_eq_mask I x]
  simp only [encryptPairNat_eq hN]
  rfl

end LevelledHE.Lib.SEClosed

end
