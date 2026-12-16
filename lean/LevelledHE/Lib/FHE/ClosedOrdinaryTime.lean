module

public import LevelledHE.Lib.FHE.ClosedGateRun
public import LevelledHE.Lib.FHE.ClosedOrdinaryProgram
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.FHEEvalFormatAlt.ClosedEvalFormat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup

/-! The ordinary closed evaluator has a polynomial execution clock on its well-formed keys. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.ClosedMachineAlt Lib.EfficiencyAlt Lib.FHEEvalScheduleAlt Lib.FHEEvalFormatAlt

private theorem finalBundleInput_polyTime :
    ComputableInPolyTime finalBundleInput encClosedGateState encClosedBundleInput := by
  have h := id' (encIn := encClosedGateState)
  have hb := encClosedGateState_bundles_polyTime h
  have hw := encClosedGateState_outWire_polyTime h
  have hB := listGetD_binary (encA := encList encNat) [] hb hw
  exact (encClosedGateState_finalCount_polyTime h).prod
    ((encClosedGateState_lam_polyTime h).prod
      ((encClosedGateState_key_polyTime h).prod
        ((const NodeType.ident (encOut := encClosedNodeType)).prod (cons' hB (const [])))))

private theorem finalBundle_tidy (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) {p : Polynomial ℕ}
    (hBundle : TidyTimedOn encClosedBundleInput (encList encNat) (closedBundleProgram S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => p.eval (encClosedBundleInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encClosedGateState encBits
      (fun s => (fun B => B.flatMap (writeBits (4 * (S.prm s.lam).t))) <$>
        closedBundleProgram S (finalBundleInput s))
      (fun _ : Unit => {s | ClosedGateSupported S s})
      (fun _ s => q.eval (encClosedGateState s).length) := by
  let U : Unit → Set ClosedGateState := fun _ => {s | ClosedGateSupported S s}
  obtain ⟨r, hpre⟩ := hBundle.preprocess_polytime (U := U) finalBundleInput_polyTime
    (fun _ _ h => h)
  have ht := (Lib.Efficiency.unary_t_at_lambda S htable).comp
    (encClosedGateState_lam_polyTime (id' (encIn := encClosedGateState)))
  obtain ⟨q, hpair⟩ := hpre.pair ht
  have hpair' : TidyTimedOn encClosedGateState (encProd encUnary (encList encNat))
      (fun s => (fun B => ((S.prm s.lam).t, B)) <$> closedBundleProgram S (finalBundleInput s))
      U (fun _ s => (q + r).eval (encClosedGateState s).length) := by
    simpa only [Polynomial.eval_add, Function.comp_apply] using hpair
  obtain ⟨v, hwrite⟩ := hpair'.map_polytime closedOutputWord_polyTime
  exact ⟨v, hwrite.congr fun _ => by simp only [Functor.map_map]⟩

/-- Prepare the wire store, execute the scheduled gates and encode the delivered bundle. -/
theorem closedOrdinaryProgram_tidy (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) {p : Polynomial ℕ}
    (hBundle : TidyTimedOn encClosedBundleInput (encList encNat) (closedBundleProgram S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => p.eval (encClosedBundleInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encClosedOrdinaryInput encBits (closedOrdinaryProgram S)
      (fun _ : Unit => {a | ClosedOrdinarySupported S a})
      (fun _ a => q.eval (encClosedOrdinaryInput a).length) := by
  let U : Unit → Set ClosedOrdinaryInput := fun _ => {a | ClosedOrdinarySupported S a}
  obtain ⟨_, hRun⟩ := closedGateRun_tidy S hBundle
  obtain ⟨_, hFirst⟩ := hRun.preprocess_polytime (U := U) (closedPrepareState_polyTime S htable)
    (fun _ _ h => closedPrepareState_supported S h)
  obtain ⟨_, hFinal⟩ := finalBundle_tidy S htable hBundle
  obtain ⟨q, hTime⟩ := hFirst.bind_polynomial hFinal
    (fun _ _ ha _ hx => closedGateRun_support S (closedPrepareState_supported S ha) hx)
  refine ⟨q, hTime.congr fun a => ?_⟩
  simp only [closedOrdinaryProgram, bind_pure_comp]

end LevelledHE.Lib.FHE

end
