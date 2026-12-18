module

public import LevelledHE.Lib.SEClosed.GateTime
public import LevelledHE.Lib.SEClosed.EvalBranches
public import LevelledHE.Lib.SECycleAlt.InitialStoreTime
import LevelledHE.Lib.SECircuitAlt.EvalWords
import LevelledHE.Lib.SECircuit.KeyWordTime
import LevelledHE.Lib.SEInfraAlt.ReadTiming
import LevelledHE.Lib.SEInfraAlt.RangeMachine
import LevelledHE.Lib.FHEEvalFormatAlt.ClosedEvalFormat
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.SECircuitAlt Lib.SECycleAlt

abbrev OrdinaryEvalInput := ℕ × SE.TransitionData × PackedCircuit × List (List Bool)
abbrev encOrdinaryEvalInput : OrdinaryEvalInput ↪ List Bool :=
  encProd encUnary (encProd SE.encSETransitionData (encProd SE.encSchemeCircuit (encList encBits)))

/-- Initialize the wire store and prepare the live schedule using its internal lane count. -/
def closedGateRunArguments (a : OrdinaryEvalInput) : GateContext × GateState :=
  let gs := closedNumericSchedule a.2.2.1
  let count := nuL a.1 (closedLaneIndex (gs.length + 1))
  ((a.1, a.2.1, a.2.2.1.1, count), gs, closedInitialStore a.1 a.2.1.N a.2.2.1 a.2.2.2)

private theorem closedGateRunArguments_polyTime :
    ComputableInPolyTime closedGateRunArguments encOrdinaryEvalInput encGateArgs := by
  let h := id' (encIn := encOrdinaryEvalInput)
  have hC := h.snd'.snd'.fst'
  have hm := (circuitCode_polyTime.comp hC).fst'
  have hgs := closedNumericSchedule_polyTime.comp hC
  have hCount := FHEEvalFormatAlt.closedOuterLaneCount_polyTime.comp
    (h.fst'.prod (length_list' hgs))
  have hd := h.snd'.fst'
  have hstore := closedInitialStore_polyTime.comp
    (h.fst'.prod ((SE.encSETransitionData_N_polyTime hd).prod h.snd'.snd'))
  exact (h.fst'.prod (hd.prod (hm.prod hCount))).prod (hgs.prod hstore)

private theorem outputWire_polyTime :
    ComputableInPolyTime (fun C : PackedCircuit => (C.2.outputs 0).toNat)
      SE.encSchemeCircuit encNat := by
  refine (listGetD_binary (encA := encNat) 0 circuitCode_polyTime.snd'.snd' (const 0)).of_enc_eq
    fun C => congrArg encNat ?_
  change (C.2.outputs 0).toNat = (List.ofFn (fun i => (C.2.outputs i).toNat)).getD 0 0
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

/-- The final identity samples the output wire at the compact output lane count. -/
def closedFinalArgs (a : OrdinaryEvalInput) (state : GateState) : BundleArgs :=
  ((SE.params a.1).nu, a.1, a.2.1, false, [closedWireBundle state.2 (a.2.2.1.2.outputs 0).toNat])

private theorem closedFinalArgs_polyTime :
    ComputableInPolyTime (fun a : OrdinaryEvalInput × GateState => closedFinalArgs a.1 a.2)
      (encProd encOrdinaryEvalInput encGateState) encBundleArgs := by
  let h := id' (encIn := encProd encOrdinaryEvalInput encGateState)
  have hC := h.fst'.snd'.snd'.fst'
  have hOut := outputWire_polyTime.comp hC
  have hB := closedWireBundle_polyTime.comp (h.snd'.snd'.prod hOut)
  have hν := SECircuit.nu_at_lambda.comp h.fst'.fst'
  exact hν.prod (h.fst'.fst'.prod (h.fst'.snd'.fst'.prod
    ((const false).prod (cons' hB (const [])))))

noncomputable def closedOrdinaryPairs (lane : SE.LaneInput → ProbComp SE.Pair)
    (a : OrdinaryEvalInput) : ProbComp (List SE.Pair) := do
  let state ← closedGateRun lane (closedGateRunArguments a)
  closedBundleProgram lane (closedFinalArgs a state)

attribute [local irreducible] closedGateRun closedGateRunArguments closedFinalArgs in
private theorem closedOrdinaryPairs_ppt {lane : SE.LaneInput → ProbComp SE.Pair}
    (hlane : IsPPTOn SE.encSELaneInput SE.encSEPair lane) :
    IsPPTOn encOrdinaryEvalInput encBundle (closedOrdinaryPairs lane) := by
  have hrun := (closedGateRun_ppt hlane).preprocess closedGateRunArguments_polyTime
  have hfinal := (closedBundleProgram_ppt hlane).preprocess closedFinalArgs_polyTime
  exact IsPPTOn.bind_with (second := fun a s => closedBundleProgram lane (closedFinalArgs a s)) hrun hfinal

noncomputable def closedOrdinaryEval (lane : SE.LaneInput → ProbComp SE.Pair)
    (a : OrdinaryEvalInput) : ProbComp (List Bool) :=
  (fun B => B.flatMap (SE.pairWord (SE.params a.1).t)) <$> closedOrdinaryPairs lane a

attribute [local irreducible] closedOrdinaryPairs in
/-- The ordinary numeric evaluator is strict polynomial time on the full encoded input. -/
theorem closedOrdinaryEval_ppt {lane : SE.LaneInput → ProbComp SE.Pair}
    (hlane : IsPPTOn SE.encSELaneInput SE.encSEPair lane) :
    IsPPTOn encOrdinaryEvalInput encBits (closedOrdinaryEval lane) := by
  let h := id' (encIn := encProd encOrdinaryEvalInput encBundle)
  have ht := SEInfraAlt.readParamsT_unary.comp h.fst'.fst'
  have hencode := pairBundleWord_polyTime.comp (ht.prod h.snd')
  exact (closedOrdinaryPairs_ppt hlane).map_with
    (f := fun a B => B.flatMap (SE.pairWord (SE.params a.1).t)) hencode

/-- Agreement for the bundle program extends through the frozen output encoding. -/
theorem closedOrdinaryEval_law_of_pairs {lane : SE.LaneInput → ProbComp SE.Pair}
    {lam : ℕ} {evk : List Bool} {d : SE.TransitionData} {C : PackedCircuit} {cs : List (List Bool)}
    (ht : SE.SetupTests lam)
    (hread : SE.readClosedEvaluationKey (SE.params lam).toTransitionParams (SE.params lam).J evk = some d)
    (hPairs : (closedOrdinaryPairs lane (lam, d, C, cs)).eval =
      (SE.closedEvalBundles lam (SE.params lam) (d.toPublic (SE.params lam).toTransitionParams) C.2
        (fun i => SE.closedInputBundle (SE.params lam).t (SE.params lam).nu d.N (cs.getD i []))).run.eval) :
    (closedOrdinaryEval lane (lam, d, C, cs)).eval = (SE.closedEval lam evk C cs).run.eval := by
  rw [closedOrdinaryEval, ProbComp.eval_map, hPairs, SE.closedEval, testsPass_of_tests ht,
    ite_eq_left rfl, SE.closedEvalAt, hread]
  simp only [SEInfraAlt.seDrawRun_bind, SEInfraAlt.seDrawRun_pure, ProbComp.eval_bind,
    ProbComp.eval_pure]
  exact (PMF.bind_pure_comp _ _).symm

end LevelledHE.Lib.SEClosed

end
