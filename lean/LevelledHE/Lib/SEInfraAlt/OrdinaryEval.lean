module

public import LevelledHE.Lib.SEInfraAlt.EvalLoop
public import LevelledHE.Lib.SEInfraAlt.EvalLayerLaw
public import LevelledHE.Lib.SECircuitAlt.EvalClocks
import LevelledHE.Lib.SECircuitAlt.EvalWords
import LevelledHE.Lib.SELevelledAlt.EvalInitial
import LevelledHE.Lib.EfficiencyAlt.ParametersRounding
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Iteration

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open SECircuitAlt (OrdinaryEvalInput encOrdinaryEvalInput)

def evalStateAt {m : ℕ} (c : SE.SchemeCircuit m) (lam : ℕ) (key : SE.EvalKey) (i : ℕ)
    (prev : Wire m c.size → List SE.Pair) : SEEvalState :=
  ⟨⟨lam, key, (SE.outWire c).toNat, LevelledHE.nuL lam key.L, (SE.params lam).nu⟩,
    (schemeSchedule key.L ⟨m, c⟩).drop i, packEvalBundles c prev⟩

def startOrdinaryEval (a : OrdinaryEvalInput) : SEEvalState :=
  let (lam, key, c, cs) := a
  evalStateAt c.2 lam key 0 (SE.initialBundles (SE.params lam) key.N c.2 cs)

def finishOrdinaryEval (s : SEEvalState) : List Bool :=
  let out := s.previous.getD s.desc.output []
  let bundle := if s.desc.key.L = 0 then List.replicate s.desc.outputCount (out.headD (1, 1)) else out
  bundle.flatMap (SE.pairWord (SE.params s.desc.lam).t)

noncomputable def ordinaryEval (a : OrdinaryEvalInput) : ProbComp (List Bool) :=
  let s := startOrdinaryEval a
  finishOrdinaryEval <$> OracleComp.iterate s.pending.length stepEvalState s

theorem evalStateAt_pending_length {m : ℕ} (c : SE.SchemeCircuit m) (lam : ℕ) (key : SE.EvalKey) (i : ℕ)
    (prev : Wire m c.size → List SE.Pair) :
    (evalStateAt c lam key i prev).pending.length = key.L - i := by
  simp only [evalStateAt, List.length_drop, schemeSchedule, List.length_map, List.length_range]

private theorem evalStateAt_layer {m : ℕ} (c : SE.SchemeCircuit m) (lam : ℕ) (key : SE.EvalKey) (i : ℕ)
    (hi : i < key.L) (prev : Wire m c.size → List SE.Pair) :
    (evalStateAt c lam key i prev).layer = exactEvalLayerInput c lam key i prev := by
  have hLength := evalStateAt_pending_length c lam key i prev
  have hi' : 0 < ((schemeSchedule key.L ⟨m, c⟩).drop i).length := by
    change 0 < (evalStateAt c lam key i prev).pending.length
    omega
  have hHead : (evalStateAt c lam key i prev).pending.headD [] =
      schemeScheduleRow (schemeScheduleData key.L ⟨m, c⟩) i := by
    change ((schemeSchedule key.L ⟨m, c⟩).drop i).headD [] = _
    rw [List.headD_eq_getD, List.getD_eq_getElem _ _ hi']
    rw [List.getElem_drop]
    simp only [Nat.add_zero, schemeSchedule, List.getElem_map, List.getElem_range]
  have hLast : (evalStateAt c lam key i prev).pending.tail.isEmpty = decide (i + 1 = key.L) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff_length_eq_zero, List.length_tail, hLength, decide_eq_true_eq]
    omega
  have hIndex : key.L - (evalStateAt c lam key i prev).pending.length = i := by omega
  dsimp only [SEEvalState.layer]
  rw [show (evalStateAt c lam key i prev).desc.key.L = key.L from rfl, hIndex, hLast, hHead]
  rfl

private theorem stepEvalState_law {m : ℕ} (c : SE.SchemeCircuit m) {lam i : ℕ} {word : List Bool}
    {key : SE.EvalKey} (hs : SE.SetupTests lam) (hk : SE.readEvalKey (SE.params lam) word = some key)
    (hi : i < key.L) (cs : List (List Bool)) {past : List (Wire m c.size → List SE.Pair)}
    (hp : past ∈ ((SE.evalHistory lam (SE.params lam) key c cs i).run).eval.support) :
    (stepEvalState (evalStateAt c lam key i (past.headD fun _ => []))).eval =
      ((SE.evalLayer lam (SE.params lam) key c i (past.headD fun _ => [])).run.eval).map
        (evalStateAt c lam key (i + 1)) := by
  let prev := past.headD fun _ => []
  let s := evalStateAt c lam key i prev
  have hwork : ¬ s.pending.isEmpty = true := by
    rw [List.isEmpty_iff_length_eq_zero, evalStateAt_pending_length]
    omega
  change (stepEvalState s).eval = _
  rw [stepEvalState, ite_eq_right hwork, ProbComp.eval_map, evalStateAt_layer c lam key i hi,
    drawEvalLayer_law c hs hk hi cs hp, PMF.map_comp]
  congr 1
  funext next
  change (⟨s.desc, s.pending.tail, packEvalBundles c next⟩ : SEEvalState) = _
  simp only [s, evalStateAt, List.tail_drop]

/-- The countdown retains only the latest bundles, with the same law as projecting the
head of the frozen history. -/
theorem iterateEvalState_law {m : ℕ} (c : SE.SchemeCircuit m) {lam : ℕ} {word : List Bool}
    {key : SE.EvalKey} (hs : SE.SetupTests lam) (hk : SE.readEvalKey (SE.params lam) word = some key)
    (cs : List (List Bool)) (i : ℕ) (hi : i ≤ key.L) :
    ProbComp.eval (OracleComp.iterate i stepEvalState (startOrdinaryEval (lam, key, ⟨m, c⟩, cs))) =
      (SE.evalHistory lam (SE.params lam) key c cs i).run.eval.map
        (fun past => evalStateAt c lam key i (past.headD fun _ => [])) := by
  induction i with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbComp.eval_pure, SELevelled.eval_history_zero, PMF.pure_map,
      List.headD_cons, startOrdinaryEval]
  | succ i ih =>
    rw [OracleComp.iterate_succ, ProbComp.eval_bind, ih (Nat.le_of_succ_le hi), PMF.bind_map,
      SELevelled.eval_history_succ, PMF.map_bind]
    apply PMF.bind_congr_on_support
    intro past hp
    simp only [Function.comp_apply]
    rw [stepEvalState_law c hs hk (Nat.lt_of_succ_le hi) cs hp, PMF.map_comp]
    rfl

/-- On a parsed ordinary key the strict countdown gives the exact output law, including
the frozen depth-zero repetition rule. -/
theorem ordinaryEval_law (lam : ℕ) (word : List Bool) (key : SE.EvalKey) (c : SEEvalCircuit)
    (cs : List (List Bool)) (hs : SE.SetupTests lam)
    (hk : SE.readEvalKey (SE.params lam) word = some key)
    (hd : SE.schemeDepth c.2 ≤ key.L) :
    (ordinaryEval (lam, key, c, cs)).eval = (SE.levelledEval lam word c cs).run.eval := by
  have hpass : SE.paramsTestsPass lam = true := decide_eq_true hs
  have hstart : (startOrdinaryEval (lam, key, c, cs)).pending.length = key.L := by
    simp only [startOrdinaryEval, evalStateAt_pending_length, Nat.sub_zero]
  unfold ordinaryEval
  dsimp only
  rw [hstart, ProbComp.eval_map, iterateEvalState_law c.2 hs hk cs key.L le_rfl, PMF.map_comp]
  simp only [SE.levelledEval, hpass, ite_true, SE.levelledEvalAt, hk,
    ite_eq_right (Nat.not_lt.mpr hd), SELevelled.eval_draw_bind, SELevelled.eval_draw_pure]
  rw [PMF.map]
  apply PMF.bind_congr_on_support
  intro past _
  simp only [Function.comp_apply, finishOrdinaryEval, evalStateAt, packEvalBundles_getD]

private theorem nuL_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ => LevelledHE.nuL a.1 a.2)
      (encProd encUnary encUnary) encUnary := by
  have hl := fst encUnary encUnary
  have hL := snd encUnary encUnary
  exact EfficiencyAlt.unary_two_pow_clog_two.comp (unary_mul' (const 4096)
    (unary_add' (unary_add' hL ((unary_pow 2).comp (Efficiency.unary_logLam.comp hl))) (const 1)))

theorem startOrdinaryEval_polyTime :
    ComputableInPolyTime startOrdinaryEval encOrdinaryEvalInput encSEEvalState := by
  have h := id' (encIn := encOrdinaryEvalInput)
  have hlam := h.fst'
  have hk := h.snd'.fst'
  have hc := h.snd'.snd'.fst'
  have hL := encSEEvalKey_L_polyTime hk
  have hn := nuL_polyTime.comp (hlam.prod hL)
  have ho := SECircuit.nu_at_lambda.comp hlam
  have hout := schemeOutput_polyTime.comp hc
  have hDesc := encSEEvalDescriptor_mk_polyTime hlam hk hout hn ho
  have hSchedule := schemeSchedule_polyTime.comp (hL.prod hc)
  have hBoard := SELevelledAlt.initialBundles_polyTime.comp
    (hlam.prod ((encSEEvalKey_N_polyTime hk).prod h.snd'.snd'))
  exact encSEEvalState_mk_polyTime hDesc hSchedule hBoard

theorem finishOrdinaryEval_polyTime :
    ComputableInPolyTime finishOrdinaryEval encSEEvalState encBits := by
  have h := id' (encIn := encSEEvalState)
  have hd := encSEEvalState_desc_polyTime h
  have ht := readParamsT_unary.comp (encSEEvalDescriptor_lam_polyTime hd)
  have hL := encSEEvalKey_L_polyTime (encSEEvalDescriptor_key_polyTime hd)
  have hnu := encSEEvalDescriptor_outputCount_polyTime hd
  have hB := listGetD_binary (encA := encList SE.encSEPair) (encL := SE.encPairLists) []
    (encSEEvalState_previous_polyTime h) (encSEEvalDescriptor_output_polyTime hd)
  have hFinal := SECircuitAlt.evalFinalBundle_polyTime.comp (hL.prod (hnu.prod hB))
  exact SECircuitAlt.pairBundleWord_polyTime.comp (ht.prod hFinal)

/-- The whole ordinary phase reuses the deterministic entry and readout around the countdown. -/
theorem ordinaryEval_ppt_of_iterate
    (h : IsPPTOn encSEEvalState encSEEvalState
      (fun s => OracleComp.iterate s.pending.length stepEvalState s)) :
    IsPPTOn encOrdinaryEvalInput encBits ordinaryEval :=
  (h.preprocess startOrdinaryEval_polyTime).map finishOrdinaryEval_polyTime

end LevelledHE.Lib.SEInfraAlt

end
