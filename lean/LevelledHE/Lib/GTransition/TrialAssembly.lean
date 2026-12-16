module

public import LevelledHE.Lib.GTransition.ActorSwap
public import LevelledHE.Lib.GTransition.TrialContinuation
public import LevelledHE.Lib.GCycleAlt.TrialBasis
public import LevelledHE.Lib.GCycleAlt.TrialSecondSwap
public import CslibFrontier.Probability.PMF.Bool

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum Cslib.Probability
open G.TransitionArithmetic (applyReversible swapRegisters)
open GCycleAlt (trialReadoutState trialSwapToReadout_factor pointTarget)
open scoped ENNReal

private abbrev TrialRecord {b : ℕ} (D : G.GroupAction b) :=
  List Bool × List Bool × Option (Fin (b ^ 2)) × Density (QWord (rawTrialQubits b D.pointBits))

private abbrev TrialOutput {b : ℕ} (D : G.GroupAction b) :=
  PMF (Option D.Group × Density (QWord 1))

private abbrev trialEstimateOutput {b : ℕ} (D : G.GroupAction b) :
    P2.Program b D.pointBits (rawTrialQubits b D.pointBits) (Option D.Group) :=
  some <$> (trialEstimateProgram b D.order D.pointBits).rewire (trialTestWires b D.pointBits)

private abbrev trialSwapToTests (b width : ℕ) :=
  swapRegisters b 1 (phaseRunQubits b width + b ^ 2 * actorAttemptQubits b + 1)

private def trialAfterActor {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (slot : Option (Fin (b ^ 2))) :
    P2.Program b D.pointBits (rawTrialQubits b D.pointBits) (Option D.Group) :=
  match slot with
  | none => .done none
  | some slot => do
    applyReversible (swapRegisters b (trialProposalStart b D.pointBits slot) 1)
    (trialPointProgram b D.pointBits (G.encodePointPair D pair)).rewire (trialCoreWires b D.pointBits)
    applyReversible (trialSwapToTests b D.pointBits)
    trialEstimateOutput D

private noncomputable def trialActorDraw {b : ℕ} (D : G.GroupAction b) : PMF (TrialRecord D) :=
  G.Program.runJoint D .exact
    ((prepareActor b D.order D.pointBits).rewire (trialProposalWires b D.pointBits))
    (Density.basis (fun _ => false))

private theorem trialCoreWires_test_disjoint (b width : ℕ)
    (i : Fin (phaseRunQubits b width)) (j : Fin (trialTestQubits b)) :
    trialCoreWires b width i ≠ trialTestWires b width j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = phaseRunQubits b width + (b ^ 2 * actorAttemptQubits b + j.val) at he
  have hi := i.isLt
  omega

private theorem trialSuccessEnsemble_finite {b : ℕ} {D : G.GroupAction b} (shift : D.Group) :
    (trialSuccessEnsemble b shift).support.Finite := by
  unfold trialSuccessEnsemble
  rw [PMF.support_bind]
  apply (Set.toFinite _).biUnion
  intro label _
  rw [PMF.support_map]
  exact (Set.toFinite _).image _

/-- Run the label estimator on the test register and retain the adjacent trial qubit. -/
noncomputable def trialReadoutOutput {b : ℕ} (D : G.GroupAction b)
    (localState : Density (QWord (1 + trialTestQubits b))) :
    PMF (Option D.Group × Density (QWord 1)) :=
  runQubitOutput D .exact
    (((trialEstimateProgram b D.order D.pointBits).rewire (Fin.natAddEmb 1)).bind (fun e => .done (some e)))
    (Fin.castAdd (trialTestQubits b) (0 : Fin 1)) localState

/-- Once the retained qubit and tests form a factor, the estimate uses only that factor. -/
private theorem trialEstimateOutput_tensor {b : ℕ} (D : G.GroupAction b)
    (localState : Density (QWord (1 + trialTestQubits b)))
    (outside : Density (OutsideWires (trialReadoutWires b D.pointBits))) :
    runQubitOutput D .exact (trialEstimateOutput D) (rawTrialWire b D.pointBits)
      ((localState.tensor outside).reindex (splitEquiv (trialReadoutWires b D.pointBits))) =
    trialReadoutOutput D localState := by
  let outer := trialReadoutWires b D.pointBits
  let control := Fin.castAdd (trialTestQubits b) (0 : Fin 1)
  let estimate := trialEstimateProgram b D.order D.pointBits
  let localProgram := (estimate.rewire (Fin.natAddEmb 1)).bind (fun e => .done (some e))
  have hre : localProgram.rewire outer = trialEstimateOutput D := by
    dsimp only [localProgram]
    rw [GRead.program_rewire_bind, GRead.program_rewire_trans, trialReadoutWires_tests]
    rfl
  change _ = runQubitOutput D .exact localProgram control localState
  rw [← hre, ← trialReadoutWires_control b D.pointBits, runQubitOutput_rewire_exact_marginal]
  unfold GRead.placedMarginal
  rw [GInfra.density_reindex_trans, Equiv.symm_trans_self, GInfra.density_reindex_refl,
    GInfra.density_discardSecond_tensor]

set_option maxHeartbeats 800000 in
private theorem trialAfterActor_recorded {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (readout : ∀ reference : D.Group,
      PrimitiveCode.recordedState (trialReadoutOutput D (trialReadoutState D reference shift)) =
        PrimitiveCode.recordedState (trialSuccessEnsemble b shift))
    (result : TrialRecord D) (hr : result ∈ (trialActorDraw D).support) (slot : Fin (b ^ 2))
    (hs : result.2.2.1 = some slot) :
    PrimitiveCode.recordedState (runQubitOutput D .exact (trialAfterActor D pair (some slot))
      (rawTrialWire b D.pointBits) result.2.2.2) =
      PrimitiveCode.recordedState (trialSuccessEnsemble b shift) := by
  classical
  let width := D.pointBits
  let core := trialCoreWires b width
  let tests := trialTestWires b width
  let out := rawTrialWire b width
  let swapActor := swapRegisters b (trialProposalStart b width slot) 1
  let swapTests := trialSwapToTests b width
  let pointProg := (trialPointProgram b width (G.encodePointPair D pair)).rewire core
  let localPointProg := trialPointProgram b width (G.encodePointPair D pair)
  let finish : P2.Program b width (rawTrialQubits b width) (Option D.Group) :=
    (applyReversible swapTests).bind (fun _ => trialEstimateOutput D)
  obtain ⟨actor, outside, hplaced, hactor, hcore, htest⟩ := trialPreparedActor_factor D result hr slot hs
  obtain ⟨localState, rest, hswapped, hflat, hblank⟩ :=
    trialSwapActor_factor D slot result.2.2.2 actor outside hplaced hactor hcore htest
  obtain ⟨post, hpoint, hentries⟩ :=
    GCycleAlt.trialPoint_recorded_law D pair shift hidden localState [] [] hflat
  change PrimitiveCode.recordedState (runQubitOutput D .exact
    ((applyReversible swapActor).bind (fun _ => pointProg.bind (fun _ => finish))) out result.2.2.2) = _
  rw [runQubitOutput_bind]
  unfold G.Program.runJoint
  rw [runJointFrom_applyReversible, PMF.pure_bind]
  dsimp only
  rw [hswapped, runQubitOutput_bind]
  change PrimitiveCode.recordedState ((G.Program.runJointFrom D.coherentGate .exact
    (localPointProg.rewire core) ((localState.tensor rest).reindex (splitEquiv core)) [] []).bind
      (fun (_, _, _, p) => runQubitOutput D .exact finish out p)) = _
  rw [GInfra.runJointFrom_rewire, hpoint, PMF.bind_map, PMF.bind_map]
  let draw := Cslib.Probability.PMF.uniformOfFintype D.Group
  let placed (r : D.Group) := ((post r).tensor rest).reindex (splitEquiv core)
  change PrimitiveCode.recordedState (draw.bind fun ref => runQubitOutput D .exact finish out (placed ref)) = _
  have hdraw : draw.support.Finite := Set.toFinite _
  rw [← PMF.bind_const draw (trialSuccessEnsemble b shift)]
  refine recordedState_bind_congr_kernel draw _ _ hdraw
    (fun ref _ => runQubitOutput_finite_support D finish out (placed ref))
    (fun _ _ => trialSuccessEnsemble_finite (D := D) shift) ?_
  intro ref _
  change PrimitiveCode.recordedState (runQubitOutput D .exact
    ((applyReversible swapTests).bind (fun _ => trialEstimateOutput D)) out (placed ref)) = _
  rw [runQubitOutput_bind]
  unfold G.Program.runJoint
  rw [runJointFrom_applyReversible, PMF.pure_bind]
  have hfresh := FreshOn.replace_factor core tests (trialCoreWires_test_disjoint b width) localState rest
    (hswapped ▸ hblank) (post ref)
  obtain ⟨outside, hfactor⟩ :=
    trialSwapToReadout_factor D ref shift (pointTarget D pair.1 ref) (post ref) rest (hentries ref) hfresh
  change PrimitiveCode.recordedState (runQubitOutput D .exact (trialEstimateOutput D) out
    ((placed ref).applyUnitary (reversibleProgramUnitary _ swapTests))) = _
  dsimp only [placed, swapTests, core, width, trialSwapToTests]
  rw [hfactor, trialEstimateOutput_tensor]
  exact readout ref

set_option maxHeartbeats 800000 in
/-- The raw trial's recorded state follows from the result of the tests on each point branch. -/
theorem rawTrial_recordedState_of_readout {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (readout : ∀ reference : D.Group,
      PrimitiveCode.recordedState (trialReadoutOutput D (trialReadoutState D reference shift)) =
        PrimitiveCode.recordedState (trialSuccessEnsemble b shift)) :
    let law := rawTrialOutputLaw D pair
    let failure := ((law.map Prod.fst) none).toReal
    let failed : PMF (Option D.Group × Density (QWord 1)) :=
      PMF.pure (none, Density.basis (fun _ => false))
    PrimitiveCode.recordedState law =
      ((1 - failure : ℝ) : ℂ) • PrimitiveCode.recordedState (trialSuccessEnsemble b shift) +
        (failure : ℂ) • PrimitiveCode.recordedState failed := by
  classical
  dsimp only
  let draw := trialActorDraw D
  let flag (result : TrialRecord D) : Bool := result.2.2.1.isNone
  let out := rawTrialWire b D.pointBits
  let failure := (((rawTrialOutputLaw D pair).map Prod.fst) none).toReal
  let failed : TrialOutput D := PMF.pure (none, Density.basis (fun _ => false))
  let success := trialSuccessEnsemble b shift
  let model (a : Bool) : TrialOutput D := if a then failed else success
  let branch (z : TrialRecord D) := runQubitOutput D .exact (trialAfterActor D pair z.2.2.1) out z.2.2.2
  let p : Set.Icc (0 : ℝ) 1 := ⟨failure, ENNReal.toReal_nonneg,
    by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one ((rawTrialOutputLaw D pair).map Prod.fst) none)⟩
  change _ = ((1 - failure : ℝ) : ℂ) • PrimitiveCode.recordedState success +
    (failure : ℂ) • PrimitiveCode.recordedState failed
  have hactual : rawTrialOutputLaw D pair = draw.bind branch := by
    change runQubitOutput D .exact
      (((prepareActor b D.order D.pointBits).rewire (trialProposalWires b D.pointBits)).bind
        (trialAfterActor D pair)) out (Density.basis (fun _ => false)) = _
    exact runQubitOutput_bind D _ _ _ _
  have hflag : draw.map flag = PMF.coin p := by
    apply PMF.ext_bool
    rw [PMF.coin_apply, ite_eq_left rfl]
    change (draw.map flag) true =
      ENNReal.ofReal ((((rawTrialOutputLaw D pair).map Prod.fst) none).toReal)
    rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), rawTrial_none_eq_prepareActor D pair]
    have hplaced : draw.map (fun z => z.2.2.1) =
        (G.Program.runJointFrom D.coherentGate .exact (prepareActor b D.order D.pointBits)
          (Density.basis (fun _ => false)) [] []).map (fun z => z.2.2.1) := by
      have hsplit := GInfra.density_basis_split (trialProposalWires b D.pointBits) (fun _ => false)
      change (G.Program.runJointFrom D.coherentGate .exact
        ((prepareActor b D.order D.pointBits).rewire (trialProposalWires b D.pointBits))
          (Density.basis (fun _ => false)) [] []).map _ = _
      rw [← hsplit, GInfra.runJointFrom_rewire, PMF.map_comp]
      rfl
    rw [← hplaced, PMF.map_apply, PMF.map_apply]
    apply tsum_congr
    intro z
    cases hz : z.2.2.1 <;> simp [flag, hz]
  rw [hactual]
  calc
    _ = PrimitiveCode.recordedState (draw.bind (model ∘ flag)) := by
      refine recordedState_bind_congr_kernel draw branch (model ∘ flag)
        (GLevelled.finite_runJointFrom_support D.coherentGate .exact _ _ [] [])
        (fun z _ => runQubitOutput_finite_support D _ out z.2.2.2) ?_ ?_
      · intro z _
        cases hz : z.2.2.1 with
        | none => simp [model, flag, hz, failed]
        | some slot =>
          simpa only [Function.comp_apply, flag, hz, Option.isNone_some, Bool.false_eq_true, ite_false,
            model, success] using trialSuccessEnsemble_finite (D := D) shift
      · intro z hz
        cases hs : z.2.2.1 with
        | none =>
          change PrimitiveCode.recordedState (branch z) = PrimitiveCode.recordedState (model (flag z))
          simp only [branch, model, flag, hs, Option.isNone_none, ite_true, trialAfterActor,
            runQubitOutput, G.Program.runJoint, G.Program.runJointFrom, PMF.pure_map, Option.isSome_none,
            Bool.false_eq_true, ite_false, failed]
        | some slot =>
          simpa only [branch, Function.comp_apply, flag, hs, Option.isNone_some, Bool.false_eq_true,
            ite_false, model, success] using trialAfterActor_recorded D pair shift hidden readout z hz slot hs
    _ = _ := by
      rw [← PMF.bind_map, hflag]
      exact recordedState_coin p failed success

end LevelledHE.Lib.GTransition

end
