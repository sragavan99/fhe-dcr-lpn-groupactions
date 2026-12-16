module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineLayer
import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

/-! Assemble a sampled challenge and its ordered layer draws into a typed view. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachineBody.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open Cslib Cslib.Probability Turing.MultiTapeTM LevelledHE.Lib.Security
open Efficiency EfficiencyAlt ComputableInPolyTime
open LevelledHE.Lib.SecureAlt (listMapM_congr)

def finishMachineView (a : PaillierPlannedState) (challenge : ℕ)
    (layers : List PaillierLayerOutput) : View :=
  { pk := .modulus (machineBoundaryModulus a.1 0)
    evk := .key
      { boundary := (List.range (a.1.shape.layers + 1)).map (machineBoundaryModulus a.1)
        inner := (List.range a.1.shape.layers).map fun i =>
          (List.range a.1.shape.gamma).map (machineInnerModulus a.1 i)
        keyBits := layers.map Prod.fst
        transitions := layers.map Prod.snd }
    challenge := writeBits (4 * a.1.shape.t) challenge }

private abbrev StateChallenge := PaillierPlannedState × ℕ
private abbrev encStateChallenge : StateChallenge ↪ List Bool := encProd encPaillierPlannedState encNat
private abbrev ViewInput := StateChallenge × List PaillierLayerOutput
private abbrev encViewInput : ViewInput ↪ List Bool := encProd encStateChallenge (encList encPaillierLayerOutput)

set_option maxHeartbeats 500000 in
private theorem polyTime_finishMachineView :
    ComputableInPolyTime (fun a : ViewInput => finishMachineView a.1.1 a.1.2 a.2)
      encViewInput encPaillierAux := by
  let es := encPaillierMachineState
  have hs : ComputableInPolyTime (fun a : ViewInput => a.1.1.1) encViewInput es :=
    (fst encStateChallenge (encList encPaillierLayerOutput)).fst'.fst'
  have hShape := encPaillierMachineState_shape_polyTime (id' (encIn := es))
  have hl := encPaillierMachineShape_layers_polyTime hShape
  have hΓ := encPaillierMachineShape_gamma_polyTime (hShape.comp (fst es encNat))
  have hBound := mapWithInput (f := fun a i => machineBoundaryModulus a i)
    (range_binary.comp (unary_add' hl (const 1))) polyTime_machineBoundaryModulus
  have hInner := mapWithInput (f := fun a i => (List.range a.shape.gamma).map (machineInnerModulus a i))
    (range_binary.comp hl) (mapWithInput (f := fun p h => machineInnerModulus p.1 p.2 h)
      (range_binary.comp hΓ) polyTime_machineInnerModulus)
  have hLayers := snd encStateChallenge (encList encPaillierLayerOutput)
  have hBits := (map (fst (encList encNat) (encList encTransitionData))).comp hLayers
  have hTrans := (map (snd (encList encNat) (encList encTransitionData))).comp hLayers
  have hEval := encEvalKey_mk_polyTime (hBound.comp hs) (hInner.comp hs) hBits hTrans
  have hM := polyTime_machineBoundaryModulus.comp (hs.prod (const 0))
  have ht := encPaillierMachineShape_t_polyTime (hShape.comp hs)
  have hChallenge := polyTime_writeBits (unary_mul' (const 4) ht)
    ((fst encStateChallenge (encList encPaillierLayerOutput)).snd')
  exact encPaillierAux_mk_polyTime (encPublicKey_modulus_polyTime hM)
    (encEvaluationKey_key_polyTime hEval) hChallenge

/-- View sampling once all the other modulus draws succeed. -/
noncomputable def drawMachineView (a : PaillierPlannedState) : DrawComp View := do
  let challenge ← drawMachineChallenge a.1
  let layers ← (List.range a.1.shape.layers).mapM (drawMachineLayer a)
  pure (finishMachineView a challenge layers)

set_option maxHeartbeats 500000 in
theorem isPPTOn_drawMachineView :
    IsPPTOn encPaillierPlannedState encPaillierAux (fun a => (drawMachineView a).run) := by
  let ei := encPaillierPlannedState
  let eo := encList encPaillierLayerOutput
  have hState := fst encPaillierMachineState encPaillierMachinePlans
  have hC := isPPTOn_drawMachineChallenge.preprocess hState
  have hl := encPaillierMachineShape_layers_polyTime (encPaillierMachineState_shape_polyTime hState)
  have hL : IsPPTOn ei eo (fun a => (List.range a.1.shape.layers).mapM fun i => (drawMachineLayer a i).run) :=
    IsPPTOn.mapMWith (program := fun a i => (drawMachineLayer a i).run)
      isPPTOn_drawMachineLayer (range_binary.comp hl)
  have hNext := (hL.preprocess (fst ei encNat)).map_with
    (f := fun (p : StateChallenge) layers => finishMachineView p.1 p.2 layers) polyTime_finishMachineView
  refine (hC.bind_with (second := fun a c => finishMachineView a c <$>
    (List.range a.1.shape.layers).mapM (fun i => (drawMachineLayer a i).run)) hNext).congr fun a => ?_
  simp only [drawMachineView, drawRun_bind, drawRun_mapM, drawRun_pure, map_eq_bind_pure_comp,
    Function.comp_def]

theorem drawMachineView_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot)
    (N : ℕ) (table : KeyGenFactorTables)
    (hExp : ∀ place, place.Valid L P.Gamma → ∀ Q,
      exponentFromFactors Q (rawFactorsAt table place) = decExp (rawTableModulus table.1 table.2 place) Q) :
    drawMachineView (⟨paillierMachineShape P v L b s, N, table⟩, (paillierMachineAdvice P v L b s).2.1) =
      drawPaillierBody P L b (s.index P)
        (readModulusTable table.1 table.2 (paillierModulusPlace P s) N) (rawTableModulus table.1 table.2)
        (paillierCipherRule P s (fun _ m => pure m)) := by
  have hLayers : (List.range L).mapM (drawMachineLayer
      (⟨paillierMachineShape P v L b s, N, table⟩, (paillierMachineAdvice P v L b s).2.1)) =
      (List.range L).mapM (fun i => drawBodyLayer P i (s.index P)
        (readModulusTable table.1 table.2 (paillierModulusPlace P s) N) (rawTableModulus table.1 table.2)
        (paillierCipherRule P s (fun _ m => pure m))) := by
    refine listMapM_congr _ fun i hi => ?_
    have h := List.mem_range.mp hi
    exact drawMachineLayer_eq P v L b s N table h (hExp (.boundary i) (by simpa [ModulusPlace.Valid] using h.le) 1)
      (fun j hj => hExp (.inner i j) ⟨h, hj⟩ _)
  have hBoundary := funext (machineBoundaryModulus_eq P v L b s N table)
  have hInner := funext fun i => funext (machineInnerModulus_eq P v L b s N table i)
  unfold drawMachineView drawPaillierBody
  rw [drawMachineChallenge_eq]
  change (_ >>= fun challenge => ((List.range L).mapM (drawMachineLayer
    (⟨paillierMachineShape P v L b s, N, table⟩, (paillierMachineAdvice P v L b s).2.1))) >>= _) = _
  simp only [hLayers, finishMachineView, hBoundary, hInner]
  rfl

end LevelledHE.Lib.SecurityAlt

end
