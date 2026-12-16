module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineAdvice
public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineKeys
public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineTransition
import LevelledHE.Lib.Efficiency.SamplerComposite
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.PolyTime

/-! Lift the key-bit and transition kernels to one layer of the simulator. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachineLayer.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open Cslib Cslib.Probability Turing.MultiTapeTM LevelledHE.Lib.Security
open Efficiency EfficiencyAlt ComputableInPolyTime
open LevelledHE.Lib.SecureAlt (listMapM_congr)

abbrev PaillierPlannedState := PaillierMachineState × PaillierMachinePlans
abbrev encPaillierPlannedState : PaillierPlannedState ↪ List Bool :=
  encProd encPaillierMachineState encPaillierMachinePlans

abbrev PaillierPlannedLayer := PaillierPlannedState × ℕ
abbrev encPaillierPlannedLayer : PaillierPlannedLayer ↪ List Bool :=
  encProd encPaillierPlannedState encNat

private abbrev PlannedSite := PaillierPlannedLayer × ℕ
private abbrev encPlannedSite : PlannedSite ↪ List Bool := encProd encPaillierPlannedLayer encNat

abbrev PaillierLayerOutput := List ℕ × List TransitionData
abbrev encPaillierLayerOutput : PaillierLayerOutput ↪ List Bool :=
  encProd (encList encNat) (encList encTransitionData)

/-- Extract the arithmetic inputs and the advised choices for one transition. -/
def machineTransitionInput (a : PaillierPlannedState) (i h : ℕ) : PaillierTransitionInput :=
  let s := a.1
  ⟨s.shape.t, exponentFromFactors s.shape.Q (factorsAtCode s.factors (true, i, h)),
    machineInnerModulus s i h, machineInnerModulus s i (h + 1), (a.2.getD i []).getD h default⟩

set_option maxHeartbeats 500000 in
private theorem polyTime_machineTransitionInput :
    ComputableInPolyTime (fun p : PlannedSite => machineTransitionInput p.1.1 p.1.2 p.2)
      encPlannedSite encPaillierTransitionInput := by
  let ei := encPlannedSite
  have hSite := fst encPaillierPlannedLayer encNat
  have hs := hSite.fst'.fst'
  have hi := hSite.snd'
  have hh := snd encPaillierPlannedLayer encNat
  have hShape := encPaillierMachineState_shape_polyTime hs
  have ht := encPaillierMachineShape_t_polyTime hShape
  have hQ := encPaillierMachineShape_Q_polyTime hShape
  have hFactors := encPaillierMachineState_factors_polyTime hs
  have hLoc : ComputableInPolyTime (fun p : PlannedSite => (true, p.1.2, p.2))
      ei encPaillierPlaceCode := (const true).prod (hi.prod hh)
  have he := polyTime_exponentFromFactors.comp
    (hQ.prod (polyTime_factorsAtCode.comp (hFactors.prod hLoc)))
  have hLayer := hs.prod hi
  have hN := polyTime_machineInnerModulus.comp (hLayer.prod hh)
  have hNext := polyTime_machineInnerModulus.comp (hLayer.prod (binary_add' hh (const 1)))
  have hRow := listGetD_binary (encA := encList encPaillierTransitionPlan) [] hSite.fst'.snd' hi
  have hPlan := listGetD_binary (encA := encPaillierTransitionPlan) default hRow hh
  exact encPaillierTransitionInput_mk_polyTime ht he hN hNext hPlan

/-- The transitions of a layer, in the order of the hybrid. -/
noncomputable def drawMachineTransitions (a : PaillierPlannedState) (i : ℕ) : DrawComp (List TransitionData) :=
  (List.range a.1.shape.gamma).mapM fun h => drawPaillierTransition (machineTransitionInput a i h)

private theorem isPPTOn_drawMachineTransitions :
    IsPPTOn encPaillierPlannedLayer (encList encTransitionData)
      (fun p : PaillierPlannedLayer => (drawMachineTransitions p.1 p.2).run) := by
  let ei := encPaillierPlannedLayer
  have hState := (fst encPaillierPlannedState encNat).fst'
  have hΓ := encPaillierMachineShape_gamma_polyTime (encPaillierMachineState_shape_polyTime hState)
  have hOne : IsPPTOn encPlannedSite encTransitionData
      (fun p : PlannedSite => (drawPaillierTransition (machineTransitionInput p.1.1 p.1.2 p.2)).run) :=
    isPPTOn_drawPaillierTransition.preprocess
      (prepare := fun p : PlannedSite => machineTransitionInput p.1.1 p.1.2 p.2) polyTime_machineTransitionInput
  have hRange : ComputableInPolyTime (fun p : PaillierPlannedLayer => List.range p.1.1.shape.gamma)
      ei (encList encNat) := range_binary.comp hΓ
  have hTrans := IsPPTOn.mapMWith (input := ei) (element := encNat) (output := encTransitionData)
    (program := fun (p : PaillierPlannedLayer) h => (drawPaillierTransition (machineTransitionInput p.1 p.2 h)).run)
    hOne hRange
  exact hTrans.congr fun p => by rw [drawMachineTransitions, drawRun_mapM]

/-- The capped layer draws one key-bit row, then the ordered list of transitions. -/
noncomputable def drawMachineLayer (a : PaillierPlannedState) (i : ℕ) : DrawComp PaillierLayerOutput := do
  let bits ← drawMachineKeyBits a.1 i
  let trans ← drawMachineTransitions a i
  pure (bits, trans)

private theorem isPPTOn_drawMachineLayer_tail :
    IsPPTOn (encProd encPaillierPlannedLayer (encList encNat)) encPaillierLayerOutput
      (fun p : PaillierPlannedLayer × List ℕ => (fun trans => (p.2, trans)) <$>
        (drawMachineTransitions p.1.1 p.1.2).run) := by
  let ei := encPaillierPlannedLayer
  let eBits := encList encNat
  let eTrans := encList encTransitionData
  have hFinish : ComputableInPolyTime
      (fun p : (PaillierPlannedLayer × List ℕ) × List TransitionData => (p.1.2, p.2))
      (encProd (encProd ei eBits) eTrans) encPaillierLayerOutput :=
    (fst (encProd ei eBits) eTrans).snd'.prod (snd _ _)
  exact (isPPTOn_drawMachineTransitions.preprocess (fst ei eBits)).map_with
    (f := fun (p : PaillierPlannedLayer × List ℕ) trans => (p.2, trans)) hFinish

private def machineLayerKeyInput (p : PaillierPlannedLayer) : PaillierMachineLayer := (p.1.1, p.2)

private theorem polyTime_machineLayerKeyInput :
    ComputableInPolyTime machineLayerKeyInput encPaillierPlannedLayer encPaillierMachineLayer :=
  (fst encPaillierPlannedState encNat).fst'.prod (snd encPaillierPlannedState encNat)

private noncomputable def machineLayerKeyDraw (p : PaillierPlannedLayer) : ProbComp (List ℕ) :=
  (drawMachineKeyBits (machineLayerKeyInput p).1 (machineLayerKeyInput p).2).run

private theorem isPPTOn_machineLayerKeyDraw :
    IsPPTOn encPaillierPlannedLayer (encList encNat) machineLayerKeyDraw :=
  isPPTOn_drawMachineKeyBits.preprocess (prepare := machineLayerKeyInput) polyTime_machineLayerKeyInput

private noncomputable def machineLayerTail (p : PaillierPlannedLayer) (bits : List ℕ) : ProbComp PaillierLayerOutput :=
  (fun trans => (bits, trans)) <$> (drawMachineTransitions p.1 p.2).run

private theorem isPPTOn_machineLayerSequence :
    IsPPTOn encPaillierPlannedLayer encPaillierLayerOutput
      (fun p => machineLayerKeyDraw p >>= machineLayerTail p) :=
  @IsPPTOn.bind_with PaillierPlannedLayer (List ℕ) PaillierLayerOutput encPaillierPlannedLayer
    (encList encNat) encPaillierLayerOutput machineLayerKeyDraw machineLayerTail
    isPPTOn_machineLayerKeyDraw isPPTOn_drawMachineLayer_tail

theorem isPPTOn_drawMachineLayer :
    IsPPTOn encPaillierPlannedLayer encPaillierLayerOutput
      (fun p : PaillierPlannedLayer => (drawMachineLayer p.1 p.2).run) := by
  refine isPPTOn_machineLayerSequence.congr fun p => ?_
  simp only [drawMachineLayer, machineLayerKeyDraw, machineLayerKeyInput, drawRun_bind, drawRun_pure]
  congr 1
  congr 1
  funext bits
  simp only [machineLayerTail, map_eq_bind_pure_comp, Function.comp_def]

private theorem machineTransitionPlan_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot)
    {i h : ℕ} (hi : i < L) (hh : h < P.Gamma) :
    (((paillierMachineAdvice P v L b s).2.1.getD i []).getD h default) =
      paillierTransitionPlan P i h s := by
  let row i := (List.range P.Gamma).map fun h => paillierTransitionPlan P i h s
  change (((List.range L).map row).getD i []).getD h default = _
  have hi' : i < ((List.range L).map row).length := by simpa only [List.length_map, List.length_range] using hi
  have hh' : h < (row i).length := by simpa only [row, List.length_map, List.length_range] using hh
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hh']
  simp only [row, List.getElem_map, List.getElem_range]

theorem drawMachineLayer_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot)
    (N : ℕ) (table : KeyGenFactorTables) {i : ℕ} (hi : i < L)
    (hBitExp : exponentFromFactors 1 (rawFactorsAt table (.boundary i)) =
      decExpOne (rawTableModulus table.1 table.2 (.boundary i)))
    (hExp : ∀ h < P.Gamma, exponentFromFactors P.toTransitionParams.Q (rawFactorsAt table (.inner i h)) =
      decExp (rawTableModulus table.1 table.2 (.inner i h)) P.toTransitionParams.Q) :
    drawMachineLayer (⟨paillierMachineShape P v L b s, N, table⟩,
      (paillierMachineAdvice P v L b s).2.1) i =
      drawBodyLayer P i (s.index P)
        (readModulusTable table.1 table.2 (paillierModulusPlace P s) N) (rawTableModulus table.1 table.2)
        (paillierCipherRule P s (fun _ m => pure m)) := by
  let p : PaillierPlannedState := (⟨paillierMachineShape P v L b s, N, table⟩, (paillierMachineAdvice P v L b s).2.1)
  let pub := readModulusTable table.1 table.2 (paillierModulusPlace P s) N
  let priv := rawTableModulus table.1 table.2
  let cipher := paillierCipherRule P s (fun _ m => pure m)
  have hTrans : (List.range P.Gamma).mapM (fun h => drawPaillierTransition (machineTransitionInput p i h)) =
      (List.range P.Gamma).mapM (fun h => drawBodyTransition P i h (s.index P)
        (pub (transitionModulusPlace P i h)) (pub (transitionModulusPlace P i (h + 1)))
        (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit cipher) := by
    refine listMapM_congr _ fun h hh => ?_
    have hh' := List.mem_range.mp hh
    have he : exponentFromFactors P.toTransitionParams.Q (factorsAtCode table (true, i, h)) =
        decExp (rawTableModulus table.1 table.2 (.inner i h)) P.toTransitionParams.Q := hExp h hh'
    dsimp only [p, machineTransitionInput]
    rw [machineInnerModulus_eq, machineInnerModulus_eq, machineTransitionPlan_eq P v L b s hi hh']
    change drawPaillierTransition ⟨P.t, exponentFromFactors P.toTransitionParams.Q
      (factorsAtCode table (true, i, h)), _, _, _⟩ = _
    rw [he, drawPaillierTransition_eq]
  unfold drawMachineLayer drawMachineTransitions drawBodyLayer
  rw [drawMachineKeyBits_eq P v L b s N table hi hBitExp]
  exact congrArg (fun draws => do
    let bits ← drawBodyKeyBits P i (pub (transitionModulusPlace P i 0)) (decExpOne (priv (.boundary i))).testBit cipher
    let trans ← draws
    pure (bits, trans)) hTrans

end LevelledHE.Lib.SecurityAlt

end
