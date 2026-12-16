module

public import LevelledHE.Lib.GInfraAlt.LevelledPlanNodes
public import LevelledHE.Lib.GInfraAlt.LevelledEvalSizes
public import LevelledHE.Defs.G.SchemeEfficiency
import LevelledHE.Lib.GLevelled.KeySupport
import LevelledHE.Proofs.lem_g_params
import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-! # Build the levelled controller plan and its fresh-register count -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

set_option maxRecDepth 4096
set_option maxHeartbeats 50000

open G Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)
open GSecurityAlt
open GSetupAlt (params_b_unary params_nu_unary levelledOutputWidth_unary)

abbrev EvalPlanResult := ℕ × LevelledControlPlan
abbrev encEvalPlanResult : EvalPlanResult ↪ List Bool := encProd encUnary encLevelledControlPlan
abbrev EvalPlanInput := ℕ × EvalKeyPort × BooleanCircuit × List (List Bool)
abbrev encEvalPlanInput : EvalPlanInput ↪ List Bool :=
  encProd encUnary (encProd encEvalKeyPort (encProd BooleanCircuit.enc (encList encBits)))

abbrev encBuildInput := encEvalPlanInput

private theorem planCircuit_polyTime :
    ComputableInPolyTime (fun x : EvalPlanInput => (x.2.2.1.1, x.2.2.1.2.code))
      encBuildInput encRawNandCode :=
  circuitRawNandCode_polyTime.comp (snd encUnary
    (encProd encEvalKeyPort (encProd BooleanCircuit.enc (encList encBits)))).snd'.fst'

private theorem planPort_polyTime :
    ComputableInPolyTime (fun x : EvalPlanInput => x.2.1) encBuildInput encEvalKeyPort :=
  (snd encUnary (encProd encEvalKeyPort (encProd BooleanCircuit.enc (encList encBits)))).fst'

private theorem planLam_polyTime :
    ComputableInPolyTime (fun x : EvalPlanInput => x.1) encBuildInput encUnary :=
  fst encUnary (encProd encEvalKeyPort (encProd BooleanCircuit.enc (encList encBits)))

def builderNodes (x : EvalPlanInput) : List NodeCoord :=
  rawLevelledNodes x.2.1.2.2.2.1 (x.2.2.1.1, x.2.2.1.2.code)

private theorem builderNodes_polyTime :
    ComputableInPolyTime builderNodes encBuildInput (encList encNodeCoord) :=
  (rawLevelledNodes_polyTime.comp (planPort_polyTime.snd'.snd'.snd'.fst'.prod planCircuit_polyTime)).of_enc_eq
    fun _ => rfl

def builderCountWith (nuIn : ℕ → ℕ → ℕ) (x : EvalPlanInput) : ℕ :=
  nuIn x.1 (builderNodes x).length

abbrev builderCount : EvalPlanInput → ℕ := builderCountWith (fun lam => (G.params lam).nuIn)

private theorem builderCount_polyTime :
    ComputableInPolyTime builderCount encBuildInput encUnary :=
  (evalNuIn_polyTime.comp (planLam_polyTime.prod (length_list' builderNodes_polyTime))).of_enc_eq
    fun x => by simp only [builderCountWith, Function.comp_apply]

private theorem logTwo_polyTime : ComputableInPolyTime Nat.log2 encUnary encUnary :=
  (unary_log_const 2).of_enc_eq fun _ => congrArg encUnary Nat.log2_eq_log_two

def builderSelectionWith (nuIn : ℕ → ℕ → ℕ) (x : EvalPlanInput) : ℕ :=
  2 * 201 * Nat.log2 (builderCountWith nuIn x)

abbrev builderSelection : EvalPlanInput → ℕ := builderSelectionWith (fun lam => (G.params lam).nuIn)

private theorem builderSelection_polyTime :
    ComputableInPolyTime builderSelection encBuildInput encUnary :=
  (unary_mul' (const (2 * 201)) (logTwo_polyTime.comp builderCount_polyTime)).of_enc_eq
    fun x => by simp only [builderSelectionWith, Function.comp_apply]

abbrev builderSlotWidthWith (b dict v : ℕ → ℕ) (nuIn : ℕ → ℕ → ℕ) :
    EvalPlanInput → ℕ :=
  evalSlotWidth ∘ fun x =>
    ((b ∘ Prod.fst) x, x.2.1.2.2.1,
      (dict ∘ Prod.fst) x, (v ∘ Prod.fst) x, builderSelectionWith nuIn x)

abbrev builderSlotWidth : EvalPlanInput → ℕ :=
  builderSlotWidthWith (fun lam => (G.params lam).b) (fun lam => (G.params lam).dictionaryList.length)
    (fun lam => (G.params lam).v) (fun lam => (G.params lam).nuIn)

private theorem builderSlotWidth_polyTime :
    ComputableInPolyTime builderSlotWidth encBuildInput encUnary :=
  evalSlotWidth_polyTime.comp ((params_b_unary.comp planLam_polyTime).prod
    (planPort_polyTime.snd'.snd'.fst'.prod ((evalDictionarySize_polyTime.comp planLam_polyTime).prod
      ((evalV_polyTime.comp planLam_polyTime).prod builderSelection_polyTime))))

def builderOutputIndex (x : EvalPlanInput) : ℕ :=
  rawNodeIndex (builderNodes x) x.2.1.2.2.2.1 (x.2.2.1.2.code.2.getD 0 0)

private theorem builderOutputIndex_polyTime :
    ComputableInPolyTime builderOutputIndex encBuildInput encUnary :=
  (rawNodeIndex_polyTime.comp (builderNodes_polyTime.prod
    (planPort_polyTime.snd'.snd'.snd'.fst'.prod
      (listGetDWithInput planCircuit_polyTime.snd'.snd' (const 0) 0)))).of_enc_eq
    fun _ => rfl

abbrev builderPlanInputWith (dict : ℕ → ℕ) (x : EvalPlanInput) : PlanNodeInput :=
  ((dict ∘ Prod.fst) x, x.2.1, (x.2.2.1.1, x.2.2.1.2.code), builderNodes x, x.2.2.2)

abbrev builderPlanInput : EvalPlanInput → PlanNodeInput :=
  builderPlanInputWith (fun lam => (G.params lam).dictionaryList.length)

private theorem builderPlanInput_polyTime :
    ComputableInPolyTime builderPlanInput encBuildInput encPlanNodeInput := by
  have hx : ComputableInPolyTime (fun x => x) encBuildInput encBuildInput := id'
  exact (evalDictionarySize_polyTime.comp planLam_polyTime).prod
    (planPort_polyTime.prod (planCircuit_polyTime.prod (builderNodes_polyTime.prod hx.snd'.snd'.snd')))

def builderPlanNodesWith (dict : ℕ → ℕ) (x : EvalPlanInput) : List LevelledControlNode :=
  (builderNodes x).map (rawPlanNode (builderPlanInputWith dict x))

abbrev builderPlanNodes : EvalPlanInput → List LevelledControlNode :=
  builderPlanNodesWith (fun lam => (G.params lam).dictionaryList.length)

private theorem builderPlanNodes_polyTime :
    ComputableInPolyTime builderPlanNodes encBuildInput (encList encLevelledControlNode) :=
  (mapWithInput (f := fun x node => rawPlanNode (builderPlanInput x) node) builderNodes_polyTime
    (rawPlanNode_polyTime.comp ((builderPlanInput_polyTime.comp (fst encBuildInput encNodeCoord)).prod
      (snd encBuildInput encNodeCoord)))).of_enc_eq fun _ => rfl

private theorem controlDataOfFields_polyTime :
    ComputableInPolyTime LevelledControlData.ofFields encLevelledControlFields encLevelledControlData :=
  .of_eq fun x => by
    rcases x with ⟨b, width, J, v, order, count, selection, slot, deliveries, output, nodes⟩
    rfl

abbrev fieldsWith (b J dict v nu : ℕ → ℕ) (nuIn : ℕ → ℕ → ℕ)
    (x : EvalPlanInput) : LevelledControlFields :=
  ((b ∘ Prod.fst) x, x.2.1.2.2.1, (J ∘ Prod.fst) x, (v ∘ Prod.fst) x, x.2.1.2.1,
    builderCountWith nuIn x, builderSelectionWith nuIn x, builderSlotWidthWith b dict v nuIn x,
    (nu ∘ Prod.fst) x, builderOutputIndex x, builderPlanNodesWith dict x)

abbrev builderFields (x : EvalPlanInput) : LevelledControlFields :=
  fieldsWith (fun lam => (G.params lam).b) (fun lam => (G.params lam).J)
    (fun lam => (G.params lam).dictionaryList.length) (fun lam => (G.params lam).v)
    (fun lam => (G.params lam).nu) (fun lam => (G.params lam).nuIn) x

private theorem fieldsWith_fixedLam (b J dict v nu : ℕ → ℕ) (nuIn : ℕ → ℕ → ℕ)
    (lam : ℕ) (port : EvalKeyPort) (C : BooleanCircuit) (inputs : List (List Bool)) :
    fieldsWith b J dict v nu nuIn (lam, port, C, inputs) =
      fieldsWith (fun _ => b lam) (fun _ => J lam) (fun _ => dict lam) (fun _ => v lam)
        (fun _ => nu lam) (fun _ => nuIn lam) (0, port, C, inputs) := rfl

private theorem builderFields_polyTime :
    ComputableInPolyTime builderFields encBuildInput encLevelledControlFields := by
  have hJ := evalParameterJ_polyTime.comp planLam_polyTime
  exact (params_b_unary.comp planLam_polyTime).prod (planPort_polyTime.snd'.snd'.fst'.prod
    (hJ.prod ((evalV_polyTime.comp planLam_polyTime).prod (planPort_polyTime.snd'.fst'.prod
      (builderCount_polyTime.prod (builderSelection_polyTime.prod (builderSlotWidth_polyTime.prod
        ((params_nu_unary.comp planLam_polyTime).prod (builderOutputIndex_polyTime.prod
          builderPlanNodes_polyTime)))))))))

def rawPlanData : EvalPlanInput → LevelledControlData :=
  LevelledControlData.ofFields ∘ builderFields

theorem rawPlanData_polyTime :
    ComputableInPolyTime rawPlanData encEvalPlanInput encLevelledControlData :=
  controlDataOfFields_polyTime.comp builderFields_polyTime

def planQubits (data : LevelledControlData) : ℕ :=
  data.nodes.length * data.count * data.slotWidth + data.deliveries * Nat.log2 data.count

theorem planQubits_polyTime : ComputableInPolyTime planQubits encLevelledControlData encUnary := by
  have h : ComputableInPolyTime LevelledControlData.fields encLevelledControlData encLevelledControlFields :=
    .of_eq fun _ => rfl
  have hcount := h.snd'.snd'.snd'.snd'.snd'.fst'
  have hslot := h.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hdeliveries := h.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hnodes := h.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  exact (unary_add' (unary_mul' (unary_mul' (length_list' hnodes) hcount) hslot)
    (unary_mul' hdeliveries ((unary_log_const 2).comp hcount))).of_enc_eq fun x => by
      simp only [planQubits, LevelledControlData.fields, Function.comp_apply, Nat.log2_eq_log_two]

def zeroEvalPlan (width : ℕ) : EvalPlanResult :=
  (0, .inl (List.replicate width false))

private theorem zeroEvalPlan_polyTime :
    ComputableInPolyTime zeroEvalPlan encUnary encEvalPlanResult :=
  (const (encOut := encUnary) 0).prod ((sumInl encBits encLevelledControlData).comp
    (bitsReplicate false))

private theorem zeroEvalPlan_eq (p : Params) :
    zeroEvalPlan (levelledOutputWidth p) = (0, .inl (levelledEvalFallback p)) := rfl

def fallbackPlan (lam : ℕ) : EvalPlanResult :=
  (0, .inl (levelledEvalFallback (G.params lam)))


private theorem fallbackPlan_polyTime :
    ComputableInPolyTime fallbackPlan encUnary encEvalPlanResult :=
  (zeroEvalPlan_polyTime.comp levelledOutputWidth_unary).of_enc_eq
    fun lam => congrArg encEvalPlanResult (zeroEvalPlan_eq (G.params lam)).symm

def planFromParsed (x : EvalPlanInput) : EvalPlanResult :=
  let C := x.2.2.1
  if C.depth ≤ x.2.1.2.2.2.1 ∧ C.1 = x.2.2.2.length then
    let data := rawPlanData x
    (planQubits data, .inr data)
  else fallbackPlan x.1

private theorem buildCircuitDepth_polyTime :
    ComputableInPolyTime BooleanCircuit.depth BooleanCircuit.enc encUnary := by
  have h := (Circuit.computableInPolyTime_rawDepthCode (σ := nandSignature) encNandOp).comp circuitRawNandCode_polyTime
  exact h.of_enc_eq fun C => congrArg encUnary (Circuit.rawDepthCode_code_eq_depth C.2).symm

private theorem planHasValidCircuit_polyTime :
    ComputableInPolyTime (fun x : EvalPlanInput =>
      decide (x.2.2.1.depth ≤ x.2.1.2.2.2.1 ∧ x.2.2.1.1 = x.2.2.2.length))
      encEvalPlanInput encBool := by
  have hx : ComputableInPolyTime (fun x => x) encEvalPlanInput encEvalPlanInput := id'
  have hdepth := buildCircuitDepth_polyTime.comp hx.snd'.snd'.fst'
  have hL := planPort_polyTime.snd'.snd'.snd'.fst'
  have hn := planCircuit_polyTime.fst'
  have hwords := length_list' hx.snd'.snd'.snd'
  exact decide_and (unary_le' hdepth hL) (decide_eq' hn hwords)

private theorem planResultOfData_polyTime :
    ComputableInPolyTime (fun x : LevelledControlData => (planQubits x, .inr x))
      encLevelledControlData encEvalPlanResult :=
  planQubits_polyTime.prod (sumInr encBits encLevelledControlData)

private theorem planFromParsed_polyTime :
    ComputableInPolyTime planFromParsed encEvalPlanInput encEvalPlanResult := by
  have hsuccess := planResultOfData_polyTime.comp rawPlanData_polyTime
  refine (ite_decide planHasValidCircuit_polyTime hsuccess
    (fallbackPlan_polyTime.comp planLam_polyTime)).of_enc_eq ?_
  intro x
  rfl

def buildFromPort (x : QuantumEvalInput × EvalKeyPort) : EvalPlanResult :=
  (BooleanCircuit.decode x.1.circuit).elim (fallbackPlan x.1.lam)
    (fun C => planFromParsed (x.1.lam, x.2, C, x.1.ciphertexts))

abbrev encEvalInputFields : (ℕ × List Bool × List Bool × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encList encBits)))

private theorem evalInputFields_polyTime :
    ComputableInPolyTime (fun x : QuantumEvalInput => (x.lam, x.evalKey, x.circuit, x.ciphertexts))
      encQuantumEvalInput encEvalInputFields := .of_eq fun _ => rfl

private theorem buildFromPort_polyTime :
    ComputableInPolyTime buildFromPort (encProd encQuantumEvalInput encEvalKeyPort) encEvalPlanResult := by
  let e := encProd encQuantumEvalInput encEvalKeyPort
  have hx := evalInputFields_polyTime.comp (fst encQuantumEvalInput encEvalKeyPort)
  have hc := decodeNandCircuit_polyTime.comp hx.snd'.snd'.fst'
  have houter := fst e BooleanCircuit.enc
  have hinput := hx.comp houter
  have hstep := planFromParsed_polyTime.comp (hinput.fst'.prod (houter.snd'.prod
    ((snd e BooleanCircuit.enc).prod hinput.snd'.snd'.snd')))
  refine (optionElimWithInput (body := fun (x : QuantumEvalInput × EvalKeyPort) C =>
    planFromParsed (x.1.lam, x.2, C, x.1.ciphertexts)) hc
    (fallbackPlan_polyTime.comp hx.fst') hstep).of_enc_eq ?_
  intro x
  rfl

abbrev evalInputFields (x : QuantumEvalInput) : ℕ × List Bool × List Bool × List (List Bool) :=
  (x.lam, x.evalKey, x.circuit, x.ciphertexts)

abbrev evalInputKeyParams (x : QuantumEvalInput) : ℕ × ℕ × List Bool :=
  (((fun lam => (G.params lam).b) ∘ (fun x => (evalInputFields x).1)) x,
    ((fun lam => (G.params lam).dictionaryList.length) ∘ (fun x => (evalInputFields x).1)) x,
    (evalInputFields x).2.1)

abbrev buildEvalPort : QuantumEvalInput → Option EvalKeyPort :=
  (fun x : ℕ × ℕ × List Bool => readEvalKeyPort x.1 x.2.1 x.2.2) ∘ evalInputKeyParams

private theorem buildEvalPort_polyTime :
    ComputableInPolyTime buildEvalPort encQuantumEvalInput (encSilentOption encEvalKeyPort) := by
  have hx := evalInputFields_polyTime
  exact readEvalKeyPort_polyTime.comp ((params_b_unary.comp hx.fst').prod
    ((evalDictionarySize_polyTime.comp hx.fst').prod hx.snd'.fst'))

/-- One deterministic input builder for both supported evaluation-key domains. -/
def buildLevelledEvalPlan (x : QuantumEvalInput) : EvalPlanResult :=
  (readEvalKeyPort (G.params x.lam).b (G.params x.lam).dictionaryList.length x.evalKey).elim
    (fallbackPlan x.lam) (fun port => buildFromPort (x, port))


private theorem evalInputProjected (x : QuantumEvalInput) (f g : ℕ → ℕ) :
    ((f ∘ fun x => (evalInputFields x).1) x,
      (g ∘ fun x => (evalInputFields x).1) x, (evalInputFields x).2.1) =
      (f x.lam, g x.lam, x.evalKey) := rfl

private theorem evalInputKeyParams_eq (x : QuantumEvalInput) :
    evalInputKeyParams x = ((G.params x.lam).b, (G.params x.lam).dictionaryList.length, x.evalKey) :=
  evalInputProjected x (fun lam => (G.params lam).b) (fun lam => (G.params lam).dictionaryList.length)

private theorem buildEvalPort_eq (x : QuantumEvalInput) :
    buildEvalPort x = readEvalKeyPort (G.params x.lam).b (G.params x.lam).dictionaryList.length x.evalKey :=
  congrArg (fun t : ℕ × ℕ × List Bool => readEvalKeyPort t.1 t.2.1 t.2.2)
    (evalInputKeyParams_eq x)

theorem buildLevelledEvalPlan_polyTime :
    ComputableInPolyTime buildLevelledEvalPlan encQuantumEvalInput encEvalPlanResult := by
  have h := optionElimWithInput (body := fun x port => buildFromPort (x, port))
    buildEvalPort_polyTime (fallbackPlan_polyTime.comp evalInputFields_polyTime.fst') buildFromPort_polyTime
  exact h.of_enc_eq fun x =>
    congrArg (fun o : Option EvalKeyPort =>
      encEvalPlanResult (o.elim (fallbackPlan x.lam) (fun port => buildFromPort (x, port))))
      (buildEvalPort_eq x).symm

private def rawPlanDataFor (p : Params) (port : EvalKeyPort) (C : BooleanCircuit)
    (inputs : List (List Bool)) : LevelledControlData :=
  LevelledControlData.ofFields (fieldsWith (fun _ => p.b) (fun _ => p.J)
    (fun _ => p.dictionaryList.length) (fun _ => p.v) (fun _ => p.nu) (fun _ => p.nuIn)
    (0, port, C, inputs))

private def nativeFieldsCore (b J dict v nu : ℕ) (nuIn : ℕ → ℕ)
    (port : EvalKeyPort) (C : BooleanCircuit) (inputs : List (List Bool)) : LevelledControlFields :=
  let code := (C.1, C.2.code)
  let L := port.2.2.2.1
  let width := port.2.2.1
  let nodes := rawLevelledNodes L code
  let count := nuIn nodes.length
  let selection := 2 * 201 * Nat.log2 count
  let slotWidth := evalSlotWidth (b, width, dict, v, selection)
  let output := rawNodeIndex nodes L (code.2.2.getD 0 0)
  let plan := nodes.map (rawPlanNode (dict, port, code, nodes, inputs))
  (b, width, J, v, port.2.1, count, selection, slotWidth, nu, output, plan)

private def nativeFieldsFor (p : Params) (port : EvalKeyPort) (C : BooleanCircuit)
    (inputs : List (List Bool)) : LevelledControlFields :=
  nativeFieldsCore p.b p.J p.dictionaryList.length p.v p.nu p.nuIn port C inputs

private def nativeRawPlanDataFor (p : Params) (port : EvalKeyPort) (C : BooleanCircuit)
    (inputs : List (List Bool)) : LevelledControlData :=
  LevelledControlData.ofFields (nativeFieldsFor p port C inputs)

private theorem nativeRawPlanDataFor_eq (p : Params) (port : EvalKeyPort) (C : BooleanCircuit)
    (inputs : List (List Bool)) (hJ : p.dictionaryList.length = p.J) :
    nativeRawPlanDataFor p port C inputs = levelledPlanData p C port.2.1
      (port.toRaw p.dictionaryList.length).data inputs := by
  let L := port.2.2.2.1
  unfold nativeRawPlanDataFor nativeFieldsFor nativeFieldsCore LevelledControlData.ofFields levelledPlanData
  simp only [EvalKeyPort.toRaw, evalSlotWidth, evalLaneQubits, phaseLaneQubits]
  change (⟨p.b, port.2.2.1, p.J, p.v, port.2.1, _, _, _, p.nu, _, _⟩ : LevelledControlData) =
    ⟨p.b, port.2.2.1, p.J, p.v, port.2.1, _, _, _, p.nu, _, _⟩
  rw [rawNandCode_output C, levelledOutputIndex, P2.levelledOutput]
  have hi := rawNodeIndex_eq C (G.levelledNodes C L) (L, outWire C.2)
  have hn := rawLevelledNodes_eq C L
  rw [hn, List.length_map]
  rw [hi]
  have hslot := congrArg (fun J => phaseQubits p.b port.2.2.1 J p.v
    (max 1 p.dictionaryList.length)) hJ
  rw [hslot]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro node _
  simpa only [Function.comp_apply, EvalKeyPort.toRaw, L, rawLevelledNodes_eq C port.2.2.2.1] using
    rawPlanNode_eq p C port inputs node

private theorem sharedFields_eq_core (b J dict v nu : ℕ) (nuIn : ℕ → ℕ) (port : EvalKeyPort)
    (C : BooleanCircuit) (inputs : List (List Bool)) :
    fieldsWith (fun _ => b) (fun _ => J) (fun _ => dict)
      (fun _ => v) (fun _ => nu) (fun _ => nuIn) (0, port, C, inputs) =
      nativeFieldsCore b J dict v nu nuIn port C inputs := rfl

private theorem sharedFields_eq_nativeFields (p : Params) (port : EvalKeyPort)
    (C : BooleanCircuit) (inputs : List (List Bool)) :
    fieldsWith (fun _ => p.b) (fun _ => p.J) (fun _ => p.dictionaryList.length)
      (fun _ => p.v) (fun _ => p.nu) (fun _ => p.nuIn) (0, port, C, inputs) =
      nativeFieldsFor p port C inputs :=
  sharedFields_eq_core p.b p.J p.dictionaryList.length p.v p.nu p.nuIn port C inputs

private theorem rawPlanDataFor_eq (p : Params) (port : EvalKeyPort) (C : BooleanCircuit)
    (inputs : List (List Bool)) (hJ : p.dictionaryList.length = p.J) :
    rawPlanDataFor p port C inputs = levelledPlanData p C port.2.1
      (port.toRaw p.dictionaryList.length).data inputs :=
  (congrArg LevelledControlData.ofFields (sharedFields_eq_nativeFields p port C inputs)).trans
    (nativeRawPlanDataFor_eq p port C inputs hJ)

private theorem rawPlanData_unfold (lam : ℕ) (port : EvalKeyPort) (C : BooleanCircuit)
    (inputs : List (List Bool)) :
    rawPlanData (lam, port, C, inputs) = rawPlanDataFor (G.params lam) port C inputs :=
  congrArg LevelledControlData.ofFields
    (fieldsWith_fixedLam (fun k => (G.params k).b) (fun k => (G.params k).J)
      (fun k => (G.params k).dictionaryList.length) (fun k => (G.params k).v)
      (fun k => (G.params k).nu) (fun k => (G.params k).nuIn) lam port C inputs)

theorem rawPlanData_eq (x : EvalPlanInput) :
    rawPlanData x = levelledPlanData (G.params x.1) x.2.2.1 x.2.1.2.1
      (x.2.1.toRaw (G.params x.1).dictionaryList.length).data x.2.2.2 := by
  obtain ⟨lam, port, C, inputs⟩ := x
  exact (rawPlanData_unfold lam port C inputs).trans
    (rawPlanDataFor_eq (G.params lam) port C inputs (LevelledHE.lem_g_params.1 lam).2.2.2.2)

theorem planQubits_eq (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (P2.QWord width)) (inputs : List (List Bool)) :
    planQubits (levelledPlanData p C order key inputs) = (levelledEvaluation p C order key inputs).qubits := by
  simp only [planQubits, levelledPlanData, levelledEvaluation, List.length_map]

/-- The native plan specified by the same tests as the public evaluator. -/
def typedLevelledPlan (F : ActionFamily) (x : QuantumEvalInput) : LevelledControlPlan :=
  let p := G.params x.lam
  match readLevelledEvalKey p.b p.dictionaryList.length x.evalKey, BooleanCircuit.decode x.circuit with
  | some key, some C =>
    if key.pp.length = F.descriptionBits p.b ∧ key.description.pointBits = F.pointBits p.b ∧
        C.depth ≤ key.depth ∧ C.1 = x.ciphertexts.length then
      .inr (levelledPlanData p C key.description.order key.data x.ciphertexts)
    else .inl (levelledEvalFallback p)
  | _, _ => .inl (levelledEvalFallback p)

private theorem supportedEvalKey_fields (F : ActionFamily) (x : QuantumEvalInput) (L : ℕ)
    (hs : (levelledScheme F).SupportedKey x.lam L P2.QuantumKeys.evalKey x.evalKey)
    {key : RawLevelledKey (G.params x.lam).dictionaryList.length}
    (hk : readLevelledEvalKey (G.params x.lam).b (G.params x.lam).dictionaryList.length x.evalKey =
      some key) :
    key.pp.length = F.descriptionBits (G.params x.lam).b ∧
      key.description.pointBits = F.pointBits (G.params x.lam).b := by
  let p := G.params x.lam
  obtain ⟨keys, hkeys, hw⟩ := hs
  rcases GLevelled.levelledKeyLaw_cases F p L keys hkeys with hfail | ⟨D, data, secret, hD, hl, hp, hsuccess⟩
  · rw [hfail] at hw
    rw [← hw] at hk
    simp [levelledFailureKeys, readLevelledEvalKey, P2.readFrame] at hk
  · rw [hsuccess] at hw
    rw [← hw] at hk
    change readLevelledEvalKey p.b p.dictionaryList.length (levelledEvalKeyWord D.pp id data) = some key at hk
    rw [readLevelledEvalKey_of_lengths D id data hl hp] at hk
    obtain rfl := Option.some.inj hk
    exact ⟨F.descriptionWidth _ _ ((F.descriptionSupport _ _).mpr ⟨D, hD⟩),
      F.pointWidth _ _ _ hD⟩

/-- The builder returns the exact register count and the native plan at supported keys. -/
theorem buildLevelledEvalPlan_agreement (F : ActionFamily) (x : QuantumEvalInput) (L : ℕ)
    (hs : (levelledScheme F).SupportedKey x.lam L P2.QuantumKeys.evalKey x.evalKey) :
    buildLevelledEvalPlan x =
      (((levelledScheme F).evaluateOn x).procedure.qubits, typedLevelledPlan F x) := by
  let p := G.params x.lam
  have hr := readEvalKeyPort_agreement p.b p.dictionaryList.length x.evalKey
  unfold buildLevelledEvalPlan typedLevelledPlan
  change _ = ((levelledEval F p x.evalKey (BooleanCircuit.decode x.circuit) x.ciphertexts).procedure.qubits, _)
  unfold levelledEval
  dsimp only [p] at hr ⊢
  cases hport : readEvalKeyPort (G.params x.lam).b (G.params x.lam).dictionaryList.length x.evalKey with
  | none =>
    rw [hport] at hr
    simp only [Option.map_none] at hr
    rw [← hr]
    rfl
  | some port =>
    rw [hport] at hr
    have hk : readLevelledEvalKey p.b p.dictionaryList.length x.evalKey =
        some (port.toRaw p.dictionaryList.length) := hr.symm
    obtain ⟨hb, hw⟩ := supportedEvalKey_fields F x L hs hk
    dsimp only [p] at hk
    rw [hk]
    simp only [Option.elim_some, buildFromPort]
    cases hc : BooleanCircuit.decode x.circuit with
    | none => rfl
    | some C =>
      change port.1.length = F.descriptionBits (G.params x.lam).b at hb
      change port.2.2.1 = F.pointBits (G.params x.lam).b at hw
      have he :
          (port.toRaw (G.params x.lam).dictionaryList.length).pp.length = F.descriptionBits (G.params x.lam).b ∧
            (port.toRaw (G.params x.lam).dictionaryList.length).description.pointBits = F.pointBits (G.params x.lam).b ∧
            C.depth ≤ (port.toRaw (G.params x.lam).dictionaryList.length).depth ∧ C.1 = x.ciphertexts.length ↔
            C.depth ≤ port.2.2.2.1 ∧ C.1 = x.ciphertexts.length := by
        simp only [EvalKeyPort.toRaw, hb, hw, true_and]
      change planFromParsed (x.lam, port, C, x.ciphertexts) = _
      unfold planFromParsed
      dsimp only
      by_cases h : C.depth ≤ port.2.2.2.1 ∧ C.1 = x.ciphertexts.length
      · erw [ite_eq_left h, ite_eq_left (he.mpr h), ite_eq_left (he.mpr h)]
        exact (congrArg (fun data : LevelledControlData => (planQubits data, Sum.inr data))
          (rawPlanData_eq (x.lam, port, C, x.ciphertexts))).trans
            (congrArg (fun n => (n, Sum.inr (levelledPlanData (G.params x.lam) C port.2.1
              (port.toRaw (G.params x.lam).dictionaryList.length).data x.ciphertexts)))
              (planQubits_eq (G.params x.lam) C port.2.1
                (port.toRaw (G.params x.lam).dictionaryList.length).data x.ciphertexts))
      · erw [ite_eq_right h, ite_eq_right (mt he.mp h), ite_eq_right (mt he.mp h)]
        rfl

end LevelledHE.Lib.GInfraAlt
end
