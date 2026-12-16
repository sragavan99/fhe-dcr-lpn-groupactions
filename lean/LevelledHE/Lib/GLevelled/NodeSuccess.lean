module

public import LevelledHE.Lib.GLevelled.NodeLaw
public import LevelledHE.Proofs.cl_g_tagged
public import LevelledHE.Lib.GClosed.Lanes
public import LevelledHE.Lib.GClosed.Keys
public import CslibFrontier.Probability.PMF.Pointwise

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open P2 (BooleanCircuit)
open Lib.GClosed
open scoped NNReal ENNReal

variable {p : Params} {C : BooleanCircuit} {L : ℕ} {D : GroupAction p.b}

theorem correctLane_tag_iff (s : LevelledLaneSetting p L C D) {layer : ℕ}
    (hLayer : layer < L + 1) (lane : Lane p.grid) (bit : Bool) :
    s.correctLane (.inr (layer, lane)) bit ↔ lane.read (s.key.secrets ⟨layer, hLayer⟩).val = bit := by
  change (∃ h : layer < L + 1, lane.read (s.key.secrets ⟨layer, h⟩).val = bit) ↔ _
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hLayer, h⟩⟩

private theorem stage_tagged_bundle (past : List (LevelledStage p.grid)) {current : LevelledStage p.grid}
    {suffix : List (LevelledStage p.grid)} {v : Fin (levelledNodes C L).length}
    (hv : v.val < past.length) (hwidth : (past[v.val]'hv).lanes.length = p.nuIn (levelledNodes C L).length) :
    LevelledLaneSetting.gateBundle
      (LevelledLaneSetting.taggedTrace p C L D.pointBits (past ++ current :: suffix)) v =
      (past[v.val]'hv).lanes.map (fun lane => .inr (((levelledNodes C L).get v).1, lane)) := by
  unfold LevelledLaneSetting.gateBundle LevelledLaneSetting.taggedTrace
  simp only [List.getElem?_append_left hv, List.getElem?_eq_getElem hv, Option.getD_some]
  let stage := past[v.val]'hv
  change (List.ofFn fun i : Fin (p.nuIn (levelledNodes C L).length) =>
    Sum.inr (((levelledNodes C L).get v).1, stage.lanes[i.val]?.getD (zeroLane p.grid))) = _
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, ← hwidth]
  · intro i hi hr
    have hil : i < stage.lanes.length := by simpa only [List.length_map] using hr
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hil, Option.getD_some]
    rfl

private theorem priorBundle_good (s : LevelledLaneSetting p L C D)
    (past : List (LevelledStage p.grid)) (current : LevelledStage p.grid)
    (suffix : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length)
    (hpast : past.length = u.val)
    (hwidth : ∀ a ∈ past, a.lanes.length = p.nuIn (levelledNodes C L).length)
    (hpos : 0 < ((levelledNodes C L).get u).1) (hprev : ((levelledNodes C L).get u).1 - 1 < L)
    (hgood : s.goodOperands u (LevelledLaneSetting.taggedTrace p C L D.pointBits
      (past ++ current :: suffix)))
    (operand : LevelledNode C) (ho : operand ∈ P2.levelledOperandNodes C ((levelledNodes C L).get u)) :
    let lanes := (past[P2.levelledNodeIndex C (levelledNodes C L) operand]?.getD default).lanes
    lanes.length = p.nuIn (levelledNodes C L).length ∧
      closedGoodBundle (s.key.secrets (⟨_, hprev⟩ : Fin L).castSucc).val (s.nodeValue operand) lanes := by
  let nodes := levelledNodes C L
  let v := P2.levelledNodeIndex C nodes operand
  have hv : v < past.length := hpast.symm ▸ levelledOperand_index_lt u hpos ho
  have hlen := hwidth past[v] (List.getElem_mem hv)
  unfold LevelledLaneSetting.goodOperands at hgood
  dsimp only at hgood
  rw [ite_eq_right (Nat.ne_of_gt hpos)] at hgood
  obtain ⟨hLT, hg⟩ := hgood operand ho
  have hNode : nodes.get ⟨v, hLT⟩ = operand :=
    get_levelledNodeIndex (levelledOperand_mem (List.get_mem nodes u) hpos ho)
  have hLayer : operand.1 = (nodes.get u).1 - 1 := by
    obtain ⟨wire, _, rfl⟩ := List.mem_map.mp ho
    rfl
  have hLayerLt : operand.1 < L + 1 := hLayer ▸ Nat.lt_succ_of_lt hprev
  rw [stage_tagged_bundle (D := D) past hv hlen, hNode] at hg
  have hg' := (tagged_bundle_good_iff s operand hLayerLt _).mpr hg
  obtain ⟨_, hUntagged⟩ := hg'
  dsimp only
  rw [List.getElem?_eq_getElem hv, Option.getD_some]
  refine ⟨hlen, (closedGoodBundle_iff _ _ _ _).mpr ?_⟩
  have hActors : (⟨operand.1, hLayerLt⟩ : Fin (L + 1)) = (⟨_, hprev⟩ : Fin L).castSucc :=
    Fin.ext hLayer
  rw [← hActors]
  exact hUntagged

private theorem lane_success_event (D : GroupAction p.b) (proc : P2.Procedure p.b D.pointBits (Lane p.grid))
    (schedule : EvalSchedule) (actor : ℕ) (bit : Bool) (threshold : ℝ≥0)
    (hs : LaneSucceeds D proc actor bit threshold)
    (hSched : FixedSchedule.HasError (D := D) (schedule p.b D.pointBits D.pp) (actionError p.b)) :
    (threshold : ℝ) < Pr[freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
      proc.program, {lane | lane.read actor = bit}] := by
  have h := NNReal.coe_lt_coe.mpr (hs.2.2 _ hSched)
  rw [coe_laneSuccess, laneReadProbability_eq_Pr] at h
  simpa only [Procedure.runWithSchedule, Program.runJoint, P2.Procedure.initialState, PMF.map_comp,
    Function.comp_def, freshProgramOutputs] using h

private def levelledInitialProcedure (s : LevelledLaneSetting p L C D) (index : Fin C.1) :
    P2.Procedure p.b D.pointBits (Lane p.grid) :=
  ⟨_, evalInitialLaneProgramIn p.grid D.order D.pointBits p.J p.v
    (levelledSelectionBits p (levelledNodes C L).length) (encodePointPair D (s.ciphertexts index))⟩

private theorem levelledSingleLaneLaw_initial (s : LevelledLaneSetting p L C D)
    (schedule : EvalSchedule) (past : List (LevelledStage p.grid))
    (u : Fin (levelledNodes C L).length) (index : Fin C.1)
    (hz : ((levelledNodes C L).get u).1 = 0)
    (hw : ((levelledNodes C L).get u).2 = .input index) :
    levelledSingleLaneLaw s schedule past u =
      freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
        (levelledInitialProcedure s index).program := by
  have hwords : s.inputWords[((levelledNodes C L).get u).2.toNat]?.getD [] =
      pointPairWord D (s.ciphertexts index) := by
    rw [hw]
    simp only [LevelledLaneSetting.inputWords, Wire.toNat_input, List.getElem?_ofFn, index.isLt,
      dite_true, Option.getD_some]
  unfold levelledSingleLaneLaw
  apply congrArg (freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp))
  unfold levelledNodeLane
  erw [ite_eq_left hz, hwords, P2.readLevelledInput, decode_pointPairWord]
  rfl

private theorem levelledSingleLaneLaw_gate (s : LevelledLaneSetting p L C D)
    (schedule : EvalSchedule) (past : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length)
    (hn : ((levelledNodes C L).get u).1 ≠ 0) (hi : ((levelledNodes C L).get u).1 - 1 < L) :
    let nodes := levelledNodes C L
    let node := nodes.get u
    let bundle := fun operand => (past[P2.levelledNodeIndex C nodes operand]?.getD default).lanes
    let input := match P2.levelledOperandNodes C node with
      | [left, right] => EvalLaneInput.nand (bundle left) (bundle right)
      | _ => EvalLaneInput.identity (bundle (node.1 - 1, node.2))
    levelledSingleLaneLaw s schedule past u =
      freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
        (evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v (levelledSelectionBits p nodes.length)
          (fun j => encodePointPair D (s.key.data.pairs ⟨node.1 - 1, hi⟩ j)) input) := by
  unfold levelledSingleLaneLaw
  dsimp only
  apply congrArg (freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp))
  unfold levelledNodeLane
  erw [ite_eq_right hn, dite_eq_left hi]
  rfl

private theorem node_gate_lane_succeeds (F : ActionFamily) (hP : EvalParametersReady p)
    (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D) (s : LevelledLaneSetting p L C D)
    (node : LevelledNode C) (i : Fin L) (count : ℕ) (hPow : ∃ k : ℕ, count = 2 ^ k)
    (bundle : LevelledNode C → List (Lane p.grid))
    (hBundle : ∀ operand ∈ P2.levelledOperandNodes C node, (bundle operand).length = count ∧
      closedGoodBundle (s.key.secrets i.castSucc).val (s.nodeValue operand) (bundle operand)) :
    let input := match P2.levelledOperandNodes C node with
      | [left, right] => EvalLaneInput.nand (bundle left) (bundle right)
      | _ => EvalLaneInput.identity (bundle (node.1 - 1, node.2))
    LaneSucceeds D ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v
      (2 * p.c * Nat.log2 count) (fun j => encodePointPair D (s.key.data.pairs i j)) input⟩
      (s.key.secrets i.succ).val (s.nodeValue node) (73 / 100) := by
  let capacity := 2 * p.c * Nat.log2 count
  let input := match P2.levelledOperandNodes C node with
    | [left, right] => EvalLaneInput.nand (bundle left) (bundle right)
    | _ => EvalLaneInput.identity (bundle (node.1 - 1, node.2))
  change LaneSucceeds D ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v
      capacity (fun j => encodePointPair D (s.key.data.pairs i j)) input⟩ _ _ _
  have ident (h : P2.levelledOperandNodes C node = [(node.1 - 1, node.2)]) :
      LaneSucceeds D ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
        (fun j => encodePointPair D (s.key.data.pairs i j)) input⟩
        (s.key.secrets i.succ).val (s.nodeValue node) (73 / 100) := by
    let prior := (node.1 - 1, node.2)
    obtain ⟨hlen, hgood⟩ := hBundle prior (by rw [h]; exact List.mem_singleton_self _)
    have hfit : (EvalLaneInput.identity (bundle prior)).selectionBits ≤ capacity := by
      change p.c * Nat.log2 (bundle prior).length ≤ 2 * p.c * Nat.log2 count
      rw [hlen, two_mul, Nat.add_mul]
      exact Nat.le_add_right _ _
    have hInput : input = EvalLaneInput.identity (bundle prior) := by simp only [input, h, prior]
    rw [hInput]
    exact identityLane_correct F p D hP hF hD _ _ _ (s.key.pairShifts i)
      (bundle prior) (s.nodeValue prior) capacity (hlen.symm ▸ hPow) hgood hfit
  cases hw : node.2 with
  | input index =>
    apply ident
    simp only [P2.levelledOperandNodes, hw, operandWires, List.map_cons, List.map_nil]
  | gate index =>
    by_cases hAt : layerOf C.2 (.gate index) = node.1
    · let left := (node.1 - 1, (C.2.program.lines index).wires 0)
      let right := (node.1 - 1, (C.2.program.lines index).wires 1)
      have h : P2.levelledOperandNodes C node = [left, right] := by
        simp only [P2.levelledOperandNodes, hw, operandWires, hAt, ite_true, List.map_cons,
          List.map_nil, left, right]
      obtain ⟨hlen, hgl⟩ := hBundle left (h.symm ▸ List.mem_cons_self ..)
      obtain ⟨hrlen, hgr⟩ := hBundle right (h.symm ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))
      have hfit : (EvalLaneInput.nand (bundle left) (bundle right)).selectionBits ≤ capacity := by
        change p.c * Nat.log2 (bundle left).length + p.c * Nat.log2 (bundle right).length ≤
          2 * p.c * Nat.log2 count
        rw [hlen, hrlen, two_mul, Nat.add_mul]
      have hInput : input = EvalLaneInput.nand (bundle left) (bundle right) := by
        simp only [input, h]
      have hValue : s.nodeValue node = !(s.nodeValue left && s.nodeValue right) := by
        simp only [LevelledLaneSetting.nodeValue, hw, Lib.Lanes.wireValue_gate, left, right]
      rw [hInput, hValue]
      exact nandLane_correct F p D hP hF hD _ _ _ (s.key.pairShifts i)
        (bundle left) (bundle right) (s.nodeValue left) (s.nodeValue right) capacity
        (hlen.symm ▸ hPow) (hrlen.symm ▸ hPow) hgl hgr hfit
    · apply ident
      simp only [P2.levelledOperandNodes, hw, operandWires, hAt, ite_false, List.map_cons, List.map_nil]

set_option maxHeartbeats 350000 in
theorem levelledSingleLane_success (F : ActionFamily) (hP : EvalParametersReady p)
    (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D)
    (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (hSched : FixedSchedule.HasError (D := D) (schedule p.b D.pointBits D.pp) (actionError p.b))
    (u : Fin (levelledNodes C L).length)
    (past : List (LevelledStage p.grid)) (current : LevelledStage p.grid)
    (suffix : List (LevelledStage p.grid)) (hpast : past.length = u.val)
    (hwidth : ∀ a ∈ past, a.lanes.length = p.nuIn (levelledNodes C L).length)
    (hgood : ((levelledNodes C L).get u).1 = 0 ∨ s.goodOperands u
      (LevelledLaneSetting.taggedTrace p C L D.pointBits (past ++ current :: suffix))) :
    let node := (levelledNodes C L).get u
    let hLayer := Nat.lt_succ_of_le (levelledNodes_layer_le (List.get_mem _ u))
    (if node.1 = 0 then (74 : ℝ) / 100 else 73 / 100) <
      Pr[levelledSingleLaneLaw s schedule past u,
        {lane | lane.read (s.key.secrets ⟨node.1, hLayer⟩).val = s.nodeValue node}] := by
  let nodes := levelledNodes C L
  let node := nodes.get u
  let count := p.nuIn nodes.length
  have hm : node ∈ nodes := List.get_mem _ u
  have hl := levelledNodes_layer_le hm
  have hLayer := Nat.lt_succ_of_le hl
  dsimp only
  by_cases hz : node.1 = 0
  · obtain ⟨i, hi⟩ := levelledNodes_input hm hz
    have hActor : (⟨node.1, hLayer⟩ : Fin (L + 1)) = 0 := Fin.ext hz
    have hValue : s.nodeValue node = s.bits i := by
      simp only [LevelledLaneSetting.nodeValue, hi, Lib.Lanes.wireValue_input]
    have hs : LaneSucceeds D (levelledInitialProcedure s i) (s.key.secrets 0).val (s.bits i)
        (74 / 100) := initialLane_correct F p D hP hF hD (s.key.secrets 0) (s.bits i)
          (s.ciphertexts i) (levelledSelectionBits p nodes.length) (s.ciphertextShifts i)
    have hPr := lane_success_event D (levelledInitialProcedure s i) schedule
      (s.key.secrets 0).val (s.bits i) (74 / 100) hs hSched
    change (if node.1 = 0 then (74 : ℝ) / 100 else 73 / 100) <
      Pr[levelledSingleLaneLaw s schedule past u,
        {lane | lane.read (s.key.secrets ⟨node.1, hLayer⟩).val = s.nodeValue node}]
    rw [ite_eq_left hz, hActor, hValue]
    rw [levelledSingleLaneLaw_initial s schedule past u i hz hi]
    refine lt_of_le_of_lt ?_ hPr
    norm_num
  · have hp : 0 < node.1 := Nat.pos_of_ne_zero hz
    have hprev : node.1 - 1 < L := by omega
    let i : Fin L := ⟨node.1 - 1, hprev⟩
    have hActor : (⟨node.1, hLayer⟩ : Fin (L + 1)) = i.succ := by
      apply Fin.ext
      change node.1 = node.1 - 1 + 1
      omega
    let bundle (operand : LevelledNode C) :=
      (past[P2.levelledNodeIndex C nodes operand]?.getD default).lanes
    have hBundle (operand : LevelledNode C) (ho : operand ∈ P2.levelledOperandNodes C node) :
        (bundle operand).length = count ∧
          closedGoodBundle (s.key.secrets i.castSucc).val (s.nodeValue operand) (bundle operand) :=
      priorBundle_good s past current suffix u hpast hwidth hp hprev (hgood.resolve_left hz) operand ho
    have hPow : ∃ k : ℕ, count = 2 ^ k := ⟨_, rfl⟩
    have hsuccess := node_gate_lane_succeeds F hP hF hD s node i count hPow bundle hBundle
    have hPr := lane_success_event D _ schedule _ _ _ hsuccess hSched
    change (if node.1 = 0 then (74 : ℝ) / 100 else 73 / 100) <
      Pr[levelledSingleLaneLaw s schedule past u,
        {lane | lane.read (s.key.secrets ⟨node.1, hLayer⟩).val = s.nodeValue node}]
    rw [ite_eq_right hz, hActor]
    rw [levelledSingleLaneLaw_gate s schedule past u hz hprev]
    refine lt_of_le_of_lt ?_ hPr
    norm_num

end LevelledHE.Lib.GLevelled
end
