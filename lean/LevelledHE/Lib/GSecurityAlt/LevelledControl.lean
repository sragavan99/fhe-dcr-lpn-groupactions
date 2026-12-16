module

public import LevelledHE.Lib.GSecurityAlt.LevelledControlPlan
public import LevelledHE.Lib.GSecurityAlt.ControlTrace
public import LevelledHE.Lib.GReadAlt.CoinTrace
import LevelledHE.Lib.GLevelled.WordLength

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open G
open P2 (BooleanCircuit QWord fairWord blockWires)
open Lib.GSetupAlt
open Lib.GReadAlt (fairNatTrace branch_fairNat)

set_option maxRecDepth 3000

/-- The lane input after resolving the node's references to completed bundles. -/
abbrev LevelledLaneRequest :=
  List Bool ⊕ (List (List Bool) × (List (List Bool) ⊕ (List (List Bool) × List (List Bool))))

abbrev LaneRenderer := LevelledControlData → ℕ → LevelledLaneRequest → CommandTrace (List Bool)

abbrev CompletedBundleWords := List (List (List Bool))

/-- Bound a prior operand by the size of one bundle in the plan. The actual stage outputs
already satisfy these length bounds. -/
def controlBundle (cfg : LevelledControlData) (prior : CompletedBundleWords) (i : ℕ) :
    List (List Bool) :=
  ((prior.getD i []).take cfg.count).map (List.take (laneWidth ⟨cfg.b⟩))

/-- Render a single plan node after its wire base has been computed. -/
def controlNodeTrace (render : LaneRenderer) (cfg : LevelledControlData)
    (prior : CompletedBundleWords) (base : ℕ) : LevelledControlNode → CommandTrace (List Bool)
  | none => pure (List.replicate (laneWidth ⟨cfg.b⟩) false)
  | some (.inl pair) => render cfg base (.inl pair)
  | some (.inr (row, .inl i)) => render cfg base (.inr (row, .inl (controlBundle cfg prior i)))
  | some (.inr (row, .inr (i, j))) =>
    render cfg base (.inr (row, .inr (controlBundle cfg prior i, controlBundle cfg prior j)))

def controlLane (render : LaneRenderer) (cfg : LevelledControlData)
    (prior : CompletedBundleWords) (node lane : ℕ) : CommandTrace (List Bool) :=
  controlNodeTrace render cfg prior ((node * cfg.count + lane) * cfg.slotWidth) (cfg.nodes.getD node none)

def controlStage (render : LaneRenderer) (cfg : LevelledControlData)
    (prior : CompletedBundleWords) (node : ℕ) : CommandTrace CompletedBundleWords := do
  let lanes ← (List.range cfg.count).mapM (controlLane render cfg prior node)
  pure (prior ++ [lanes])

def controlDelivery (cfg : LevelledControlData) (prior : CompletedBundleWords)
    (i : ℕ) : CommandTrace (List Bool) := do
  let count := Nat.log2 cfg.count
  let base := cfg.nodes.length * cfg.count * cfg.slotWidth
  let index ← fairNatTrace (base + i * count) count
  let zero := List.replicate (laneWidth ⟨cfg.b⟩) false
  pure (if index < cfg.count then (prior.getD cfg.outputIndex []).getD index zero else zero)

/-- Replay the branch selected by the supplied history and keep the visited commands. -/
def levelledControlTrace (render : LaneRenderer) : LevelledControlPlan → CommandTrace (List Bool)
  | .inl fallback => pure fallback
  | .inr cfg => do
    let prior ← (List.range cfg.nodes.length).foldlM (controlStage render cfg) []
    let delivered ← (List.range cfg.deliveries).mapM (controlDelivery cfg prior)
    pure delivered.flatten

private def stageWords {grid : Grid} (stages : List (LevelledStage grid)) : CompletedBundleWords :=
  stages.map (fun s => s.lanes.map Lane.word)

private theorem stageWords_getD {grid : Grid} (stages : List (LevelledStage grid)) (i : ℕ) :
    (stageWords stages).getD i [] = (stages.getD i default).lanes.map Lane.word := by
  by_cases hi : i < stages.length
  · have hj : i < (stageWords stages).length := by simpa only [stageWords, List.length_map] using hi
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
    simp only [stageWords, List.getElem_map]
  · have hj : ¬ i < (stageWords stages).length := by simpa only [stageWords, List.length_map] using hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi),
      List.getElem?_eq_none (Nat.le_of_not_gt hj), Option.getD_none]
    rfl

private theorem normalized_stageWords {grid : Grid} (cfg : LevelledControlData)
    (stages : List (LevelledStage grid)) (i : ℕ) (hb : cfg.b = grid.b)
    (hc : ∀ s ∈ stages, s.lanes.length = cfg.count) :
    controlBundle cfg (stageWords stages) i = (stages.getD i default).lanes.map Lane.word := by
  unfold controlBundle
  rw [stageWords_getD]
  have hlen : (stages.getD i default).lanes.length ≤ cfg.count := by
    by_cases hi : i < stages.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (hc _ (List.getElem_mem hi)).le
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none]
      exact Nat.zero_le _
  rw [List.take_of_length_le (by simpa only [List.length_map] using hlen), List.map_map]
  apply List.map_congr_left
  intro lane _
  have he : (⟨cfg.b⟩ : Grid) = grid := by cases grid; cases hb; rfl
  rw [Function.comp_apply, he, ← Lib.GLevelled.lane_word_length lane, List.take_length]

private theorem trace_map_mapM {α β γ : Type} (f : α → CommandTrace β) (g : β → γ)
    (xs : List α) : List.map g <$> xs.mapM f = xs.mapM (fun a => g <$> f a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, map_bind, bind_map_left, map_pure, List.map_cons, ← ih]

private theorem length_trace_mapM {α β : Type} (f : α → CommandTrace β)
    (xs : List α) (history : List Bool) : ((xs.mapM f) history).2.1.length = xs.length := by
  induction xs generalizing history with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons]
    change (((xs.mapM f) (f a history).2.2).2.1.length + 1) = xs.length + 1
    exact congrArg (· + 1) (ih _ )

private theorem index_getD_map {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (a : α) :
    (xs.map f).getD i (f a) = f (xs.getD i a) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem controlDelivery_eq (p : Params) (cfg : LevelledControlData)
    (stages : List (LevelledStage p.grid)) (i : ℕ) (hb : cfg.b = p.b) :
    controlDelivery cfg (stageWords stages) i = (do
      let count := Nat.log2 cfg.count
      let base := cfg.nodes.length * cfg.count * cfg.slotWidth
      let index ← fairNatTrace (base + i * count) count
      let bundle := List.ofFn fun t : Fin cfg.count =>
        (stages.getD cfg.outputIndex default).lanes.getD t.val (zeroLane p.grid)
      pure (Lane.word (bundle.getD index (zeroLane p.grid)))) := by
  unfold controlDelivery
  apply congrArg (CommandTrace.bind (fairNatTrace
    (cfg.nodes.length * cfg.count * cfg.slotWidth + i * Nat.log2 cfg.count) (Nat.log2 cfg.count)))
  funext index
  dsimp only
  have he : (⟨cfg.b⟩ : Grid) = p.grid := by rw [hb]; rfl
  rw [he, ← Lib.GLevelled.zeroLane_word, stageWords_getD, index_getD_map]
  by_cases hi : index < cfg.count
  · simp only [ite_true, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true,
      Option.getD_some]
  · simp only [ite_false, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_false,
      Option.getD_none]

/-- The dictionary pairs and the lane words needed by an identity or NAND. -/
def requestOperands {grid : Grid} : EvalLaneInput grid →
    List (List Bool) ⊕ (List (List Bool) × List (List Bool))
  | .identity bundle => .inl (bundle.map Lane.word)
  | .nand left right => .inr (left.map Lane.word, right.map Lane.word)

/-- Agreement of a lane renderer with the initial and gate lane programs on typed data. -/
structure LaneRendererCorrect (render : LaneRenderer) : Prop where
  initial (cfg : LevelledControlData) (base : ℕ) (pair : P2.RawPointPair cfg.width) :
    Lane.word <$> ProgramTrace.branch (fun i => base + i.val)
      (evalInitialLaneProgramIn ⟨cfg.b⟩ cfg.order cfg.width cfg.J cfg.v cfg.selection pair) =
      render cfg base (.inl (P2.rawPointPairWord pair))
  gate (cfg : LevelledControlData) (base : ℕ) (pairs : PairTable ⟨cfg.b⟩ (QWord cfg.width))
      (input : EvalLaneInput ⟨cfg.b⟩) (hb : 1 ≤ cfg.b) :
    Lane.word <$> ProgramTrace.branch (fun i => base + i.val)
      (evalGateLaneProgramIn ⟨cfg.b⟩ cfg.order cfg.width cfg.J cfg.v cfg.selection pairs input) =
      render cfg base (.inr (List.ofFn fun j => P2.rawPointPairWord (pairs j), requestOperands input))

private abbrev slotCount (p : Params) (C : BooleanCircuit) (L : ℕ) : ℕ :=
  p.nuIn (levelledNodes C L).length

private abbrev selectWidth (p : Params) (C : BooleanCircuit) (L : ℕ) : ℕ :=
  levelledSelectionBits p (levelledNodes C L).length

private abbrev slotStride (p : Params) (C : BooleanCircuit) (L width : ℕ) : ℕ :=
  evalLaneQubits p.grid width p.J p.v (selectWidth p C L)

private abbrev stageWidth (p : Params) (C : BooleanCircuit) (L width : ℕ) : ℕ :=
  (levelledNodes C L).length * slotCount p C L * slotStride p C L width

private abbrev deliveryWidth (p : Params) (C : BooleanCircuit) (L : ℕ) : ℕ :=
  p.nu * Nat.log2 (slotCount p C L)

private def blockSlotWires {nodes count stride : ℕ} (extra : ℕ) (u : Fin nodes) (i : Fin count) :
    Fin stride ↪ Fin (nodes * count * stride + extra) :=
  (blockWires (finProdFinEquiv (u, i))).trans (Fin.castAddEmb extra)

private def placedSlot (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
    (prior : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length)
    (i : Fin (slotCount p C L)) :
    P2.Program p.b width (stageWidth p C L width + deliveryWidth p C L) (Lane p.grid) :=
  let nodes := levelledNodes C L
  (levelledNodeLane p C order (selectWidth p C L) key nodes (nodes.get u) inputs prior).rewire
    (blockSlotWires (stride := slotStride p C L width) (deliveryWidth p C L) u i)

private def stageProgram (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
    (prior : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length) :
    P2.Program p.b width (stageWidth p C L width + deliveryWidth p C L) (List (LevelledStage p.grid)) := do
  let out ← P2.Program.recordOutcomes ((List.finRange (slotCount p C L)).mapM
    (placedSlot p C order key inputs prior u))
  pure (prior ++ [⟨out.1, out.2⟩])

private def deliveryProgram (p : Params) (C : BooleanCircuit) (L width : ℕ)
    (prior : List (LevelledStage p.grid)) (i : Fin p.nu) :
    P2.Program p.b width (stageWidth p C L width + deliveryWidth p C L) (Lane p.grid) := do
  let output := (prior[levelledOutputIndex C L]?.getD default).lanes
  let bundle := List.ofFn fun t : Fin (slotCount p C L) => output[t.val]?.getD (zeroLane p.grid)
  let coins ← fairWord ((blockWires (size := Nat.log2 (slotCount p C L)) i).trans
    (Fin.natAddEmb (stageWidth p C L width)))
  let fit : Nat.log2 bundle.length = Nat.log2 (slotCount p C L) := by simp [bundle]
  pure (evalSelectLane p.grid bundle (fun j => coins (Fin.cast fit j)))

private theorem evaluation_program_eq (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool)) :
    (levelledEvaluation p C order key inputs).program = (do
      let stages ← (List.finRange (levelledNodes C L).length).foldlM
        (stageProgram p C order key inputs) []
      let delivered ← (List.finRange p.nu).mapM (deliveryProgram p C L width stages)
      pure (stages, delivered)) := rfl

private theorem val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem nodeLane_trace_eq (render : LaneRenderer) (hr : LaneRendererCorrect render)
    (p : Params) (C : BooleanCircuit) {L width : ℕ} (order base : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
    (prior : List (LevelledStage p.grid)) (node : LevelledNode C)
    (hprior : ∀ s ∈ prior, s.lanes.length = slotCount p C L) :
    Lane.word <$> ProgramTrace.branch (fun j => base + j.val)
      (levelledNodeLane p C order (selectWidth p C L) key (levelledNodes C L) node inputs prior) =
      controlNodeTrace render (levelledPlanData p C order key inputs) (stageWords prior) base
        (levelledPlanNode p C key inputs node) := by
  let cfg := levelledPlanData p C order key inputs
  have hb : 1 ≤ cfg.b := by
    change 1 ≤ p.b
    exact Nat.le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 _)
  have hnorm (j : ℕ) :
      controlBundle cfg (stageWords prior) j = (prior[j]?.getD default).lanes.map Lane.word :=
    normalized_stageWords cfg prior j rfl hprior
  change _ = controlNodeTrace render cfg (stageWords prior) base (levelledPlanNode p C key inputs node)
  unfold levelledNodeLane levelledPlanNode
  dsimp only
  by_cases h0 : node.1 = 0
  · erw [ite_eq_left h0, ite_eq_left h0]
    exact hr.initial cfg base _
  · erw [ite_eq_right h0, ite_eq_right h0]
    by_cases hk : node.1 - 1 < L
    · erw [dite_eq_left hk, dite_eq_left hk]
      generalize h : P2.levelledOperandNodes C node = operands
      cases operands with
      | nil =>
        simp only [controlNodeTrace, hnorm]
        exact hr.gate cfg base _ (EvalLaneInput.identity _) hb
      | cons a tail =>
        cases tail with
        | nil =>
          simp only [controlNodeTrace, hnorm]
          exact hr.gate cfg base _ (EvalLaneInput.identity _) hb
        | cons b rest =>
          cases rest with
          | nil =>
            simp only [controlNodeTrace, hnorm]
            exact hr.gate cfg base _ (EvalLaneInput.nand _ _) hb
          | cons c tail =>
            simp only [controlNodeTrace, hnorm]
            exact hr.gate cfg base _ (EvalLaneInput.identity _) hb
    · erw [dite_eq_right hk, dite_eq_right hk, ProgramTrace.branch_pure, map_pure,
        Lib.GLevelled.zeroLane_word]
      rfl

private theorem blockSlotWires_val {nodes count stride : ℕ} (extra : ℕ)
    (u : Fin nodes) (i : Fin count) :
    Fin.val ∘ blockSlotWires (stride := stride) extra u i =
      fun j => (u.val * count + i.val) * stride + j.val := by
  funext j
  change (finProdFinEquiv (finProdFinEquiv (u, i), j)).val = _
  simp only [finProdFinEquiv_apply_val]
  ac_rfl

private theorem planNode_getD (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
    (u : Fin (levelledNodes C L).length) :
    (levelledPlanData p C order key inputs).nodes.getD u.val none =
      levelledPlanNode p C key inputs ((levelledNodes C L).get u) := by
  have hu : u.val < (levelledPlanData p C order key inputs).nodes.length := by
    simpa only [levelledPlanData, List.length_map] using u.isLt
  rw [List.getD_eq_getElem _ _ hu]
  simp only [levelledPlanData, List.getElem_map]
  rfl

private theorem placedSlot_trace_eq (render : LaneRenderer) (hr : LaneRendererCorrect render)
    (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
    (prior : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length)
    (i : Fin (slotCount p C L))
    (hprior : ∀ s ∈ prior, s.lanes.length = slotCount p C L) :
    Lane.word <$> ProgramTrace.branch Fin.val (placedSlot p C order key inputs prior u i) =
      controlLane render (levelledPlanData p C order key inputs) (stageWords prior) u.val i.val := by
  let cfg := levelledPlanData p C order key inputs
  let node := (levelledNodes C L).get u
  let base := (u.val * cfg.count + i.val) * cfg.slotWidth
  let lane := levelledNodeLane p C order (selectWidth p C L) key (levelledNodes C L) node inputs prior
  let embedding := blockSlotWires (stride := slotStride p C L width) (deliveryWidth p C L) u i
  let branch (place : Fin (slotStride p C L width) → ℕ) := Lane.word <$> ProgramTrace.branch place lane
  let renderNode := controlNodeTrace render cfg (stageWords prior) base
  have hrewire : ProgramTrace.branch Fin.val (placedSlot p C order key inputs prior u i) =
      ProgramTrace.branch (Fin.val ∘ embedding) lane :=
    ProgramTrace.branch_rewire Fin.val embedding lane
  calc
    _ = branch (Fin.val ∘ embedding) := congrArg (Functor.map Lane.word) hrewire
    _ = branch (fun j => base + j.val) := congrArg branch (blockSlotWires_val (deliveryWidth p C L) u i)
    _ = renderNode (levelledPlanNode p C key inputs node) :=
      nodeLane_trace_eq render hr p C order base key inputs prior node hprior
    _ = _ := congrArg renderNode (planNode_getD p C order key inputs u).symm

private theorem branch_stageWords {b width n : ℕ} {grid : Grid}
    (wires : Fin n → ℕ) (slots : P2.Program b width n (List (Lane grid)))
    (prior : List (LevelledStage grid)) :
    stageWords <$> ProgramTrace.branch wires (do
      let out ← slots.recordOutcomes
      pure (prior ++ [⟨out.1, out.2⟩])) = (do
      let lanes ← List.map Lane.word <$> ProgramTrace.branch wires slots
      pure (stageWords prior ++ [lanes])) := by
  rw [ProgramTrace.branch_bind']
  simp only [ProgramTrace.branch_pure, map_bind, map_pure]
  rw [← branch_recordOutcomes_snd wires slots, Functor.map_map, bind_map_left]
  apply congrArg (fun next => (ProgramTrace.branch wires slots.recordOutcomes).bind next)
  funext out
  simp only [stageWords, List.map_append, List.map_cons, List.map_nil]

private theorem branch_stageLanes {b width n : ℕ} {grid : Grid}
    (wires : Fin n → ℕ) (slots : P2.Program b width n (List (Lane grid)))
    (prior : List (LevelledStage grid)) (history : List Bool) :
    let out := (ProgramTrace.branch wires slots.recordOutcomes history).2.1
    (ProgramTrace.branch wires (do
      let observed ← slots.recordOutcomes
      pure (prior ++ [⟨observed.1, observed.2⟩])) history).2.1 = prior ++ [⟨out.1, out.2⟩] := by
  rw [ProgramTrace.branch_bind']
  simp only [ProgramTrace.branch_pure]
  rfl

private theorem stageProgram_trace_eq (render : LaneRenderer) (hr : LaneRendererCorrect render)
    (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
    (prior : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length)
    (hprior : ∀ s ∈ prior, s.lanes.length = slotCount p C L) :
    stageWords <$> ProgramTrace.branch Fin.val (stageProgram p C order key inputs prior u) =
      controlStage render (levelledPlanData p C order key inputs) (stageWords prior) u.val := by
  let slots := (List.finRange (slotCount p C L)).mapM (placedSlot p C order key inputs prior u)
  have hslot : List.map Lane.word <$> ProgramTrace.branch Fin.val slots =
      (List.range (slotCount p C L)).mapM
        (controlLane render (levelledPlanData p C order key inputs) (stageWords prior) u.val) := by
    unfold slots
    rw [ProgramTrace.branch_mapM, trace_map_mapM, ← val_finRange, List.mapM_map]
    apply congrArg (fun f : Fin (slotCount p C L) → CommandTrace (List Bool) =>
      (List.finRange (slotCount p C L)).mapM f)
    funext i
    exact placedSlot_trace_eq render hr p C order key inputs prior u i hprior
  have h := branch_stageWords Fin.val slots prior
  rw [hslot] at h
  exact h

private theorem stage_lanes_append {grid : Grid} (prior : List (LevelledStage grid))
    (out : List Bool × List (Lane grid)) (count : ℕ) (hprior : ∀ s ∈ prior, s.lanes.length = count)
    (hlanes : out.2.length = count) :
    ∀ s ∈ prior ++ [⟨out.1, out.2⟩], s.lanes.length = count := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact hprior s hs
  · rw [List.mem_singleton] at hs
    rw [hs]
    exact hlanes

private theorem stageProgram_lanes_length (p : Params) (C : BooleanCircuit) {L width : ℕ}
    (order : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) (prior : List (LevelledStage p.grid))
    (u : Fin (levelledNodes C L).length) (hprior : ∀ s ∈ prior, s.lanes.length = slotCount p C L)
    (history : List Bool) :
    ∀ s ∈ (ProgramTrace.branch Fin.val (stageProgram p C order key inputs prior u) history).2.1,
      s.lanes.length = slotCount p C L := by
  let slots := (List.finRange (slotCount p C L)).mapM (placedSlot p C order key inputs prior u)
  let out := (ProgramTrace.branch Fin.val slots.recordOutcomes history).2.1
  have hlanes : out.2.length = slotCount p C L := by
    have h := congrArg (fun t : CommandTrace (List (Lane p.grid)) => (t history).2.1.length)
      (branch_recordOutcomes_snd Fin.val slots)
    simp only [trace_map_apply] at h
    change out.2.length = _ at h
    rw [h]
    unfold slots
    rw [ProgramTrace.branch_mapM, length_trace_mapM, List.length_finRange]
  have h := branch_stageLanes Fin.val slots prior history
  have he : stageProgram p C order key inputs prior u = (do
      let result ← slots.recordOutcomes
      pure (prior ++ [⟨result.1, result.2⟩])) := rfl
  rw [he, h]
  exact stage_lanes_append prior out (slotCount p C L) hprior hlanes

private theorem trace_fold_map {α β ι : Type} (f : α → β) (inv : α → Prop)
    (first : α → ι → CommandTrace α) (second : β → ι → CommandTrace β)
    (agrees : ∀ a i, inv a → f <$> first a i = second (f a) i)
    (preserves : ∀ a i history, inv a → inv (first a i history).2.1)
    (indices : List ι) (a : α) (ha : inv a) :
    f <$> indices.foldlM first a = indices.foldlM second (f a) := by
  induction indices generalizing a with
  | nil => rfl
  | cons i indices ih =>
    rw [List.foldlM_cons, List.foldlM_cons, map_bind, ← agrees a i ha, bind_map_left]
    funext history
    change ((first a i history).1 ++
      ((fun a => f <$> indices.foldlM first a) (first a i history).2.1 (first a i history).2.2).1,
      ((fun a => f <$> indices.foldlM first a) (first a i history).2.1 (first a i history).2.2).2) =
      ((first a i history).1 ++
      ((indices.foldlM second (f (first a i history).2.1)) (first a i history).2.2).1,
      ((indices.foldlM second (f (first a i history).2.1)) (first a i history).2.2).2)
    dsimp only
    rw [ih _ (preserves a i history ha)]

private theorem stages_trace_eq (render : LaneRenderer) (hr : LaneRendererCorrect render)
    (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
    (indices : List (Fin (levelledNodes C L).length)) (prior : List (LevelledStage p.grid))
    (hprior : ∀ s ∈ prior, s.lanes.length = slotCount p C L) :
    stageWords <$> indices.foldlM (fun prior u =>
      ProgramTrace.branch Fin.val (stageProgram p C order key inputs prior u)) prior =
      (indices.map Fin.val).foldlM (controlStage render (levelledPlanData p C order key inputs))
        (stageWords prior) := by
  rw [List.foldlM_map]
  exact trace_fold_map stageWords (fun prior => ∀ s ∈ prior, s.lanes.length = slotCount p C L)
    (fun prior u => ProgramTrace.branch Fin.val (stageProgram p C order key inputs prior u))
    (fun prior u => controlStage render (levelledPlanData p C order key inputs) prior u.val)
    (stageProgram_trace_eq render hr p C order key inputs)
    (fun prior u history hp => stageProgram_lanes_length p C order key inputs prior u hp history)
    indices prior hprior

private theorem wordNat_cast {n m : ℕ} (h : n = m) (word : QWord m) :
    P2.wordNat (fun j => word (Fin.cast h j)) = P2.wordNat word := by
  subst m
  rfl

private theorem deliveryProgram_trace_eq (p : Params) (C : BooleanCircuit) {L width : ℕ}
    (order : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) (prior : List (LevelledStage p.grid)) (i : Fin p.nu) :
    Lane.word <$> ProgramTrace.branch Fin.val (deliveryProgram p C L width prior i) =
      controlDelivery (levelledPlanData p C order key inputs) (stageWords prior) i.val := by
  let count := slotCount p C L
  let size := Nat.log2 count
  let base := stageWidth p C L width + i.val * size
  let wires := (blockWires (size := size) i).trans (Fin.natAddEmb (stageWidth p C L width))
  let bundle := List.ofFn fun t : Fin count =>
    (prior.getD (levelledOutputIndex C L) default).lanes.getD t.val (zeroLane p.grid)
  let select := fun index => Lane.word (bundle.getD index (zeroLane p.grid))
  have hplace (j : Fin size) : (wires j).val = base + j.val := by
    change stageWidth p C L width + (finProdFinEquiv (i, j)).val = _
    simp only [finProdFinEquiv_apply_val, base]
    ring
  rw [controlDelivery_eq p _ _ _ rfl]
  simp only [levelledPlanData, List.length_map]
  change _ = (fairNatTrace base size >>= fun index => pure (select index))
  rw [← branch_fairNat (b := p.b) (width := width) Fin.val wires base hplace]
  unfold deliveryProgram
  rw [ProgramTrace.branch_bind', ProgramTrace.branch_map]
  simp only [map_bind, ProgramTrace.branch_pure, map_pure, bind_map_left,
    evalSelectLane, wordNat_cast]
  rfl

/-- The renderer visits exactly the evaluator's commands and returns the prescribed ciphertext. -/
theorem levelledControlTrace_eq (render : LaneRenderer) (hr : LaneRendererCorrect render)
    (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool)) :
    levelledControlTrace render (.inr (levelledPlanData p C order key inputs)) =
      ProgramTrace.branch Fin.val ((bundleWord ∘ Prod.snd) <$>
        (levelledEvaluation p C order key inputs).program) := by
  let cfg := levelledPlanData p C order key inputs
  let stages := (List.finRange (levelledNodes C L).length).foldlM (fun prior u =>
    ProgramTrace.branch Fin.val (stageProgram p C order key inputs prior u)) []
  have hs : stageWords <$> stages = (List.range cfg.nodes.length).foldlM (controlStage render cfg) [] := by
    have he := stages_trace_eq render hr p C order key inputs (List.finRange (levelledNodes C L).length)
      [] (by simp)
    simpa only [val_finRange, cfg, stageWords, levelledPlanData, List.map_nil, List.length_map] using he
  have hd (prior : List (LevelledStage p.grid)) :
      List.map Lane.word <$> (List.finRange p.nu).mapM (fun i =>
        ProgramTrace.branch Fin.val (deliveryProgram p C L width prior i)) =
        (List.range cfg.deliveries).mapM (controlDelivery cfg (stageWords prior)) := by
    rw [trace_map_mapM]
    change _ = (List.range p.nu).mapM _
    rw [← val_finRange, List.mapM_map]
    apply congrArg (fun f : Fin p.nu → CommandTrace (List Bool) => (List.finRange p.nu).mapM f)
    funext i
    exact deliveryProgram_trace_eq p C order key inputs prior i
  let registerSize := stageWidth p C L width + deliveryWidth p C L
  let program : P2.Program p.b width registerSize (List (LevelledStage p.grid) × List (Lane p.grid)) := do
    let prior ← (List.finRange (levelledNodes C L).length).foldlM (stageProgram p C order key inputs) []
    let delivered ← (List.finRange p.nu).mapM (deliveryProgram p C L width prior)
    pure (prior, delivered)
  have hp : ProgramTrace.branch Fin.val ((bundleWord ∘ Prod.snd) <$> program) =
      ProgramTrace.branch Fin.val ((bundleWord ∘ Prod.snd) <$>
        (levelledEvaluation p C order key inputs).program) := rfl
  rw [← hp]
  unfold program
  rw [ProgramTrace.branch_map, ProgramTrace.branch_bind', ProgramTrace.branch_foldlM]
  simp only [map_bind, ProgramTrace.branch_bind', ProgramTrace.branch_mapM, ProgramTrace.branch_pure,
    map_pure, Function.comp_apply]
  change ((List.range cfg.nodes.length).foldlM (controlStage render cfg) [] >>= _) = (stages >>= _)
  rw [← hs, bind_map_left]
  apply congrArg (stages.bind)
  funext prior
  change ((List.range cfg.deliveries).mapM (controlDelivery cfg (stageWords prior)) >>= fun xs => pure xs.flatten) =
    ((List.finRange p.nu).mapM (fun i =>
      ProgramTrace.branch Fin.val (deliveryProgram p C L width prior i)) >>= fun xs => pure (bundleWord xs))
  rw [← hd, bind_map_left]
  simp only [bundleWord, List.flatMap_def]

/-- The controller selects a command from the replayed branch using a binary step. -/
def levelledControlCommand (render : LaneRenderer) (plan : LevelledControlPlan) (step : ℕ)
    (history : List Bool) : Option (List Bool) :=
  let out := levelledControlTrace render plan history
  ProgramTrace.traceCommand out.1 out.2.1 step history.length

/-- The agreement holds for every query, including incomplete and oversized histories. -/
theorem levelledControlCommand_eq (render : LaneRenderer) (hr : LaneRendererCorrect render)
    (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
    (step : ℕ) (history : List Bool) :
    levelledControlCommand render (.inr (levelledPlanData p C order key inputs)) step history =
      (((bundleWord ∘ Prod.snd) <$> (levelledEvaluation p C order key inputs).program)).command
        id step history := by
  unfold levelledControlCommand
  rw [levelledControlTrace_eq render hr]
  exact ProgramTrace.traceCommand_eq _ id _ _

theorem levelledControlCommand_fallback (render : LaneRenderer) (word : List Bool) (step : ℕ)
    (history : List Bool) :
    levelledControlCommand render (.inl word) step history =
      (P2.Program.done (κ := 0) (p := 0) (n := 0) word).command id step history := by
  exact ProgramTrace.traceCommand_eq (P2.Program.done (κ := 0) (p := 0) (n := 0) word)
    id step history

end LevelledHE.Lib.GSecurityAlt

end
