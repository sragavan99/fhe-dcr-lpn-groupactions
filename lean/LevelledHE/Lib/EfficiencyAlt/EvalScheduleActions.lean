module

public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleAgreement
public import LevelledHE.Lib.EfficiencyAlt.LaneMachine
import LevelledHE.Lib.Efficiency.SamplerMachine

/-! Serialize the schedule as individual lane calls, wire commits and layer commits. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-- A lane reads the previous layer. Committing a wire records its finished bundle, and
committing a layer publishes all its bundles to the next layer. -/
inductive EvalAction where
  | lane (k : ℕ) (nand : Bool) (operands : List ℕ)
  | commitWire
  | commitLayer

enc_inductive encEvalAction : EvalAction where
  | lane : encUnary, encBool, (encList encNat)
  | commitWire
  | commitLayer

/-- Previous-layer bundles, completed bundles of the current layer, and the current wire's lanes. -/
structure EvalActionState where
  previous : WireBundles
  layer : WireBundles
  bundle : List ℕ

enc_structure encEvalActionState : EvalActionState where
  previous : (encList (encList encNat)),
  layer : (encList (encList encNat)),
  bundle : (encList encNat)

def actionsForWire (nu nuInternal L out k w : ℕ) (node : ScheduledNode) : List EvalAction :=
  (match node with
  | none => []
  | some (nand, ops) =>
    let count := if w = out ∧ k + 1 = L then nu else nuInternal
    List.replicate count (.lane k nand ops)) ++ [.commitWire]

def actionsForLayer (nu nuInternal L out k : ℕ) (row : List ScheduledNode) : List EvalAction :=
  (List.range row.length).flatMap (fun w => actionsForWire nu nuInternal L out k w (row.getD w none)) ++
    [.commitLayer]

def evalActions (nu nuInternal L out : ℕ) (rows : List (List ScheduledNode)) : List EvalAction :=
  (List.range L).flatMap fun k => actionsForLayer nu nuInternal L out k (rows.getD k [])

def appendLane (state : EvalActionState) (c : ℕ) : EvalActionState :=
  {state with bundle := state.bundle ++ [c]}

def commitWire (state : EvalActionState) : EvalActionState :=
  {state with layer := state.layer ++ [state.bundle], bundle := []}

def commitLayer (state : EvalActionState) : EvalActionState :=
  ⟨state.layer, [], []⟩

noncomputable def drawEvalAction (S : LevelledSetup) (lam : ℕ) (ek : EvalKey)
    (state : EvalActionState) (action : EvalAction) : DrawComp EvalActionState :=
  match action with
  | .lane k nand ops => appendLane state <$> S.lane lam ek k (if nand then .nand else .ident)
      (ops.map fun w => state.previous.getD w [])
  | .commitWire => pure (commitWire state)
  | .commitLayer => pure (commitLayer state)

/-- Read a lane request from the stored key and previous-layer bundles. -/
def evalLaneInput (lam width levels : ℕ) (ek : EvalKey) (state : EvalActionState)
    (k : ℕ) (nand : Bool) (ops : List ℕ) : LaneInput :=
  ⟨lam, width, levels, ek.boundary.getD k 0, ek.transitions.getD k [], ek.keyBits.getD k [], nand,
    ops.map fun w => state.previous.getD w []⟩

/-- The machine step with the parameter widths already computed. -/
noncomputable def runEvalAction (S : LevelledSetup) (lam width levels : ℕ) (ek : EvalKey)
    (state : EvalActionState) (action : EvalAction) : ProbComp EvalActionState :=
  match action with
  | .lane k nand ops => appendLane state <$> preparedLane S (evalLaneInput lam width levels ek state k nand ops)
  | .commitWire => pure (commitWire state)
  | .commitLayer => pure (commitLayer state)

theorem runEvalAction_eq (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (state : EvalActionState)
    (action : EvalAction) :
    runEvalAction S lam (S.paramTable lam).t (S.paramTable lam).Gamma ek state action =
      (drawEvalAction S lam ek state action).run := by
  cases action with
  | lane k nand ops =>
    let operands := ops.map fun w => state.previous.getD w []
    cases nand with
    | false =>
      change (appendLane state <$> preparedLane S (laneInputOf S lam ek k .ident operands)) =
        (appendLane state <$> S.lane lam ek k .ident operands).run
      rw [prepared_lane_eq, Efficiency.drawRun_map]
    | true =>
      change (appendLane state <$> preparedLane S (laneInputOf S lam ek k .nand operands)) =
        (appendLane state <$> S.lane lam ek k .nand operands).run
      rw [prepared_lane_eq, Efficiency.drawRun_map]
  | commitWire | commitLayer => simp only [runEvalAction, drawEvalAction, Efficiency.drawRun_pure]

private theorem foldActions_lanes (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (k : ℕ)
    (nand : Bool) (ops : List ℕ) (state : EvalActionState) (count : ℕ) :
    (List.replicate count (EvalAction.lane k nand ops)).foldlM (drawEvalAction S lam ek) state =
      (fun bundle => {state with bundle := state.bundle ++ bundle}) <$>
        (List.range count).mapM (fun _ =>
          S.lane lam ek k (if nand then .nand else .ident) (ops.map fun w => state.previous.getD w [])) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.replicate_succ', List.foldlM_append, List.range_succ, List.mapM_append, ih]
    simp [drawEvalAction]
    congr 1
    funext bundle
    congr 1
    funext c
    simp only [appendLane, List.append_assoc]

private theorem foldActions_wire (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out k w : ℕ)
    (node : ScheduledNode) (prev next : WireBundles) :
    (actionsForWire (S.prm lam).nu (nuL lam L) L out k w node).foldlM
      (drawEvalAction S lam ek) ⟨prev, next, []⟩ =
    (fun bundle => (⟨prev, next ++ [bundle], []⟩ : EvalActionState)) <$>
      evalScheduledWire S lam ek L out k w node prev := by
  cases node with
  | none => simp [actionsForWire, drawEvalAction, commitWire, evalScheduledWire]
  | some spec =>
    obtain ⟨nand, ops⟩ := spec
    simp only [actionsForWire, List.foldlM_append, foldActions_lanes, List.nil_append,
      List.foldlM_cons, List.foldlM_nil, drawEvalAction, pure_bind, commitWire,
      evalScheduledWire, bind_pure_comp, Functor.map_map]

private theorem foldActions_layer_wires (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out k : ℕ)
    (row : List ScheduledNode) (prev next : WireBundles) (wires : List ℕ) :
    (wires.flatMap (fun w => actionsForWire (S.prm lam).nu (nuL lam L) L out k w
      (row.getD w none))).foldlM (drawEvalAction S lam ek) ⟨prev, next, []⟩ =
      (fun bundles => (⟨prev, next ++ bundles, []⟩ : EvalActionState)) <$>
        wires.mapM (fun w => evalScheduledWire S lam ek L out k w (row.getD w none) prev) := by
  induction wires generalizing next with
  | nil => simp
  | cons w wires ih =>
    simp only [List.flatMap_cons, List.foldlM_append, foldActions_wire, bind_map_left, ih,
      List.mapM_cons, map_bind, List.append_assoc, List.singleton_append]
    congr 1
    funext bundle
    rw [map_eq_bind_pure_comp]
    simp only [map_pure]
    rfl

private theorem foldActions_layer (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out k : ℕ)
    (row : List ScheduledNode) (prev : WireBundles) :
    (actionsForLayer (S.prm lam).nu (nuL lam L) L out k row).foldlM
      (drawEvalAction S lam ek) ⟨prev, [], []⟩ =
      (fun bundles => (⟨bundles, [], []⟩ : EvalActionState)) <$>
        evalScheduledLayer S lam ek L out k row prev := by
  simp only [actionsForLayer, List.foldlM_append, foldActions_layer_wires, List.nil_append,
    List.foldlM_cons, List.foldlM_nil, drawEvalAction, commitLayer, pure_bind,
    evalScheduledLayer, bind_pure_comp, Functor.map_map]

private theorem foldActions_layers (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out : ℕ)
    (rows : List (List ScheduledNode)) (layers : List ℕ) (prev : WireBundles) :
    (layers.flatMap fun k => actionsForLayer (S.prm lam).nu (nuL lam L) L out k (rows.getD k [])).foldlM
        (drawEvalAction S lam ek) ⟨prev, [], []⟩ =
      (fun bundles => (⟨bundles, [], []⟩ : EvalActionState)) <$>
        layers.foldlM (fun prev k => evalScheduledLayer S lam ek L out k (rows.getD k []) prev) prev := by
  induction layers generalizing prev with
  | nil => simp
  | cons k layers ih =>
    simp only [List.flatMap_cons, List.foldlM_append, foldActions_layer, bind_map_left, ih,
      List.foldlM_cons, map_bind]

theorem drawEvalActions_eq (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out n g : ℕ)
    (rows : List (List ScheduledNode)) (cs : List (List Bool)) :
    (evalActions (S.prm lam).nu (nuL lam L) L out rows).foldlM (drawEvalAction S lam ek)
      ⟨initialWireBundles (S.prm lam).t (ek.boundary.getD 0 0) n g cs, [], []⟩ =
    (fun bundles => (⟨bundles, [], []⟩ : EvalActionState)) <$>
      evalScheduledLayers S lam ek L out n g rows cs L :=
  foldActions_layers S lam ek L out rows _ _

/-- The capped run of the serialized actions gives exactly the final bundles of Eval. -/
theorem runEvalActions_eq (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out n g : ℕ)
    (rows : List (List ScheduledNode)) (cs : List (List Bool)) :
    EvalActionState.previous <$>
      (evalActions (S.prm lam).nu (nuL lam L) L out rows).foldlM
        (runEvalAction S lam (S.paramTable lam).t (S.paramTable lam).Gamma ek)
        ⟨initialWireBundles (S.prm lam).t (ek.boundary.getD 0 0) n g cs, [], []⟩ =
      (evalScheduledLayers S lam ek L out n g rows cs L).run := by
  have hfold (actions : List EvalAction) (state : EvalActionState) :
      (actions.foldlM (drawEvalAction S lam ek) state).run =
        actions.foldlM (runEvalAction S lam (S.paramTable lam).t (S.paramTable lam).Gamma ek) state := by
    induction actions generalizing state with
    | nil => exact Efficiency.drawRun_pure state
    | cons a actions ih =>
      simp only [List.foldlM_cons, Efficiency.drawRun_bind, ← runEvalAction_eq, ih]
  rw [← hfold, drawEvalActions_eq, Efficiency.drawRun_map, Functor.map_map]
  simp

end LevelledHE.Lib.EfficiencyAlt

end
