module

public import LevelledHE.Lib.GCycleAlt.ClosedDescriptor
public import LevelledHE.Lib.GCycleAlt.ClosedSlotMachine
public import LevelledHE.Lib.GReadAlt.EvalLaneTrace
public import LevelledHE.Lib.GReadAlt.NormalizeLane
import LevelledHE.Lib.GCycleAlt.ClosedReplayBundle
import LevelledHE.Lib.GSecurityAlt.ControlTrace

/-! # Replay the closed evaluator's ordered stage bundles -/

@[expose] public section

namespace LevelledHE.Lib.GClosed

set_option maxRecDepth 4096

open Cslib Turing.MultiTapeTM G GCycleAlt GReadAlt GSetupAlt

/-- The lane words of the bundles already evaluated, in stage order. -/
abbrev ClosedStageWords := List (List (List Bool))
abbrev ClosedReplayPlan := ℕ × ℕ × ℕ × ClosedEvalPlan

def closedSplitBundle (p : Params) (word : List Bool) : List (List Bool) :=
  (List.range p.nu).map fun i =>
    normalizedLaneWord p.b ((word.drop (i * laneWidth p.grid)).take (laneWidth p.grid))

def closedReplayOperand (p : Params) (plan : ClosedEvalPlan) (prior : ClosedStageWords)
    (wire : ℕ) : List (List Bool) :=
  match prior[plan.1.findIdx fun gate => gate.wire == wire]? with
  | some bundle => bundle
  | none =>
    match plan.2.1[wire]?.getD (.inl plan.2.2.1) with
    | .inl _ => []
    | .inr word => closedSplitBundle p word

def closedStagePayload (p : Params) (plan : ClosedEvalPlan) (prior : ClosedStageWords)
    (gate : ClosedGate) : Option EvalLaneTracePayload :=
  let pairs := plan.2.2.2.map fun pair => pair.1 ++ pair.2
  let bundle := closedReplayOperand p plan prior
  match gate with
  | .initial wire =>
    match plan.2.1[wire]?.getD (.inl plan.2.2.1) with
    | .inl pair => some (.inl (pair.1 ++ pair.2))
    | .inr _ => none
  | .identity _ operand => some (.inr (pairs, .inl (bundle operand)))
  | .nand _ left right => some (.inr (pairs, .inr (bundle left, bundle right)))

abbrev ClosedLaneRenderer :=
  ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → EvalLaneTracePayload → CommandTrace (List Bool)

def renderClosedStage (render : ClosedLaneRenderer) (plan : ClosedReplayPlan)
    (prior : ClosedStageWords) (u : ℕ) : CommandTrace ClosedStageWords := do
  let (lam, width, order, data) := plan
  let p := G.params lam
  let count := data.1.length
  let gate := data.1[u]?.getD (.initial 0)
  let bundle ← (List.range (closedLaneCountAt p count u)).mapM fun i =>
    (closedStagePayload p data prior gate).elim (pure (zeroLane p.grid).word)
      (render p.b order width p.J p.v (closedSelectionCapacity p count) (closedSlotBase p width count u i))
  pure (prior ++ [bundle])

def renderClosedStages (render : ClosedLaneRenderer) (plan : ClosedReplayPlan) :
    CommandTrace (List Bool) := do
  let prior ← (List.range plan.2.2.2.1.length).foldlM (renderClosedStage render plan) []
  pure (prior.getLast?.elim (closedEvalFallback (G.params plan.1)) (fun bundle => true :: bundle.flatten))

private theorem mapM_some_words (p : Grid) (parse : ℕ → Option (Lane p))
    (xs : List ℕ) (lanes : List (Lane p)) (h : xs.mapM parse = some lanes) :
    xs.map (fun i => ((parse i).getD (zeroLane p)).word) = lanes.map Lane.word := by
  induction xs generalizing lanes with
  | nil =>
    cases h
    rfl
  | cons i xs ih =>
    cases hp : parse i with
    | none => simp [List.mapM_cons, hp, bind] at h
    | some lane =>
      cases ht : xs.mapM parse with
      | none => simp [List.mapM_cons, hp, ht, bind] at h
      | some tail =>
        have he : lane :: tail = lanes := by simpa [List.mapM_cons, hp, ht, bind] using h
        subst lanes
        simp only [List.map_cons, hp, Option.getD_some, ih tail ht]

private theorem closedSplitBundle_eq (p : G.Params) {word : List Bool} {lanes : List (Lane p.grid)}
    (h : decodeBundleOfWidth p.grid p.nu word = some lanes) :
    closedSplitBundle p word = lanes.map Lane.word := by
  let slice (i : ℕ) := (word.drop (i * laneWidth p.grid)).take (laneWidth p.grid)
  let parse (i : ℕ) := decodeLaneOfWidth p.grid (slice i)
  have hm : (List.range p.nu).mapM parse = some lanes := by
    unfold decodeBundleOfWidth decodeBundleWith at h
    split at h
    · exact h
    · cases h
  calc
    closedSplitBundle p word = (List.range p.nu).map
        (fun i => ((parse i).getD (zeroLane p.grid)).word) := by
      apply List.map_congr_left
      intro i _
      exact normalizedLaneWord_eq p.grid (slice i)
    _ = _ := mapM_some_words p.grid parse _ _ hm

private theorem closedSplitBundle_of_eval (p : G.Params) {count width : ℕ}
    (key : ClosedEvalKey count width) {word : List Bool} {lanes : List (Lane p.grid)}
    (h : closedEvalInput p key word = .evaluated lanes) :
    closedSplitBundle p (word.drop 1) = lanes.map Lane.word := by
  rcases word with _ | ⟨tag, payload⟩
  · cases h
  · cases tag
    · cases hd : P2.decodePointPair width payload <;>
        simp [closedEvalInput, decodeClosedCiphertext, hd] at h
    · cases hd : decodeBundleOfWidth p.grid p.nu payload with
      | none => simp [closedEvalInput, decodeClosedCiphertext, hd] at h
      | some out =>
        have he : out = lanes := by simpa [closedEvalInput, decodeClosedCiphertext, hd] using h
        subst lanes
        exact closedSplitBundle_eq p hd

private def encodeClosedStages {p : Grid} (stages : List (ClosedStage p)) : ClosedStageWords :=
  stages.map (fun stage => stage.lanes.map Lane.word)

private theorem encodeClosedStages_append {p : Grid} (prior : List (ClosedStage p))
    (record : List Bool) (lanes : List (Lane p)) :
    encodeClosedStages (prior ++ [⟨record, lanes⟩]) =
      encodeClosedStages prior ++ [lanes.map Lane.word] := by
  simp only [encodeClosedStages, List.map_append, List.map_cons, List.map_nil]

private theorem closedPlanOperand_agrees (p : G.Params) {count width : ℕ}
    (key : ClosedEvalKey count width) (C : P2.BooleanCircuit) (cts : List (List Bool))
    (wire : ℕ) :
    (assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)).2.1[wire]?.getD
      (.inl (pointWords key.points)) =
      match closedEvalInput p key (cts[wire]?.getD []) with
      | .fresh pair => .inl (pointWords pair)
      | .evaluated _ => .inr ((cts[wire]?.getD []).drop 1) := by
  unfold assembleClosedEvalPlan
  simp only [List.getElem?_map, closedEvalKeyWords, levelledOutputWidth]
  cases h : cts[wire]? with
  | none => simp [closedEvalInput, decodeClosedCiphertext]
  | some word =>
    simp only [Option.map_some, Option.getD_some]
    exact closedOperandCode_agrees p key word

private theorem closedReplayOperand_agrees (p : G.Params) {count width : ℕ}
    (key : ClosedEvalKey count width) (C : P2.BooleanCircuit) (cts : List (List Bool))
    (hArity : C.1 = cts.length) (prior : List (ClosedStage p.grid)) (wire : ℕ) :
    closedReplayOperand p (assembleClosedEvalPlan
      (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)) (encodeClosedStages prior) wire =
      (closedOperandBundle (fun i => closedEvalInput p key (cts[i]?.getD []))
        (closedGates C (fun i => (closedEvalInput p key (cts[i.val]?.getD [])).isFresh)) prior wire).map Lane.word := by
  unfold closedReplayOperand closedOperandBundle
  simp only [encodeClosedStages, List.getElem?_map, assembleClosedEvalPlan_gates p key C cts hArity,
    G.levelledOutputWidth]
  generalize he : prior[(closedGates C
    (fun i => (closedEvalInput p key (cts[i.val]?.getD [])).isFresh)).findIdx
      (fun gate => gate.wire == wire)]? = stage
  cases stage with
  | some stage => rfl
  | none =>
    have h := closedPlanOperand_agrees p key C cts wire
    have hpoints :
        (assembleClosedEvalPlan (width, p.nu * laneWidth p.grid, closedEvalKeyWords key, C, cts)).2.2.1 =
          pointWords key.points := rfl
    rw [hpoints]
    simp only [G.levelledOutputWidth] at h
    rw [h]
    cases hi : closedEvalInput p key (cts[wire]?.getD []) with
    | fresh pair => rfl
    | evaluated lanes => exact closedSplitBundle_of_eval p key hi


private theorem closedPlanPoints (p : G.Params) {count width : ℕ}
    (key : ClosedEvalKey count width) (C : P2.BooleanCircuit) (cts : List (List Bool)) :
    (assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)).2.2.1 =
      pointWords key.points := rfl

private theorem closedPlanPairs (p : G.Params) {count width : ℕ}
    (key : ClosedEvalKey count width) (C : P2.BooleanCircuit) (cts : List (List Bool)) :
    ((assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)).2.2.2.map
      fun pair => pair.1 ++ pair.2) = List.ofFn (fun i => P2.rawPointPairWord (key.pairs i)) := by
  simp only [assembleClosedEvalPlan, closedEvalKeyWords, List.ofFn_eq_map, List.map_map]
  rfl

private def closedInitialPayload {grid : Grid} {width : ℕ}
    (input : ClosedCiphertext grid width) : Option EvalLaneTracePayload :=
  match input with
  | .fresh pair => some (.inl (P2.rawPointPairWord pair))
  | .evaluated _ => none

private theorem branch_closedInitialReplay (grid : Grid) (order width J v capacity base : ℕ)
    (input : ClosedCiphertext grid width) :
    ProgramTrace.branch
      (fun i : Fin (evalLaneQubits grid width J v capacity) => base + i.val)
      (Lane.word <$> (match input with
        | .fresh pair => evalInitialLaneProgramIn grid order width J v capacity pair
        | .evaluated _ => pure (zeroLane grid))) =
      (closedInitialPayload input).elim (pure (zeroLane grid).word)
        (evalLaneTrace grid.b order width J v capacity base) := by
  cases input with
  | fresh pair =>
    exact branch_evalInitialLaneProgramIn grid order width J v capacity base pair
  | evaluated lanes =>
    change ProgramTrace.branch (fun i : Fin (evalLaneQubits grid width J v capacity) => base + i.val)
      (Lane.word <$> (pure (zeroLane grid) : P2.Program grid.b width _ (Lane grid))) = pure (zeroLane grid).word
    rw [map_pure, ProgramTrace.branch_pure]

private theorem closedStagePayload_initial (p : G.Params) (plan : ClosedEvalPlan)
    (words : ClosedStageWords) (wire : ℕ) {width : ℕ} (input : ClosedCiphertext p.grid width)
    (ciphertextWord : List Bool)
    (hinput : plan.2.1[wire]?.getD (.inl plan.2.2.1) =
      match input with
      | .fresh pair => .inl (pointWords pair)
      | .evaluated _ => .inr ciphertextWord) :
    closedStagePayload p plan words (.initial wire) = closedInitialPayload input := by
  unfold closedStagePayload
  dsimp only
  rw [hinput]
  cases input <;> rfl

private theorem closedStagePayload_identity (p : G.Params) (plan : ClosedEvalPlan)
    (words : ClosedStageWords) (wire operand : ℕ) (pairs : List (List Bool)) (bundle : List (List Bool))
    (hpairs : (plan.2.2.2.map fun pair => pair.1 ++ pair.2) = pairs)
    (hoperand : closedReplayOperand p plan words operand = bundle) :
    closedStagePayload p plan words (.identity wire operand) = some (.inr (pairs, .inl bundle)) :=
  congrArg₂ (fun ps bs => (some (.inr (ps, .inl bs)) : Option EvalLaneTracePayload)) hpairs hoperand

private theorem closedStagePayload_nand (p : G.Params) (plan : ClosedEvalPlan)
    (words : ClosedStageWords) (wire left right : ℕ) (pairs : List (List Bool))
    (lhs rhs : List (List Bool))
    (hpairs : (plan.2.2.2.map fun pair => pair.1 ++ pair.2) = pairs)
    (hleft : closedReplayOperand p plan words left = lhs)
    (hright : closedReplayOperand p plan words right = rhs) :
    closedStagePayload p plan words (.nand wire left right) = some (.inr (pairs, .inr (lhs, rhs))) :=
  congrArg₂ (fun ps (bs : List (List Bool) × List (List Bool)) => (some (.inr (ps, .inr bs)) : Option EvalLaneTracePayload)) hpairs
    (congrArg₂ Prod.mk hleft hright)

private theorem branch_closedGateReplay_of (p : G.Params) (hp : 1 ≤ p.b) (order width base : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width)
    (input : ℕ → ClosedCiphertext p.grid width) (gates : List ClosedGate)
    (prior : List (ClosedStage p.grid)) (plan : ClosedEvalPlan)
    (words : ClosedStageWords) (ciphertextWords : ℕ → List Bool)
    (hoperand : ∀ wire, closedReplayOperand p plan words wire =
      (closedOperandBundle input gates prior wire).map Lane.word)
    (hpairs : (plan.2.2.2.map fun pair => pair.1 ++ pair.2) =
      List.ofFn (fun i => P2.rawPointPairWord (key.pairs i)))
    (hinputs : ∀ wire, plan.2.1[wire]?.getD (.inl plan.2.2.1) =
      match input wire with
      | .fresh pair => .inl (pointWords pair)
      | .evaluated _ => .inr (ciphertextWords wire))
    (gate : ClosedGate) :
    ProgramTrace.branch (fun i => base + i.val) (Lane.word <$> closedGateLane p order width key input gates prior gate) =
      (closedStagePayload p plan words gate).elim (pure (zeroLane p.grid).word)
        (evalLaneTrace p.b order width p.J p.v (closedSelectionCapacity p gates.length) base) := by
  let capacity := closedSelectionCapacity p gates.length
  let render (payload : Option EvalLaneTracePayload) :=
    payload.elim (pure (zeroLane p.grid).word) (evalLaneTrace p.b order width p.J p.v capacity base)
  change _ = render (closedStagePayload p plan words gate)
  cases gate with
  | initial wire =>
    have hs := closedStagePayload_initial p plan words wire _ _ (hinputs wire)
    have ht := branch_closedInitialReplay p.grid order width p.J p.v capacity base (input wire)
    refine Eq.trans ?_ (congrArg render hs.symm)
    unfold closedGateLane
    dsimp only
    cases hi : input wire with
    | fresh pair =>
      rw [hi] at ht
      exact ht
    | evaluated lanes =>
      rw [hi] at ht
      exact ht
  | identity wire operand =>
    let bundle := closedOperandBundle input gates prior operand
    have ht := branch_evalGateLaneProgramIn p.grid hp order width p.J p.v capacity base key.pairs
      (.identity bundle)
    have hs := closedStagePayload_identity p plan words wire operand _ _ hpairs (hoperand operand)
    exact ht.trans (congrArg render hs.symm)
  | nand wire left right =>
    let lhs := closedOperandBundle input gates prior left
    let rhs := closedOperandBundle input gates prior right
    have ht := branch_evalGateLaneProgramIn p.grid hp order width p.J p.v capacity base key.pairs (.nand lhs rhs)
    have hs := closedStagePayload_nand p plan words wire left right _ _ _ hpairs (hoperand left) (hoperand right)
    exact ht.trans (congrArg render hs.symm)

private theorem branch_closedGateReplay (p : G.Params) (hp : 1 ≤ p.b) (order width base : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (C : P2.BooleanCircuit) (cts : List (List Bool))
    (hArity : C.1 = cts.length) (prior : List (ClosedStage p.grid)) (gate : ClosedGate) :
    let plan := assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)
    let input := fun i : ℕ => closedEvalInput p key (cts[i]?.getD [])
    let gates := closedGates C (fun i => (input i.val).isFresh)
    ProgramTrace.branch (fun i => base + i.val) (Lane.word <$> closedGateLane p order width key input gates prior gate) =
      (closedStagePayload p plan (encodeClosedStages prior) gate).elim (pure (zeroLane p.grid).word)
        (evalLaneTrace p.b order width p.J p.v (closedSelectionCapacity p gates.length) base) :=
  branch_closedGateReplay_of p hp order width base key
    (fun i => closedEvalInput p key (cts[i]?.getD [])) _ prior _ (encodeClosedStages prior)
    (fun wire => (cts[wire]?.getD []).drop 1) (closedReplayOperand_agrees p key C cts hArity prior)
    (closedPlanPairs p key C cts) (closedPlanOperand_agrees p key C cts) gate

private theorem branch_closedStageWords {b width n : ℕ} {grid : Grid}
    (wires : Fin n → ℕ) (slots : P2.Program b width n (List (Lane grid)))
    (prior : List (ClosedStage grid)) :
    encodeClosedStages <$> ProgramTrace.branch wires (do
      let out ← slots.recordOutcomes
      pure (prior ++ [⟨out.1, out.2⟩])) = (do
      let lanes ← List.map Lane.word <$> ProgramTrace.branch wires slots
      pure (encodeClosedStages prior ++ [lanes])) := by
  rw [ProgramTrace.branch_bind']
  simp only [ProgramTrace.branch_pure, map_bind, map_pure]
  rw [← GSecurityAlt.branch_recordOutcomes_snd wires slots, Functor.map_map, bind_map_left]
  apply congrArg (fun next => (ProgramTrace.branch wires slots.recordOutcomes).bind next)
  funext out
  simp only [encodeClosedStages_append]

private theorem renderClosedStage_gate (lam width order : ℕ)
    (data : ClosedEvalPlan) (prior : ClosedStageWords) (gates : List ClosedGate)
    (hg : data.1 = gates) (u : Fin gates.length) :
    let p := G.params lam
    renderClosedStage evalLaneTrace (lam, width, order, data) prior u.val = (do
      let lanes ← (List.range (closedLaneCount p u)).mapM (fun i =>
        (closedStagePayload p data prior (gates.get u)).elim
          (pure (zeroLane p.grid).word)
          (evalLaneTrace p.b order width p.J p.v (closedSelectionCapacity p gates.length)
            (closedSlotBase p width gates.length u.val i)))
      pure (prior ++ [lanes])) := by
  let p := G.params lam
  let atGates (gs : List ClosedGate) : CommandTrace ClosedStageWords := do
    let lanes ← (List.range (closedLaneCountAt p gs.length u.val)).mapM (fun i =>
      (closedStagePayload p data prior (gs[u.val]?.getD (.initial 0))).elim
        (pure (zeroLane p.grid).word)
        (evalLaneTrace p.b order width p.J p.v (closedSelectionCapacity p gs.length)
          (closedSlotBase p width gs.length u.val i)))
    pure (prior ++ [lanes])
  change atGates data.1 = _
  rw [show atGates data.1 = atGates gates from congrArg atGates hg]
  unfold atGates
  rw [closedLaneCountAt_eq p u, List.getElem?_eq_getElem u.isLt, Option.getD_some]
  rfl

private theorem branch_closedStageReplay (lam order width : ℕ)
    (key : ClosedEvalKey (G.params lam).dictionaryList.length width)
    (C : P2.BooleanCircuit) (cts : List (List Bool)) (hArity : C.1 = cts.length)
    (prior : List (ClosedStage (G.params lam).grid))
    (u : Fin (closedGates C (fun i => (closedEvalInput (G.params lam) key (cts[i.val]?.getD [])).isFresh)).length) :
    let p := G.params lam
    let plan := assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)
    let input := fun i : ℕ => closedEvalInput p key (cts[i]?.getD [])
    let gates := closedGates C (fun i => (input i.val).isFresh)
    encodeClosedStages <$> ProgramTrace.branch Fin.val (closedStageStep p order width key input gates prior u) =
      renderClosedStage evalLaneTrace (lam, width, order, plan) (encodeClosedStages prior) u.val := by
  let p := G.params lam
  let input := fun i : ℕ => closedEvalInput p key (cts[i]?.getD [])
  let gates := closedGates C (fun i => (input i.val).isFresh)
  let count := closedLaneCount p u
  let plan := assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)
  have hp : 1 ≤ p.b := by
    change 1 ≤ 2 ^ (p.e * max 4 (ceilSqrt p.e)) + 8
    exact (show 1 ≤ 8 by decide).trans (Nat.le_add_left _ _)
  have hg : plan.1 = gates := assembleClosedEvalPlan_gates p key C cts hArity
  let lane := closedGateLane p order width key input gates prior (gates.get u)
  let slots := closedBundleProgram p order width key input gates prior u
  let replay (base : ℕ) :=
    (closedStagePayload p plan (encodeClosedStages prior) (gates.get u)).elim
      (pure (zeroLane p.grid).word)
      (evalLaneTrace p.b order width p.J p.v (closedSelectionCapacity p gates.length) base)
  have hslot : List.map Lane.word <$> ProgramTrace.branch Fin.val slots =
      (List.range count).mapM (fun i => replay (closedSlotBase p width gates.length u.val i)) :=
    branch_closedBundleReplay p width gates.length u lane replay
      (fun base => branch_closedGateReplay p hp order width base key C cts hArity prior (gates.get u))
  have h := branch_closedStageWords Fin.val slots prior
  rw [hslot] at h
  change encodeClosedStages <$> ProgramTrace.branch Fin.val (closedStageStep p order width key input gates prior u) =
    renderClosedStage evalLaneTrace (lam, width, order, plan) (encodeClosedStages prior) u.val
  rw [renderClosedStage_gate lam width order plan (encodeClosedStages prior) gates hg u]
  exact h

private theorem trace_fold_closed {α β ι : Type} (f : α → β)
    (first : α → ι → CommandTrace α) (second : β → ι → CommandTrace β)
    (agrees : ∀ a i, f <$> first a i = second (f a) i) (indices : List ι) (a : α) :
    f <$> indices.foldlM first a = indices.foldlM second (f a) := by
  induction indices generalizing a with
  | nil => rfl
  | cons i indices ih =>
    rw [List.foldlM_cons, List.foldlM_cons, map_bind, ← agrees a i, bind_map_left]
    apply congrArg (fun k => first a i >>= k)
    funext x
    exact ih x

private theorem closedDelivered_words (p : G.Params) (stages : List (ClosedStage p.grid)) :
    (encodeClosedStages stages).getLast?.elim (closedEvalFallback p) (fun bundle => true :: bundle.flatten) =
      closedDelivered p stages := by
  simp only [encodeClosedStages, List.getLast?_map, closedDelivered]
  cases stages.getLast? <;> rfl

/-- Replay the native closed program with the stage records erased from the controller state. -/
theorem renderClosedStages_eq (lam order width : ℕ)
    (key : ClosedEvalKey (G.params lam).dictionaryList.length width)
    (C : P2.BooleanCircuit) (cts : List (List Bool)) (hArity : C.1 = cts.length) :
    renderClosedStages evalLaneTrace
      (lam, width, order, assembleClosedEvalPlan
        (width, levelledOutputWidth (G.params lam), closedEvalKeyWords key, C, cts)) =
      ProgramTrace.branch Fin.val (closedDelivered (G.params lam) <$>
        (closedStages (G.params lam) order width C key cts).program) := by
  let p := G.params lam
  let input := fun i : ℕ => closedEvalInput p key (cts[i]?.getD [])
  let gates := closedGates C (fun i => (input i.val).isFresh)
  let data := assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)
  let plan : ClosedReplayPlan := (lam, width, order, data)
  have hg : data.1 = gates := assembleClosedEvalPlan_gates p key C cts hArity
  unfold renderClosedStages
  rw [closedStages_as_fold]
  change _ = ProgramTrace.branch Fin.val (closedDelivered p <$> (List.finRange gates.length).foldlM
    (closedStageStep p order width key input gates) [])
  rw [ProgramTrace.branch_map, ProgramTrace.branch_foldlM]
  change _ = closedDelivered p <$> (List.finRange gates.length).foldlM
    (fun prior u => ProgramTrace.branch Fin.val (closedStageStep p order width key input gates prior u)) []
  let out : ClosedStageWords → List Bool :=
    fun prior => prior.getLast?.elim (closedEvalFallback p) (fun bundle => true :: bundle.flatten)
  have hout := funext (closedDelivered_words p)
  rw [← hout]
  change _ = (fun stages => out (encodeClosedStages stages)) <$> (List.finRange gates.length).foldlM _ []
  rw [← Functor.map_map]
  rw [trace_fold_closed encodeClosedStages _
    (fun (prior : ClosedStageWords) (u : Fin gates.length) => renderClosedStage evalLaneTrace plan prior u.val)
    (branch_closedStageReplay lam order width key C cts hArity)]
  simp only [← List.foldlM_map, List.map_coe_finRange_eq_range]
  rw [show (assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)).1.length =
    gates.length from congrArg List.length hg]
  simp only [bind_pure_comp]
  rfl


end LevelledHE.Lib.GClosed
end
