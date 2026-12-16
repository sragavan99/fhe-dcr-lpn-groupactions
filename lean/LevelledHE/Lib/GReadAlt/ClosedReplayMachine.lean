module

public import LevelledHE.Lib.GReadAlt.ClosedReplayPayload
public import LevelledHE.Lib.GReadAlt.EvalLaneSizes
public import LevelledHE.Lib.GReadAlt.TraceFold
import LevelledHE.Lib.GInfraAlt.LevelledEvalSizes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G Lib.GClosed Lib.GCycleAlt Lib.GSetupAlt
open CommandTrace (Remaining)
open Cslib.Encoding (length_delimit encList_append encList_singleton)

set_option maxHeartbeats 60000
set_option maxRecDepth 4096

private abbrev StageFields := (ClosedReplayPlan × ClosedStageWords) × ℕ
private abbrev encStageFields : StageFields ↪ List Bool :=
  encProd (encProd encClosedReplayPlan encClosedStageWords) encUnary

private def stagePositions (x : ClosedReplayPlan) : List ℕ :=
  List.range x.2.2.2.1.length

private theorem stagePositions_polyTime :
    ComputableInPolyTime stagePositions encClosedReplayPlan (encList encUnary) :=
  range.comp (length_list' (id' (encIn := encClosedReplayPlan)).snd'.snd'.snd'.fst')

private theorem stageCount_unary : ComputableInPolyTime (fun x : ClosedReplayPlan => x.2.2.2.1.length)
    encClosedReplayPlan encUnary :=
  length_list' (id' (encIn := encClosedReplayPlan)).snd'.snd'.snd'.fst'

private def stageLanePositions (x : StageFields) : List ℕ :=
  List.range (closedLaneCountAt (G.params x.1.1.1) x.1.1.2.2.2.1.length x.2)

private theorem stageLanePositions_polyTime :
    ComputableInPolyTime stageLanePositions encStageFields (encList encUnary) := by
  have hx := fst (encProd encClosedReplayPlan encClosedStageWords) encUnary
  have hu := snd (encProd encClosedReplayPlan encClosedStageWords) encUnary
  have ha := hx.fst'.fst'.prod ((stageCount_unary.comp hx.fst').prod hu)
  exact range.comp (closedLaneCountAt_unary.comp ha)

private def lanePayload (x : StageFields) : Option EvalLaneTracePayload :=
  let (plan, prior) := x.1
  closedStagePayload (G.params plan.1) plan.2.2.2 prior (plan.2.2.2.1.getD x.2 (.initial 0))

private theorem lanePayload_polyTime : ComputableInPolyTime lanePayload encStageFields
    (encOption encEvalLaneTracePayload) := by
  have hx := fst (encProd encClosedReplayPlan encClosedStageWords) encUnary
  have hu := snd (encProd encClosedReplayPlan encClosedStageWords) encUnary
  have hd := hx.fst'.snd'.snd'.snd'
  have hg := listGetDWithInput hd.fst' hu (.initial 0)
  exact closedStagePayload_polyTime.comp (hx.fst'.fst'.prod (hd.prod (hx.snd'.prod hg)))

private abbrev LaneFields := StageFields × ℕ
private abbrev encLaneFields : LaneFields ↪ List Bool := encProd encStageFields encUnary

private def lanePlan (x : LaneFields) : ClosedReplayPlan := x.1.1.1

private def laneBaseInput (x : LaneFields) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let plan := lanePlan x
  (plan.1, plan.2.1, plan.2.2.2.1.length, x.1.2, x.2)

private def laneBaseFromFields (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  closedSlotBase (G.params x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

private def laneContextWith (b J v : ℕ → ℕ) (cap : ℕ × ℕ → ℕ)
    (base : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ) (x : LaneFields) : EvalLaneContext :=
  let plan := lanePlan x
  let lam := fun y : LaneFields => (lanePlan y).1
  ((b ∘ lam) x, plan.2.2.1, plan.2.1, (J ∘ lam) x, (v ∘ lam) x,
    (cap ∘ fun y : LaneFields =>
      ((lanePlan y).1, ((fun p : ClosedReplayPlan => p.2.2.2.1.length) ∘ lanePlan) y)) x,
    ((fun n : ℕ => n) ∘ (base ∘ laneBaseInput)) x)

private def laneContext : LaneFields → EvalLaneContext :=
  laneContextWith (fun l => (G.params l).b) (fun l => (G.params l).J)
    (fun l => (G.params l).v) (fun y => closedSelectionCapacity (G.params y.1) y.2)
    laneBaseFromFields

private theorem laneContext_polyTime : ComputableInPolyTime laneContext encLaneFields encEvalLaneContext := by
  have hx := fst encStageFields encUnary
  have hp : ComputableInPolyTime lanePlan encLaneFields encClosedReplayPlan := hx.fst'.fst'
  have hlam := hp.fst'
  have hcount := stageCount_unary.comp hp
  have hb := params_b_unary.comp hlam
  have hJ := Lib.GInfraAlt.evalParameterJ_polyTime.comp hlam
  have hv := Lib.GInfraAlt.evalV_polyTime.comp hlam
  have hn := closedSelectionCapacity_unary.comp (hlam.prod hcount)
  have hi := snd encStageFields encUnary
  have hfields : ComputableInPolyTime laneBaseInput encLaneFields
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) :=
    hlam.prod (hp.snd'.fst'.prod (hcount.prod (hx.snd'.prod hi)))
  have rawBase : ComputableInPolyTime laneBaseFromFields
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) encUnary :=
    closedSlotBase_unary
  have hbase := unary_to_binary.comp (rawBase.comp hfields)
  unfold laneContext laneContextWith
  exact hb.prod (hp.snd'.snd'.fst'.prod (hp.snd'.fst'.prod
    (hJ.prod (hv.prod (hn.prod hbase)))))

private def packLaneArgs (x : EvalLaneContext × EvalLaneTracePayload) : EvalLaneTraceArgs :=
  let c := x.1
  (c.b, c.order, c.width, c.J, c.v, c.capacity, c.base, x.2)

private theorem packLaneArgs_polyTime : ComputableInPolyTime packLaneArgs
    (encProd encEvalLaneContext encEvalLaneTracePayload) encEvalLaneTraceArgs := by
  have h := fst encEvalLaneContext encEvalLaneTracePayload
  have hp := snd encEvalLaneContext encEvalLaneTracePayload
  have htail := h.snd'.snd'.snd'.snd'.snd'
  exact h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod (h.snd'.snd'.snd'.fst'.prod
    (h.snd'.snd'.snd'.snd'.fst'.prod (htail.fst'.prod (htail.snd'.prod hp))))))

private def replayLaneContext (x : EvalLaneContext × EvalLaneTracePayload) : CommandTrace (List Bool) :=
  let c := x.1
  evalLaneTrace c.b c.order c.width c.J c.v c.capacity c.base x.2

private theorem replayLaneContext_polyTime : TracePolyTime replayLaneContext
    (encProd encEvalLaneContext encEvalLaneTracePayload) encBits := by
  have h := TracePolyTime.comp evalLaneTrace_polyTime packLaneArgs_polyTime
  exact h.of_eq fun _ => rfl

private def laneTraceFrom (c : EvalLaneContext) (payload : Option EvalLaneTracePayload) :
    CommandTrace (List Bool) :=
  payload.elim (CommandTrace.pure (zeroLane ⟨c.b⟩).word) (fun p => replayLaneContext (c, p))

private theorem laneTraceFrom_polyTime {A : Type} {e : A ↪ List Bool}
    {c : A → EvalLaneContext} {payload : A → Option EvalLaneTracePayload}
    (hc : ComputableInPolyTime c e encEvalLaneContext)
    (hp : ComputableInPolyTime payload e (encOption encEvalLaneTracePayload)) :
    TracePolyTime (fun x => laneTraceFrom (c x) (payload x)) e encBits := by
  have hzero := TracePolyTime.pure (zeroLaneWord_polyTime.comp hc.fst')
  have ha := hc.comp (fst e encEvalLaneTracePayload)
  have hy := TracePolyTime.comp replayLaneContext_polyTime (ha.prod (snd e encEvalLaneTracePayload))
  have h := TracePolyTime.optionElim hp hzero hy
  exact h.of_eq fun _ => rfl

private def laneTraceAt (x : StageFields) (i : ℕ) : CommandTrace (List Bool) :=
  laneTraceFrom (laneContext (x, i)) (lanePayload x)

private theorem laneTraceAt_polyTime : TracePolyTime
    (fun x : StageFields × ℕ => laneTraceAt x.1 x.2) encLaneFields encBits := by
  have h := laneTraceFrom_polyTime laneContext_polyTime (lanePayload_polyTime.comp (fst encStageFields encUnary))
  unfold laneTraceAt
  exact h

private theorem laneTraceAt_remaining (x : StageFields) (i : ℕ) :
    Remaining (laneTraceAt x i) := by
  unfold laneTraceAt laneTraceFrom replayLaneContext
  cases lanePayload x with
  | none => exact CommandTrace.remaining_pure _
  | some p => exact evalLaneTrace_remaining _ _ _ _ _ _ _ p

private theorem laneTraceAt_word_length (x : StageFields) (i : ℕ) (history : List Bool) :
    (laneTraceAt x i history).2.1.length = laneWidth (G.params x.1.1.1).grid := by
  unfold laneTraceAt laneTraceFrom replayLaneContext
  cases lanePayload x with
  | none => exact Lib.GLevelled.lane_word_length _
  | some p => exact evalLaneTrace_word_length _ _ _ _ _ _ _ p history

private theorem mapM_trace_shape {α β : Type} (f : α → CommandTrace β) (xs : List α)
    (size : β → ℕ) (k : ℕ) (hwidth : ∀ a h, size (f a h).2.1 = k) (history : List Bool) :
    let out := (xs.mapM f history).2.1
    out.length = xs.length ∧ ∀ item ∈ out, size item = k := by
  induction xs generalizing history with
  | nil => simp [pure, CommandTrace.pure]
  | cons a xs ih =>
    rw [List.mapM_cons]
    let first := f a history
    let tail := xs.mapM f first.2.2
    change (first.2.1 :: tail.2.1).length = (a :: xs).length ∧
      ∀ item ∈ first.2.1 :: tail.2.1, size item = k
    obtain ⟨hlen, hall⟩ := ih first.2.2
    exact ⟨congrArg Nat.succ hlen, fun item hitem =>
      (List.mem_cons.mp hitem).elim (fun eq => eq ▸ hwidth a history) (hall item)⟩

private abbrev laneWidthAtLam (lam : ℕ) : ℕ := laneWidth (G.params lam).grid

private theorem laneWidthAtLam_unary : ComputableInPolyTime laneWidthAtLam encUnary encUnary := by
  unfold laneWidthAtLam Params.grid
  exact laneWidth_unary.comp params_b_unary

private abbrev encGrowthFields := encProd encUnary encUnary

private def growthFromFields (x : ℕ × ℕ) : ℕ :=
  2 * (x.1 * (2 * x.2 + 3)) + 1

private theorem growthFromFields_unary :
    ComputableInPolyTime growthFromFields encGrowthFields encUnary :=
  unary_add' (unary_mul' (const 2) (unary_mul' (fst encUnary encUnary)
    (unary_add' (unary_mul' (const 2) (snd encUnary encUnary)) (const 3)))) (const 1)

private def stageGrowthWith (cap : ℕ × ℕ → ℕ) (width : ℕ → ℕ)
    (plan : ClosedReplayPlan) : ℕ :=
  growthFromFields (cap (plan.1, plan.2.2.2.1.length), width plan.1)

private theorem stageGrowthWith_unary {cap : ℕ × ℕ → ℕ} {width : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap (encProd encUnary encUnary) encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime (stageGrowthWith cap width) encClosedReplayPlan encUnary := by
  have hlam := (id' (encIn := encClosedReplayPlan)).fst'
  exact growthFromFields_unary.comp ((hcap.comp (hlam.prod stageCount_unary)).prod
    (hwidth.comp hlam))

private def stageGrowth : ClosedReplayPlan → ℕ :=
  stageGrowthWith (fun x => closedLaneCapacity (G.params x.1) x.2) laneWidthAtLam

private theorem stageGrowth_unary : ComputableInPolyTime stageGrowth encClosedReplayPlan encUnary :=
  stageGrowthWith_unary closedLaneCapacity_unary laneWidthAtLam_unary

private theorem encStageAppend_length_le (prior : ClosedStageWords) (bundle : List (List Bool))
    (cap width : ℕ) (hc : bundle.length ≤ cap)
    (hw : ∀ lane ∈ bundle, lane.length = width) :
    (encClosedStageWords (prior ++ [bundle])).length ≤
      (encClosedStageWords prior).length + growthFromFields (cap, width) := by
  have hlen := length_encList_le encBits bundle (b := width) fun lane hlane => by
    rw [encBits_apply, hw lane hlane]
  have hmul := hlen.trans (Nat.mul_le_mul hc (show 2 * width + 1 ≤ 2 * width + 3 by omega))
  simp only [encClosedStageWords, encLaneWords, encList_append, encList_singleton,
    List.length_append, length_delimit, growthFromFields]
  omega

private def nativeLaneTraceAt (x : StageFields) (i : ℕ) : CommandTrace (List Bool) :=
  let plan := x.1.1
  let p := G.params plan.1
  let count := plan.2.2.2.1.length
  (lanePayload x).elim (pure (zeroLane p.grid).word)
    (evalLaneTrace p.b plan.2.2.1 plan.2.1 p.J p.v
      (closedSelectionCapacity p count) (closedSlotBase p plan.2.1 count x.2 i))

private theorem laneTraceFrom_fields (b order width J v capacity base : ℕ)
    (payload : Option EvalLaneTracePayload) :
    laneTraceFrom (b, order, width, J, v, capacity, base) payload =
      payload.elim (CommandTrace.pure (zeroLane (Grid.mk b)).word)
        (evalLaneTrace b order width J v capacity base) := rfl

private theorem laneContextWith_eq_fields (b J v : ℕ → ℕ) (cap : ℕ → ℕ → ℕ)
    (base : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (x : StageFields) (i : ℕ) :
    let plan := x.1.1
    let count := plan.2.2.2.1.length
    laneContextWith b J v (fun y => cap y.1 y.2)
      (fun y => base y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (x, i) =
      (b plan.1, plan.2.2.1, plan.2.1, J plan.1, v plan.1, cap plan.1 count,
        base plan.1 plan.2.1 count x.2 i) := rfl

private theorem laneContext_eq_fields (x : StageFields) (i : ℕ) :
    let plan := x.1.1
    let p := G.params plan.1
    let count := plan.2.2.2.1.length
    laneContext (x, i) =
      (p.b, plan.2.2.1, plan.2.1, p.J, p.v, closedSelectionCapacity p count,
        closedSlotBase p plan.2.1 count x.2 i) :=
  laneContextWith_eq_fields (fun l => (G.params l).b) (fun l => (G.params l).J)
    (fun l => (G.params l).v) (fun l => closedSelectionCapacity (G.params l))
    (fun l => closedSlotBase (G.params l)) x i

private theorem laneTraceAt_eq_native (x : StageFields) (i : ℕ) :
    laneTraceAt x i = nativeLaneTraceAt x i := by
  unfold laneTraceAt nativeLaneTraceAt
  rw [laneContext_eq_fields]
  exact laneTraceFrom_fields _ _ _ _ _ _ _ _

private theorem renderClosedStage_bind_native (plan : ClosedReplayPlan) (prior : ClosedStageWords)
    (u : ℕ) :
    renderClosedStage evalLaneTrace plan prior u =
      ((stageLanePositions ((plan, prior), u)).mapM (nativeLaneTraceAt ((plan, prior), u))).bind
        (fun bundle => CommandTrace.pure (prior ++ [bundle])) := rfl

private theorem renderClosedStage_bind_eq (plan : ClosedReplayPlan) (prior : ClosedStageWords)
    (u : ℕ) :
    renderClosedStage evalLaneTrace plan prior u =
      ((stageLanePositions ((plan, prior), u)).mapM (laneTraceAt ((plan, prior), u))).bind
        (fun bundle => CommandTrace.pure (prior ++ [bundle])) := by
  rw [renderClosedStage_bind_native]
  have hlane := funext (laneTraceAt_eq_native ((plan, prior), u))
  rw [hlane]

private theorem stageAppendTrace_bound (p : Params) (stages u width : ℕ)
    (prior : ClosedStageWords) (f : ℕ → CommandTrace (List Bool))
    (hw : ∀ i h, (f i h).2.1.length = width) (history : List Bool) :
    (encClosedStageWords
      ((((List.range (closedLaneCountAt p stages u)).mapM f).bind
        (fun bundle => CommandTrace.pure (prior ++ [bundle]))) history).2.1).length ≤
      (encClosedStageWords prior).length +
        growthFromFields (closedLaneCapacity p stages, width) := by
  let indices := List.range (closedLaneCountAt p stages u)
  let out := indices.mapM f history
  change (encClosedStageWords (prior ++ [out.2.1])).length ≤ _
  have hshape := mapM_trace_shape f indices List.length _ hw history
  have hcount : out.2.1.length ≤ closedLaneCapacity p stages := by
    rw [show out.2.1.length = indices.length from hshape.1]
    simp only [indices, List.length_range, closedLaneCountAt, closedLaneCapacity]
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact encStageAppend_length_le prior out.2.1 _ _ hcount hshape.2

private theorem stageGrowth_bound (plan : ClosedReplayPlan) (prior : ClosedStageWords)
    (u : ℕ) (history : List Bool) :
    (encClosedStageWords (renderClosedStage evalLaneTrace plan prior u history).2.1).length ≤
      (encClosedStageWords prior).length + stageGrowth plan := by
  rw [renderClosedStage_bind_eq]
  exact stageAppendTrace_bound (G.params plan.1) plan.2.2.2.1.length u (laneWidthAtLam plan.1) prior
    (laneTraceAt ((plan, prior), u)) (laneTraceAt_word_length ((plan, prior), u)) history

private theorem renderClosedStage_polyTime : TracePolyTime
    (fun x : (ClosedReplayPlan × ClosedStageWords) × ℕ => renderClosedStage evalLaneTrace x.1.1 x.1.2 x.2)
    encStageFields encClosedStageWords := by
  have hbundle : TracePolyTime (fun x => (stageLanePositions x).mapM (laneTraceAt x))
      encStageFields encLaneWords :=
    TracePolyTime.mapM (id' (encIn := encStageFields)) stageLanePositions_polyTime
      laneTraceAt_polyTime laneTraceAt_remaining
  have hx := fst encStageFields encLaneWords
  have hprior := hx.fst'.snd'
  have hb := snd encStageFields encLaneWords
  have happend := listAppend' hprior (cons' hb (const []))
  have h := hbundle.bind (body := fun x bundle => CommandTrace.pure (x.1.2 ++ [bundle]))
    (TracePolyTime.pure happend)
  exact h.of_eq fun x => renderClosedStage_bind_eq x.1.1 x.1.2 x.2

theorem renderClosedStage_remaining (plan : ClosedReplayPlan) (prior : ClosedStageWords) (u : ℕ) :
    Remaining (renderClosedStage evalLaneTrace plan prior u) := by
  rw [renderClosedStage_bind_eq]
  exact (Remaining.mapM (laneTraceAt_remaining ((plan, prior), u)) (stageLanePositions ((plan, prior), u))).bind
    (fun _ => CommandTrace.remaining_pure _)

private theorem closedStageFold_polyTime : TracePolyTime
    (fun x => (stagePositions x).foldlM (renderClosedStage evalLaneTrace x) []) encClosedReplayPlan encClosedStageWords := by
  have hg := stageGrowth_unary.polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hg
  exact traceFoldlM_of_valueGrowth id' stagePositions_polyTime (const [])
    renderClosedStage_polyTime hg (fun x a i h _ => stageGrowth_bound x a i h)
    (fun x a i _ => renderClosedStage_remaining x a i)


private def closedReplayOutput (x : ClosedReplayPlan × ClosedStageWords) : List Bool :=
  x.2.getLast?.elim (closedEvalFallback (G.params x.1.1)) (fun bundle => true :: bundle.flatten)

private theorem closedLastBundle_polyTime {A : Type} {encA : A ↪ List Bool}
    {stages : A → ClosedStageWords}
    (hStages : ComputableInPolyTime stages encA encClosedStageWords) :
    ComputableInPolyTime (fun x => (stages x).getLast?) encA (encSilentOption encLaneWords) := by
  have hlast := listGetElem?_binary_with hStages
    (unary_to_binary.comp (unary_sub' (length_list' hStages) (const 1)))
  exact hlast.of_enc_eq fun x => congrArg (encSilentOption encLaneWords)
    (List.getLast?_eq_getElem? (l := stages x))

private theorem prependTrue_polyTime {A : Type} {encA : A ↪ List Bool} {f : A → List Bool}
    (hf : ComputableInPolyTime f encA encBits) :
    ComputableInPolyTime (fun x => true :: f x) encA encBits :=
  (bitsAppend (const [true]) hf).of_enc_eq fun _ => rfl

private def fallbackAtWidth (n : ℕ) : List Bool := true :: List.replicate n false

private theorem fallbackAtWidth_polyTime : ComputableInPolyTime fallbackAtWidth encUnary encBits :=
  prependTrue_polyTime (bitsReplicate false)

private theorem fallbackAtWidth_eq (p : Params) :
    fallbackAtWidth (levelledOutputWidth p) = closedEvalFallback p := rfl

private theorem closedFallback_polyTime :
    ComputableInPolyTime (fun lam => closedEvalFallback (G.params lam)) encUnary encBits := by
  exact (fallbackAtWidth_polyTime.comp levelledOutputWidth_unary).of_enc_eq fun lam =>
    congrArg encBits (fallbackAtWidth_eq (G.params lam)).symm

private theorem closedReplayOutput_polyTime :
    ComputableInPolyTime closedReplayOutput (encProd encClosedReplayPlan encClosedStageWords) encBits := by
  let ei := encProd encClosedReplayPlan encClosedStageWords
  have hp := (fst encClosedReplayPlan encClosedStageWords).fst'
  have hlast := closedLastBundle_polyTime (snd encClosedReplayPlan encClosedStageWords)
  have hzero := closedFallback_polyTime.comp hp
  have hout := prependTrue_polyTime (bitsFlatten (snd ei encLaneWords))
  exact optionElimWithInput (body := fun _ bundle => true :: bundle.flatten) hlast hzero hout

/-- Replay every placed lane in the closed evaluator and encode the delivered bundle. -/
theorem renderClosedStages_polyTime :
    TracePolyTime (Lib.GClosed.renderClosedStages evalLaneTrace) encClosedReplayPlan encBits := by
  exact closedStageFold_polyTime.bind
    (body := fun x bundles => CommandTrace.pure (closedReplayOutput (x, bundles)))
    (TracePolyTime.pure closedReplayOutput_polyTime)

end LevelledHE.Lib.GReadAlt
end
