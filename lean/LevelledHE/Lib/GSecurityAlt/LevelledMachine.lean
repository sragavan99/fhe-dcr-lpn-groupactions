module

public import LevelledHE.Lib.GSecurityAlt.LevelledControl
import LevelledHE.Lib.GSetupAlt.BundleMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open G Cslib Turing.MultiTapeTM ComputableInPolyTime Lib.GSetupAlt
open Lib.GReadAlt (fairNatTrace fairNatTrace_polyTime)
open Cslib.Encoding (length_encProd)

abbrev encLevelledLaneWords := encList encBits
abbrev encLevelledLaneOperands := encSum encLevelledLaneWords
  (encProd encLevelledLaneWords encLevelledLaneWords)
abbrev encLevelledLaneRequest : LevelledLaneRequest ↪ List Bool :=
  encSum encBits (encProd encLevelledLaneWords encLevelledLaneOperands)
abbrev encCompletedBundleWords : CompletedBundleWords ↪ List Bool := encList encLevelledLaneWords
abbrev encLaneRendererInput := encProd (encProd encLevelledControlData encNat) encLevelledLaneRequest

structure LaneRendererTimed (render : LaneRenderer) : Prop where
  polyTime : TracePolyTime (fun x => render x.1.1 x.1.2 x.2) encLaneRendererInput encBits
  remaining : ∀ cfg base request, CommandTrace.Remaining (render cfg base request)

private theorem controlFields_polyTime :
    ComputableInPolyTime LevelledControlData.fields encLevelledControlData encLevelledControlFields :=
  id'.of_enc_eq fun _ => rfl

private theorem controlWidth_polyTime :
    ComputableInPolyTime (fun cfg : LevelledControlData => laneWidth ⟨cfg.b⟩)
      encLevelledControlData encUnary :=
  laneWidth_unary.comp controlFields_polyTime.fst'

private abbrev encStageInput := encProd (encProd encLevelledControlData encCompletedBundleWords) encUnary

private theorem controlCount_polyTime :
    ComputableInPolyTime LevelledControlData.count encLevelledControlData encUnary :=
  controlFields_polyTime.snd'.snd'.snd'.snd'.snd'.fst'

private theorem controlSlotWidth_polyTime :
    ComputableInPolyTime LevelledControlData.slotWidth encLevelledControlData encUnary :=
  controlFields_polyTime.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'

private theorem controlDeliveries_polyTime :
    ComputableInPolyTime LevelledControlData.deliveries encLevelledControlData encUnary :=
  controlFields_polyTime.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'

private theorem controlOutputIndex_polyTime :
    ComputableInPolyTime LevelledControlData.outputIndex encLevelledControlData encUnary :=
  controlFields_polyTime.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'

private theorem controlNodes_polyTime :
    ComputableInPolyTime LevelledControlData.nodes encLevelledControlData (encList encLevelledControlNode) :=
  controlFields_polyTime.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'

private theorem controlBundle_polyTime :
    ComputableInPolyTime (fun x : (LevelledControlData × CompletedBundleWords) × ℕ =>
      controlBundle x.1.1 x.1.2 x.2)
      (encProd (encProd encLevelledControlData encCompletedBundleWords) encUnary) encLevelledLaneWords := by
  let enc := encProd encLevelledControlData encCompletedBundleWords
  have hx := fst enc encUnary
  have hw := controlWidth_polyTime.comp hx.fst'
  have hi := snd enc encUnary
  have hlookup := listGetDWithInput hx.snd' hi []
  have htake := listTakeWithInput hlookup (controlCount_polyTime.comp hx.fst')
  exact mapWith (bitsTakeWithInput (snd encUnary encBits) (fst encUnary encBits)) hw htake

private def controlRequest (cfg : LevelledControlData) (prior : CompletedBundleWords) (node : ℕ) :
    Option LevelledLaneRequest :=
  match cfg.nodes.getD node none with
  | none => none
  | some (.inl pair) => some (.inl pair)
  | some (.inr (row, .inl i)) => some (.inr (row, .inl (controlBundle cfg prior i)))
  | some (.inr (row, .inr (i, j))) =>
    some (.inr (row, .inr (controlBundle cfg prior i, controlBundle cfg prior j)))

private abbrev encRequest := encOption encLevelledLaneRequest

private theorem controlRequest_polyTime :
    ComputableInPolyTime (fun x : (LevelledControlData × CompletedBundleWords) × ℕ =>
      controlRequest x.1.1 x.1.2 x.2) encStageInput encRequest := by
  let encState := encProd encLevelledControlData encCompletedBundleWords
  let encIndices := encSum encUnary (encProd encUnary encUnary)
  let encRow := encProd encLevelledLaneWords encIndices
  let encValue := encSum encBits encRow
  have hs := fst encState encUnary
  have hn := snd encState encUnary
  have hlookup := listGetDWithInput (controlNodes_polyTime.comp hs.fst') hn none
  have hsome := optionSome encLevelledLaneRequest
  have hinitial := hsome.comp ((sumInl encBits (encProd encLevelledLaneWords encLevelledLaneOperands)).comp
    (snd encStageInput encBits))
  have hrow := snd encStageInput encRow
  have hrowState := (fst encStageInput encRow).fst'
  let encRowInput := encProd encStageInput encRow
  have hleft := (sumInl encLevelledLaneWords (encProd encLevelledLaneWords encLevelledLaneWords)).comp
    (controlBundle_polyTime.comp ((hrowState.comp (fst encRowInput encUnary)).prod
      (snd encRowInput encUnary)))
  let encPair := encProd encUnary encUnary
  have hp := fst encRowInput encPair
  have hi := snd encRowInput encPair
  have hb1 := controlBundle_polyTime.comp ((hrowState.comp hp).prod hi.fst')
  have hb2 := controlBundle_polyTime.comp ((hrowState.comp hp).prod hi.snd')
  have hright := (sumInr encLevelledLaneWords (encProd encLevelledLaneWords encLevelledLaneWords)).comp
    (hb1.prod hb2)
  let selectLeft (x : ((LevelledControlData × CompletedBundleWords) × ℕ) ×
      (List (List Bool) × LevelledOperands)) (i : ℕ) : List (List Bool) ⊕ (List (List Bool) × List (List Bool)) :=
    .inl (controlBundle x.1.1.1 x.1.1.2 i)
  let selectRight (x : ((LevelledControlData × CompletedBundleWords) × ℕ) ×
      (List (List Bool) × LevelledOperands)) (ij : ℕ × ℕ) : List (List Bool) ⊕ (List (List Bool) × List (List Bool)) :=
    .inr (controlBundle x.1.1.1 x.1.1.2 ij.1, controlBundle x.1.1.1 x.1.1.2 ij.2)
  have hoperands := sumElimWithInput (eg := encRowInput) (ed := encLevelledLaneOperands)
    (left := selectLeft) (right := selectRight) hrow.snd' hleft hright
  have hgate := hsome.comp ((sumInr encBits (encProd encLevelledLaneWords encLevelledLaneOperands)).comp
    (hrow.fst'.prod hoperands))
  let gate (x : (LevelledControlData × CompletedBundleWords) × ℕ)
      (row : List (List Bool) × LevelledOperands) : Option LevelledLaneRequest :=
    some (.inr (row.1, row.2.elim
      (fun i => .inl (controlBundle x.1.1 x.1.2 i))
      (fun ij => .inr (controlBundle x.1.1 x.1.2 ij.1, controlBundle x.1.1 x.1.2 ij.2))))
  have hcase := sumElimWithInput (eg := encProd encStageInput encValue) (ed := encRequest)
    (left := fun _ pair => some (Sum.inl pair)) (right := fun x row => gate x.1 row)
    (snd encStageInput encValue) (hinitial.comp
      ((fst (encProd encStageInput encValue) encBits).fst'.prod (snd _ _)))
      (hgate.comp ((fst (encProd encStageInput encValue) encRow).fst'.prod (snd _ _)))
  have h := optionElimWithInput (body := fun x node => node.elim (fun pair => some (.inl pair)) (gate x))
    hlookup (const (encOut := encRequest) none) hcase
  refine h.of_enc_eq ?_
  intro x
  simp only [controlRequest, Function.comp_apply]
  cases x.1.1.nodes.getD x.2 none with
  | none => rfl
  | some value =>
    rcases value with pair | ⟨row, i | ⟨i, j⟩⟩ <;> rfl

private def compactControlLane (render : LaneRenderer) (cfg : LevelledControlData)
    (node : ℕ) (request : Option LevelledLaneRequest) (lane : ℕ) : CommandTrace (List Bool) :=
  match request with
  | none => pure (List.replicate (laneWidth ⟨cfg.b⟩) false)
  | some req => render cfg ((node * cfg.count + lane) * cfg.slotWidth) req

private theorem compactControlLane_eq (render : LaneRenderer) (cfg : LevelledControlData)
    (prior : CompletedBundleWords) (node lane : ℕ) :
    compactControlLane render cfg node (controlRequest cfg prior node) lane =
    controlLane render cfg prior node lane := by
  unfold compactControlLane controlRequest controlLane
  cases cfg.nodes.getD node none with
  | none => rfl
  | some value => rcases value with pair | ⟨row, i | ⟨i, j⟩⟩ <;> rfl

private abbrev encCompactStage := encProd (encProd encLevelledControlData encUnary) encRequest

private theorem compactControlLane_polyTime (render : LaneRenderer) (hr : LaneRendererTimed render) :
    TracePolyTime (fun x : ((LevelledControlData × ℕ) × Option LevelledLaneRequest) × ℕ =>
      compactControlLane render x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encCompactStage encUnary) encBits := by
  let encArgs := encProd encCompactStage encUnary
  let encQuery := encProd encArgs encBits
  have hx := fst encArgs encBits
  have hcfg := hx.fst'.fst'.fst'
  have hop := hx.fst'.snd'
  have hnode := hx.fst'.fst'.snd'
  have hbase := unary_to_binary.comp (unary_mul'
    (unary_add' (unary_mul' hnode (controlCount_polyTime.comp hcfg)) hx.snd')
    (controlSlotWidth_polyTime.comp hcfg))
  have hz := (bitsReplicate false).comp (controlWidth_polyTime.comp hcfg)
  have hnone := (const (encOut := encCommandEvents) []).prod (hz.prod (snd encArgs encBits))
  have hf := fst encQuery encLevelledLaneRequest
  have hsome := ComputableInPolyTime.comp hr.polyTime
    ((((hcfg.prod hbase).comp hf).prod (snd encQuery encLevelledLaneRequest)).prod
      ((snd encArgs encBits).comp hf))
  let body (x : (((LevelledControlData × ℕ) × Option LevelledLaneRequest) × ℕ) × List Bool)
      (req : LevelledLaneRequest) : List CommandEvent × List Bool × List Bool :=
    let (((cfg, node), _), lane) := x.1
    render cfg ((node * cfg.count + lane) * cfg.slotWidth) req x.2
  refine (optionElimWithInput (body := body) hop hnone hsome).of_enc_eq ?_
  rintro ⟨⟨⟨⟨cfg, node⟩, opt⟩, lane⟩, history⟩
  cases opt <;> rfl

private theorem compactControlLane_remaining (render : LaneRenderer) (hr : LaneRendererTimed render)
    (cfg : LevelledControlData) (node : ℕ) (request : Option LevelledLaneRequest) (lane : ℕ) :
    CommandTrace.Remaining (compactControlLane render cfg node request lane) := by
  cases request with
  | none => exact CommandTrace.remaining_pure _
  | some req => exact hr.remaining _ _ _

private def compactControlStage (render : LaneRenderer) (cfg : LevelledControlData)
    (node : ℕ) (request : Option LevelledLaneRequest) : CommandTrace (List (List Bool)) :=
  (List.range cfg.count).mapM (compactControlLane render cfg node request)

private theorem compactControlStage_polyTime (render : LaneRenderer) (hr : LaneRendererTimed render) :
    TracePolyTime (fun x : (LevelledControlData × ℕ) × Option LevelledLaneRequest =>
      compactControlStage render x.1.1 x.1.2 x.2) encCompactStage encLevelledLaneWords :=
  TracePolyTime.mapM id'
    (range.comp (controlCount_polyTime.comp (fst (encProd encLevelledControlData encUnary) encRequest).fst'))
    (compactControlLane_polyTime render hr) (fun _ _ => compactControlLane_remaining render hr _ _ _ _)

private theorem controlStage_eq (render : LaneRenderer) (cfg : LevelledControlData)
    (prior : CompletedBundleWords) (node : ℕ) :
    controlStage render cfg prior node = (do
      let lanes ← compactControlStage render cfg node (controlRequest cfg prior node)
      pure (prior ++ [lanes])) := by
  unfold controlStage compactControlStage
  rw [funext (compactControlLane_eq render cfg prior node)]

private theorem controlStage_polyTime (render : LaneRenderer) (hr : LaneRendererTimed render) :
    TracePolyTime (fun x : (LevelledControlData × CompletedBundleWords) × ℕ =>
      controlStage render x.1.1 x.1.2 x.2) encStageInput encCompletedBundleWords := by
  have hs := fst (encProd encLevelledControlData encCompletedBundleWords) encUnary
  have hi := snd (encProd encLevelledControlData encCompletedBundleWords) encUnary
  have hcompact := (compactControlStage_polyTime render hr).comp
    ((hs.fst'.prod hi).prod controlRequest_polyTime)
  have hx := fst encStageInput encLevelledLaneWords
  have hy := snd encStageInput encLevelledLaneWords
  have happend := (listAppend encLevelledLaneWords).comp
    ((hs.snd'.comp hx).prod ((cons encLevelledLaneWords).comp (hy.prod (const []))))
  exact (hcompact.bind (TracePolyTime.pure happend)).of_eq (fun _ => controlStage_eq _ _ _ _)

private def bundleSize (cfg : LevelledControlData) : ℕ :=
  cfg.count * (2 * laneWidth ⟨cfg.b⟩ + 1)

private theorem controlBundle_size (cfg : LevelledControlData) (prior : CompletedBundleWords) (i : ℕ) :
    (encLevelledLaneWords (controlBundle cfg prior i)).length ≤ bundleSize cfg := by
  unfold controlBundle bundleSize
  apply length_encList_le_mul encBits
  · simp only [List.length_map, List.length_take]
    exact Nat.min_le_left _ _
  · intro word hword
    obtain ⟨src, _, rfl⟩ := List.mem_map.mp hword
    simp only [encBits_apply, List.length_take]
    exact Nat.min_le_left _ _

private theorem controlNode_size (cfg : LevelledControlData) (node : ℕ) :
    (encLevelledControlNode (cfg.nodes.getD node none)).length ≤ (encLevelledControlData cfg).length := by
  have hcfg : (encList encLevelledControlNode cfg.nodes).length ≤ (encLevelledControlData cfg).length := by
    change _ ≤ (encLevelledControlFields cfg.fields).length
    simp only [encLevelledControlFields, length_encProd, LevelledControlData.fields]
    omega
  by_cases hi : node < cfg.nodes.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact (length_le_encList_of_mem encLevelledControlNode (List.getElem_mem hi)).trans hcfg
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none]
    exact Nat.zero_le _

private theorem controlRequest_size (cfg : LevelledControlData) (prior : CompletedBundleWords) (node : ℕ) :
    (encRequest (controlRequest cfg prior node)).length ≤
      (encLevelledControlData cfg).length + 3 * bundleSize cfg + 3 := by
  have hs := controlNode_size cfg node
  unfold controlRequest
  cases h : cfg.nodes.getD node none with
  | none => exact Nat.zero_le _
  | some value =>
    rw [h] at hs
    rcases value with pair | ⟨row, i | ⟨i, j⟩⟩
    · exact hs.trans (by omega)
    · have hb := controlBundle_size cfg prior i
      simp only [encRequest, encLevelledLaneRequest, encLevelledLaneOperands, encLevelledLaneWords, encLevelledControlNode,
        encOption_some, encSum_inl, encSum_inr, List.length_cons, length_encProd] at hs ⊢
      dsimp only [encLevelledLaneWords] at hb
      omega
    · have hb1 := controlBundle_size cfg prior i
      have hb2 := controlBundle_size cfg prior j
      simp only [encRequest, encLevelledLaneRequest, encLevelledLaneOperands, encLevelledLaneWords, encLevelledControlNode,
        encOption_some, encSum_inr, List.length_cons, length_encProd] at hs ⊢
      dsimp only [encLevelledLaneWords] at hb1 hb2
      omega

private theorem controlStages_polyTime (render : LaneRenderer) (hr : LaneRendererTimed render) :
    TracePolyTime (fun cfg : LevelledControlData =>
      (List.range cfg.nodes.length).foldlM (controlStage render cfg) [])
      encLevelledControlData encCompletedBundleWords := by
  obtain ⟨c, d, hbound⟩ := (compactControlStage_polyTime render hr).polyBounded_length.exists_le
  let encIn := encProd encLevelledControlData encBits
  let size (x : LevelledControlData × List Bool) :=
    16 * ((encLevelledControlData x.1).length + x.1.nodes.length + bundleSize x.1 + x.2.length + 4)
  have hsize : PolyBounded (fun x => (encIn x).length) size := by
    have hcfg := fst encLevelledControlData encBits
    have hnodes := (length_list' (controlNodes_polyTime.comp hcfg)).polyBounded_length
    have hcount := (controlCount_polyTime.comp hcfg).polyBounded_length
    have hwidth := (controlWidth_polyTime.comp hcfg).polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hnodes hcount hwidth
    have hbundle : PolyBounded (fun x => (encIn x).length) (fun x => bundleSize x.1) :=
      hcount.mul (((PolyBounded.const 2).mul hwidth).add (PolyBounded.const 1))
    have hhistory := (snd encLevelledControlData encBits).polyBounded_length
    simp only [encBits_apply] at hhistory
    exact (PolyBounded.const 16).mul ((((hcfg.polyBounded_length.add hnodes).add hbundle).add
      hhistory).add (PolyBounded.const 4))
  let bound (x : LevelledControlData × List Bool) := c * (size x + 1) ^ d
  have hpoly : PolyBounded (fun x => (encIn x).length) bound :=
    (PolyBounded.const c).mul ((hsize.add (PolyBounded.const 1)).pow d)
  refine TracePolyTime.foldlM_withHistory id' (range.comp (length_list' controlNodes_polyTime))
    (const []) (controlStage_polyTime render hr) (growth := fun x => 2 * bound x + 1)
    (((PolyBounded.const 2).mul hpoly).add (PolyBounded.const 1)) ?_
  intro x prior node history hnode hhistory
  have hnode' := List.mem_range.mp hnode
  let request := controlRequest x.1 prior node
  let out := compactControlStage render x.1 node request history
  have hreq := controlRequest_size x.1 prior node
  have hinput : (encProd encCompactStage encBits (((x.1, node), request), history)).length ≤ size x := by
    change (encRequest request).length ≤ _ at hreq
    simp only [encCompactStage, length_encProd, encBits_apply, encUnary_apply, List.length_replicate, size]
    omega
  have hout := (hbound (((x.1, node), request), history)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hinput) _))
  change (encTraceResult encLevelledLaneWords out).length ≤ bound x at hout
  simp only [encTraceResult, length_encProd, encBits_apply] at hout
  have hremaining := CommandTrace.Remaining.mapM
    (compactControlLane_remaining render hr x.1 node request) (List.range x.1.count) history
  rw [controlStage_eq]
  change (encCommandEvents (out.1 ++ [])).length ≤ _ ∧
    (encCompletedBundleWords (prior ++ [out.2.1])).length ≤ (encCompletedBundleWords prior).length + _ ∧
    out.2.2.length ≤ history.length
  refine ⟨?_, ?_, hremaining⟩
  · rw [List.append_nil]
    omega
  · simp only [encCompletedBundleWords, Cslib.Encoding.encList_append, Cslib.Encoding.encList_cons,
      Cslib.Encoding.encList_nil, List.length_append, Cslib.Encoding.length_delimit, List.length_nil]
    omega

private theorem controlDelivery_polyTime :
    TracePolyTime (fun x : (LevelledControlData × CompletedBundleWords) × ℕ =>
      controlDelivery x.1.1 x.1.2 x.2) encStageInput encBits := by
  let encState := encProd encLevelledControlData encCompletedBundleWords
  have hs := fst encState encUnary
  have hi := snd encState encUnary
  have hd := hs.fst'
  have hc := controlCount_polyTime.comp hd
  have hn := length_list' (controlNodes_polyTime.comp hd)
  have hlog : ComputableInPolyTime (fun x : (LevelledControlData × CompletedBundleWords) × ℕ =>
      Nat.log2 x.1.1.count) encStageInput encUnary := by
    exact (unary_log_two.comp hc).of_enc_eq fun x => by
      simp only [Nat.log2_eq_log_two, Function.comp_apply]
  have hbase := unary_mul' (unary_mul' hn hc) (controlSlotWidth_polyTime.comp hd)
  have ht := fairNatTrace_polyTime.comp
    ((unary_to_binary.comp (unary_add' hbase (unary_mul' hi hlog))).prod hlog)
  let encDelivery := encProd encStageInput encNat
  have hx := fst encStageInput encNat
  have hj := snd encStageInput encNat
  have hcfg := hd.comp hx
  have hz := (bitsReplicate false).comp (controlWidth_polyTime.comp hcfg)
  have htest := binary_lt' hj ((unary_to_binary.comp hc).comp hx)
  have hbundle := listGetDWithInput (hs.snd'.comp hx) (controlOutputIndex_polyTime.comp hcfg) []
  have hlookup := listGetElem?_binary_with (encA := encBits) hbundle hj
  have hselect := optionElimWithInput (body := fun _ a => a) hlookup hz (snd encDelivery encBits)
  let deliverWord (x : ((LevelledControlData × CompletedBundleWords) × ℕ) × ℕ) :=
    let cfg := x.1.1.1
    let zero := List.replicate (laneWidth ⟨cfg.b⟩) false
    if x.2 < cfg.count then (x.1.1.2.getD cfg.outputIndex []).getD x.2 zero else zero
  have hword : ComputableInPolyTime deliverWord encDelivery encBits := by
    refine (ite' htest hselect hz).of_enc_eq ?_
    intro x
    simp only [deliverWord, Function.comp_apply, decide_eq_true_eq, List.getD_eq_getElem?_getD]
    cases (x.1.1.2[x.1.1.1.outputIndex]?.getD [])[x.2]? <;> rfl
  exact ht.bind (body := fun x i => CommandTrace.pure (deliverWord (x, i))) (TracePolyTime.pure hword)

private theorem controlDelivery_remaining (cfg : LevelledControlData) (prior : CompletedBundleWords)
    (i : ℕ) : CommandTrace.Remaining (controlDelivery cfg prior i) := by
  unfold controlDelivery
  apply CommandTrace.Remaining.bind _ (fun _ => CommandTrace.remaining_pure _)
  intro history
  change (history.drop (Nat.log2 cfg.count)).length ≤ history.length
  rw [List.length_drop]
  exact Nat.sub_le _ _

private theorem controlRun_polyTime (render : LaneRenderer) (hr : LaneRendererTimed render) :
    TracePolyTime (fun cfg : LevelledControlData => levelledControlTrace render (.inr cfg))
      encLevelledControlData encBits := by
  let encState := encProd encLevelledControlData encCompletedBundleWords
  have hdelivery : TracePolyTime (fun x : LevelledControlData × CompletedBundleWords =>
      (List.range x.1.deliveries).mapM (controlDelivery x.1 x.2)) encState encLevelledLaneWords :=
    TracePolyTime.mapM (encP := encState) (encI := encUnary) (encIn := encState) (encA := encBits)
      (par := fun x : LevelledControlData × CompletedBundleWords => x)
      (list := fun x => List.range x.1.deliveries)
      (step := fun x i => controlDelivery x.1 x.2 i) id'
      (range.comp (controlDeliveries_polyTime.comp (fst encLevelledControlData encCompletedBundleWords)))
      controlDelivery_polyTime (fun x i => controlDelivery_remaining x.1 x.2 i)
  have hflatten : ComputableInPolyTime List.flatten encLevelledLaneWords encBits :=
    (listToBits.comp ((flatten encBool).comp (map bitsToList))).of_enc_eq fun xs => by
      change encBits xs.flatten = encBits (List.map id xs).flatten
      rw [List.map_id]
  exact (controlStages_polyTime render hr).bindContext (hdelivery.map' hflatten)

theorem levelledControlTrace_polyTime (render : LaneRenderer) (hr : LaneRendererTimed render) :
    TracePolyTime (levelledControlTrace render) encLevelledControlPlan encBits := by
  let encQuery := encProd encLevelledControlPlan encBits
  have hin := fst encLevelledControlPlan encBits
  have hh := snd encLevelledControlPlan encBits
  have hleft := fst encQuery encBits
  have hright := fst encQuery encLevelledControlData
  have hbase : TracePolyTime (fun word : List Bool => CommandTrace.pure word) encBits encBits :=
    TracePolyTime.pure id'
  have h := sumElimWithInput
    (left := fun (x : LevelledControlPlan × List Bool) fallback => CommandTrace.pure fallback x.2)
    (right := fun (x : LevelledControlPlan × List Bool) cfg => levelledControlTrace render (.inr cfg) x.2) hin
    (ComputableInPolyTime.comp hbase ((snd encQuery encBits).prod (hh.comp hleft)))
    (ComputableInPolyTime.comp (controlRun_polyTime render hr)
      ((snd encQuery encLevelledControlData).prod (hh.comp hright)))
  refine h.of_enc_eq ?_
  rintro ⟨fallback | cfg, history⟩ <;> rfl

/-- The total typed replay machine uses polynomial time in the encoded plan and query. -/
theorem levelledControlCommand_polyTime (render : LaneRenderer) (hr : LaneRendererTimed render) :
    ComputableInPolyTime (fun x : LevelledControlPlan × ℕ × List Bool =>
      levelledControlCommand render x.1 x.2.1 x.2.2)
      (encProd encLevelledControlPlan (encProd encNat encBits)) (encOption encBits) := by
  have hp := fst encLevelledControlPlan (encProd encNat encBits)
  have hx := snd encLevelledControlPlan (encProd encNat encBits)
  have ht := ComputableInPolyTime.comp (levelledControlTrace_polyTime render hr) (hp.prod hx.snd')
  exact traceCommand_polyTime.comp (ht.fst'.prod (ht.snd'.fst'.prod (hx.fst'.prod (length_bits.comp hx.snd'))))

end LevelledHE.Lib.GSecurityAlt

end
