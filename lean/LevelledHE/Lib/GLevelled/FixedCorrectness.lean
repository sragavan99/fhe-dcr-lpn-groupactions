module

public import LevelledHE.Statements.lem_g_correct
public import LevelledHE.Proofs.lem_g_node
public import LevelledHE.Proofs.lem_lane_votes_generic
public import LevelledHE.Lib.GInfra.VoteTrace
public import LevelledHE.Lib.GClosed.LaneCodec
public import CslibFrontier.Probability.PMF.EventBind

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Circuits Cslib.Probability
open P2 (BooleanCircuit)
open Lib.GInfra
open scoped ENNReal

variable {p : Params} {L : ℕ} {C : BooleanCircuit} {D : GroupAction p.b}

private theorem outputBundle_tag_eq (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (run : LevelledTrace p C L D.pointBits) (hr : run ∈ (s.traceLaw schedule).support)
    (u : Fin (levelledNodes C L).length) (hu : u.val = levelledOutputIndex C L) :
    LevelledLaneSetting.gateBundle run u =
      (List.ofFn (LevelledLaneSetting.outputBundle run)).map
        (fun lane => .inr (((levelledNodes C L).get u).1, lane)) := by
  rw [levelledTrace_eq_stageLaw] at hr
  obtain ⟨stages, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  simp only [LevelledLaneSetting.outputBundle, ← hu, dite_eq_left u.isLt,
    LevelledLaneSetting.gateBundle, List.map_ofFn, Function.comp_def, LevelledLaneSetting.taggedTrace]

set_option maxRecDepth 1500 in
set_option maxHeartbeats 500000 in
theorem levelled_delivery_failure (F : ActionFamily) (hP : EvalParametersReady p)
    (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D) (s : LevelledLaneSetting p L C D)
    (schedule : EvalSchedule)
    (hSched : FixedSchedule.HasError (D := D) (schedule p.b D.pointBits D.pp) (actionError p.b)) :
    Pr[s.traceAndDeliveryLaw schedule,
      {sample | readLaneMajority (s.key.secrets (Fin.last L)).val (List.ofFn sample.2) ≠ C.eval s.bits}] ≤
      levelledLaneError p := by
  classical
  have ⟨⟨V, h, _, _, _, hValue, ⟨out, hOut, hIdx, hNode⟩, hSpec⟩,
      hGiven, hBundle, hCount, hFinite, _, hDelivery, _⟩ := cl_g_tagged F p hP L C D hD s schedule
  let nodes := levelledNodes C L
  let count := p.nuIn nodes.length
  let law := s.traceLaw schedule
  let voteLaw := law.map (LevelledLaneSetting.voteTrace h)
  let value := V.program.trace P2.levelledVoteInterpretation s.bits
  let goodInput (u : Fin V.size) (r : LaneVotes.Trace (fun _ : Fin V.size => count)
      (LevelledTaggedLane p.grid D.pointBits) (List Bool)) :=
    ∀ i, let w := (V.program.lines u).wires i
         LaneVotes.IsGood (7 / 10) s.correctLane (value w) (r.bundle s.inputBundles w)
  let goodAt (u : Fin V.size) (r : LaneVotes.Trace (fun _ : Fin V.size => count)
      (LevelledTaggedLane p.grid D.pointBits) (List Bool)) :=
    LaneVotes.IsGood (7 / 10) s.correctLane (value (.gate u)) (r.bundle s.inputBundles (.gate u))
  have hVoteFinite : voteLaw.support.Finite := by
    unfold voteLaw
    rw [PMF.support_map]
    exact hFinite.image _
  have hLocal (u : Fin V.size) (r : voteLaw.support) (hr : goodInput u r.val) :
      let conditional := LaneVotes.Trace.conditionBefore voteLaw u r
      let indicators := conditional.map fun run (i : Fin count) =>
        decide (s.correctLane ((run.stages u).2 i) (value (.gate u)))
      indicators = PMF.pi (fun i => indicators.map fun bits => bits i) ∧
        ∀ i : Fin count, 1 - (27 : ℝ) / 100 ≤
          Pr[conditional, {run | s.correctLane ((run.stages u).2 i) (value (.gate u))}] := by
    obtain ⟨sample, hsample, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp r.property
    let source : law.support := ⟨sample, hsample⟩
    have hSub : r = voteTraceSupport h law source := Subtype.ext heq.symm
    let j := Fin.cast h u
    have hv : value (.gate u) = s.nodeValue (nodes.get j) := (hSpec sample u).1
    have hGo : s.goodOperands j sample := (hSpec sample u).2.mpr (by
      change goodInput u (LevelledLaneSetting.voteTrace h sample)
      rw [heq]
      exact hr)
    obtain ⟨_, hInd, hRead⟩ := lem_g_node F p hP hF L C D hD s schedule hSched j source (Or.inr hGo)
    dsimp only
    rw [hSub, voteTrace_conditionBefore, PMF.map_comp, hv]
    refine ⟨hInd, fun i => ?_⟩
    rw [PMF.toOuterMeasure_map_apply]
    have hi := hRead i
    change (if (nodes.get j).1 = 0 then (74 : ℝ) / 100 else 73 / 100) <
      Pr[LaneVotes.Trace.conditionBefore law j source,
        {r | s.correctLane ((r.stages j).2 i) (s.nodeValue (nodes.get j))}] at hi
    have hlow : 1 - (27 : ℝ) / 100 ≤ (if (nodes.get j).1 = 0 then (74 : ℝ) / 100 else 73 / 100) := by
      split <;> norm_num
    exact hlow.trans hi.le
  let cone := LaneVotes.outputCone V.program out
  let safe : Set (LevelledTrace p C L D.pointBits) :=
    {r | ∀ u ∈ cone, goodAt u (LevelledLaneSetting.voteTrace h r)}
  let rate := Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1))
  have hUnsafe : Pr[law, safeᶜ] ≤ rate := by
    have raw := (lem_lane_votes_generic _ _ s.correctLane (7 / 10) (by norm_num) (by norm_num)
      C.1 V.size _ V.program P2.levelledVoteInterpretation s.bits s.inputBundles hGiven
      (fun _ => count) (fun _ => hCount) voteLaw hVoteFinite (27 / 100) (by norm_num) (by norm_num)
      hLocal).2.1 out
    change Pr[voteLaw, {r | ∃ u ∈ cone, ¬ goodAt u r}] ≤
      ∑ u ∈ cone, Real.exp (-2 * (count : ℝ) * (1 - 7 / 10 - 27 / 100 : ℝ) ^ 2) at raw
    rw [show voteLaw = law.map (LevelledLaneSetting.voteTrace h) from rfl, PMF.toOuterMeasure_map_apply] at raw
    have hset : (LevelledLaneSetting.voteTrace h) ⁻¹' {r | ∃ u ∈ cone, ¬ goodAt u r} = safeᶜ := by
      ext r
      change (∃ u ∈ cone, ¬ goodAt u (LevelledLaneSetting.voteTrace h r)) ↔
        ¬ (∀ u ∈ cone, goodAt u (LevelledLaneSetting.voteTrace h r))
      push Not
      rfl
    rw [hset, Finset.sum_const, nsmul_eq_mul] at raw
    refine raw.trans ((mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans
      (internal_vote_bound p nodes.length))
    have hcard : cone.card ≤ nodes.length := by
      simpa only [Fintype.card_fin, h] using (Finset.card_le_univ cone)
    exact_mod_cast hcard
  let failure : Set (LevelledTrace p C L D.pointBits × (Fin p.nu → Lane p.grid)) :=
    {sample | readLaneMajority (s.key.secrets (Fin.last L)).val (List.ofFn sample.2) ≠ C.eval s.bits}
  have hStep (run : LevelledTrace p C L D.pointBits) (hr : run ∈ law.support) (hs : run ∈ safe) :
      Pr[(LevelledLaneSetting.deliveryLaw run).map (run, ·), failure] ≤ rate := by
    have houtMem : out ∈ cone := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    let j := Fin.cast h out
    have hIdx' : j.val = levelledOutputIndex C L := hIdx
    have hgood := hs out houtMem
    change LaneVotes.IsGood (7 / 10) s.correctLane (value (.gate out))
      (LevelledLaneSetting.gateBundle run j) at hgood
    have hVSpec : value (.gate out) = s.nodeValue ((levelledNodes C L).get j) := (hSpec run out).1
    rw [hVSpec, outputBundle_tag_eq s schedule run hr j hIdx'] at hgood
    let bundle := LevelledLaneSetting.outputBundle run
    obtain ⟨hLayer, hRead⟩ := (hBundle j (List.ofFn bundle)).mpr hgood
    have hLayerLast : (⟨((levelledNodes C L).get j).1, hLayer⟩ : Fin (L + 1)) = Fin.last L := by
      apply Fin.ext
      exact congrArg Prod.fst hNode
    have hv : value (.gate out) = C.eval s.bits := by
      rw [← hValue]
      change _ = value (V.outputs 0)
      rw [hOut]
    have hVR := hVSpec.symm.trans hv
    rw [hLayerLast, hVR] at hRead
    let _ : NeZero count := ⟨hCount.ne'⟩
    have hbound := tuple_majority_error bundle (fun lane => lane.read (s.key.secrets (Fin.last L)).val)
      (C.eval s.bits) (7 / 10) p.nu (by norm_num) (by norm_num) (nu_pos p) hRead
    rw [PMF.toOuterMeasure_map_apply]
    let err := Real.exp (-(2 * ((7 / 10 : ℝ) * (p.nu : ℝ) - ((p.nu / 2 : ℕ) : ℝ)) ^ 2) / (p.nu : ℝ))
    have hLocal : Pr[LevelledLaneSetting.deliveryLaw run, (fun a => (run, a)) ⁻¹' failure] ≤ err := by
      simpa only [LevelledLaneSetting.deliveryLaw, bundle, failure, Set.preimage_ofPred_eq,
        readLaneMajority, List.map_ofFn, Function.comp_def] using hbound
    exact hLocal.trans ((majority_floor_bound (nu_pos p) (by norm_num)).trans (delivered_vote_bound p))
  change Pr[s.traceAndDeliveryLaw schedule, failure] ≤ _
  rw [hDelivery]
  have hTotal := PMF.toOuterMeasure_bind_failure_toReal_le law
    (fun run => (LevelledLaneSetting.deliveryLaw run).map (run, ·)) safe failure (Real.exp_pos _).le hStep
  have hRate : rate ≤ Real.exp (-100 * ((p.v : ℝ) ^ 2 + 1)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine hTotal.trans ((add_le_add hUnsafe hRate).trans ?_)
  change rate + Real.exp (-100 * ((p.v : ℝ) ^ 2 + 1)) ≤ _
  unfold levelledLaneError
  rw [two_mul]
  exact add_le_add hRate le_rfl

set_option maxHeartbeats 500000 in
private theorem levelledDec_bundle (F : ActionFamily) (s : LevelledLaneSetting p L C D)
    (lanes : List (Lane p.grid)) (hlen : lanes.length = p.nu) :
    (levelledScheme F).decrypt p.lam s.key.words.secretKey (bundleWord lanes) =
      readLaneMajority (s.key.secrets (Fin.last L)).val lanes := by
  let a := (s.key.secrets (Fin.last L)).val
  have ha : a < 2 ^ p.b := (s.key.secrets (Fin.last L)).val_lt.trans D.orderUpper
  have hw : (writeBits p.b a).length = p.grid.b := List.length_ofFn
  have hdecode : decodeBundle p.grid p.nu (bundleWord lanes) = some lanes := by
    simpa only [hlen] using Lib.GClosed.decodeBundle_bundleWord lanes
  change levelledDec p.grid p.nu (writeBits p.b a) (bundleWord lanes) = readLaneMajority a lanes
  simp only [levelledDec, hw, ite_true, hdecode, Sanity.Levelled.natOfBits_writeBits ha]

/-- The evaluation-only error bound, under one schedule at a well-formed fixed key. -/
theorem levelled_fixed_key_correct (F : ActionFamily) (hP : EvalParametersReady p)
    (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D) (s : LevelledLaneSetting p L C D)
    (schedule : EvalSchedule)
    (hSched : FixedSchedule.HasError (D := D) (schedule p.b D.pointBits D.pp) (actionError p.b)) :
    Pr[(levelledScheme F).runEvalWithSchedule p.lam schedule s.key.words.evalKey C s.inputWords,
      {r | (levelledScheme F).decrypt p.lam s.key.words.secretKey r.2 ≠ C.eval s.bits}] ≤ levelledLaneError p := by
  let law := (levelledScheme F).runEvalWithSchedule p.lam schedule s.key.words.evalKey C s.inputWords
  let decrypt := (levelledScheme F).decrypt p.lam s.key.words.secretKey
  let bad : Set (List Bool) := {ct | decrypt ct ≠ C.eval s.bits}
  let typed := s.executionLaw schedule
  let emit (r : List Bool × (List (LevelledStage p.grid) × List (Lane p.grid))) := bundleWord r.2.2
  let delivered (r : List Bool × (List (LevelledStage p.grid) × List (Lane p.grid))) :=
    fun j : Fin p.nu => r.2.2[j.val]?.getD (zeroLane p.grid)
  let loss : Set (LevelledTrace p C L D.pointBits × (Fin p.nu → Lane p.grid)) :=
    {sample | readLaneMajority (s.key.secrets (Fin.last L)).val (List.ofFn sample.2) ≠ C.eval s.bits}
  change Pr[law, Prod.snd ⁻¹' bad] ≤ _
  rw [← PMF.toOuterMeasure_map_apply, levelledEval_output_eq F hD s schedule]
  change Pr[typed.map emit, bad] ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  have hProj : s.traceAndDeliveryLaw schedule = typed.map (fun r =>
    (LevelledLaneSetting.taggedTrace p C L D.pointBits r.2.1, delivered r)) := rfl
  have hAgree : typed.toOuterMeasure (emit ⁻¹' bad) = typed.toOuterMeasure
      ((fun r => (LevelledLaneSetting.taggedTrace p C L D.pointBits r.2.1, delivered r)) ⁻¹' loss) := by
    apply Cslib.Probability.PMF.toOuterMeasure_congr_on_support
    intro r hr
    have hlen := (levelledExecution_shape s schedule r hr).2.1
    have hList : List.ofFn (delivered r) = r.2.2 := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hlen]
      · intro j _ hj
        simp only [List.getElem_ofFn, delivered, List.getElem?_eq_getElem hj, Option.getD_some]
    change (levelledScheme F).decrypt p.lam s.key.words.secretKey (bundleWord r.2.2) ≠ C.eval s.bits ↔
      readLaneMajority (s.key.secrets (Fin.last L)).val (List.ofFn (delivered r)) ≠ C.eval s.bits
    rw [levelledDec_bundle F s r.2.2 hlen, hList]
  rw [hAgree, ← PMF.toOuterMeasure_map_apply, ← hProj]
  exact levelled_delivery_failure F hP hF hD s schedule hSched

end LevelledHE.Lib.GLevelled
end
