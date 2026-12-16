module

public import LevelledHE.Lib.GClosed.Keys
public import LevelledHE.Lib.GLevelled.VoteBounds
public import LevelledHE.Proofs.lem_lane_votes_generic
public import CslibFrontier.Probability.PMF.EventCalculus

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled Cslib.Probability Cslib.Circuits
open scoped ENNReal NNReal

theorem closedVote_delivered_bound (p : Params) :
    Real.exp (-2 * (p.nu : ℝ) * (1 - 7 / 10 - 27 / 100 : ℝ) ^ 2) ≤
      Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1)) := by
  have hcount : (2 : ℝ) ^ 16 * ((p.v : ℝ) ^ 2 + 1) ≤ p.nu := by exact_mod_cast nu_ge p
  have hp : 0 ≤ (p.v : ℝ) ^ 2 + 1 := by positivity
  rw [Real.exp_le_exp]
  rw [show (2 : ℝ) ^ 16 = 65536 by norm_num] at hcount
  linarith only [hcount, hp]

theorem closedVote_sum_le (p : Params) {stages : ℕ} (last : Fin stages)
    (hlast : last.val + 1 = stages) :
    (∑ u : Fin stages, Real.exp (-2 * (closedLaneCount p u : ℝ) * (1 - 7 / 10 - 27 / 100 : ℝ) ^ 2)) ≤
      2 * Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1)) := by
  classical
  let weight (u : Fin stages) :=
    Real.exp (-2 * (closedLaneCount p u : ℝ) * (1 - 7 / 10 - 27 / 100 : ℝ) ^ 2)
  let internal := Real.exp (-2 * (p.nuIn stages : ℝ) * (1 - 7 / 10 - 27 / 100 : ℝ) ^ 2)
  have hweight (u : Fin stages) (hu : u ∈ Finset.univ.erase last) : weight u = internal := by
    have hne : u ≠ last := (Finset.mem_erase.mp hu).1
    have hne' : u.val + 1 ≠ stages := fun h => hne (Fin.ext (by omega))
    simp only [weight, internal, closedLaneCount, ite_eq_right hne']
  have hinter : (∑ u ∈ Finset.univ.erase last, weight u) ≤
      Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1)) := by
    rw [Finset.sum_congr rfl hweight]
    simp only [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)).trans
      (internal_vote_bound p stages)
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset last Finset.univ)).trans_eq
      (Finset.card_fin stages)
  have hdeliver : weight last ≤ Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1)) := by
    simpa only [weight, closedLaneCount, ite_eq_left hlast] using closedVote_delivered_bound p
  change (∑ u, weight u) ≤ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
  linarith only [hinter, hdeliver]

theorem runRecorded_output_eq_controller {α : Type} (proc : EvalProcedure α) (schedule : EvalSchedule) :
    (proc.runRecorded schedule).map Prod.snd = (proc.runController schedule).map Prod.snd := by
  rw [EvalProcedure.runRecorded, EvalProcedure.runController, PMF.map_comp, PMF.map_comp]
  rfl

theorem closedVote_error_of_bundleLaws {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    {C : P2.BooleanCircuit} (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (laws : s.BundleLaws schedule)
    (hgood : ∀ run ∈ (s.traceLaw schedule).support,
      ∀ out : Fin s.gates.length, out.val + 1 = s.gates.length →
      LaneVotes.IsGood (7 / 10) s.correct (C.eval s.bits) (run.bundle s.inputBundle (.gate out)) →
      s.key.GoodCiphertext D (s.outputFromTrace run).2 (C.eval s.bits)) :
    P2.closedEventProbability ((closedEval F p (closedKeyWords (some s.key)).evalKey
      (some C) (List.ofFn s.ciphertexts)).runRecorded schedule)
      (fun result => ¬ s.key.GoodCiphertext D result.2 (C.eval s.bits)) ≤ closedEvaluationError p := by
  classical
  let law := s.traceLaw schedule
  let proc := closedEval F p (closedKeyWords (some s.key)).evalKey (some C) (List.ofFn s.ciphertexts)
  obtain ⟨_, hfinite, houtput, hinput, V, _, count, ⟨out, _, hlast, hvalue, hcone⟩, hcounts, hcond⟩ := laws
  let plan : Program P2.levelledVoteSignature C.1 s.gates.length := count ▸ V.program
  let value := plan.trace P2.levelledVoteInterpretation s.bits
  let goodAt (u : Fin s.gates.length) (run : s.Trace) :=
    LaneVotes.IsGood (7 / 10) s.correct (value (.gate u)) (run.bundle s.inputBundle (.gate u))
  have ⟨_, ht, _⟩ := lem_lane_votes_generic _ _ s.correct (7 / 10) (by norm_num) (by norm_num)
    C.1 s.gates.length _ plan P2.levelledVoteInterpretation s.bits s.inputBundle hinput
    (closedLaneCount p) hcounts law hfinite (27 / 100) (by norm_num) (by norm_num) (by
      intro u run hoperand
      obtain ⟨hind, hmargin⟩ := hcond u run hoperand
      let cond := LaneVotes.Trace.conditionBefore law u run
      let bundle := cond.map fun run => (run.stages u).2
      let judge := fun (item : ClosedTaggedLane p.grid D.pointBits) =>
        decide (s.correct item (value (.gate u)))
      let indicators := cond.map fun run i => judge ((run.stages u).2 i)
      have he : indicators = bundle.map (fun lanes i => judge (lanes i)) := by
        rw [PMF.map_comp]
        rfl
      refine ⟨?_, ?_⟩
      · change indicators = _
        have hf (i : Fin (closedLaneCount p u)) :
            indicators.map (fun bits => bits i) = (bundle.map (fun lanes => lanes i)).map judge := by
          simp only [he, PMF.map_comp]
          rfl
        change indicators = PMF.pi (fun i => indicators.map (fun bits => bits i))
        rw [show (fun i => indicators.map (fun bits => bits i)) =
          (fun i => (bundle.map (fun lanes => lanes i)).map judge) from funext hf]
        rw [PMF.pi_map, he]
        change bundle = PMF.pi (fun i => bundle.map (fun lanes => lanes i)) at hind
        rw [← hind]
      · intro i
        have hi := NNReal.coe_lt_coe.mpr (hmargin i)
        rw [closedEventProbability_eq] at hi
        have hi' : (73 / 100 : ℝ) < Pr[cond, {run | s.correct ((run.stages u).2 i) (value (.gate u))}] := by
          simpa only [NNReal.coe_div, NNReal.coe_ofNat, ENNReal.coe_toNNReal_eq_toReal] using hi
        linarith only [hi'])
  have htail := ht out
  change Pr[law, {run | ∃ u ∈ LaneVotes.outputCone plan out, ¬ goodAt u run}] ≤ _ at htail
  rw [hcone] at htail
  let event : Set (List Bool) := {word | ¬ s.key.GoodCiphertext D word (C.eval s.bits)}
  have heq : Pr[proc.runRecorded schedule, Prod.snd ⁻¹' event] =
      Pr[law, (Prod.snd ∘ s.outputFromTrace) ⁻¹' event] := by
    rw [← PMF.toOuterMeasure_map_apply, runRecorded_output_eq_controller, ← houtput, PMF.map_comp,
      PMF.toOuterMeasure_map_apply]
  have hprob : Pr[law, (Prod.snd ∘ s.outputFromTrace) ⁻¹' event] ≤
      2 * Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1)) := by
    refine (PMF.toOuterMeasure_toReal_mono_on_support law (t := {run | ∃ u ∈ Finset.univ, ¬ goodAt u run})
      ?_).trans (htail.trans (closedVote_sum_le p out hlast))
    intro run hrun hbad
    refine ⟨out, Finset.mem_univ _, fun hg => hbad ?_⟩
    apply hgood run hrun out hlast
    rw [← hvalue]
    exact hg
  change P2.closedEventProbability (proc.runRecorded schedule)
      (fun result => ¬ s.key.GoodCiphertext D result.2 (C.eval s.bits)) ≤ _
  rw [closedEventProbability_eq, closedEvaluationError]
  apply NNReal.coe_le_coe.mp
  rw [ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal _ (by positivity)]
  change Pr[proc.runRecorded schedule, Prod.snd ⁻¹' event] ≤ _
  exact heq.le.trans hprob

end LevelledHE.Lib.GClosed
end
