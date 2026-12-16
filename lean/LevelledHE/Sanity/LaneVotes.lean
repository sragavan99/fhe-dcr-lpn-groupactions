module

public import LevelledHE.Defs.LaneVotes
import LevelledHE.Statements.lem_lane_votes_generic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Small finite traces for `lem:lane-votes-generic`, paper-v2 prelims.tex at f8b6d4a6. -/

@[expose] public section

namespace LevelledHE.Sanity.LaneVotes

open Cslib.Circuits Cslib.Probability LevelledHE.LaneVotes
open scoped ENNReal

def agrees (lane bit : Bool) : Prop := lane = bit

theorem correct_count :
    correctCount agrees true [true, false, true] = 2 ∧
    correctCount agrees false [true, false, true] = 1 := by
  simp [correctCount, agrees]

/-- Exactly three correct lanes meet the threshold. A tie falls below it. -/
theorem good_boundary :
    IsGood (3 / 4) agrees true [true, true, false, true] ∧
    ¬ IsGood (3 / 4) agrees true [true, true, false, false] := by
  norm_num [IsGood, correctCount, agrees]

def laneCount (u : Fin 3) : ℕ := u.val + 1

/-- Run 1 changes the earlier records. Run 2 changes only the final record. -/
def testTrace (run : Fin 3) : Trace laneCount ℕ ℕ where
  initial := 2
  stages u := (if (u.val < 2 ∧ run = 1) ∨ (u.val = 2 ∧ run = 2) then 99 else 10 + u.val,
    fun i => 3 * u.val + i.val)

theorem fixed_lane_count : ((testTrace 0).stages 2).2 (2 : Fin 3) = 8 := rfl

theorem bundles_in_wire_order :
    (testTrace 0).bundle (fun _ : Fin 1 => [8, 9]) (.input 0) = [8, 9] ∧
    (testTrace 0).bundle (fun _ : Fin 1 => [8, 9]) (.gate 2) = [6, 7, 8] := by decide

/-- The second gate's record and its second lane both appear in the prefix before the last gate. -/
theorem history_in_gate_order :
    ((testTrace 0).historyBefore 2).1 = 2 ∧
    (((testTrace 0).historyBefore 2).2 ⟨0, by decide⟩).1 = 10 ∧
    (((testTrace 0).historyBefore 2).2 ⟨1, by decide⟩).1 = 11 ∧
    (((testTrace 0).historyBefore 2).2 ⟨1, by decide⟩).2 ⟨1, by decide⟩ = 4 := by decide

noncomputable def runChoice : PMF (Fin 3) :=
  PMF.ofFintype (fun _ => (3 : ℝ≥0∞)⁻¹) (by
    norm_num [Fin.sum_univ_succ]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp))

noncomputable def traceLaw : PMF (Trace laneCount ℕ ℕ) := runChoice.map testTrace

theorem supported (run : Fin 3) : testTrace run ∈ traceLaw.support := by
  rw [traceLaw, PMF.mem_support_map_iff]
  refine ⟨run, ?_, rfl⟩
  simp [runChoice]

/-- Conditioning keeps a changed future record and excludes a changed earlier record. -/
theorem conditional_history :
    let given : traceLaw.support := ⟨testTrace 0, supported 0⟩
    testTrace 2 ∈ (Trace.conditionBefore traceLaw 2 given).support ∧
      testTrace 1 ∉ (Trace.conditionBefore traceLaw 2 given).support := by
  simp only [Trace.conditionBefore, PMF.mem_support_filter_iff, Set.mem_ofPred_eq]
  refine ⟨⟨?_, supported 2⟩, fun h => ?_⟩
  · unfold Trace.historyBefore
    congr 1
    funext v
    have hv : v.val < 2 := v.isLt
    simp [testTrace, Nat.ne_of_lt hv]
  · have he := congrArg (fun before => (before.2 ⟨0, by decide⟩).1) h.1
    exact (by decide : (99 : ℕ) ≠ 10) he

abbrev gateSignature : Signature := ⟨Bool, fun nand => if nand then 2 else 1⟩

def gateMeaning : Interpretation gateSignature Bool
  | true, x => !(x 0 && x 1)
  | false, x => x 0

/-- Gates 1 and 2 form an identity chain after gate 0. Gate 3 reads only the input. -/
def voteProgram : Program gateSignature 1 4 :=
  (((Program.empty.gate ⟨true, ![.input 0, .input 0]⟩).gate ⟨false, ![.gate 0]⟩).gate
    ⟨false, ![.gate 1]⟩).gate ⟨true, ![.input 0, .input 0]⟩

theorem vote_gates :
    voteProgram.trace gateMeaning ![true] (.gate 0) = false ∧
    voteProgram.trace gateMeaning ![false] (.gate 1) = true := by decide

theorem gate_operands : ∀ v u : Fin 4, IsGateOperand voteProgram v u ↔
    (v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 2) := by
  unfold IsGateOperand
  decide

private theorem ordered_path {v u : Fin 4}
    (h : Relation.ReflTransGen (IsGateOperand voteProgram) v u) : v ≤ u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (gate_operands _ _).mp hstep <;>
      exact ih.trans (by decide)

theorem output_cone : outputCone voteProgram 2 = {0, 1, 2} := by
  classical
  have h₀ := (gate_operands 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h₁ := (gate_operands 1 2).mpr (Or.inr ⟨rfl, rfl⟩)
  ext u
  rw [outputCone, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  fin_cases u
  · exact iff_of_true (.tail (.single h₀) h₁) (by decide)
  · exact iff_of_true (.single h₁) (by decide)
  · exact iff_of_true .refl (by decide)
  · exact iff_of_false (fun h => (by decide : ¬ (3 : Fin 4) ≤ 2) (ordered_path h)) (by decide)

private abbrev twoLaneTrace := Trace (fun _ : Fin 1 => 2) Bool Unit

private noncomputable def biasedBit : PMF Bool :=
  PMF.ofFintype (fun b => if b then (3 / 4 : ℝ≥0∞) else 1 / 4) (by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

private noncomputable def twoLaneLawFrom (source : Fin 2 → Fin 2) : PMF twoLaneTrace :=
  (Cslib.Probability.PMF.pi (fun _ : Fin 2 => biasedBit)).map fun bits =>
    ⟨(), fun _ => ((), bits ∘ source)⟩

private noncomputable def twoLaneLaw : PMF twoLaneTrace := twoLaneLawFrom id

private def copiedSource (_ : Fin 2) : Fin 2 := 0

private noncomputable def copiedLaneLaw : PMF twoLaneTrace := twoLaneLawFrom copiedSource

private def singleIdentity : Program gateSignature 1 1 :=
  Program.empty.gate ⟨false, ![.input 0]⟩

private theorem identity_gate_value (u : Fin 1) :
    singleIdentity.trace gateMeaning (fun _ => true) (.gate u) = true := by
  fin_cases u
  decide

private theorem condition_first_gate (law : PMF twoLaneTrace) (u : Fin 1)
    (given : law.support) : Trace.conditionBefore law u given = law := by
  have hu : u = 0 := Subsingleton.elim _ _
  subst u
  have allHistories : {run : twoLaneTrace | run.historyBefore 0 = given.val.historyBefore 0} =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro run
    exact Prod.ext (Subsingleton.elim _ _) (funext fun i => i.elim0)
  ext run
  rw [Trace.conditionBefore, PMF.filter_apply, allHistories, Set.indicator_univ,
    law.tsum_coe, inv_one, mul_one]

open Classical in
private theorem two_lane_joint_and_marginals (source : Fin 2 → Fin 2) (u : Fin 1)
    (given : (twoLaneLawFrom source).support) :
    let conditional := Trace.conditionBefore (twoLaneLawFrom source) u given
    let indicators := conditional.map fun run (i : Fin 2) => decide (agrees ((run.stages u).2 i) true)
    indicators =
        (Cslib.Probability.PMF.pi (fun _ : Fin 2 => biasedBit)).map (fun bits => bits ∘ source) ∧
      (∀ i : Fin 2, indicators.map (fun bits => bits i) = biasedBit) ∧
      ∀ i : Fin 2, 1 - (1 / 4 : ℝ) ≤ Pr[conditional, {run | agrees ((run.stages u).2 i) true}] := by
  let conditional := Trace.conditionBefore (twoLaneLawFrom source) u given
  let indicators := conditional.map fun run (i : Fin 2) => decide (agrees ((run.stages u).2 i) true)
  have hjoint : indicators =
      (Cslib.Probability.PMF.pi (fun _ : Fin 2 => biasedBit)).map (fun bits => bits ∘ source) := by
    dsimp only [indicators, conditional]
    rw [condition_first_gate, twoLaneLawFrom, PMF.map_comp]
    congr 1
    funext bits i
    change decide (agrees (bits (source i)) true) = bits (source i)
    cases bits (source i) <;> simp [agrees]
  have hmarginal (i : Fin 2) : indicators.map (fun bits => bits i) = biasedBit := by
    rw [hjoint, PMF.map_comp]
    exact Cslib.Probability.PMF.pi_map_eval _ (source i)
  refine ⟨hjoint, hmarginal, fun i => ?_⟩
  rw [← Cslib.Probability.PMF.probability_map_decide_mem]
  change 1 - (1 / 4 : ℝ) ≤
    ((conditional.map fun run => decide (agrees ((run.stages u).2 i) true)) true).toReal
  have hsingle : (conditional.map fun run => decide (agrees ((run.stages u).2 i) true)) =
      indicators.map (fun bits => bits i) := by
    unfold indicators
    rw [PMF.map_comp]
    rfl
  rw [hsingle, hmarginal]
  norm_num [biasedBit, ENNReal.toReal_div]

open Classical in
private theorem independent_two_lanes (u : Fin 1) (given : twoLaneLaw.support) :
    let conditional := Trace.conditionBefore twoLaneLaw u given
    let indicators := conditional.map fun run (i : Fin 2) => decide (agrees ((run.stages u).2 i) true)
    indicators = Cslib.Probability.PMF.pi (fun i => indicators.map fun bits => bits i) ∧
      ∀ i : Fin 2, 1 - (1 / 4 : ℝ) ≤ Pr[conditional, {run | agrees ((run.stages u).2 i) true}] := by
  let conditional := Trace.conditionBefore twoLaneLaw u given
  let indicators := conditional.map fun run (i : Fin 2) => decide (agrees ((run.stages u).2 i) true)
  obtain ⟨hjoint, hmarginal, hbound⟩ := two_lane_joint_and_marginals id u given
  change indicators = _ at hjoint
  change ∀ i : Fin 2, indicators.map (fun bits => bits i) = biasedBit at hmarginal
  refine ⟨?_, hbound⟩
  change indicators = Cslib.Probability.PMF.pi (fun i => indicators.map fun bits => bits i)
  rw [show (fun i : Fin 2 => indicators.map fun bits => bits i) = (fun _ => biasedBit) from
    funext hmarginal]
  exact hjoint.trans (PMF.map_id _)

open Classical in
/-- Both lanes copy one biased bit, so there are two outcomes and each lane has conditional
correctness probability `3/4`. The mixed outcome `![true, false]` has positive mass in the product
of the marginals and zero mass in the copied law. A premise asking only for the marginal bound
would admit these lanes. -/
private theorem copied_lanes_reject_product (u : Fin 1) (given : copiedLaneLaw.support) :
    let conditional := Trace.conditionBefore copiedLaneLaw u given
    let indicators := conditional.map fun run (i : Fin 2) => decide (agrees ((run.stages u).2 i) true)
    (∀ i : Fin 2, 1 - (1 / 4 : ℝ) ≤ Pr[conditional, {run | agrees ((run.stages u).2 i) true}]) ∧
      indicators ≠ Cslib.Probability.PMF.pi (fun i => indicators.map fun bits => bits i) := by
  let conditional := Trace.conditionBefore copiedLaneLaw u given
  let indicators := conditional.map fun run (i : Fin 2) => decide (agrees ((run.stages u).2 i) true)
  obtain ⟨hjoint, hmarginal, hbound⟩ := two_lane_joint_and_marginals copiedSource u given
  change indicators = _ at hjoint
  change ∀ i : Fin 2, indicators.map (fun bits => bits i) = biasedBit at hmarginal
  refine ⟨hbound, ?_⟩
  change indicators ≠ Cslib.Probability.PMF.pi (fun i => indicators.map fun bits => bits i)
  intro hproduct
  let mixed : Fin 2 → Bool := ![true, false]
  have hmixed :
      mixed ∈ (Cslib.Probability.PMF.pi (fun i => indicators.map fun bits => bits i)).support := by
    rw [Cslib.Probability.PMF.mem_support_pi_iff]
    intro i
    rw [PMF.mem_support_iff, hmarginal]
    cases mixed i <;> simp [biasedBit]
  rw [← hproduct, hjoint, PMF.mem_support_map_iff] at hmixed
  obtain ⟨bits, -, hbits⟩ := hmixed
  have hsame : (bits ∘ copiedSource) 0 = (bits ∘ copiedSource) 1 := rfl
  rw [hbits] at hsame
  exact Bool.noConfusion hsame

/-- One identity gate on a good input with two independently sampled lanes. Success probability
`3/4` permits `a = 2/3` and `p = 1/4`, satisfying the strict hypothesis of the generic lemma.
The law of the indicators remains a product after conditioning on the fixed input history. -/
private theorem two_lane_instance (generic : LevelledHE.Statements.lem_lane_votes_generic)
    (given : twoLaneLaw.support) :
    Pr[Trace.conditionBefore twoLaneLaw 0 given,
      {run | ¬ IsGood (2 / 3) agrees true (run.bundle (fun _ : Fin 1 => [true]) (.gate 0))}] ≤
      Real.exp (-4 * (1 - 2 / 3 - 1 / 4) ^ 2) := by
  have hgood (i : Fin 1) : IsGood (2 / 3) agrees true [true] := by
    norm_num [IsGood, correctCount, agrees]
  have hfinite : twoLaneLaw.support.Finite := by
    rw [twoLaneLaw, twoLaneLawFrom, PMF.support_map]
    exact (Set.toFinite _).image _
  have h := generic Bool Unit agrees (2 / 3) (by norm_num) (by norm_num)
    1 1 gateSignature singleIdentity gateMeaning (fun _ => true) (fun _ => [true]) hgood
    (fun _ => 2) (fun _ => by decide) twoLaneLaw hfinite (1 / 4) (by norm_num) (by norm_num)
    (fun u history _ => by
      dsimp only
      rw [identity_gate_value u]
      exact independent_two_lanes u history)
  have hoperand : ∀ i, IsGood (2 / 3) agrees
      (singleIdentity.trace gateMeaning (fun _ => true) ((singleIdentity.lines 0).wires i))
      (given.val.bundle (fun _ => [true]) ((singleIdentity.lines 0).wires i)) := by
    intro i
    fin_cases i
    exact hgood 0
  simpa only [identity_gate_value, Nat.cast_ofNat, show (-2 * (2 : ℝ)) = -4 by norm_num]
    using (h.1 0 given hoperand).1

end LevelledHE.Sanity.LaneVotes

end
