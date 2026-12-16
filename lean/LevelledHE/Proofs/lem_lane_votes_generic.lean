module

public import LevelledHE.Statements.lem_lane_votes_generic
public import LevelledHE.Lib.Lanes.GenericTails
public import CslibFrontier.Computability.Circuit.Program
public import CslibFrontier.Probability.Conditioning
public import Mathlib.Data.Finset.Max

/-! Conditioning on histories, bounding the first bad gate, and counting the output cone. -/

@[expose] public section

namespace LevelledHE

open Cslib.Probability Cslib.Circuits LaneVotes Lib.Lanes
open scoped BigOperators

/-- For a supported observation of a run, the conditional law agrees with filtering the run
law on the observation. -/
private theorem conditionalSnd_eq_filter_observation {Ω History : Type}
    (law : PMF Ω) (observe : Ω → History) (x : law.support) :
    PMF.conditionalSnd (law.map fun y => (observe y, y)) (observe x.val) =
      law.filter {y | observe y = observe x.val} ⟨x.val, rfl, x.property⟩ := by
  classical
  let joint := law.map fun y => (observe y, y)
  have hmarg : joint.map Prod.fst = law.map observe := _root_.PMF.map_comp _ _ _
  have hx : observe x.val ∈ (joint.map Prod.fst).support := by
    rw [hmarg]
    exact (_root_.PMF.mem_support_map_iff _ _ _).mpr ⟨x.val, x.property, rfl⟩
  have hmass : (joint.map Prod.fst) (observe x.val) =
      law.toOuterMeasure {y | observe y = observe x.val} := by
    rw [hmarg, ← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply]
    rfl
  apply _root_.PMF.ext
  intro y
  change PMF.conditionalSnd joint (observe x.val) y = _
  rw [PMF.conditionalSnd_apply joint _ hx, hmass, _root_.PMF.filter_apply,
    ← _root_.PMF.toOuterMeasure_apply, div_eq_mul_inv]
  congr 1
  rw [_root_.PMF.map_apply, tsum_eq_single y]
  · simp only [Prod.mk.injEq, and_true, Set.indicator_apply, Set.mem_ofPred_eq, eq_comm]
  · intro z hne
    simp only [Prod.mk.injEq, Ne.symm hne, and_false, ite_false]

/-- A history-measurable guard can be included in an event bounded on each guarded history. -/
private theorem probability_guarded_by_history {Ω History : Type}
    (law : PMF Ω) (observe : Ω → History) (guard : Ω → Prop) (E : Set Ω)
    (hguard : ∀ x y, observe x = observe y → (guard x ↔ guard y))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ (x : law.support), guard x.val →
      Pr[law.filter {y | observe y = observe x.val} ⟨x.val, rfl, x.property⟩, E] ≤ ε) :
    Pr[law, {y | guard y ∧ y ∈ E}] ≤ ε := by
  classical
  let joint := law.map fun y => (observe y, y)
  let kernel := PMF.conditionalSnd joint
  have hmarg : joint.map Prod.fst = law.map observe := _root_.PMF.map_comp _ _ _
  have hlaw : (law.map observe).bind kernel = law := by
    calc
      (law.map observe).bind kernel =
          ((joint.map Prod.fst).bind (fun hist => (kernel hist).map (hist, ·))).map Prod.snd := by
        rw [← hmarg, _root_.PMF.map_bind]
        congr 1
        funext hist
        rw [_root_.PMF.map_comp]
        exact (_root_.PMF.map_id (kernel hist)).symm
      _ = joint.map Prod.snd := congrArg (fun p : PMF (History × Ω) => p.map Prod.snd)
        (PMF.bind_conditionalSnd joint)
      _ = law := (_root_.PMF.map_comp _ _ _).trans (_root_.PMF.map_id _)
  rw [← hlaw]
  refine prob_bind_le (law.map observe) kernel _ hε ?_
  intro hist hhist
  obtain ⟨x, hx, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hhist
  have hf := conditionalSnd_eq_filter_observation law observe ⟨x, hx⟩
  change kernel (observe x) = _ at hf
  rw [hf]
  by_cases hg : guard x
  · have hsub : {y | guard y ∧ y ∈ E} ⊆ E := fun _ hy => hy.2
    exact (PMF.toOuterMeasure_toReal_mono _ hsub).trans (hcond ⟨x, hx⟩ hg)
  · have hz : (law.filter {y | observe y = observe x} ⟨x, rfl, hx⟩).toOuterMeasure
        {y | guard y ∧ y ∈ E} = 0 := by
      rw [_root_.PMF.toOuterMeasure_apply_eq_zero_iff, _root_.PMF.support_filter]
      exact Set.disjoint_left.mpr fun y hy he => hg ((hguard y x hy.1).mp he.1)
    rw [hz, ENNReal.toReal_zero]
    exact hε

private theorem gate_mem_outputCone {inputs gates : ℕ} {σ : Signature}
    (C : Program σ inputs gates) (u out : Fin gates) :
    u ∈ outputCone C out ↔ Relation.ReflTransGen (IsGateOperand C) u out := by
  classical
  simp only [outputCone, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem operand_history_invariant {Lane Record : Type} {inputs gates : ℕ}
    {counts : Fin gates → ℕ} {σ : Signature}
    (C : Program σ inputs gates) (value : Wire inputs gates → Bool)
    (initial : Fin inputs → List Lane) (correct : Lane → Bool → Prop) (a : ℝ)
    (u : Fin gates) (x y : Trace counts Lane Record) (h : x.historyBefore u = y.historyBefore u) :
    (∀ i, let w := (C.lines u).wires i; IsGood a correct (value w) (x.bundle initial w)) ↔
    (∀ i, let w := (C.lines u).wires i; IsGood a correct (value w) (y.bundle initial w)) := by
  have he (i : Fin (σ.Arity (C.lines u).op)) :
      x.bundle initial ((C.lines u).wires i) = y.bundle initial ((C.lines u).wires i) := by
    cases hw : (C.lines u).wires i with
    | input j => rfl
    | gate v =>
      have hv : v < u := C.lt_of_lines_wires_eq_gate u i v hw
      exact congrArg (fun hist => List.ofFn (hist.2 ⟨v.val, hv⟩).2) h
  simp only [he]

/-- Bound the first bad gate of the cone using its own conditional bad-bundle estimate.
Every gate operand of this first bad gate is earlier and belongs to the same cone. -/
private theorem output_cone_bad_probability {Lane Record : Type} {inputs gates : ℕ}
    {counts : Fin gates → ℕ} {σ : Signature}
    (C : Program σ inputs gates) (value : Wire inputs gates → Bool)
    (initial : Fin inputs → List Lane) (correct : Lane → Bool → Prop) (a : ℝ)
    (law : PMF (Trace counts Lane Record)) (out : Fin gates)
    (hinit : ∀ i, IsGood a correct (value (.input i)) (initial i))
    (bound : Fin gates → ℝ) (hbound : ∀ u, 0 ≤ bound u)
    (hlocal : ∀ u (x : law.support),
      (∀ i, let w := (C.lines u).wires i; IsGood a correct (value w) (x.val.bundle initial w)) →
      Pr[Trace.conditionBefore law u x,
        {y | ¬ IsGood a correct (value (.gate u)) (y.bundle initial (.gate u))}] ≤ bound u) :
    Pr[law, {run | ∃ u ∈ outputCone C out,
        ¬ IsGood a correct (value (.gate u)) (run.bundle initial (.gate u))}] ≤
      ∑ u ∈ outputCone C out, bound u := by
  classical
  let goodAt (u : Fin gates) (run : Trace counts Lane Record) :=
    IsGood a correct (value (.gate u)) (run.bundle initial (.gate u))
  let goodOperands (u : Fin gates) (run : Trace counts Lane Record) :=
    ∀ i, let w := (C.lines u).wires i; IsGood a correct (value w) (run.bundle initial w)
  let cone := outputCone C out
  let E (u : cone) : Set (Trace counts Lane Record) := {run | goodOperands u run ∧ ¬ goodAt u run}
  have hfirst : {run | ∃ u ∈ cone, ¬ goodAt u run} ⊆ ⋃ u, E u := by
    rintro run ⟨v, hv, hvbad⟩
    let bad := cone.filter fun u => ¬ goodAt u run
    have hbad : bad.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, hvbad⟩⟩
    let u := bad.min' hbad
    have hu : u ∈ bad := Finset.min'_mem _ _
    obtain ⟨hucone, hubad⟩ := Finset.mem_filter.mp hu
    refine Set.mem_iUnion.mpr ⟨⟨u, hucone⟩, ?_, hubad⟩
    intro i
    dsimp only
    cases hw : (C.lines u).wires i with
    | input j => exact hinit j
    | gate w =>
      have hwlt : w < u := C.lt_of_lines_wires_eq_gate u i w hw
      have hwcone : w ∈ cone := (gate_mem_outputCone C w out).mpr <|
        ((gate_mem_outputCone C u out).mp hucone).head ⟨i, hw⟩
      change goodAt w run
      by_contra hbadw
      exact (not_le_of_gt hwlt) (bad.min'_le w (Finset.mem_filter.mpr ⟨hwcone, hbadw⟩))
  have hprob (u : cone) : Pr[law, E u] ≤ bound u :=
    probability_guarded_by_history law (fun run => run.historyBefore u) (goodOperands u)
      {run | ¬ goodAt u run}
      (operand_history_invariant C value initial correct a u) (hbound u) (hlocal u)
  calc
    Pr[law, {run | ∃ u ∈ cone, ¬ goodAt u run}] ≤ Pr[law, ⋃ u, E u] :=
      PMF.toOuterMeasure_toReal_mono _ hfirst
    _ ≤ ∑ u : cone, Pr[law, E u] := prob_iUnion_le_sum law E
    _ ≤ ∑ u : cone, bound u := Finset.sum_le_sum fun u _ => hprob u
    _ = ∑ u ∈ cone, bound u := Finset.sum_coe_sort _ _

/-- At most two predecessor cones and the output gate are added at each step of the depth bound. -/
private theorem card_output_cone_le {inputs gates : ℕ} {σ : Signature}
    (C : Program σ inputs gates) (hfan : C.FanInAtMost 2)
    (L : ℕ) (out : Fin gates)
    (hpaths : ∀ path : List (Fin gates), path.IsChain (IsGateOperand C) →
      path.getLast? = some out → path.length ≤ L) :
    (outputCone C out).card ≤ 2 ^ L - 1 := by
  classical
  induction L generalizing out with
  | zero =>
    have h := hpaths [out] (List.IsChain.singleton out) rfl
    simp at h
  | succ L ih =>
    let cones (i : Fin (σ.Arity (C.lines out).op)) : Finset (Fin gates) :=
      match (C.lines out).wires i with
      | .input _ => ∅
      | .gate v => outputCone C v
    let predCones := Finset.univ.biUnion cones
    have hsub : outputCone C out ⊆ insert out predCones := by
      intro v hv
      rcases ((gate_mem_outputCone C v out).mp hv).cases_tail with h | ⟨u, hu, i, hi⟩
      · exact Finset.mem_insert.mpr (Or.inl h.symm)
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
        simp only [cones, hi]
        exact (gate_mem_outputCone C v u).mpr hu
    have hcones (i : Fin (σ.Arity (C.lines out).op)) :
        (cones i).card ≤ 2 ^ L - 1 := by
      cases hw : (C.lines out).wires i with
      | input j => simp [cones, hw]
      | gate v =>
        simp only [cones, hw]
        apply ih v
        intro path hpath hlast
        have hchain : (path ++ [out]).IsChain (IsGateOperand C) := by
          refine hpath.append (List.IsChain.singleton _) ?_
          simp only [hlast, List.head?_cons, Option.mem_def, Option.some.injEq]
          rintro w rfl u rfl
          exact ⟨i, hw⟩
        have hh := hpaths (path ++ [out]) hchain (by simp)
        simp only [List.length_append, List.length_singleton] at hh
        omega
    have hpred : predCones.card ≤ 2 * (2 ^ L - 1) := by
      calc
        predCones.card ≤ (Finset.univ : Finset (Fin (σ.Arity (C.lines out).op))).card *
            (2 ^ L - 1) := Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hcones i
        _ = σ.Arity (C.lines out).op * (2 ^ L - 1) := by simp
        _ ≤ 2 * (2 ^ L - 1) := Nat.mul_le_mul_right _ (Program.fanInAtMost_iff.mp hfan out)
    calc
      (outputCone C out).card ≤ (insert out predCones).card := Finset.card_le_card hsub
      _ ≤ predCones.card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 * (2 ^ L - 1) + 1 := Nat.add_le_add_right hpred _
      _ = 2 ^ (L + 1) - 1 := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ L := by positivity
        omega

theorem lem_lane_votes_generic : Statements.lem_lane_votes_generic := by
  intro Lane Record correct a ha _ inputs gates σ C I μ initial hinit counts hcount
    law _ value goodOperands goodAt p _ hp hproduct badBound
  have ht (u : Fin gates) (x : law.support) (hg : goodOperands u x.val) :
      Pr[Trace.conditionBefore law u x, {run | ¬ goodAt u run}] ≤ badBound u ∧
        Pr[Trace.conditionBefore law u x, {run | 2 * correctCount correct (value (.gate u))
          (run.bundle initial (.gate u)) ≤ counts u}] ≤
          Real.exp (-2 * (counts u : ℝ) * (1 / 2 - p) ^ 2) := by
    obtain ⟨hprod, hsucc⟩ := hproduct u x hg
    exact conditional_vote_tails (a := a) (p := p) (hcount u)
      (Trace.conditionBefore law u x) (fun run => (run.stages u).2)
      correct (value (.gate u)) ha hp hprod hsucc
  refine ⟨ht, ?_, ?_⟩
  · intro out
    exact output_cone_bad_probability C value initial correct a law out hinit badBound
      (fun _ => Real.exp_pos _ |>.le) (fun u x hg => (ht u x hg).1)
  · intro out L hfan hpaths
    exact card_output_cone_le C hfan L out hpaths

end LevelledHE

end
