module

public import LevelledHE.Lib.SELevelled.LaneSupport

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE

variable {m : ℕ} (C : SE.SchemeCircuit m) (lam : ℕ) (key : SE.EvalKey)
variable (cs : List (List Bool)) (μ : Fin m → Bool) (x : ℕ → ℕ)

/-- Both node tails apply on a supported history with good operands. -/
def NodeTails : Prop :=
  ∀ k < key.L, ∀ past ∈ (SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs k)).eval.support,
    ∀ w : Wire m C.size, SE.isNode C key.L w (k + 1) = true →
    (∀ u ∈ SE.operandWires C w (k + 1),
      SE.GoodBundle key.N (x k) ((past.headD fun _ => []) u) (SE.wireValue C μ u)) →
    let law := (SE.DrawComp.run (SE.nodeBundle lam (SE.params lam) key C k (past.headD fun _ => []) w)).eval
    let count := SE.laneCount lam (SE.params lam) key.L C w (k + 1)
    Pr[law, {B | ¬ SE.GoodBundle key.N (x (k + 1)) B (SE.wireValue C μ w)}] ≤
      Real.exp (-(count : ℝ) / 50) ∧
    Pr[law, {B | majorityBit (B.map (SE.bitX key.N (x (k + 1)))) ≠ SE.wireValue C μ w}] ≤
      Real.exp (-(count : ℝ) / 4)

private def badOperands (w : Wire m C.size) (k : ℕ) : Set (List (Wire m C.size → List SE.Pair)) :=
  {past | ¬ ∀ u ∈ SE.operandWires C w (k + 1),
    SE.GoodBundle key.N (x k) ((past.headD fun _ => []) u) (SE.wireValue C μ u)}

private theorem badOperands_le (w : Wire m C.size) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ u ∈ SE.operandWires C w (k + 1),
      Pr[(SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs k)).eval,
        {past | ¬ SE.GoodBundle key.N (x k) ((past.headD fun _ => []) u) (SE.wireValue C μ u)}] ≤ δ) :
    Pr[(SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs k)).eval, badOperands C key μ x w k] ≤ 2 * δ := by
  classical
  let ws := SE.operandWires C w (k + 1)
  let E (i : Fin ws.length) : Set (List (Wire m C.size → List SE.Pair)) :=
    {past | ¬ SE.GoodBundle key.N (x k) ((past.headD fun _ => []) (ws.get i))
      (SE.wireValue C μ (ws.get i))}
  let law := (SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs k)).eval
  calc
    _ ≤ Pr[law, ⋃ i, E i] := by
      apply PMF.toOuterMeasure_toReal_mono
      intro past hp
      simp only [badOperands, Set.mem_ofPred_eq, not_forall] at hp
      obtain ⟨u, hu, hf⟩ := hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hf⟩
    _ ≤ ∑ i : Fin ws.length, Pr[law, E i] := Lanes.prob_iUnion_le_sum law E
    _ ≤ ∑ _i : Fin ws.length, δ := Finset.sum_le_sum (fun i _ => h _ (List.get_mem ws i))
    _ = (ws.length : ℝ) * δ := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast operand_length_le C w (k + 1)) hδ

/-- History induction for the first vote bound, following Part I's
`Lib.Lanes.badBundles_probability_le`. A per-node recursive bound counts a repeated
operand twice, so its geometric factor remains valid for a cone with shared wires. -/
theorem bad_bundle_le
    (hinit : ∀ w : Wire m C.size, SE.isNode C key.L w 0 = true →
      SE.GoodBundle key.N (x 0) (SE.initialBundles (SE.params lam) key.N C cs w) (SE.wireValue C μ w))
    (hstep : NodeTails C lam key cs μ x) {k : ℕ} (hk : k < key.L)
    (w : Wire m C.size) (hw : SE.isNode C key.L w k = true) :
    Pr[(SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs k)).eval,
      {past | ¬ SE.GoodBundle key.N (x k) ((past.headD fun _ => []) w) (SE.wireValue C μ w)}] ≤
      ((2 : ℝ) ^ k - 1) * Real.exp (-(LevelledHE.nuL lam key.L : ℝ) / 50) := by
  classical
  let δ := Real.exp (-(LevelledHE.nuL lam key.L : ℝ) / 50)
  have hδ : 0 ≤ δ := Real.exp_nonneg _
  induction k generalizing w with
  | zero =>
    rw [eval_history_zero, PMF.toOuterMeasure_pure_apply, ite_eq_right (by
      exact not_not_intro (hinit w hw))]
    rw [ENNReal.toReal_zero, pow_zero, sub_self, zero_mul]
  | succ k ih =>
    let before := (SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs k)).eval
    let after (past : (List (Wire m C.size → List SE.Pair))) :=
      (SE.DrawComp.run (SE.evalLayer lam (SE.params lam) key C k (past.headD fun _ => []))).eval
    let A := badOperands C key μ x w k
    have hk' := (Nat.lt_succ_self k).trans hk
    have hA := badOperands_le C lam key cs μ x w k
      (δ := ((2 : ℝ) ^ k - 1) * δ) (by
        apply mul_nonneg _ hδ
        exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (fun u hu =>
      ih hk' u (operand_isNode C hw hu))
    rw [eval_history_succ]
    refine (Lanes.prob_bind_le_add before (fun past => (after past).map (· :: past)) A _ hδ ?_).trans ?_
    · intro past hp hp'
      have hg : ∀ u ∈ SE.operandWires C w (k + 1), SE.GoodBundle key.N (x k)
          ((past.headD fun _ => []) u) (SE.wireValue C μ u) := not_not.mp hp'
      have htail := (hstep k hk' past hp w hw hg).1
      rw [SE.laneCount, ite_eq_right (fun h => hk.ne h.2)] at htail
      rw [PMF.toOuterMeasure_map_apply]
      change Pr[after past, {bs | ¬ SE.GoodBundle key.N (x (k + 1)) (bs w) (SE.wireValue C μ w)}] ≤ δ
      rw [← evalLayer_map_node C lam (SE.params lam) key k _ w hw, PMF.toOuterMeasure_map_apply] at htail
      exact htail
    · calc
        _ ≤ 2 * (((2 : ℝ) ^ k - 1) * δ) + δ := add_le_add_left hA δ
        _ = _ := by rw [pow_succ]; ring

/-- At the top of a positive-depth history, the final vote incurs the second tail.
This follows Part I's `Lib.Lanes.final_majority_error_le` using the history's head. -/
theorem final_vote_le {k : ℕ} (hL : key.L = k + 1) (hd : SE.schemeDepth C ≤ key.L)
    (hinit : ∀ w : Wire m C.size, SE.isNode C key.L w 0 = true →
      SE.GoodBundle key.N (x 0) (SE.initialBundles (SE.params lam) key.N C cs w) (SE.wireValue C μ w))
    (hstep : NodeTails C lam key cs μ x) :
    Pr[(SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs key.L)).eval,
      {past | majorityBit (((past.headD fun _ => []) (SE.outWire C)).map (SE.bitX key.N (x key.L))) ≠
        C.eval SE.schemeInterpretation μ 0}] ≤
      (2 : ℝ) ^ key.L * Real.exp (-(LevelledHE.nuL lam key.L : ℝ) / 50) +
        Real.exp (-((SE.params lam).nu : ℝ) / 4) := by
  let before := (SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs k)).eval
  let after (past : (List (Wire m C.size → List SE.Pair))) :=
    (SE.DrawComp.run (SE.evalLayer lam (SE.params lam) key C k (past.headD fun _ => []))).eval
  let w := SE.outWire C
  let A := badOperands C key μ x w k
  let δ := Real.exp (-(LevelledHE.nuL lam key.L : ℝ) / 50)
  let ε := Real.exp (-((SE.params lam).nu : ℝ) / 4)
  have hδ : 0 ≤ δ := Real.exp_nonneg _
  have hε : 0 ≤ ε := Real.exp_nonneg _
  have hk : k < key.L := by omega
  have hw : SE.isNode C key.L w (k + 1) = true := hL ▸ outWire_isNode C hd
  have hA : Pr[before, A] ≤ 2 ^ key.L * δ := by
    have h := badOperands_le C lam key cs μ x w k
      (δ := ((2 : ℝ) ^ k - 1) * δ) (by
        exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hδ) (fun u hu =>
      bad_bundle_le C lam key cs μ x hinit hstep hk u (operand_isNode C hw hu))
    refine h.trans ?_
    change 2 * (((2 : ℝ) ^ k - 1) * δ) ≤ _
    rw [hL, pow_succ]
    nlinarith only [hδ]
  have he := eval_history_succ C lam (SE.params lam) key cs k
  rw [← hL] at he
  rw [he]
  refine (Lanes.prob_bind_le_add before (fun past => (after past).map (· :: past)) A _ hε ?_).trans
    (add_le_add_left hA ε)
  intro past hp hp'
  have hg : ∀ u ∈ SE.operandWires C w (k + 1), SE.GoodBundle key.N (x k)
      ((past.headD fun _ => []) u) (SE.wireValue C μ u) := not_not.mp hp'
  have htail := (hstep k hk past hp w hw hg).2
  rw [SE.laneCount, ite_eq_left ⟨rfl, hL.symm⟩, ← hL] at htail
  rw [PMF.toOuterMeasure_map_apply]
  change Pr[after past, {bs | majorityBit ((bs w).map (SE.bitX key.N (x key.L))) ≠
    C.eval SE.schemeInterpretation μ 0}] ≤ ε
  rw [← evalLayer_map_node C lam (SE.params lam) key k _ w hw, PMF.toOuterMeasure_map_apply] at htail
  exact htail

end LevelledHE.Lib.SELevelled

end
