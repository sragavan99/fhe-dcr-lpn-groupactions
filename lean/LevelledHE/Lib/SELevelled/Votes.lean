module

public import LevelledHE.Lib.SELevelled.Distribution
public import LevelledHE.Proofs.lem_majority_selections
public import LevelledHE.Proofs.lem_hoeffding
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Probability
open LevelledHE.SE

open Classical in
/-- The selection counts the valid pairs that decode to the operand bit. -/
noncomputable def correctVote (N x : ℕ) (b : Bool) (c : SE.Pair) : Bool :=
  decide (SE.CorrectLane N x c b)

/-- A full batch with enough certified selections to force its majority. -/
def SelectionGood (N x : ℕ) (b : Bool) (selected : List SE.Pair) : Prop :=
  selected.length = 33 ∧ 17 ≤ (selected.filter (correctVote N x b)).length

private theorem selection_exp_le :
    Real.exp (-2 * (33 : ℝ) * (7 / 8 - 1 / 2) ^ 2) ≤ 1 / 1000 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc
    _ ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by norm_num)
    _ = (Real.exp 1 ^ 8)⁻¹ := by rw [Real.exp_neg, ← Real.exp_natCast_mul]; norm_num
    _ ≤ ((5 / 2 : ℝ) ^ 8)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he _)
    _ ≤ _ := by norm_num

/-- Part I's `lem_majority_selections` applied to the actual independent SE selections. -/
theorem repeated_selection_failure_le (N x : ℕ) (b : Bool) (B : List SE.Pair)
    (hp : ∃ j, B.length = 2 ^ j) (hg : SE.GoodBundle N x B b) :
    Pr[(SE.DrawComp.run ((List.range 33).mapM fun _ => SE.selectLane B)).eval,
      {B' | ¬ SelectionGood N x b B'}] ≤ 1 / 1000 := by
  classical
  obtain ⟨j, hj⟩ := hp
  let : NeZero B.length := ⟨hj.symm ▸ pow_ne_zero _ (by decide)⟩
  let u := PMF.uniformOfFintype (Fin B.length)
  let good := correctVote N x b
  rw [eval_draw_repeated, eval_selectLane ⟨j, hj⟩, PMF.iid_map, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  have ht := lem_majority_selections SE.Pair B good (7 / 8) 33
    (by norm_num) (by norm_num) (by norm_num) hg
  apply le_trans _ ((ht.1.trans ht.2.1).trans selection_exp_le)
  apply PMF.toOuterMeasure_toReal_mono (PMF.iid u 33)
  intro v hv
  change ¬ SelectionGood N x b (List.ofFn (fun i => B.get (v i))) at hv
  change ((Finset.univ.filter fun i => good (B.get (v i))).card) ≤ 33 / 2
  have hcount := List.countP_ofFn (fun i => B.get (v i)) good
  rw [List.countP_eq_length_filter] at hcount
  rw [← hcount]
  by_contra! hi
  exact hv ⟨List.length_ofFn, hi⟩

/-- Each operand has an in-order selection batch with enough votes for its own value. -/
def OperandSelectionsGood {α : Type} (N x : ℕ) (b : α → Bool) (ws : List α)
    (selected : List (List SE.Pair)) : Prop :=
  selected.length = ws.length ∧
    ∀ i : Fin ws.length, SelectionGood N x (b (ws.get i)) (selected.getD i [])

/-- The Part I operand union bound, using the general majority-selection result for pairs. -/
theorem operand_selection_failure_le {α : Type} (N x : ℕ) (b : α → Bool)
    (ws : List α) (prev : α → List SE.Pair)
    (hp : ∀ w ∈ ws, ∃ j, (prev w).length = 2 ^ j)
    (hg : ∀ w ∈ ws, SE.GoodBundle N x (prev w) (b w)) :
    Pr[(SE.DrawComp.run (SE.selectLaneInputs (ws.map prev))).eval,
      {selected | ¬ OperandSelectionsGood N x b ws selected}] ≤ (ws.length : ℝ) / 1000 := by
  classical
  let draw := fun w => (List.range 33).mapM fun _ => SE.selectLane (prev w)
  let law := (SE.DrawComp.run (ws.mapM draw)).eval
  let E (i : Fin ws.length) := {selected : List (List SE.Pair) |
    ¬ SelectionGood N x (b (ws.get i)) (selected.getD i [])}
  rw [SE.selectLaneInputs, List.mapM_map]
  change Pr[law, _] ≤ _
  calc
    _ ≤ Pr[law, ⋃ i, E i] := by
      apply PMF.toOuterMeasure_toReal_mono_on_support
      intro selected hs hfail
      exact Set.mem_iUnion.mpr (not_forall.mp
        (fun h => hfail ⟨length_of_mem_draw_mapM ws draw hs, h⟩))
    _ ≤ ∑ i : Fin ws.length, Pr[law, E i] := Lanes.prob_iUnion_le_sum law E
    _ ≤ ∑ _i : Fin ws.length, (1 : ℝ) / 1000 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ws.get i ∈ ws := List.get_mem ws i
      have hlaw : law.map (fun selected => selected.getD i []) =
          (SE.DrawComp.run (draw (ws.get i))).eval := by
        simp only [law, eval_draw, Lanes.evalWith_mapM_getD]
      have ht := repeated_selection_failure_le N x (b (ws.get i)) (prev (ws.get i)) (hp _ hi) (hg _ hi)
      rw [← hlaw, PMF.toOuterMeasure_map_apply] at ht
      exact ht
    _ = (ws.length : ℝ) / 1000 := by simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The Part I independent-bundle Hoeffding bounds, with pair validity in the vote predicate. -/
theorem bundle_tails (N x : ℕ) (b : Bool) (p : PMF SE.Pair) {n : ℕ} (hn : 1 ≤ n)
    (hv : ∀ c ∈ p.support, SE.ValidLane N x c)
    (hf : Pr[p, {c | SE.bitX N x c ≠ b}] ≤ 1 / 100) :
    let law := (PMF.iid p n).map List.ofFn
    Pr[law, {B | ¬ SE.GoodBundle N x B b}] ≤ Real.exp (-(n : ℝ) / 50) ∧
    Pr[law, {B | majorityBit (B.map (SE.bitX N x)) ≠ b}] ≤ Real.exp (-(n : ℝ) / 4) := by
  classical
  let good := correctVote N x b
  let bad := fun c => decide (¬ good c)
  let law := (PMF.iid p n).map List.ofFn
  have hp : Pr[p, {c | bad c}] ≤ 1 / 100 :=
    (PMF.toOuterMeasure_toReal_mono_on_support p (fun c hc h => by
      change bad c = true at h
      change SE.bitX N x c ≠ b
      simpa only [bad, good, correctVote, decide_eq_true_eq,
        SE.CorrectLane, hv c hc, true_and] using h)).trans hf
  have hcount (B : List SE.Pair) : B.length = (B.filter good).length + (B.filter bad).length := by
    simpa only [bad, ← List.countP_eq_length_filter] using B.length_eq_countP_add_countP good
  have hcountR (B : List SE.Pair) : (B.length : ℝ) = (B.filter good).length + (B.filter bad).length := by
    exact_mod_cast hcount B
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  constructor
  · refine (PMF.toOuterMeasure_toReal_mono law
      (t := {B | (B.length : ℝ) * (1/8) ≤ (B.filter bad).length}) ?_).trans <|
      (Lanes.iid_filter_tail lem_hoeffding p bad hn hp (by norm_num)).trans <|
        Real.exp_le_exp.mpr (by nlinarith only [hn'])
    intro B hB
    change ¬ ((7 / 8 : ℝ) * (B.length : ℝ) ≤ (B.filter good).length) at hB
    change (B.length : ℝ) * (1 / 8) ≤ (B.filter bad).length
    linarith only [hcountR B, lt_of_not_ge hB]
  · refine (PMF.toOuterMeasure_toReal_mono law
      (t := {B | (B.length : ℝ) * (1/2) ≤ (B.filter bad).length}) ?_).trans <|
      (Lanes.iid_filter_tail lem_hoeffding p bad hn hp (by norm_num)).trans <|
        Real.exp_le_exp.mpr (by nlinarith only [hn'])
    intro B hB
    change (B.length : ℝ) * (1 / 2) ≤ (B.filter bad).length
    by_contra! h
    have ho : B.length < 2 * (B.filter good).length := by
      exact_mod_cast (show (B.length : ℝ) < 2 * (B.filter good).length by
        linarith only [hcountR B, h])
    exact hB (Lanes.majorityBit_eq_of_filter B (SE.bitX N x) good b
      (fun c hc => (of_decide_eq_true hc : SE.CorrectLane N x c b).2) ho)

end LevelledHE.Lib.SELevelled

end
