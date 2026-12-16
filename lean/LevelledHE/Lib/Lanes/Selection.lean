module

public import LevelledHE.Lib.Lanes.NodeSupport
public import LevelledHE.Lib.Samplers.Field
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.EventCalculus
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The lane selections are uniform and a majority of the 33 selections is good with high probability. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Circuits Cslib.Probability
open scoped ENNReal

open Classical in
/-- A lane counts as a certified vote if it is a unit and has the required decoded bit. -/
noncomputable def certifiedVote (N : ℕ) (b : Bool) (c : ℕ) : Bool :=
  decide (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b)

theorem certifiedVote_spec (N : ℕ) (b : Bool) (c : ℕ) :
    certifiedVote N b c ↔ IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b := by
  simp only [certifiedVote, decide_eq_true_eq]

/-- All 33 positions are present, and at least 17 certify the requested bit. -/
def SelectionGood (N : ℕ) (b : Bool) (xs : List ℕ) : Prop :=
  xs.length = 33 ∧ 17 ≤ (xs.filter (certifiedVote N b)).length

private theorem selectIndex_pow_law (j : ℕ) :
    ProbComp.eval (DrawComp.run (selectIndex (2 ^ j))) =
      (PMF.uniformOfFintype (Fin (2 ^ j))).map Fin.val := by
  have hpos : 0 < (2 : ℕ) ^ j := by positivity
  let _ : NeZero ((2 : ℕ) ^ j) := ⟨hpos.ne'⟩
  ext i
  rw [Lib.Samplers.eval_run_selectIndex]
  by_cases hi : i < 2 ^ j
  · rw [PMF.map_apply_eq_of_unique _ (a₀ := ⟨i, hi⟩) rfl fun _ _ h => Fin.ext h]
    simp only [ite_eq_left hi, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hi]
    symm
    exact PMF.map_apply_eq_zero_of_forall_ne _ fun a _ h => hi (h ▸ a.isLt)

private theorem selectIndex_law (n : ℕ) [NeZero n] (h : ∃ j, n = 2 ^ j) :
    ProbComp.eval (DrawComp.run (selectIndex n)) =
      (PMF.uniformOfFintype (Fin n)).map Fin.val := by
  obtain ⟨j, rfl⟩ := h
  exact selectIndex_pow_law j

private theorem list_ofFn_getD {α : Type} (B : List α) (d : α) :
    (List.ofFn fun i : Fin B.length => B.getD i d) = B := by
  calc
    (List.ofFn fun i : Fin B.length => B.getD i d) = List.ofFn B.get := by
      congr 1
      funext i
      rw [List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]
    _ = B := List.ofFn_get B

/-- Uniform selection from a supported good bundle has failure probability at most one eighth. -/
theorem selectLane_failure_le (N : ℕ) (b : Bool) (B : List ℕ)
    (hpow : ∃ j, B.length = 2 ^ j) (hgood : GoodBundle N B b) :
    Pr[ProbComp.eval (DrawComp.run (selectLane B)), {c | ¬ certifiedVote N b c}] ≤ 1/8 := by
  classical
  obtain ⟨j, hj⟩ := hpow
  have hpos : 0 < B.length := hj ▸ (by positivity : (0 : ℕ) < 2 ^ j)
  let _ : NeZero B.length := ⟨hpos.ne'⟩
  let get := fun i : Fin B.length => B.getD i 0
  have hind :
      ProbComp.eval (DrawComp.run (selectIndex B.length)) =
        (PMF.uniformOfFintype (Fin B.length)).map Fin.val :=
    selectIndex_law B.length ⟨j, hj⟩
  have hselect : ProbComp.eval (DrawComp.run (selectLane B)) =
      (PMF.uniformOfFintype (Fin B.length)).map get := by
    simp only [selectLane, eval_run_eq_evalWith, OracleComp.evalWith_bind, OracleComp.evalWith_pure]
    rw [← eval_run_eq_evalWith, hind]
    let U := PMF.uniformOfFintype (Fin B.length)
    change (U.map Fin.val).bind (PMF.pure ∘ fun i => B.getD i 0) = U.map get
    rw [PMF.bind_pure_comp, PMF.map_comp]
    rfl
  rw [hselect, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fin]
  let bad := fun c => decide (¬ certifiedVote N b c)
  have hcount : ((Finset.univ : Finset (Fin B.length)).filter
      (fun i => i ∈ get ⁻¹' {c | ¬ certifiedVote N b c})).card = (B.filter bad).length := by
    have he := List.countP_ofFn get bad
    rw [show List.ofFn get = B from list_ofFn_getD B 0, List.countP_eq_length_filter] at he
    rw [he]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
      Set.mem_ofPred_eq, bad, decide_eq_true_eq]
  rw [hcount]
  have hc : B.length = (B.filter (certifiedVote N b)).length + (B.filter bad).length := by
    simpa only [bad, ← List.countP_eq_length_filter] using B.length_eq_countP_add_countP (certifiedVote N b)
  have hg : 7 * B.length ≤ 8 * (B.filter (certifiedVote N b)).length := (goodBundle_iff_filter N B b).mp hgood
  have hle : 8 * (B.filter bad).length ≤ B.length := by omega
  have hle' : (8 : ℝ) * (B.filter bad).length ≤ B.length := by exact_mod_cast hle
  apply (div_le_iff₀ (by exact_mod_cast hpos)).mpr
  linarith only [hle']

private theorem selection_exp_le :
    Real.exp (-2 * (33 : ℝ) * (1/2 - 1/8) ^ 2) ≤ 1 / 1000 := by
  have h₁ : (5/2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp : (5/2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h₁ _
  calc
    Real.exp (-2 * (33 : ℝ) * (1/2 - 1/8) ^ 2) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by norm_num)
    _ = (Real.exp 1 ^ 8)⁻¹ := by rw [Real.exp_neg, ← Real.exp_natCast_mul]; norm_num
    _ ≤ ((5/2 : ℝ) ^ 8)⁻¹ := inv_anti₀ (by positivity) hp
    _ ≤ 1 / 1000 := by norm_num

private theorem filter_selection_tail (hoeffding : Statements.lem_hoeffding)
    (program : DrawComp ℕ) (bad : ℕ → Bool) (n : ℕ) (hn : 1 ≤ n)
    (hmean : Pr[ProbComp.eval (DrawComp.run program), {c | bad c}] ≤ 1/8) :
    Pr[ProbComp.eval (DrawComp.run ((List.range n).mapM fun _ => program)),
      {xs | (xs.length : ℝ) * (1/2) ≤ (xs.filter bad).length}] ≤
      Real.exp (-2 * (n : ℝ) * (1/2 - 1/8) ^ 2) := by
  rw [eval_run_repeated n program]
  exact iid_filter_tail hoeffding _ bad hn hmean (by norm_num)

/-- A good input bundle yields at least 17 certified selections, except with probability at most
1/1000. All selections are drawn with replacement. -/
theorem repeated_selection_failure_le (hoeffding : Statements.lem_hoeffding)
    (N : ℕ) (b : Bool) (B : List ℕ) (hpow : ∃ j, B.length = 2 ^ j) (hgood : GoodBundle N B b) :
    Pr[ProbComp.eval (DrawComp.run ((List.range 33).mapM fun _ => selectLane B)),
      {xs | ¬ SelectionGood N b xs}] ≤ 1 / 1000 := by
  classical
  let law := ProbComp.eval (DrawComp.run ((List.range 33).mapM fun _ => selectLane B))
  let p := ProbComp.eval (DrawComp.run (selectLane B))
  let bad := fun c => decide (¬ certifiedVote N b c)
  have hmean : Pr[p, {c | bad c}] ≤ 1/8 := by
    have he : {c | bad c} = {c | ¬ certifiedVote N b c} := by
      ext c
      simp only [Set.mem_ofPred_eq, bad, decide_eq_true_eq]
    rw [he]
    exact selectLane_failure_le N b B hpow hgood
  have htail : Pr[law, {xs | (xs.length : ℝ) * (1/2) ≤ (xs.filter bad).length}] ≤
      Real.exp (-2 * (33 : ℝ) * (1/2 - 1/8) ^ 2) := by
    exact filter_selection_tail hoeffding (selectLane B) bad 33 (by decide) hmean
  refine (PMF.toOuterMeasure_toReal_mono_on_support law ?_).trans (htail.trans selection_exp_le)
  intro xs hxs hfail
  change xs ∈ (ProbComp.eval (DrawComp.run ((List.range 33).mapM fun _ => selectLane B))).support at hxs
  rw [eval_run_eq_evalWith] at hxs
  have hlen := length_of_mem_evalWith_mapM _ _ _ hxs
  rw [List.length_range] at hlen
  have hcount : xs.length = (xs.filter (certifiedVote N b)).length + (xs.filter bad).length := by
    simpa only [bad, ← List.countP_eq_length_filter] using xs.length_eq_countP_add_countP (certifiedVote N b)
  have hf : (xs.filter (certifiedVote N b)).length < 17 :=
    Nat.lt_of_not_le fun h => hfail ⟨hlen, h⟩
  have hc : xs.length ≤ 2 * (xs.filter bad).length := by omega
  have hc' : (xs.length : ℝ) ≤ 2 * (xs.filter bad).length := by exact_mod_cast hc
  change (xs.length : ℝ) * (1/2) ≤ (xs.filter bad).length
  linarith only [hc']

/-- Each operand has an in-order list of selections with at least 17 certified votes. -/
def OperandSelectionsGood {α : Type} (N : ℕ) (b : α → Bool) (ws : List α)
    (sel : List (List ℕ)) : Prop :=
  sel.length = ws.length ∧
    ∀ i : Fin ws.length, SelectionGood N (b (ws.get i)) (sel.getD i [])

/-- A union bound over the operands gives their joint selection-error bound. -/
theorem operand_selection_failure_le {α : Type} (hoeffding : Statements.lem_hoeffding)
    (N : ℕ) (b : α → Bool) (ws : List α) (prev : α → List ℕ)
    (hpow : ∀ w ∈ ws, ∃ j, (prev w).length = 2 ^ j)
    (hgood : ∀ w ∈ ws, GoodBundle N (prev w) (b w)) :
    Pr[ProbComp.eval (DrawComp.run ((ws.map prev).mapM fun B => (List.range 33).mapM fun _ => selectLane B)),
      {sel | ¬ OperandSelectionsGood N b ws sel}] ≤ (ws.length : ℝ) / 1000 := by
  classical
  let f := fun w => (List.range 33).mapM fun _ => selectLane (prev w)
  let law := ProbComp.eval (DrawComp.run (ws.mapM f))
  let E := fun i : Fin ws.length => {sel : List (List ℕ) | ¬ SelectionGood N (b (ws.get i)) (sel.getD i [])}
  rw [List.mapM_map]
  change Pr[law, _] ≤ _
  have hsub : Pr[law, {sel | ¬ OperandSelectionsGood N b ws sel}] ≤ Pr[law, ⋃ i, E i] := by
    apply PMF.toOuterMeasure_toReal_mono_on_support
    intro sel hs hfail
    change sel ∈ (ProbComp.eval (DrawComp.run (ws.mapM f))).support at hs
    rw [eval_run_eq_evalWith] at hs
    have hlen := length_of_mem_evalWith_mapM _ _ _ hs
    exact Set.mem_iUnion.mpr (not_forall.mp (fun hg => hfail ⟨hlen, hg⟩))
  calc
    _ ≤ Pr[law, ⋃ i, E i] := hsub
    _ ≤ ∑ i : Fin ws.length, Pr[law, E i] := prob_iUnion_le_sum law E
    _ ≤ ∑ _i : Fin ws.length, (1 : ℝ) / 1000 := by
      apply Finset.sum_le_sum
      intro i _
      have hwi : ws.get i ∈ ws := List.get_mem ws i
      have ht := repeated_selection_failure_le hoeffding N (b (ws.get i)) (prev (ws.get i))
        (hpow _ hwi) (hgood _ hwi)
      have hlaw : law.map (fun sel => sel.getD i []) = ProbComp.eval (DrawComp.run (f (ws.get i))) := by
        simp only [law, eval_run_eq_evalWith, evalWith_mapM_getD]
      have ht' : Pr[ProbComp.eval (DrawComp.run (f (ws.get i))), {xs | ¬ SelectionGood N (b (ws.get i)) xs}] ≤
          1 / 1000 := ht
      rw [← hlaw, PMF.toOuterMeasure_map_apply] at ht'
      exact ht'
    _ = (ws.length : ℝ) / 1000 := by simp [nsmul_eq_mul, div_eq_mul_inv]

end LevelledHE.Lib.Lanes

end
