module

public import LevelledHE.Lib.Closed.SelectionCircuit
public import LevelledHE.Lib.Lanes.GenericTails
public import LevelledHE.Sanity.Chain
public import LevelledHE.Proofs.lem_hoeffding
public import LevelledHE.Statements.lem_closed_lane

/-! The closed lane draws fresh selections and returns a residue regardless of correctness. -/

@[expose] public section

namespace LevelledHE.Lib.Closed

open Cslib Cslib.Probability Lib.Lanes

private theorem selectLane_mem (B : List ℕ) (hp : ∃ j, B.length = 2 ^ j) {c : ℕ}
    (hc : c ∈ (ProbComp.eval (DrawComp.run (selectLane B))).support) : c ∈ B := by
  obtain ⟨j, hj⟩ := hp
  rw [eval_run_eq_evalWith, selectLane, OracleComp.evalWith_bind, PMF.mem_support_bind_iff] at hc
  obtain ⟨i, hi, hci⟩ := hc
  simp only [OracleComp.evalWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hci
  rw [← eval_run_eq_evalWith, hj, PMF.mem_support_iff, Lib.Samplers.eval_run_selectIndex] at hi
  have hlt : i < 2 ^ j := by
    by_contra h
    exact hi (ite_eq_right h)
  rw [hci]
  exact List.getD_mem 0 (hj.symm ▸ hlt)

private theorem selections_support {α : Type} (ws : List α) (prev : α → List ℕ)
    (N : ℕ) (hpow : ∀ w ∈ ws, ∃ j, (prev w).length = 2 ^ j)
    (hlt : ∀ w ∈ ws, ∀ c ∈ prev w, c < N ^ 2) {sel : List (List ℕ)}
    (hs : sel ∈ (ProbComp.eval (DrawComp.run
      ((ws.map prev).mapM fun B => (List.range 33).mapM fun _ => selectLane B))).support) :
    sel.length = ws.length ∧ ∀ B ∈ sel, B.length = 33 ∧ ∀ c ∈ B, c < N ^ 2 := by
  rw [List.mapM_map, Sanity.Samplers.support_run] at hs
  have hrel := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hs
  refine ⟨hrel.length_eq.symm, fun B hB => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  have hi' : i < ws.length := hrel.length_eq.symm ▸ hi
  have hdraw := Sanity.Chain.forall₂_getElem hrel i hi' hi
  have hlaw := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hdraw
  refine ⟨hlaw.length_eq.symm.trans List.length_range, fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have hk' : k < (List.range 33).length := hlaw.length_eq.symm ▸ hk
  have hcoin := Sanity.Chain.forall₂_getElem hlaw k hk' hk
  rw [← Sanity.Samplers.support_run] at hcoin
  have hw : ws[i] ∈ ws := List.getElem_mem hi'
  exact hlt _ hw _ (selectLane_mem _ (hpow _ hw) hcoin)

/-- On any reachable good operands with positive power-of-two lengths, one closed lane fails
with probability at most one percent. -/
theorem closedLane_failure_le (lane : Statements.lem_closed_lane)
    (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) (lam : ℕ) (ht : S.Tests lam)
    (key : TransitionKey (S.tp lam)) (hk : key.IsClosed)
    {α : Type} (val : α → Bool) (ty : NodeType) (ws : List α) (prev : α → List ℕ)
    (hw : ws.length = (match ty with | .nand => 2 | .ident => 1))
    (hpow : ∀ w ∈ ws, ∃ j, (prev w).length = 2 ^ j)
    (hlt : ∀ w ∈ ws, ∀ c ∈ prev w, c < key.pub.N ^ 2)
    (hgood : ∀ w ∈ ws, GoodBundle key.pub.N (prev w) (val w)) :
    let b := match ty with
      | .nand => !((ws.map val).getD 0 false && (ws.map val).getD 1 false)
      | .ident => (ws.map val).getD 0 false
    Pr[ProbComp.eval (DrawComp.run (S.closedLane lam key.pub ty (ws.map prev))),
      {c | ¬ (IsUnit (c : ZMod (key.pub.N ^ 2)) ∧ decodedBit key.pub.N c = b)}] ≤ 1 / 100 := by
  let b := match ty with
    | .nand => !((ws.map val).getD 0 false && (ws.map val).getD 1 false)
    | .ident => (ws.map val).getD 0 false
  let draw := (ws.map prev).mapM fun B => (List.range 33).mapM fun _ => selectLane B
  let p := ProbComp.eval (DrawComp.run draw)
  let q := fun sel => ProbComp.eval (DrawComp.run (S.closedLaneWithSelections lam key.pub ty sel))
  let E := {sel | ¬ OperandSelectionsGood key.pub.N val ws sel}
  let F := {c : ℕ | ¬ (IsUnit (c : ZMod (key.pub.N ^ 2)) ∧ decodedBit key.pub.N c = b)}
  have hbind : ProbComp.eval (DrawComp.run (S.closedLane lam key.pub ty (ws.map prev))) = p.bind q := by
    simp only [LevelledSetup.closedLane, p, q, draw, eval_run_eq_evalWith, OracleComp.evalWith_bind]
  change Pr[ProbComp.eval (DrawComp.run (S.closedLane lam key.pub ty (ws.map prev))), F] ≤ _
  rw [hbind]
  have hbad := operand_selection_failure_le lem_hoeffding key.pub.N val ws prev hpow hgood
  have htail : Pr[p.bind q, F] ≤ Pr[p, E] + 1 / 1024 := by
    apply prob_bind_le_add p q E F (by norm_num)
    intro sel hsel hE
    have hs := selections_support ws prev key.pub.N hpow hlt hsel
    have hv := closedLaneCircuit_valuesAt S hgen lam ht key hk val ty ws sel hw (not_not.mp hE)
    have hr := (lane S hgen lam ht key hk ty sel (hs.1.trans hw) hs.2).2
    change Pr[q sel, {c | ¬ (IsUnit (c : ZMod (key.pub.N ^ 2)) ∧
      decodedBit key.pub.N c = ((S.closedLaneCircuit lam key.pub.N ty sel).valuesAt
        (List.ofFn (exponentBits (S.tp lam) key.pub.N)) (S.prm lam).Gamma).getD 0 false)}] < _ at hr
    rw [hv] at hr
    cases ty <;> exact hr.le
  have hw2 : ws.length ≤ 2 := by
    rw [hw]
    cases ty <;> decide
  have hw2' : (ws.length : ℝ) ≤ 2 := by exact_mod_cast hw2
  linarith only [htail, hbad, hw2']

/-- The conditional gate law is an independent product, so the generic (7/8) vote tail
gives the closed evaluator's exponential bound. -/
theorem closedGateBundle_failure_le (S : LevelledSetup) (lam : ℕ)
    (pub : TransitionPublic (S.tp lam)) (ty : NodeType) (operands : List (List ℕ)) (b : Bool)
    (n : ℕ) (hn : 0 < n)
    (hf : Pr[ProbComp.eval (DrawComp.run (S.closedLane lam pub ty operands)),
      {c | ¬ (IsUnit (c : ZMod (pub.N ^ 2)) ∧ decodedBit pub.N c = b)}] ≤ 1 / 100) :
    Pr[ProbComp.eval (DrawComp.run (S.closedGateBundle lam pub ty operands n)),
      {B | ¬ GoodBundle pub.N B b}] ≤ Real.exp (-(n : ℝ) / 38) := by
  classical
  let p := ProbComp.eval (DrawComp.run (S.closedLane lam pub ty operands))
  let prod := PMF.iid p n
  let correct (c : ℕ) (v : Bool) := IsUnit (c : ZMod (pub.N ^ 2)) ∧ decodedBit pub.N c = v
  let vote := fun c => @decide (correct c b) (Classical.propDecidable _)
  have hprod : prod.map (fun v i => vote (v i)) =
      PMF.pi (fun i => (prod.map (fun v j => vote (v j))).map fun bits => bits i) := by
    have hm : prod.map (fun v i => vote (v i)) = PMF.pi (fun _ : Fin n => p.map vote) := by
      change (PMF.iid p n).map _ = _
      rw [← PMF.iid_map, ← PMF.piFin_const, PMF.piFin_eq_pi]
    rw [hm]
    simp only [PMF.pi_map_eval]
  have hsucc (i : Fin n) : 1 - (1 / 100 : ℝ) ≤ Pr[prod, {v | correct (v i) b}] := by
    have he : {v : Fin n → ℕ | correct (v i) b} = (fun v => v i) ⁻¹' {c | correct c b} := rfl
    rw [he, ← PMF.toOuterMeasure_map_apply]
    change 1 - (1 / 100 : ℝ) ≤ Pr[(PMF.iid p n).map (fun v => v i), {c | correct c b}]
    rw [← PMF.piFin_const, PMF.piFin_map_eval]
    have h := PMF.toOuterMeasure_toReal_add_compl p {c | correct c b}
    change Pr[p, {c | correct c b}] + Pr[p, {c | ¬ correct c b}] = 1 at h
    linarith only [h, hf]
  have hi (B : List ℕ) : GoodBundle pub.N B b ↔ LaneVotes.IsGood (7 / 8) correct b B := by
    rw [goodBundle_iff_filter, LaneVotes.IsGood, LaneVotes.correctCount]
    have he : (B.filter fun c : ℕ => decide (IsUnit (c : ZMod (pub.N ^ 2)) ∧
        decodedBit pub.N c = b)) = B.filter vote := by
      apply congrArg (fun f : ℕ → Bool => B.filter f)
      funext c
      exact Bool.eq_iff_iff.mpr (by simp only [vote, correct, decide_eq_true_eq])
    rw [he]
    change 7 * B.length ≤ 8 * (B.filter vote).length ↔
      (7 / 8 : ℝ) * B.length ≤ (B.filter vote).length
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  have htail := (conditional_vote_tails hn prod id correct b
    (a := 7 / 8) (p := 1 / 100) (by norm_num) (by norm_num) hprod hsucc).1
  rw [LevelledSetup.closedGateBundle, eval_run_repeated, PMF.toOuterMeasure_map_apply]
  have hs : List.ofFn ⁻¹' {B : List ℕ | ¬ GoodBundle pub.N B b} =
      {v : Fin n → ℕ | ¬ LaneVotes.IsGood (7 / 8) correct b (List.ofFn v)} := by
    ext v
    exact not_congr (hi _)
  rw [hs]
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith only [hn']

end LevelledHE.Lib.Closed

end
