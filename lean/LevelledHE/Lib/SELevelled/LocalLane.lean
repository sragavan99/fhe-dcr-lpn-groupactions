module

public import LevelledHE.Lib.SELevelled.LaneSupport
public import LevelledHE.Lib.SEClosed.Selection
public import LevelledHE.Proofs.lem_se_one_lane

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE

private theorem operand_count_eq (ty : NodeType) :
    NodeType.casesOn ty 2 1 = (match ty with | .nand => 2 | .ident => 1) := by cases ty <;> rfl

set_option maxHeartbeats 1500000 in
/-- Given supported, good operand bundles, the actual lane law has a valid output
and the single-lane error used by the independent vote bounds. This is the SE variant
of Part I's `Lib.Lanes.conditional_lane_failure_of_valid_transitions`. -/
theorem lane_error_of_good {lam L : ℕ} {data : SE.LevelledKeyData}
    (ht : SE.SetupTests lam) (hd : KeyDataFacts (SE.params lam) L data)
    (i : ℕ) (hi : i < L) {α : Type} (ws : List α) (prev : α → List SE.Pair)
    (ty : NodeType) (values : α → Bool) (v : Bool)
    (hv : (match ty with
        | .nand => !((ws.map values).getD 0 false && (ws.map values).getD 1 false)
        | .ident => (ws.map values).getD 0 false) = v)
    (hws : ws.length = NodeType.casesOn ty 2 1)
    (hp : ∀ w ∈ ws, ∃ j, (prev w).length = 2 ^ j)
    (hr : ∀ w ∈ ws, ∀ c ∈ prev w, SE.PairInRange data.ek.N c)
    (hg : ∀ w ∈ ws, SE.GoodBundle data.ek.N
      (data.exponents.getD (i * ((SE.params lam).Gamma + 1)) 0) (prev w) (values w)) :
    let p := SE.params lam
    let x := data.exponents.getD ((i + 1) * (p.Gamma + 1)) 0
    let law := (SE.DrawComp.run (SE.lane p data.ek i ty (ws.map prev))).eval
    (∀ c ∈ law.support, SE.ValidLane data.ek.N x c) ∧
      Pr[law, {c | SE.bitX data.ek.N x c ≠ v}] ≤ 1 / 100 := by
  let p := SE.params lam
  let N := data.ek.N
  let base := i * (p.Gamma + 1)
  let x (h : ℕ) := data.exponents.getD (base + h) 0
  let tables (h : ℕ) : SE.TransitionKey p.toTransitionParams :=
    ⟨(SE.TransitionData.mk N ((data.ek.layerTables p i).getD h [])).toPublic p.toTransitionParams,
      x h, x (h + 1)⟩
  let select := (SE.DrawComp.run (SE.selectLaneInputs (ws.map prev))).eval
  let circuit := fun sel => SE.laneCircuit p.t p.ell N ty sel
  let run (sel : List (List SE.Pair)) :=
    (SE.DrawComp.run (SE.laneRun p.toTransitionParams p.Gamma (fun h => (tables (h + 1)).pub)
      (circuit sel) (SE.derivedInputs (tables 0).pub))).eval
  have hkey : SE.IsKeyModulus p.toTransitionParams N := hd.keyModulus
  have hx (j : ℕ) : x j < 2 ^ p.ell := by
    change data.exponents.getD (base + j) 0 < 2 ^ (SE.params lam).ell
    exact exponent_getD_lt hd (base + j)
  have hdst : data.exponents.getD ((i + 1) * (p.Gamma + 1)) 0 = x (p.Gamma + 1) := by
    dsimp only [x, base]
    rw [Nat.add_mul, Nat.one_mul]
  have ht' (h : ℕ) (hh : h ≤ p.Gamma) :
      (tables h).Valid ∧ (tables h).pub.N = N ∧ (tables h).src = x h ∧ (tables h).dst = x (h + 1) :=
    ⟨layer_table_valid hd i hi h hh, rfl, rfl, rfl⟩
  have hshape (sel : List (List SE.Pair)) (hs : sel ∈ select.support) :
      sel.length = NodeType.casesOn ty 2 1 ∧
      ∀ B ∈ sel, B.length = 33 ∧ ∀ c ∈ B, SE.PairInRange N c := by
    obtain ⟨hlen, hrange⟩ := supported_selection (ws.map prev) sel (fun B hB => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hB
      exact hp w hw) (fun B hB => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hB
        exact hr w hw) hs
    exact ⟨hlen.trans ((List.length_map _).trans hws), hrange⟩
  have hlane (sel : List (List SE.Pair)) (hs : sel ∈ select.support) :=
    let spec := @SEClosed.laneCircuit_spec lam ht N hkey ty sel ((hshape sel hs).1.trans (operand_count_eq ty)) (hshape sel hs).2
    lem_se_one_lane lam ht N hd.modulus x (fun h _ => hx h) tables ht'
      (circuit sel) spec.2.2.2.1 spec.1 spec.2.1 (spec.1 ▸ spec.2.2.2.2.1) spec.2.2.1
  have hlaw : (SE.DrawComp.run (SE.lane p data.ek i ty (ws.map prev))).eval = select.bind run := by
    simp only [SE.lane, SE.laneFromTables, SE.laneWithInputs, eval_draw_bind]
    rfl
  change (∀ c ∈ (SE.DrawComp.run (SE.lane p data.ek i ty (ws.map prev))).eval.support,
    SE.ValidLane N (data.exponents.getD ((i + 1) * (p.Gamma + 1)) 0) c) ∧
    Pr[(SE.DrawComp.run (SE.lane p data.ek i ty (ws.map prev))).eval,
      {c | SE.bitX N (data.exponents.getD ((i + 1) * (p.Gamma + 1)) 0) c ≠ v}] ≤ 1 / 100
  rw [hlaw, hdst]
  constructor
  · intro c hc
    rw [PMF.mem_support_bind_iff] at hc
    obtain ⟨sel, hs, hc⟩ := hc
    change c ∈ (SE.DrawComp.run (SE.laneRun p.toTransitionParams p.Gamma
      (fun h => (tables (h + 1)).pub) (circuit sel) (SE.derivedInputs (tables 0).pub))).eval.support at hc
    rw [SE.laneRun, eval_draw_bind, PMF.mem_support_bind_iff] at hc
    obtain ⟨coins, _, hc⟩ := hc
    rw [eval_draw_pure, PMF.mem_support_pure_iff] at hc
    subst c
    exact (hlane sel hs).1 coins
  · let A := {sel | ¬ OperandSelectionsGood N (x 0) values ws sel}
    have hg' : ∀ w ∈ ws, SE.GoodBundle N (x 0) (prev w) (values w) := by
      intro w hw
      dsimp only [N, x, base, p, Nat.add_zero]
      exact hg w hw
    have hsel := @operand_selection_failure_le α N (x 0) values ws prev hp hg'
    change Pr[select, A] ≤ (ws.length : ℝ) / 1000 at hsel
    have hlen : (ws.length : ℝ) ≤ 2 := by cases ty <;> norm_num [hws]
    refine (Lanes.prob_bind_le_add select run A _ (show 0 ≤ (1 / 2048 : ℝ) by norm_num) ?_).trans ?_
    · intro sel hs hA
      have hgood : OperandSelectionsGood N (x 0) values ws sel := not_not.mp hA
      have hb := @SEClosed.laneCircuit_valuesAt lam N (x 0) ht hkey (hx 0) α
        values ty ws sel (hws.trans (operand_count_eq ty)) (hshape sel hs).2 hgood
      have hb' : ((circuit sel).valuesAt (List.ofFn (fun j : Fin p.ell => (x 0).testBit j.val))
          p.Gamma).getD 0 false = v := by
        cases ty <;> exact hb.trans hv
      have h := (hlane sel hs).2.le
      change Pr[run sel, {c | SE.bitX N (x (p.Gamma + 1)) c ≠ _}] ≤ _ at h
      rw [hb'] at h
      exact h
    · linarith only [hsel, hlen]

end LevelledHE.Lib.SELevelled

end
