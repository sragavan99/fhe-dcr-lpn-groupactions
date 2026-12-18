module

public import LevelledHE.Lib.SEClosed.Setup
public import LevelledHE.Lib.SEClosed.Selection
import LevelledHE.Proofs.lem_se_closed_lane
import LevelledHE.Sanity.Chain

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability Lib.SELevelled Lib.SESecurity

/-- The invariant needed to invoke the actual selection law: each reachable bundle has a
positive power-of-two count, canonical fields, and a certified majority. -/
def Ready (N x : ℕ) (b : Bool) (B : List SE.Pair) : Prop :=
  (∃ j, B.length = 2 ^ j) ∧ (∀ c ∈ B, SE.PairInRange N c) ∧ SE.GoodBundle N x B b

/-- Sanitizing malformed minority lanes preserves the certified majority. -/
theorem closedInputBundle_ready {lam : ℕ} (ht : SE.SetupTests lam)
    {key : SE.ClosedKey (SE.params lam).toTransitionParams} (hk : key.Valid)
    {B : List SE.Pair} {b : Bool}
    (hlen : B.length = 1 ∨ B.length = (SE.params lam).nu)
    (hbytes : ∀ c ∈ B, c.1 < 2 ^ (4 * (SE.params lam).t) ∧ c.2 < 2 ^ (4 * (SE.params lam).t))
    (hgood : SE.GoodBundle key.publicData.N key.x B b) :
    Ready key.publicData.N key.x b
      (SE.closedInputBundle (SE.params lam).t (SE.params lam).nu key.publicData.N
        (B.flatMap (SE.pairWord (SE.params lam).t))) := by
  let p := SE.params lam
  let N := key.publicData.N
  let clean := fun c : SE.Pair => if SE.PairUnit N c then c else (1, 1)
  have ht0 : 0 < p.t := (by decide : 0 < 64).trans_le ht.t_ge
  have hν : 0 < p.nu := Nat.pow_pos (by decide)
  rw [SE.closedInputBundle, readClosedLanes_pairWord ht0 hν hlen hbytes]
  change Ready N key.x b (B.map clean)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]
    rcases hlen with h | h
    · exact ⟨0, h⟩
    · exact ⟨_, h⟩
  · intro c hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    unfold clean
    split
    · rename_i hd
      exact hd.1
    · have hN := one_lt_of_isModulus hk.1
      have h := one_lt_pow₀ hN (show 2 ≠ 0 by decide)
      exact ⟨h, h⟩
  · classical
    let good := correctVote N key.x b
    have hcount : (B.filter good).length ≤ ((B.map clean).filter good).length := by
      rw [List.filter_map, List.length_map]
      simp only [← List.countP_eq_length_filter]
      apply List.countP_mono_left
      intro c _ hc
      have hcorrect : SE.CorrectLane N key.x c b := decide_eq_true_eq.mp hc
      obtain ⟨μ, hμ⟩ := hcorrect.1
      simpa only [Function.comp_apply, clean, ite_eq_left hμ.1] using hc
    change (7/8 : ℝ) * ((B.map clean).length : ℝ) ≤ (↑((B.map clean).filter good).length)
    rw [List.length_map]
    exact hgood.trans (by exact_mod_cast hcount)

theorem constantPair_ready {lam : ℕ}
    {key : SE.ClosedKey (SE.params lam).toTransitionParams} (hk : key.Valid) (b : Bool) :
    Ready key.publicData.N key.x b [SE.constantPair key.publicData.N b] := by
  have hc := correctLane_constantPair (x := key.x)
    hk.2.2.2.2.2.2.modulus (one_lt_of_isModulus hk.1) b
  refine ⟨⟨0, rfl⟩, ?_, goodBundle_singleton hc⟩
  obtain ⟨μ, hμ⟩ := hc.1
  intro c h
  rw [List.mem_singleton.mp h]
  exact hμ.1.1

private theorem mem_draw_getD_mapM {α β : Type} (xs : List α) (f : α → SE.DrawComp β)
    (d : β) (i : Fin xs.length) {out : List β}
    (hout : out ∈ (SE.DrawComp.run (xs.mapM f)).eval.support) :
    out.getD i d ∈ (f (xs.get i)).run.eval.support := by
  have h : out.getD i d ∈ ((SE.DrawComp.run (xs.mapM f)).eval.map
      (fun ys => ys.getD i d)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨out, hout, rfl⟩
  simpa only [eval_draw, Lib.Lanes.evalWith_mapM_getD] using h

/-- Part I's `selections_support` for the actual SE pair draws. -/
theorem selections_support {α : Type} (ws : List α) (prev : α → List SE.Pair)
    (N : ℕ) (hpow : ∀ w ∈ ws, ∃ j, (prev w).length = 2 ^ j)
    (hrange : ∀ w ∈ ws, ∀ c ∈ prev w, SE.PairInRange N c)
    {sel : List (List SE.Pair)} (hs : sel ∈ (SE.selectLaneInputs (ws.map prev)).run.eval.support) :
    sel.length = ws.length ∧ ∀ B ∈ sel, B.length = 33 ∧ ∀ c ∈ B, SE.PairInRange N c := by
  rw [SE.selectLaneInputs, List.mapM_map] at hs
  let draw (w : α) := (List.range 33).mapM fun _ => SE.selectLane (prev w)
  have hlen := length_of_mem_draw_mapM ws draw hs
  refine ⟨hlen, fun B hB => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  let j : Fin ws.length := ⟨i, hlen ▸ hi⟩
  have hdraw := mem_draw_getD_mapM ws draw [] j hs
  change sel.getD i [] ∈ (draw (ws.get j)).run.eval.support at hdraw
  rw [List.getD_eq_getElem _ _ hi] at hdraw
  have hbatch := length_of_mem_draw_mapM (List.range 33) (fun _ => SE.selectLane (prev (ws.get j))) hdraw
  refine ⟨hbatch.trans List.length_range, fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  let l : Fin (List.range 33).length := ⟨k, hbatch ▸ hk⟩
  have hcoin := mem_draw_getD_mapM (List.range 33) (fun _ => SE.selectLane (prev (ws.get j))) (1, 1) l hdraw
  change sel[i].getD k (1, 1) ∈ (SE.selectLane (prev (ws.get j))).run.eval.support at hcoin
  rw [List.getD_eq_getElem _ _ hk] at hcoin
  have hw : ws.get j ∈ ws := List.get_mem _ _
  exact hrange _ hw _ (mem_of_mem_selectLane (hpow _ hw) hcoin)

private theorem lane_bound {α : Type} {lam : ℕ} (ht : SE.SetupTests lam)
    {key : SE.ClosedKey (SE.params lam).toTransitionParams} (hk : key.Valid)
    (value : α → Bool) (ty : NodeType) (ws : List α) (prev : α → List SE.Pair)
    (hw : ws.length = (match ty with | .nand => 2 | .ident => 1))
    (hready : ∀ w ∈ ws, Ready key.publicData.N key.x (value w) (prev w)) :
    let p := SE.params lam
    let pub := key.transition.pub
    let law := (SE.closedLane p pub (SE.derivedInputs pub) ty (ws.map prev)).run.eval
    let b := NodeType.casesOn ty (!((ws.map value).getD 0 false && (ws.map value).getD 1 false))
      ((ws.map value).getD 0 false)
    (∀ c ∈ law.support, SE.ValidLane pub.N key.x c) ∧
      Pr[law, {c | SE.bitX pub.N key.x c ≠ b}] ≤ 1 / 100 := by
  let p := SE.params lam
  let pub := key.transition.pub
  let b : Bool := NodeType.casesOn ty (!((ws.map value).getD 0 false && (ws.map value).getD 1 false))
    ((ws.map value).getD 0 false)
  let draw := SE.selectLaneInputs (ws.map prev)
  let law := draw.run.eval
  let kernel := fun sel => (SE.closedLaneWithSelections p pub (SE.derivedInputs pub) ty sel).run.eval
  let E := {sel | ¬ OperandSelectionsGood pub.N key.x value ws sel}
  let F := {c : SE.Pair | SE.bitX pub.N key.x c ≠ b}
  have hout : (SE.closedLane p pub (SE.derivedInputs pub) ty (ws.map prev)).run.eval =
      law.bind kernel := by
    exact eval_draw_bind _ _
  have hr (sel : List (List SE.Pair)) (hsel : sel ∈ law.support) :=
    selections_support ws prev pub.N (fun w hw => (hready w hw).1)
      (fun w hw => (hready w hw).2.1) hsel
  change (∀ c ∈ (SE.closedLane p pub (SE.derivedInputs pub) ty (ws.map prev)).run.eval.support,
    SE.ValidLane pub.N key.x c) ∧
      Pr[(SE.closedLane p pub (SE.derivedInputs pub) ty (ws.map prev)).run.eval, F] ≤ 1/100
  rw [hout]
  constructor
  · intro c hc
    obtain ⟨sel, hsel, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc
    have hs := hr sel hsel
    exact (lem_se_closed_lane lam ht key hk ty sel (hs.1.trans hw) hs.2).1 c hc
  · have hbad := operand_selection_failure_le pub.N key.x value ws prev
      (fun w hw => (hready w hw).1) (fun w hw => (hready w hw).2.2)
    have htail : Pr[law.bind kernel, F] ≤ Pr[law, E] + 1 / 2048 := by
      apply Lib.Lanes.prob_bind_le_add law kernel E F (by norm_num)
      intro sel hsel hE
      have hs := hr sel hsel
      have hv := laneCircuit_valuesAt ht hk.2.2.2.2.2.2.modulus hk.2.2.2.2.2.2.src_lt
        value ty ws sel hw hs.2 (not_not.mp hE)
      have hv' : ((SE.laneCircuit p.t p.ell pub.N ty sel).valuesAt
        (List.ofFn (SE.truePoint (ell := p.ell) key.x)) p.Gamma).getD 0 false = b := by
        cases ty <;> exact hv
      have hbit := (lem_se_closed_lane lam ht key hk ty sel (hs.1.trans hw) hs.2).2
      change Pr[kernel sel, {c | SE.bitX pub.N key.x c ≠
        ((SE.laneCircuit p.t p.ell pub.N ty sel).valuesAt
          (List.ofFn (SE.truePoint (ell := p.ell) key.x)) p.Gamma).getD 0 false}] < _ at hbit
      rw [hv'] at hbit
      exact hbit.le
    have hw2 : ws.length ≤ 2 := by
      cases ty
      · exact hw.le
      · exact hw.le.trans (by decide : 1 ≤ 2)
    have hw2' : (ws.length : ℝ) ≤ 2 := by exact_mod_cast hw2
    change Pr[law, E] ≤ (ws.length : ℝ) / 1000 at hbad
    linarith only [htail, hbad, hw2']

/-- A gate's independent lane invocations preserve canonical bundle shape and satisfy
the Part I vote tail (which here gives an estimate stronger than the requested exponent). -/
theorem closedGateBundle_ready_failure_le {α : Type} {lam : ℕ} (ht : SE.SetupTests lam)
    {key : SE.ClosedKey (SE.params lam).toTransitionParams} (hk : key.Valid)
    (value : α → Bool) (ty : NodeType) (ws : List α) (prev : α → List SE.Pair)
    (hw : ws.length = (match ty with | .nand => 2 | .ident => 1))
    (hready : ∀ w ∈ ws, Ready key.publicData.N key.x (value w) (prev w)) (j : ℕ) :
    let p := SE.params lam
    let pub := key.transition.pub
    let b := NodeType.casesOn ty (!((ws.map value).getD 0 false && (ws.map value).getD 1 false))
      ((ws.map value).getD 0 false)
    Pr[(SE.closedGateBundle p pub (SE.derivedInputs pub) ty (ws.map prev) (2 ^ j)).run.eval,
      {B | ¬ Ready pub.N key.x b B}] ≤ Real.exp (-((2 ^ j : ℕ) : ℝ) / 38) := by
  let p := SE.params lam
  let pub := key.transition.pub
  let lane := SE.closedLane p pub (SE.derivedInputs pub) ty (ws.map prev)
  let b : Bool := NodeType.casesOn ty (!((ws.map value).getD 0 false && (ws.map value).getD 1 false))
    ((ws.map value).getD 0 false)
  let n := 2 ^ j
  change Pr[(SE.closedGateBundle p pub (SE.derivedInputs pub) ty (ws.map prev) n).run.eval,
    {B | ¬ Ready pub.N key.x b B}] ≤ Real.exp (-(n : ℝ) / 38)
  have hbound : (∀ c ∈ lane.run.eval.support, SE.ValidLane pub.N key.x c) ∧
      Pr[lane.run.eval, {c | SE.bitX pub.N key.x c ≠ b}] ≤ 1 / 100 := by
    have h := lane_bound ht hk value ty ws prev hw hready
    cases ty <;> exact h
  change Pr[(SE.DrawComp.run ((List.range n).mapM fun _ => lane)).eval,
    {B | ¬ Ready pub.N key.x b B}] ≤ _
  rw [eval_draw_repeated]
  classical
  let good := correctVote pub.N key.x b
  let bad := fun c => decide (¬ good c)
  have hbad : Pr[lane.run.eval, {c | bad c}] ≤ 1 / 100 :=
    (PMF.toOuterMeasure_toReal_mono_on_support lane.run.eval (fun c hc h => by
      change bad c = true at h
      change SE.bitX pub.N key.x c ≠ b
      simpa only [bad, good, correctVote, decide_eq_true_eq,
        SE.CorrectLane, hbound.1 c hc, true_and] using h)).trans hbound.2
  refine (PMF.toOuterMeasure_toReal_mono_on_support _
    (t := {B : List SE.Pair | (B.length : ℝ) * (1 / 8) ≤ (B.filter bad).length}) ?_).trans <|
    (Lib.Lanes.iid_filter_tail lem_hoeffding lane.run.eval bad (Nat.pow_pos (by decide)) hbad
      (by norm_num)).trans (Real.exp_le_exp.mpr ?_)
  · intro B hB hf
    rw [PMF.mem_support_map_iff] at hB
    obtain ⟨f, hf', rfl⟩ := hB
    have hrange : ∀ c ∈ List.ofFn f, SE.PairInRange pub.N c := by
      intro c hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      have hmem := (PMF.mem_support_iid_iff _ _).mp hf' i
      obtain ⟨μ, hμ⟩ := hbound.1 (f i) hmem
      exact hμ.1.1
    have hfail : ¬ SE.GoodBundle pub.N key.x (List.ofFn f) b :=
      fun hg => hf ⟨⟨j, List.length_ofFn⟩, hrange, hg⟩
    change ¬ ((7 / 8 : ℝ) * ((List.ofFn f).length : ℝ) ≤ ↑((List.ofFn f).filter good).length)
      at hfail
    have hc : (List.ofFn f).length = ((List.ofFn f).filter good).length +
        ((List.ofFn f).filter bad).length := by
      simpa only [bad, ← List.countP_eq_length_filter] using
        (List.ofFn f).length_eq_countP_add_countP good
    have hc' : ((List.ofFn f).length : ℝ) = ↑((List.ofFn f).filter good).length +
        ↑((List.ofFn f).filter bad).length := by exact_mod_cast hc
    change ((List.ofFn f).length : ℝ) * (1 / 8) ≤ ↑((List.ofFn f).filter bad).length
    linarith only [hc', lt_of_not_ge hfail]
  · have hnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith only [hnonneg]

end LevelledHE.Lib.SEClosed

end
