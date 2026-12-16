module

public import LevelledHE.Defs.G.LevelledHybrids
public import LevelledHE.Lib.Samplers.Retry
public import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability LevelledHE.G LevelledHE.Lib.Samplers
open scoped ENNReal

private theorem dyadicActionError (b : ℕ) :
    ENNReal.ofReal (actionError b) = ((2 : ℝ≥0∞) ^ (b ^ 2))⁻¹ := by
  rw [actionError, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem drawActor_closeTo_uniform {b : ℕ} (D : GroupAction b) :
    CloseTo (ProbComp.eval (drawActor b D.order))
      ((PMF.uniformOfFintype D.Group).map ZMod.val) (ENNReal.ofReal (actionError b)) := by
  let S := cappedActorSampler b D.order
  let source := Finset.range (2 ^ b)
  let good := Finset.range D.order
  let w := ((2 : ℝ≥0∞) ^ b)⁻¹
  have hw0 : w ≠ 0 := by simp [w]
  have hwt : w ≠ ⊤ := by simp [w]
  have hattempt (x : ℕ) : ProbComp.eval S.attempt x = if x ∈ source then w else 0 := by
    simpa only [S, source, w, cappedActorSampler, Finset.mem_range] using
      Sanity.Samplers.eval_fairNumber b x
  have hgood (x : ℕ) : x ∈ good ↔ x ∈ source ∧ S.good x := by
    simp only [S, good, source, cappedActorSampler, Finset.mem_range]
    exact ⟨fun hx => ⟨hx.trans D.orderUpper, hx⟩, And.right⟩
  have hne : good.Nonempty := ⟨0, Finset.mem_range.2 D.orderPrime.pos⟩
  have hs := successProb_of_uniform S source good w hw0 hattempt hgood
  have hone : (1 / 2 : ℝ≥0∞) ≤ S.successProb := by
    have hb : 0 < b := by
      by_contra! h
      have hz : b = 0 := by omega
      have horder := D.orderUpper
      have hbpow : (2 : ℕ) ^ b = 1 := by simp [hz]
      rw [hbpow] at horder
      exact (not_lt_of_ge D.orderPrime.one_lt.le) horder
    rw [hs]
    simp only [good, Finset.card_range]
    change (1 / 2 : ℝ≥0∞) ≤ (D.order : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ b)⁻¹
    have hpow : (2 : ℝ≥0∞) ^ b = 2 * (2 : ℝ≥0∞) ^ (b - 1) := by
      nth_rw 1 [show b = b - 1 + 1 from (Nat.sub_add_cancel hb).symm]
      rw [pow_succ']
    rw [← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),
      hpow, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact_mod_cast D.orderLower
  have hexhaust : S.exhaustion ≤ ENNReal.ofReal (actionError b) := by
    rw [exhaustion_eq, dyadicActionError, ENNReal.inv_pow]
    change (1 - S.successProb) ^ (b ^ 2) ≤ _
    apply pow_le_pow_left'
    simpa only [ENNReal.one_sub_inv_two, one_div] using (tsub_le_tsub_left hone 1)
  obtain ⟨hzero, hscalar⟩ :=
    Sanity.Samplers.exact_of_uniform S source good w hw0 hwt hattempt hgood hne
  have hmap : S.exact = (PMF.uniformOfFintype D.Group).map (some ∘ ZMod.val) := by
    ext o
    cases o with
    | none =>
      rw [hzero]
      symm
      exact Probability.PMF.map_apply_eq_zero_of_forall_ne _ (fun _ _ h => by cases h)
    | some x =>
      rw [hscalar]
      by_cases hx : x < D.order
      · rw [ite_eq_left (Finset.mem_range.2 hx)]
        simp only [good, Finset.card_range]
        rw [Probability.PMF.map_apply_eq_of_unique _
          (show (some ∘ ZMod.val) (x : D.Group) = some x by
            exact congrArg some (ZMod.val_natCast_of_lt hx))
          (fun a _ ha => ZMod.val_injective D.order
            (Option.some.inj ha |>.trans (ZMod.val_natCast_of_lt hx).symm)),
          PMF.uniformOfFintype_apply, ZMod.card]
      · rw [ite_eq_right (fun h => hx (Finset.mem_range.1 h))]
        symm
        exact Probability.PMF.map_apply_eq_zero_of_forall_ne _
          (fun a _ h => hx (Option.some.inj h ▸ ZMod.val_lt a))
  rw [drawActor, ProbComp.eval_map]
  have h := ((closeTo_run_exact S).mono hexhaust).map (fun a => a.getD 0)
  rwa [hmap, PMF.map_comp, show ((fun a : Option ℕ => a.getD 0) ∘ (some ∘ ZMod.val)) =
    (ZMod.val : D.Group → ℕ) from rfl] at h

theorem cappedAct_closeTo_exact {b : ℕ} (F : ActionFamily) (D : GroupAction b)
    (hAct : ActBound F.act D) (actor : ℕ) (ha : actor < D.order) (x : D.Point) :
    CloseTo (ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
      (D.pointWord D.basePoint)).act actor (D.pointWord x)))
      (PMF.pure (D.pointWord (D.act (actor : D.Group) x))) (ENNReal.ofReal (actionError b)) := by
  let a : D.Group := (actor : D.Group)
  let result := D.pointWord (D.act a x)
  have haWord : writeBits b actor = D.groupWord a := by
    simp only [writeBits, P2.GroupAction.groupWord, a, ZMod.val_natCast_of_lt ha]
  let law := ProbComp.eval (F.runAct D.pp (D.groupWord a) (D.pointWord x))
  have hclose : CloseTo law (PMF.pure result) (ENNReal.ofReal (actionError b)) := by
    rw [closeTo_pure_iff, PMF.toOuterMeasure_compl, PMF.toOuterMeasure_apply_singleton]
    rw [ENNReal.le_ofReal_iff_toReal_le
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (by unfold actionError; positivity),
      ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
    exact hAct a x
  let fallback := fun w : List Bool =>
    if w.length = D.pointBits then w else D.pointWord D.basePoint
  have hwidth : result.length = D.pointBits := by simp [result, P2.GroupAction.pointWord]
  have h := hclose.map fallback
  rw [PMF.pure_map, show fallback result = result by simp [fallback, hwidth]] at h
  simpa only [law, fallback, cappedLevelledActions, haWord, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, Function.comp_def] using h

/-- Encode both canonical point words of a pair. -/
def encodePointPair {b : ℕ} (D : GroupAction b)
    (xy : P2.PointPair D.Point) : P2.PointPair (List Bool) :=
  (D.pointWord xy.1, D.pointWord xy.2)

theorem closeTo_bind_encoded {X Y X' Y' : Type} {p : PMF X} {q : PMF Y}
    {source : Y → X} {result : Y' → X'} {f : X → PMF X'} {g : Y → PMF Y'} {ε δ : ℝ≥0∞}
    (h : CloseTo p (q.map source) ε)
    (hcont : ∀ y ∈ q.support, CloseTo (f (source y)) ((g y).map result) δ) :
    CloseTo (p.bind f) ((q.bind g).map result) (ε + δ) := by
  rw [PMF.map_bind]
  apply (h.bind_left f).trans
  rw [PMF.bind_map]
  exact CloseTo.bind_right q hcont

theorem closeTo_eval_pi_encoded {k : ℕ} {X Y : Fin k → Type}
    {p : (i : Fin k) → ProbComp (X i)} {q : (i : Fin k) → ProbComp (Y i)}
    {encode : (i : Fin k) → Y i → X i} {ε : ℝ≥0∞}
    (h : ∀ i, CloseTo (ProbComp.eval (p i)) ((ProbComp.eval (q i)).map (encode i)) ε) :
    CloseTo (ProbComp.eval (OracleComp.pi p))
      ((ProbComp.eval (OracleComp.pi q)).map fun ys i => encode i (ys i)) (k * ε) := by
  rw [← ProbComp.eval_pi_map]
  simp only [ProbComp.eval_pi_eq_piFin, ProbComp.eval_map]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    CloseTo.piFin_sum (δ := fun _ => ε) h

theorem exactDraw_support {b : ℕ} (D : GroupAction b) {a : ℕ}
    (ha : a ∈ (ProbComp.eval (LevelledActions.exact D).draw).support) : a < D.order := by
  simp only [LevelledActions.exact, ProbComp.eval_map, PMF.mem_support_map_iff] at ha
  obtain ⟨z, _, rfl⟩ := ha
  exact ZMod.val_lt z

theorem cappedDraw_closeTo_exact (F : ActionFamily) {b : ℕ} (D : GroupAction b) :
    let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval M.draw) (ProbComp.eval (LevelledActions.exact D).draw)
      (ENNReal.ofReal (actionError b)) := by
  simpa only [cappedLevelledActions, LevelledActions.exact, ProbComp.eval_map, ProbComp.eval_uniform]
    using drawActor_closeTo_uniform D

theorem cappedPoint_closeTo_exact (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (hAct : ActBound F.act D) :
    let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval M.point) ((ProbComp.eval (LevelledActions.exact D).point).map D.pointWord)
      (2 * ENNReal.ofReal (actionError b)) := by
  dsimp only
  rw [two_mul]
  simp only [LevelledActions.point, ProbComp.eval_bind]
  rw [PMF.map_bind]
  apply (cappedDraw_closeTo_exact F D).bind
  intro a ha
  simp only [LevelledActions.exact, ProbComp.eval_pure, PMF.pure_map]
  exact cappedAct_closeTo_exact F D hAct a (exactDraw_support D ha) D.basePoint

theorem cappedLevel_closeTo_exact (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (hAct : ActBound F.act D) :
    let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval M.level)
      ((ProbComp.eval (LevelledActions.exact D).level).map fun (a, xy) => (a, encodePointPair D xy))
      (4 * ENNReal.ofReal (actionError b)) := by
  let ε := ENNReal.ofReal (actionError b)
  dsimp only
  rw [show (4 : ℝ≥0∞) * ε = ε + (2 * ε + ε) by ring]
  simp only [LevelledActions.level, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map_bind]
  apply (cappedDraw_closeTo_exact F D).bind
  intro a ha
  apply closeTo_bind_encoded (cappedPoint_closeTo_exact F D hAct)
  intro x _
  have hact := cappedAct_closeTo_exact F D hAct a (exactDraw_support D ha) x
  have h := hact.map (fun y => (a, D.pointWord x, y))
  simpa only [LevelledActions.exact, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map,
    PMF.map, Function.comp_def, encodePointPair] using h

theorem cappedPair_closeTo_exact (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (hAct : ActBound F.act D) (xy : P2.PointPair D.Point) (bit : Bool) :
    let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval (M.pair (encodePointPair D xy) bit))
      ((ProbComp.eval ((LevelledActions.exact D).pair xy bit)).map (encodePointPair D))
      (3 * ENNReal.ofReal (actionError b)) := by
  let ε := ENNReal.ofReal (actionError b)
  dsimp only
  rw [show (3 : ℝ≥0∞) * ε = ε + (ε + ε) by ring]
  simp only [LevelledActions.pair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
  apply (cappedDraw_closeTo_exact F D).bind
  intro actor hactor
  let second := (actor + P2.bitNat bit) % D.order
  have hfirst := cappedAct_closeTo_exact F D hAct actor (exactDraw_support D hactor) xy.1
  have hsecond := cappedAct_closeTo_exact F D hAct second (Nat.mod_lt _ D.orderPrime.pos) xy.2
  change CloseTo
    ((ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
      (D.pointWord D.basePoint)).act actor (D.pointWord xy.1))).bind fun x =>
      (ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).act second (D.pointWord xy.2))).bind
        fun y => PMF.pure (x, y))
    _ _
  simp only [LevelledActions.exact, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, encodePointPair]
  let last := D.pointWord (D.act (second : D.Group) xy.2)
  have h := hfirst.bind (f := fun x =>
    (ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
      (D.pointWord D.basePoint)).act second (D.pointWord xy.2))).map (x, ·))
    (g := fun x => PMF.pure (x, last)) (δ := ε) (by
      intro x _
      simpa only [PMF.pure_map, last] using hsecond.map (x, ·))
  simpa only [PMF.pure_bind, PMF.map, Function.comp_def, last] using h

end LevelledHE.Lib.GSecurity

end
