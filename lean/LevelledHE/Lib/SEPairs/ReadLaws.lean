module

public import LevelledHE.Defs.SE.ReadProbability
public import LevelledHE.Lib.SEPairs.Residue
public import LevelledHE.Lib.Lanes.ExactRead
public import LevelledHE.Lib.Lanes.DrawCount
public import LevelledHE.Lib.Samplers.Field

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open Cslib Cslib.Probability
open scoped ENNReal

theorem eval_seDraw {α : Type} (d : SE.DrawComp α) :
    ProbComp.eval (SE.DrawComp.run d) =
      OracleComp.evalWith (fun q : SE.SamplerRequest => ProbComp.eval q.sampler.run) d :=
  Samplers.eval_cappedRun _ _

/-- The nontrivial short-exponent range query has the exact law of Part I's field draw. -/
theorem exactEval_drawRange (t r : ℕ) (hr : 2 ≤ r) :
    SE.DrawComp.exactEval (SE.drawRange t r) =
      (PMF.uniformOfFintype (Fin (max r 1))).map Fin.val := by
  have h : SE.DrawComp.exactEval (SE.drawRange t r) =
      LevelledHE.DrawComp.exactEval (LevelledHE.drawField t r) := by
    simp only [SE.drawRange, ite_eq_right (show ¬ r ≤ 1 by omega), SE.DrawComp.ofPartI,
      SE.DrawComp.exactEval, LevelledHE.DrawComp.exactEval, exactRun,
      OracleComp.evalWith_substitute, drawField, OracleComp.evalWith_bind,
      OracleComp.evalWith_query, OracleComp.evalWith_pure, SE.SamplerRequest.ofPartI,
      SE.SamplerRequest.sampler]
  rw [h]
  have hp : 0 < r := by omega
  exact Lanes.exactEval_drawField_eq_uniform t r hp
    (Sanity.Samplers.exact_field_none t r hp) (Sanity.Samplers.exact_field t r hp)

private def readCoinsOf {π : SE.TransitionParams} (r : ℕ) (vals : List ℕ) : SE.ReadCoins π r :=
  fun i => ⟨(vals.getD i.val 0) % max r 1, Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

/-- A read tape consists of independent range draws, with the same encoding as Part I's
`Lib.Lanes.evalWith_mapM_of_pi`. -/
theorem evalWith_drawReadCoins_of_map (o : SE.SamplerRequest → PMF (Option ℕ))
    (π : SE.TransitionParams) (r : ℕ) (U : PMF (Fin (max r 1)))
    (hU : OracleComp.evalWith o (SE.drawRange π.t r) = U.map Fin.val) :
    OracleComp.evalWith o (SE.drawReadCoins π r) = PMF.pi (fun _ : SE.Var π => U) := by
  have h : OracleComp.evalWith o ((List.range π.ell).mapM fun _ => SE.drawRange π.t r) =
      (PMF.pi (fun _ : SE.Var π => U)).map
        (fun v => List.ofFn fun i => (v i).val) := by
    have h' := Lanes.evalWith_mapM_of_pi o (List.range π.ell) (fun _ => SE.drawRange π.t r)
      (γ := fun _ => Fin (max r 1)) (fun _ => U) (fun _ => Fin.val)
      (fun _ => hU)
    rw [List.length_range] at h'
    exact h'
  rw [SE.drawReadCoins, OracleComp.evalWith_bind]
  change (OracleComp.evalWith o _).map (readCoinsOf r) = _
  rw [h, PMF.map_comp]
  have hdecode (v : SE.ReadCoins π r) : readCoinsOf r (List.ofFn fun i => (v i).val) = v := by
    funext i
    apply Fin.ext
    have hi : i.val < (List.ofFn fun i => (v i).val).length := by simp
    simp only [readCoinsOf, List.getD_eq_getElem _ _ hi, List.getElem_ofFn,
      Nat.mod_eq_of_lt (v i).isLt]
  rw [show (readCoinsOf r ∘ fun v : SE.ReadCoins π r => List.ofFn fun i => (v i).val) = id
    from funext hdecode, PMF.map_id]

/-- The exact read tape is a product of independent uniform range draws. -/
theorem exactEval_drawReadCoins (π : SE.TransitionParams) (r : ℕ) (hr : 2 ≤ r) :
    SE.DrawComp.exactEval (SE.drawReadCoins π r) = PMF.uniformOfFintype (SE.ReadCoins π r) := by
  rw [← PMF.pi_uniformOfFintype (α := fun _ : SE.Var π => Fin (max r 1))]
  exact evalWith_drawReadCoins_of_map _ π r _ (exactEval_drawRange π.t r hr)

private theorem drawRange_drawsAtMost {t r : ℕ} (ht : 64 ≤ t) (hr : r.Prime) :
    DrawsAtMost SE.SamplerRequest.sampler (((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹) (SE.drawRange t r) 1 := by
  rw [SE.drawRange, ite_eq_right (show ¬ r ≤ 1 from hr.one_lt.not_ge)]
  exact .queryBind (SE.SamplerRequest.range t r) _ 0 (Samplers.field_sampler t r ht hr).2.1.le
    fun _ _ => .pure _ 0

/-- With the actual bounded retries, a read tape costs one possible exhaustion per bit. -/
theorem closeTo_drawReadCoins {π : SE.TransitionParams} (ht : 64 ≤ π.t) {r : ℕ} (hr : r.Prime) :
    CloseTo (ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)))
      (SE.DrawComp.exactEval (SE.drawReadCoins π r)) ((π.ell : ℝ≥0∞) * ((2 ^ (π.t ^ 2))⁻¹)) := by
  let ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (π.t ^ 2))⁻¹
  have hc (xs : List ℕ) : DrawsAtMost SE.SamplerRequest.sampler ε
      (xs.mapM fun _ => SE.drawRange π.t r) xs.length := by
    induction xs with
    | nil => exact .pure [] 0
    | cons a xs ih =>
      rw [List.mapM_cons, List.length_cons, Nat.add_comm]
      apply Lanes.drawsAtMost_bind (drawRange_drawsAtMost ht hr)
      intro x
      simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind ih
        (fun ys => DrawsAtMost.pure (sampler := SE.SamplerRequest.sampler) (ε := ε) (x :: ys) 0)
  apply Samplers.closeTo_cappedRun_exactRun
  unfold SE.drawReadCoins
  exact Lanes.drawsAtMost_bind (m := π.ell) (n := 0)
    (by simpa only [List.length_range] using hc (List.range π.ell))
    (fun vals => .pure (readCoinsOf r vals) 0)

/-- The capped adaptive strategy estimate follows the sequential conditional failure rule
`Lib.Lanes.prob_bind_le_add` used by Part I. Skipping a read leaves the state unchanged. -/
theorem readStrategy_failure_le {π : SE.TransitionParams} {N m : ℕ}
    (S : SE.ReadStrategy π N m) (x : Fin m → ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hread : ∀ (k : Fin m) (c : SE.Pair), SE.PairInRange N c →
      ∀ (P : π.P) (r : π.R),
        Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)),
          {u | ¬ SE.IntervalEvent (x k) r
            (SE.liftedRead r (SE.checksumWeights π N c P) u)}] ≤ β) :
    (ProbComp.eval (SE.DrawComp.run (S.fails x)) true).toReal ≤ (m : ℝ) * β := by
  let State := List ((r : π.R) × SE.ReadCoins π r) × Bool
  let step (state : State) (k : Fin m) : SE.DrawComp State := do
    let (history, failed) := state
    match S.next k history with
    | none => pure (history, failed)
    | some (c, P, r) =>
      let coins ← SE.drawReadCoins π r
      let y := SE.liftedValue r (SE.checksumWeights π N c.val P) coins (SE.truePoint (x k))
      pure (history ++ [⟨r, coins⟩], failed || decide ((π.W r : ℤ) < |y|))
  let init : State := ([], false)
  let law (l : List (Fin m)) := ProbComp.eval (SE.DrawComp.run (l.foldlM step init))
  let bad : Set State := {s | s.2 = true}
  have hs (s : State) (k : Fin m) (hgood : s ∉ bad) :
      Pr[ProbComp.eval (SE.DrawComp.run (step s k)), bad] ≤ β := by
    obtain ⟨history, flag⟩ := s
    have hf : flag = false := Bool.eq_false_iff.mpr hgood
    subst flag
    dsimp only [step]
    cases he : S.next k history with
    | none =>
      simpa [bad, eval_seDraw, OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply] using hβ
    | some query =>
      obtain ⟨c, P, r⟩ := query
      simp only [bind_pure_comp, eval_seDraw, OracleComp.evalWith_map]
      rw [PMF.toOuterMeasure_map_apply]
      have hevent : (fun u : SE.ReadCoins π r => (history ++ [⟨r, u⟩],
          false || decide ((π.W r : ℤ) < |SE.liftedValue r (SE.checksumWeights π N c.val P) u
            (SE.truePoint (x k))|))) ⁻¹' bad =
          {u | ¬ SE.IntervalEvent (x k) r
            (SE.liftedRead r (SE.checksumWeights π N c.val P) u)} := by
        ext u
        change (false || decide ((π.W r : ℤ) < |SE.liftedValue r (SE.checksumWeights π N c.val P)
          u (SE.truePoint (x k))|)) = true ↔
          ¬ SE.IntervalEvent (x k) r (SE.liftedRead r (SE.checksumWeights π N c.val P) u)
        simp only [Bool.false_or, decide_eq_true_eq,
          SE.IntervalEvent, boolEval_liftedRead, not_le]
      rw [hevent]
      simpa only [eval_seDraw] using hread k c.val c.property P r
  have hfold (l : List (Fin m)) : Pr[law l, bad] ≤ (l.length : ℝ) * β := by
    induction l using List.reverseRecOn with
    | nil =>
      simp [law, init, bad, eval_seDraw, OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply]
    | append_singleton pref k ih =>
      have hlaw : law (pref ++ [k]) =
          (law pref).bind (fun s => ProbComp.eval (SE.DrawComp.run (step s k))) := by
        simp only [law, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, eval_seDraw,
          OracleComp.evalWith_bind, bind_pure]
      rw [hlaw]
      refine (Lanes.prob_bind_le_add (law pref) _ bad bad hβ (fun s _ => hs s k)).trans ?_
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add_left ih _
  change (ProbComp.eval (SE.DrawComp.run ((List.finRange m).foldlM step init >>= fun s =>
    pure s.2)) true).toReal ≤ _
  rw [bind_pure_comp, eval_seDraw, OracleComp.evalWith_map, ← eval_seDraw]
  change (((law (List.finRange m)).map Prod.snd) true).toReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  change Pr[law (List.finRange m), bad] ≤ _
  simpa only [List.length_finRange] using hfold (List.finRange m)

end LevelledHE.Lib.SEPairs

end
