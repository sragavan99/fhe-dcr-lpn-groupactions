module

public import LevelledHE.Lib.FHE.CycleFormat
public import LevelledHE.Statements.lem_samplers
import LevelledHE.Lib.Samplers.Retry
import LevelledHE.Lib.Secure.DrawCount
import LevelledHE.Lib.Lanes.KeyEncryption
import LevelledHE.Lib.Reductions.Prefix
import CslibFrontier.Crypto.Game.CloseTo

/-! The sampler comparison for the closed evaluation key and its fresh challenge. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

private theorem run_bind {α β : Type} (p : DrawComp α) (f : α → DrawComp β) :
    ProbComp.eval (DrawComp.run (p >>= f)) =
      (ProbComp.eval p.run).bind (fun a => ProbComp.eval (f a).run) := by
  simp only [DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_bind]

private theorem exact_bind {α β : Type} (p : DrawComp α) (f : α → DrawComp β) :
    DrawComp.exactEval (p >>= f) = p.exactEval.bind (fun a => (f a).exactEval) :=
  OracleComp.evalWith_bind ..

private theorem exact_pure {α : Type} (a : α) :
    DrawComp.exactEval (pure a) = PMF.pure a :=
  OracleComp.evalWith_pure (fun q : SamplerRequest => q.sampler.exact) a

private theorem exact_map {α β : Type} (f : α → β) (p : DrawComp α) :
    DrawComp.exactEval (f <$> p) = p.exactEval.map f :=
  OracleComp.evalWith_map ..

private theorem run_pure {α : Type} (a : α) :
    ProbComp.eval (DrawComp.run (pure a)) = PMF.pure a := by
  simp only [DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_pure]

private theorem run_map {α β : Type} (f : α → β) (p : DrawComp α) :
    ProbComp.eval (DrawComp.run (f <$> p)) = (ProbComp.eval p.run).map f := by
  simp only [DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_map]

private theorem reformat_gameView (π : TransitionParams) (view : KeyCycleView) :
    keyCycleReformat π.t (encKeyCycleView π view) =
      encClosedView π
        ⟨.modulus view.modulus,
          .key ⟨view.modulus, view.modulus, view.matrices, view.maskedExponents, view.monomials⟩,
          writeBits (4 * π.t) view.challenge⟩ := by
  unfold keyCycleReformat encKeyCycleView
  rw [show (encClosedTransitionData π
      ⟨view.modulus, view.modulus, view.matrices, view.maskedExponents, view.monomials⟩ ++
      writeBits (4 * π.t) view.challenge).take (4 * π.t) = writeBits (4 * π.t) view.modulus by
    unfold encClosedTransitionData
    simp only [List.append_assoc, List.take_left' (Sanity.Levelled.length_writeBits _ _)]]
  simp only [encClosedView, encClosedPublicPart, encClosedEvaluationKey, List.append_assoc]

/-- On passing tests, the exact closed view is the exact game with duplicated modulus. -/
theorem exact_closedView_map_eq (hs : Statements.lem_samplers) (S : LevelledSetup) (lam : ℕ)
    (h : S.Tests lam) (b : Bool) :
    (S.closedView lam b).exactEval.map (encClosedView (S.tp lam)) =
      (keyCycleGame S.alpha S.theta S.delta' lam b).map (keyCycleReformat (S.tp lam).t) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, ha, _, _⟩ := hs
  have hmod := ha (S.prm lam).t (logLam lam) h.t_ge
  have htest : SetupTests S.alpha S.theta S.delta' lam := h
  simp only [LevelledSetup.closedView, LevelledSetup.closedKeyGen, keyCycleGame, ite_eq_left h,
    ite_eq_left htest, exact_bind, bind_assoc, hmod, PMF.bind_map, Function.comp_def,
    PMF.map_bind, keyCycleView, PMF.monad_bind_eq_bind]
  congr 1
  funext (key : BalancedModulus.Desc)
  have hN : key.val.1 * key.val.2 ≠ 0 :=
    Nat.mul_ne_zero key.property.prime_fst.ne_zero key.property.prime_snd.ne_zero
  simp [drawTransition, exact_bind, exact_pure, LevelledSetup.closedEnc, LevelledSetup.enc,
    h, hN, exact_map, PMF.pure_bind, PMF.bind_map, Function.comp_def,
    BalancedModulus.Desc.modulus, BalancedModulus.Desc.p, BalancedModulus.Desc.q,
    LevelledSetup.tp, LevelledSetup.prm, reformat_gameView]
  rfl

private theorem close_draw_bind {α β : Type} {p : DrawComp α} {f : α → DrawComp β}
    {ε δ : ℝ≥0∞} (hp : CloseTo (ProbComp.eval p.run) p.exactEval ε)
    (hf : ∀ a ∈ (ProbComp.eval p.run).support,
      CloseTo (ProbComp.eval (f a).run) (f a).exactEval δ) :
    CloseTo (ProbComp.eval (p >>= f).run) (p >>= f).exactEval (ε + δ) := by
  rw [run_bind, exact_bind]
  exact add_comm δ ε ▸ ((CloseTo.bind_right _ hf).trans (hp.bind_left _))

private theorem close_draw_pure {α : Type} (a : α) (ε : ℝ≥0∞) :
    CloseTo (ProbComp.eval (DrawComp.run (pure a))) (DrawComp.exactEval (pure a)) ε := by
  rw [run_pure, exact_pure]
  exact (CloseTo.refl _).mono zero_le

private theorem close_draw_map {α β : Type} {p : DrawComp α} {ε : ℝ≥0∞}
    (h : CloseTo (ProbComp.eval p.run) p.exactEval ε) (f : α → β) :
    CloseTo (ProbComp.eval (DrawComp.run (f <$> p))) (DrawComp.exactEval (f <$> p)) ε := by
  rw [run_map, exact_map]
  exact h.map f

private theorem close_draw_mapM {α β : Type} {xs : List α} {f : α → DrawComp β}
    {cost : α → ℝ≥0∞}
    (h : ∀ x ∈ xs, CloseTo (ProbComp.eval (f x).run) (f x).exactEval (cost x)) :
    CloseTo (ProbComp.eval (xs.mapM f).run) (xs.mapM f).exactEval ((xs.map cost).sum) := by
  induction xs with
  | nil => exact close_draw_pure [] 0
  | cons x xs ih =>
    simp only [List.mapM_cons, List.map_cons, List.sum_cons]
    refine close_draw_bind (h x (by simp)) fun y _ => ?_
    simpa only [add_zero] using close_draw_bind (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
      (fun ys _ => close_draw_pure (y :: ys) 0)

private theorem close_draw_noise {t r k : ℕ} {ε : ℝ≥0∞}
    (hf : (SamplerRequest.field t r).sampler.exhaustion ≤ ε) :
    CloseTo (ProbComp.eval (drawNoise t r k).run) (drawNoise t r k).exactEval ε := by
  unfold drawNoise
  have hb : CloseTo (ProbComp.eval (drawBits k).run) (drawBits k).exactEval 0 :=
    Lib.Samplers.closeTo_cappedRun_exactRun
      (m := 1) (ε := 0) (by
        unfold drawBits
        exact .queryBind _ _ 0 (Sanity.Samplers.bits_exhaustion k).le fun o _ => .pure _ 0)
      |>.mono (by simp)
  simpa only [zero_add] using close_draw_bind hb (f := fun br =>
    if br = 0 then drawField t r else pure 0) (δ := ε) (fun br _ => by
      split
      · simpa only [DrawComp.run, DrawComp.exactEval, Nat.cast_one, one_mul] using
          Lib.Samplers.closeTo_cappedRun_exactRun (Lib.Secure.drawsAtMost_drawField hf)
      · exact close_draw_pure 0 ε)

private theorem close_drawMasked (P : SchemeParams) (x : ℕ → Bool) {ε : ℝ≥0∞}
    (hR : ∀ r ∈ rList P.toTransitionParams, 2 ≤ r)
    (hf : ∀ r ∈ rList P.toTransitionParams, (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε) :
    CloseTo (ProbComp.eval (drawMasked P x).run) (drawMasked P x).exactEval
      (((4 * P.t + 1) * numVars P.toTransitionParams : ℕ) * ε) := by
  let π := P.toTransitionParams
  let row r : DrawComp (List (List ℕ) × List ℕ × List ℕ) := do
    let A ← (List.range (4 * π.t)).mapM fun _ => (List.range (π.d r)).mapM fun _ =>
      drawField π.t r
    let f ← (List.range (π.d r)).mapM fun _ => drawNoise π.t r (tauExp P r)
    let f := capMask (π.w r) f
    pure (A, f, maskedExponent π.t r A f x)
  have hrow r (hr : r ∈ rList π) :
      CloseTo (ProbComp.eval (row r).run) (row r).exactEval
        (((4 * P.t + 1) * π.d r : ℕ) * ε) := by
    have hfield : CloseTo (ProbComp.eval (drawField π.t r).run) (drawField π.t r).exactEval ε := by
      change CloseTo (ProbComp.eval (drawField P.t r).run) (drawField P.t r).exactEval ε
      simpa only [DrawComp.run, DrawComp.exactEval, Nat.cast_one, one_mul] using
        Lib.Samplers.closeTo_cappedRun_exactRun (Lib.Secure.drawsAtMost_drawField (hf r hr))
    have hcols := close_draw_mapM (xs := List.range (π.d r))
      (f := fun _ => drawField π.t r) (cost := fun _ => ε) (fun _ _ => hfield)
    simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul] at hcols
    have hmat := close_draw_mapM (xs := List.range (4 * π.t))
      (f := fun _ => (List.range (π.d r)).mapM fun _ => drawField π.t r)
      (cost := fun _ => (π.d r : ℝ≥0∞) * ε) (fun _ _ => hcols)
    have hnoise := close_draw_mapM (xs := List.range (π.d r))
      (f := fun _ => drawNoise π.t r (tauExp P r)) (cost := fun _ => ε)
      (fun _ _ => close_draw_noise (hf r hr))
    simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul] at hmat hnoise
    unfold row
    have hh := close_draw_bind hmat (fun A _ =>
      close_draw_bind hnoise (fun f _ => close_draw_pure
        (A, capMask (π.w r) f, maskedExponent π.t r A (capMask (π.w r) f) x) 0))
    change CloseTo _ _ (((4 * π.t + 1) * π.d r : ℕ) * ε)
    push_cast
    rw [add_mul, one_mul, add_mul, mul_assoc]
    simpa only [add_zero, Nat.cast_mul, Nat.cast_ofNat] using hh
  have hr := close_draw_mapM hrow
  have hb := close_draw_bind hr (fun rows _ => close_draw_pure
    (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2)) 0)
  have hsum : ((rList π).map fun r => π.d r).sum ≤ numVars π := by
    rw [rList, Sanity.Params.numVars_eq]
    have hp := (Finset.sort_perm_toList π.R (· ≤ ·)).map π.d
    rw [hp.sum_eq, Finset.sum_map_toList]
    exact Finset.sum_le_sum fun r hr => Nat.le_mul_of_pos_right _ (by
      have := hR r ((Finset.mem_sort (· ≤ ·)).mpr hr)
      omega)
  have hcost :
      ((rList π).map fun r => (((4 * P.t + 1) * π.d r : ℕ) : ℝ≥0∞) * ε).sum ≤
        (((4 * P.t + 1) * numVars π : ℕ) : ℝ≥0∞) * ε := by
    have hcast : (((rList π).map π.d).sum : ℝ≥0∞) ≤ numVars π := by exact_mod_cast hsum
    have heq (rs : List ℕ) :
        (rs.map fun r => (((4 * P.t + 1) * π.d r : ℕ) : ℝ≥0∞) * ε).sum =
          (↑(4 * P.t + 1 : ℕ) * ↑(rs.map π.d).sum) * ε := by
      induction rs with
      | nil => simp
      | cons r rs ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          Nat.cast_mul, show ((π.d r + (rs.map π.d).sum : ℕ) : ℝ≥0∞) =
            (π.d r : ℝ≥0∞) + (rs.map π.d).sum from Nat.cast_add _ _, mul_add, add_mul]
    rw [heq, Nat.cast_mul]
    gcongr
  exact (by simpa only [add_zero, drawMasked] using hb : CloseTo _ _ _).mono hcost

private theorem close_draw_monomials (π : TransitionParams) (N : ℕ) (f : List (List ℕ))
    {ε : ℝ≥0∞} (hu : (SamplerRequest.unit π.t N).sampler.exhaustion ≤ ε) :
    CloseTo (ProbComp.eval (drawMonomials π N f).run) (drawMonomials π N f).exactEval
      ((numMonomials π : ℝ≥0∞) * ε) := by
  have hc := close_draw_mapM (xs := monomialSets π)
    (f := fun I => drawEncrypt π.t N (monomialValue π f I)) (cost := fun _ => ε)
    (fun I _ => by
      simpa only [DrawComp.run, DrawComp.exactEval, Nat.cast_one, one_mul] using
        Lib.Samplers.closeTo_cappedRun_exactRun
          (Lib.Secure.drawsAtMost_drawEncrypt (monomialValue π f I : ℤ) hu))
  have hlen : (monomialSets π).length = numMonomials π := by
    rw [monomialSets, dictionaryList, Finset.length_sort, numMonomials]
  simpa only [drawMonomials, List.map_const', List.sum_replicate, nsmul_eq_mul, hlen] using hc

private theorem close_draw_challenge (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam)
    (b : Bool) {N : ℕ} (hN : N ≠ 0) {ε : ℝ≥0∞}
    (hu : (SamplerRequest.unit (S.prm lam).t N).sampler.exhaustion ≤ ε) :
    CloseTo (ProbComp.eval (S.closedEnc lam (.modulus N) b).run)
      (S.closedEnc lam (.modulus N) b).exactEval ε := by
  classical
  simp only [LevelledSetup.closedEnc, LevelledSetup.enc, ite_eq_left h, ite_eq_right hN, drawCleanBit]
  apply close_draw_map
  simpa only [DrawComp.run, DrawComp.exactEval, Nat.cast_one, one_mul] using
    Lib.Samplers.closeTo_cappedRun_exactRun (Lib.Secure.drawsAtMost_drawEncrypt _ hu)

set_option maxHeartbeats 1000000 in
private theorem close_draw_transition (P : SchemeParams) (N : ℕ) {ε δ : ℝ≥0∞}
    (hR : ∀ r ∈ rList P.toTransitionParams, 2 ≤ r)
    (hf : ∀ r ∈ rList P.toTransitionParams, (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε)
    (hu : (SamplerRequest.unit P.t N).sampler.exhaustion ≤ δ) :
    CloseTo (ProbComp.eval (drawTransition P N N).run) (drawTransition P N N).exactEval
      ((((4 * P.t + 1) * numVars P.toTransitionParams : ℕ) : ℝ≥0∞) * ε +
        (numMonomials P.toTransitionParams : ℝ≥0∞) * δ) := by
  unfold drawTransition
  refine close_draw_bind (close_drawMasked P _ hR hf) fun m _ => ?_
  simpa only [add_zero] using close_draw_bind (close_draw_monomials P.toTransitionParams N m.2.1 hu)
    (fun mons _ => close_draw_pure ((⟨N, N, m.1, m.2.2, mons⟩ : TransitionData), m.2.1) 0)

theorem keyCycleSamplingError_nonneg (P : SchemeParams) (lam : ℕ) :
    0 ≤ keyCycleSamplingError P lam := by
  unfold keyCycleSamplingError
  positivity

private theorem keyCycleSamplingError_ofReal (P : SchemeParams) (lam : ℕ) :
    ENNReal.ofReal (keyCycleSamplingError P lam) =
      (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-8 * (logLam lam : ℝ) ^ 2)) +
      (((4 * P.t + 1) * numVars P.toTransitionParams : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (P.t ^ 2))⁻¹ +
      ((numMonomials P.toTransitionParams + 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-2 * (P.t : ℝ) ^ 2)) := by
  unfold keyCycleSamplingError
  have hpt : (P.t : ℝ) ^ 2 = ((P.t ^ 2 : ℕ) : ℝ) := by norm_cast
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat, Real.rpow_neg (by norm_num), hpt, Real.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_ofNat]
  rw [← hpt]
  simp only [neg_mul]

/-- The capped closed view differs from its exact version by the three sampler budgets. -/
theorem close_closedView (hs : Statements.lem_samplers) (S : LevelledSetup) (lam : ℕ)
    (h : S.Tests lam) (b : Bool) :
    CloseTo (ProbComp.eval (S.closedView lam b).run) (S.closedView lam b).exactEval
      (ENNReal.ofReal (keyCycleSamplingError (S.prm lam) lam)) := by
  classical
  let P := S.prm lam
  let π := S.tp lam
  let εp := ENNReal.ofReal (Real.exp (-8 * (logLam lam : ℝ) ^ 2))
  let εf := ((2 : ℝ≥0∞) ^ (P.t ^ 2))⁻¹
  let εu := ENNReal.ofReal (Real.exp (-2 * (P.t : ℝ) ^ 2))
  let numField := (4 * P.t + 1) * numVars π
  let numUnit := numMonomials π + 1
  have htest : SetupTests S.alpha S.theta S.delta' lam := h
  have hprime r (hr : r ∈ rList π) : r.Prime := by
    have hr' : r ∈ (params S.alpha S.theta S.delta' lam).Rlist :=
      List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hr)
    exact (Lib.Reductions.prime_and_ne_two_of_mem_Rlist hr').1
  have hf r (hr : r ∈ rList π) : (SamplerRequest.field P.t r).sampler.exhaustion ≤ εf := by
    have hr' : r ∈ P.Rlist := List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hr)
    exact (hs.2.2.1 _ _ h.t_ge (hprime r hr)
      (hs.2.2.2.1 S.alpha S.theta S.delta' lam htest.t_ge r hr')).2.1.le
  have hp : CloseTo (ProbComp.eval (drawModulus P.t (logLam lam)).run)
      (drawModulus P.t (logLam lam)).exactEval (2 * εp) := by
    have hprimeSampler := (hs.1 P.t (logLam lam) h.t_ge).2.2.1
    simpa only [DrawComp.run, DrawComp.exactEval, Nat.cast_ofNat, εp] using
      Lib.Samplers.closeTo_cappedRun_exactRun
        (Lib.Secure.drawsAtMost_drawModulus hprimeSampler)
  rw [keyCycleSamplingError_ofReal]
  change CloseTo _ _ ((2 * εp + numField * εf) + numUnit * εu)
  rw [add_assoc]
  simp only [LevelledSetup.closedView, LevelledSetup.closedKeyGen, ite_eq_left h, bind_assoc]
  apply close_draw_bind hp
  intro m hm
  cases m with
  | none =>
      simp only [pure_bind, LevelledSetup.closedEnc, LevelledSetup.enc, ite_eq_left h, ite_true]
      exact close_draw_pure _ _
  | some pq =>
      have ht : 64 ≤ P.t := h.t_ge
      have hN := Lib.Secure.isModulus_of_mem_drawModulus (t := P.t)
        (v := logLam lam) (pq := pq) (by omega)
        ((Sanity.Samplers.support_run _).le hm)
      have hmod : pq.1 * pq.2 ≠ 0 := (Lib.Lanes.modulus_pos hN).ne'
      have hu : (SamplerRequest.unit P.t (pq.1 * pq.2)).sampler.exhaustion ≤ εu :=
        (hs.2.1 _ _ h.t_ge hN).2.1
      simp only [bind_assoc, pure_bind]
      have htrans := close_draw_transition P (pq.1 * pq.2)
        (fun r hr => (hprime r hr).two_le) hf hu
      have hc := close_draw_challenge S lam h b hmod hu
      have hview := close_draw_bind htrans (fun d _ => close_draw_bind hc
        (fun challenge _ => close_draw_pure
          (⟨.modulus (pq.1 * pq.2), .key d.1, challenge⟩ : ClosedView) 0))
      dsimp only [numField, numUnit, π, LevelledSetup.tp]
      simpa only [add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using hview

/-- The encoded law of the capped closed scheme in the fixed-pair experiment. -/
noncomputable def closedGameLaw (S : LevelledSetup) (lam : ℕ) (b : Bool) : PMF (List Bool) :=
  (ProbComp.eval (S.closedView lam b).run).map (encClosedView (S.tp lam))

/-- The exact game with the modulus copied into the format of a closed view. -/
noncomputable def formattedCycleLaw (S : LevelledSetup) (lam : ℕ) (b : Bool) : PMF (List Bool) :=
  (keyCycleGame S.alpha S.theta S.delta' lam b).map (keyCycleReformat (S.tp lam).t)

/-- The pointwise closeness of the two encoded views, for either challenge bit. -/
theorem closedGameLaw_closeTo (hs : Statements.lem_samplers) (S : LevelledSetup) (lam : ℕ)
    (h : S.Tests lam) (b : Bool) :
    CloseTo (closedGameLaw S lam b) (formattedCycleLaw S lam b)
      (ENNReal.ofReal (keyCycleSamplingError (S.prm lam) lam)) := by
  rw [formattedCycleLaw, ← exact_closedView_map_eq hs S lam h b]
  exact (close_closedView hs S lam h b).map _

theorem distinguishing_advantage_le_close {X Y : PMF (List Bool)} {ε : ℝ≥0}
    (h : CloseTo X Y (ε : ℝ≥0∞)) (A : List Bool → ProbComp Bool) :
    Game.advantage (distinguishingGame X A) (distinguishingGame Y A) ≤ ε := by
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
    Game.advantage_bind_le_of_closeTo h (fun w => ProbComp.eval (A w))

/-- The difference between the capped and exact advantages is at most twice the sampler error. -/
theorem cycleAdvantage_sub_le (hs : Statements.lem_samplers) (S : LevelledSetup) (lam : ℕ)
    (h : S.Tests lam) (A : List Bool → ProbComp Bool) :
    |(Game.advantage (distinguishingGame (closedGameLaw S lam false) A)
        (distinguishingGame (closedGameLaw S lam true) A) : ℝ) -
      (keyCycleAdvantage S.alpha S.theta S.delta' lam (A ∘ keyCycleReformat (S.tp lam).t) : ℝ)| ≤
      2 * keyCycleSamplingError (S.prm lam) lam := by
  let ε : ℝ≥0 := Real.toNNReal (keyCycleSamplingError (S.prm lam) lam)
  have hε : (ε : ℝ) = keyCycleSamplingError (S.prm lam) lam :=
    Real.coe_toNNReal _ (keyCycleSamplingError_nonneg _ _)
  have hhop (b : Bool) := distinguishing_advantage_le_close (ε := ε)
    (by simpa only [← ENNReal.ofReal_coe_nnreal, hε] using closedGameLaw_closeTo hs S lam h b) A
  have hfmt (b : Bool) : distinguishingGame (formattedCycleLaw S lam b) A =
      distinguishingGame (keyCycleGame S.alpha S.theta S.delta' lam b)
        (A ∘ keyCycleReformat (S.tp lam).t) := by
    simp only [formattedCycleLaw, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
      PMF.bind_map, Function.comp_def]
  rw [keyCycleAdvantage, ← hfmt false, ← hfmt true]
  simp only [Game.coe_advantage]
  let p (b : Bool) := (distinguishingGame (closedGameLaw S lam b) A).succProbability
  let q (b : Bool) := (distinguishingGame (formattedCycleLaw S lam b) A).succProbability
  have hdist := dist_dist_dist_le (p false : ℝ) (p true) (q false) (q true)
  have hhop' (b : Bool) : |(p b : ℝ) - q b| ≤ keyCycleSamplingError (S.prm lam) lam := by
    rw [← Game.coe_advantage]
    exact hε ▸ (NNReal.coe_le_coe.mpr (hhop b))
  calc
    abs (abs ((p false : ℝ) - p true) - abs ((q false : ℝ) - q true)) ≤
        |(p false : ℝ) - q false| + |(p true : ℝ) - q true| := by
      simpa only [Real.dist_eq] using hdist
    _ ≤ 2 * keyCycleSamplingError (S.prm lam) lam := by
      linarith only [hhop' false, hhop' true]

end LevelledHE.Lib.FHE

end
