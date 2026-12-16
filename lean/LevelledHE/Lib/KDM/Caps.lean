module

public import LevelledHE.Lib.KDM.Program
public import LevelledHE.Lib.Closed.DerivedDraws
public import LevelledHE.Lib.Samplers.Retry
public import LevelledHE.Lib.Lanes.DrawCount
public import LevelledHE.Lib.Secure.DrawCount
public import LevelledHE.Statements.lem_samplers
public import CslibFrontier.Probability.PMF.Bool

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib Cslib.Probability
open scoped ENNReal

theorem capped_draw_bind {A B : Type} (p : DrawComp A) (f : A → DrawComp B) :
    (p >>= f).run.eval = p.run.eval.bind (fun a => (f a).run.eval) := by
  simp only [DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_bind]

theorem exact_draw_bind {A B : Type} (p : DrawComp A) (f : A → DrawComp B) :
    (p >>= f).exactEval = p.exactEval.bind (fun a => (f a).exactEval) :=
  OracleComp.evalWith_bind ..

theorem capped_draw_pure {A : Type} (a : A) : (pure a : DrawComp A).run.eval = PMF.pure a := by
  simp only [DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_pure]

theorem exact_draw_pure {A : Type} (a : A) : (pure a : DrawComp A).exactEval = PMF.pure a :=
  OracleComp.evalWith_pure (fun q : SamplerRequest => q.sampler.exact) a

private theorem close_draw_bind {A B : Type} {p : DrawComp A} {f : A → DrawComp B}
    {ε δ : ℝ≥0∞} (hp : CloseTo p.run.eval p.exactEval ε)
    (hf : ∀ a ∈ p.run.eval.support, CloseTo (f a).run.eval (f a).exactEval δ) :
    CloseTo (p >>= f).run.eval (p >>= f).exactEval (ε + δ) := by
  rw [capped_draw_bind, exact_draw_bind]
  exact add_comm δ ε ▸ (CloseTo.bind_right _ hf).trans (hp.bind_left _)

private theorem close_draw_bind_map {A B : Type} {p : DrawComp A} {ε : ℝ≥0∞}
    (hp : CloseTo p.run.eval p.exactEval ε) (f : A → B) :
    CloseTo (p >>= fun a => pure (f a)).run.eval (p >>= fun a => pure (f a)).exactEval ε := by
  rw [capped_draw_bind, exact_draw_bind]
  simp_rw [capped_draw_pure, exact_draw_pure]
  exact hp.map f

private theorem close_units {t N n : ℕ} {ε : ℝ≥0∞}
    (h : (SamplerRequest.unit t N).sampler.exhaustion ≤ ε) :
    let P := (List.finRange n).mapM fun _ => drawUnit t N
    CloseTo P.run.eval P.exactEval ((n : ℝ≥0∞) * ε) := by
  have hone : DrawsAtMost SamplerRequest.sampler ε (drawUnit t N) 1 :=
    .queryBind _ _ 0 h (fun o _ => .pure (o.getD 1) 0)
  have hm := Lib.Secure.drawsAtMost_mapM_const (List.finRange n) (fun _ => drawUnit t N)
    1 (fun _ _ => hone)
  simpa only [DrawComp.run, DrawComp.exactEval, List.length_finRange, Nat.mul_one] using Lib.Samplers.closeTo_cappedRun_exactRun hm

private theorem close_drawBitVector_budget {π : TransitionParams} (pub : TransitionPublic π)
    {εf εu : ℝ≥0∞} (hf : (SamplerRequest.field π.t 3).sampler.exhaustion ≤ εf)
    (hu : (SamplerRequest.unit π.t pub.N).sampler.exhaustion ≤ εu) (h3 : 3 ∈ π.R) :
    CloseTo (drawBitVector pub).run.eval (drawBitVector pub).exactEval
      (((4 * π.t * numVars π : ℕ) : ℝ≥0∞) * εf + ((4 * π.t : ℕ) : ℝ≥0∞) * εu) := by
  have hder := Lib.Samplers.closeTo_cappedRun_exactRun (Lib.Closed.drawDerivedBits_drawsAtMost pub hf)
  have hder' : CloseTo (drawDerivedBits pub).run.eval (drawDerivedBits pub).exactEval
      (((4 * π.t * numVars π : ℕ) : ℝ≥0∞) * εf) := by
    apply hder.mono
    gcongr
    exact Lib.Closed.fieldThreeCoinCount_le π h3
  unfold drawBitVector
  apply close_draw_bind hder'
  intro derived _
  exact close_draw_bind_map (close_units hu) _

private theorem sampler_bounds (hs : Statements.lem_samplers) {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam) {N : ℕ} (hN : IsModulus (params α θ δ' lam).t N) :
    let P := params α θ δ' lam
    (SamplerRequest.field P.t 3).sampler.exhaustion ≤ ((2 : ℝ≥0∞) ^ (P.t ^ 2))⁻¹ ∧
    (SamplerRequest.unit P.t N).sampler.exhaustion ≤ ENNReal.ofReal (Real.exp (-(2 * (P.t : ℝ) ^ 2))) ∧
    3 ∈ P.toTransitionParams.R := by
  let P := params α θ δ' lam
  have ht : 64 ≤ P.t := htests.t_ge
  have h3lt : 3 < 2 ^ P.t :=
    (by decide : 3 < 2 ^ (2 : ℕ)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨rs, hrs⟩ := Sanity.Params.Rlist_cons α θ δ' lam
  refine ⟨(hs.2.2.1 P.t 3 ht (by decide) h3lt).2.1.le, ?_, ?_⟩
  · simpa only [neg_mul] using (hs.2.1 P.t N ht hN).2.1
  · apply List.mem_toFinset.mpr
    exact hrs ▸ List.mem_cons_self

theorem exbSamplingError_nonneg (P : SchemeParams) (extra : ℕ) : 0 ≤ exbSamplingError P extra := by
  unfold exbSamplingError
  positivity

private theorem ofReal_exbSamplingError (P : SchemeParams) (extra : ℕ) :
    ENNReal.ofReal (exbSamplingError P extra) =
      (((4 * P.t * numVars P.toTransitionParams : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (P.t ^ 2))⁻¹) +
        ((4 * P.t + extra : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * (P.t : ℝ) ^ 2))) := by
  unfold exbSamplingError
  have hpt : (P.t : ℝ) ^ 2 = ((P.t ^ 2 : ℕ) : ℝ) := by norm_cast
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    Real.rpow_neg (by norm_num), show (P.t : ℝ) ^ 2 = ((P.t ^ 2 : ℕ) : ℝ) from hpt,
    Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_ofNat, ← hpt]

/-- Exact and capped derived ciphertext vectors differ only within the field and unit budgets. -/
theorem close_drawBitVector (hs : Statements.lem_samplers) {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam)
    (pub : TransitionPublic (params α θ δ' lam).toTransitionParams)
    (hN : IsModulus (params α θ δ' lam).t pub.N) :
    CloseTo (drawBitVector pub).run.eval (drawBitVector pub).exactEval
      (ENNReal.ofReal (exbSamplingError (params α θ δ' lam) 0)) := by
  obtain ⟨hf, hu, h3⟩ := sampler_bounds hs htests hN
  rw [ofReal_exbSamplingError, Nat.add_zero]
  exact close_drawBitVector_budget pub hf hu h3

private theorem close_drawCleanBit {t N : ℕ} (b : Bool) {ε : ℝ≥0∞}
    (h : (SamplerRequest.unit t N).sampler.exhaustion ≤ ε) :
    CloseTo (drawCleanBit t N b).run.eval (drawCleanBit t N b).exactEval ε := by
  simpa only [DrawComp.run, DrawComp.exactEval, Nat.cast_one, one_mul, drawCleanBit] using
    Lib.Samplers.closeTo_cappedRun_exactRun (Lib.Secure.drawsAtMost_drawEncrypt _ h)

private theorem close_drawBits (k : ℕ) : CloseTo (drawBits k).run.eval (drawBits k).exactEval 0 := by
  have h : DrawsAtMost SamplerRequest.sampler 0 (drawBits k) 1 :=
    .queryBind _ _ 0 (Sanity.Samplers.bits_exhaustion k).le (fun o _ => .pure (o.getD 0) 0)
  simpa only [DrawComp.run, DrawComp.exactEval, mul_zero] using Lib.Samplers.closeTo_cappedRun_exactRun h

/-- The linear reduction has no capped draw after the derived ciphertext vector. -/
theorem close_drawLinearInput (hs : Statements.lem_samplers) {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam)
    (pub : TransitionPublic (params α θ δ' lam).toTransitionParams)
    (hN : IsModulus (params α θ δ' lam).t pub.N) (c : ℕ) :
    CloseTo (drawLinearInput pub c).run.eval (drawLinearInput pub c).exactEval
      (ENNReal.ofReal (exbSamplingError (params α θ δ' lam) 0)) :=
  close_draw_bind_map (close_drawBitVector hs htests pub hN) _

/-- The quadratic experiment adds the exhaustion bound for one clean-bit encryption. -/
theorem close_drawQuadraticInputs (hs : Statements.lem_samplers) {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam)
    (pub : TransitionPublic (params α θ δ' lam).toTransitionParams)
    (hN : IsModulus (params α θ δ' lam).t pub.N) (c : ℕ) :
    CloseTo (drawQuadraticInputs pub c).run.eval (drawQuadraticInputs pub c).exactEval
      (ENNReal.ofReal (exbSamplingError (params α θ δ' lam) 1)) := by
  let P := params α θ δ' lam
  let εu := ENNReal.ofReal (Real.exp (-(2 * (P.t : ℝ) ^ 2)))
  have hu := (sampler_bounds hs htests hN).2.1
  have hsplit : ENNReal.ofReal (exbSamplingError P 1) =
      ENNReal.ofReal (exbSamplingError P 0) + εu := by
    rw [ofReal_exbSamplingError, ofReal_exbSamplingError, Nat.add_zero, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_assoc]
    rfl
  rw [hsplit]
  unfold drawQuadraticInputs
  apply close_draw_bind (close_drawBitVector hs htests pub hN)
  intro vec _
  rw [← zero_add (a := εu)]
  apply close_draw_bind (close_drawBits 1)
  intro coin _
  exact close_draw_bind_map (close_drawCleanBit (decide (coin = 1)) hu) _

/-- The one-bit request that drives the independent challenge is exactly fair. -/
theorem exactEval_trialBit :
    (drawBits 1).exactEval.map (fun n => decide (n = 1)) = PMF.uniformOfFintype Bool := by
  apply PMF.ext_bool
  rw [Sanity.Samplers.exactEval_drawBits, _root_.PMF.map_apply, tsum_eq_single 1]
  · rw [Sanity.Samplers.eval_fairNumber, PMF.uniformOfFintype_apply]
    norm_num [Fintype.card_bool]
  · intro n hn
    simp [hn]

/-- With exact draws the second challenge is independent conditional on the ciphertext vector,
with a fresh uniform bit and the same clean-bit law as the real challenge. -/
theorem exactEval_drawQuadraticInputs {π : TransitionParams} (pub : TransitionPublic π) (c : ℕ) :
    (drawQuadraticInputs pub c).exactEval =
      (drawBitVector pub).exactEval.bind (fun vec =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (drawCleanBit π.t pub.N b).exactEval.map fun c' =>
            (encExponentCiphertextView π.t ⟨pub.N, vec, c⟩,
              encExponentCiphertextView π.t ⟨pub.N, vec, c'⟩, b)) := by
  unfold drawQuadraticInputs
  simp only [exact_draw_bind, exact_draw_pure]
  apply congrArg ((drawBitVector pub).exactEval.bind)
  funext vec
  rw [← exactEval_trialBit, _root_.PMF.bind_map]
  rfl

end LevelledHE.Lib.KDM

end
