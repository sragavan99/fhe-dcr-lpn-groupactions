module

public import LevelledHE.Statements.lem_exact_draws
public import LevelledHE.Lib.Security.Capped
public import LevelledHE.Lib.Samplers.Retry
public import LevelledHE.Lib.Efficiency.KeyGenLength
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_chain
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Proofs.lem_samplers
public import LevelledHE.Lib.Params.Scale
public import CslibFrontier.Crypto.Negligible.Dyadic

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability
open Lib.Security Lib.Secure Lib.Samplers
open scoped ENNReal NNReal

private theorem closeTo_drawRequest_bind {α : Type} (q : SamplerRequest)
    (next : Option ℕ → DrawComp α) {ε₁ ε₂ : ℝ≥0∞} (hq : q.sampler.exhaustion ≤ ε₂)
    (hnext : ∀ a ∈ q.sampler.run.eval.support,
      CloseTo (next a).run.eval (next a).exactEval ε₁) :
    CloseTo
      (DrawComp.run (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) q >>= next)).eval
      (DrawComp.exactEval (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) q >>= next))
      (ε₁ + ε₂) := by
  simp only [DrawComp.run, eval_cappedRun, DrawComp.exactEval, exactRun,
    OracleComp.evalWith_bind, OracleComp.evalWith_query] at hnext ⊢
  exact (CloseTo.bind_right _ hnext).trans
    (((closeTo_run_exact q.sampler).mono hq).bind_left _)

private theorem closeTo_securityDraws {α : Type} {t v : ℕ} {sim : DrawComp α} {pr uf : ℕ}
    {ε : ℝ≥0∞}
    (hp : ∀ a, (SamplerRequest.prime t v a).sampler.exhaustion ≤ ε)
    (hu : ∀ N, IsModulus t N → (SamplerRequest.unit t N).sampler.exhaustion ≤ ε)
    (hf : ∀ r, r.Prime → r < 2 ^ t → (SamplerRequest.field t r).sampler.exhaustion ≤ ε)
    (h : SecurityDrawsAtMost t v sim pr uf) :
    CloseTo sim.run.eval sim.exactEval ((pr + uf : ℕ) * ε) := by
  induction h with
  | done a p u =>
    simp only [DrawComp.run, eval_cappedRun, DrawComp.exactEval, exactRun, OracleComp.evalWith_pure]
    exact (CloseTo.refl _).mono zero_le
  | prime avoid next p u _ ih =>
    simpa only [Nat.add_right_comm p 1 u, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      using closeTo_drawRequest_bind _ next (hp avoid) ih
  | unit N next p u hN _ ih =>
    simpa only [← Nat.add_assoc p u 1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      using closeTo_drawRequest_bind _ next (hu N hN) ih
  | field r next p u hr hr_lt _ ih =>
    simpa only [← Nat.add_assoc p u 1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      using closeTo_drawRequest_bind _ next (hf r hr hr_lt) ih
  | bits k next p u _ ih =>
    simpa only [add_zero] using closeTo_drawRequest_bind _ next
      (Sanity.Samplers.bits_exhaustion k).le ih

theorem lem_exact_draws : Statements.lem_exact_draws := by
  intro εD δ εL S hT L hL
  constructor
  · let budget lam := chainDrawBudget (S.prm lam) (L lam)
    have hbudget : PolynomiallyBounded budget :=
      chainDrawBudget_polynomiallyBounded lem_admissible lem_param_asymptotics S hT L hL
    refine ⟨fun lam => chainRequestError lam * (budget lam : ℝ≥0),
      negligible_chainRequestError.mul_polynomiallyBounded hbudget, ?_⟩
    intro lam hTests b
    obtain ⟨hc, he⟩ := lem_chain S lam (L lam) b
    dsimp only
    rw [hc, he]
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, mul_comm, budget] using
      closeTo_chainView_capped_exact lem_samplers S hT.one_le_theta lam (L lam) b hTests
  · intro p
    let budget lam := 2 * (L lam + 1) * ((S.prm lam).Gamma + 1) + p.eval lam
    have hΓ := Lib.Efficiency.polynomiallyBounded_Gamma S
    have hbudget : PolynomiallyBounded budget := by dsimp only [budget]; fun_prop
    refine ⟨fun lam => chainRequestError lam * (budget lam : ℝ≥0),
      negligible_chainRequestError.mul_polynomiallyBounded hbudget, ?_⟩
    intro lam hTests α sim P hsim
    let t := (S.prm lam).t
    have ht : 64 ≤ t := hTests.t_ge
    have hv : logLam lam ≤ t := Lib.Params.logLam_le_t hT.one_le_theta S.alpha S.delta' lam
    have hp a : (SamplerRequest.prime t (logLam lam) a).sampler.exhaustion ≤
        (chainRequestError lam : ℝ≥0∞) := by
      refine ((lem_samplers.1 t (logLam lam) ht).2.2.1 a).trans ?_
      rw [neg_mul]
      apply exp_le_chainRequestError lam
      nlinarith only [sq_nonneg (logLam lam : ℝ)]
    have hu N (hN : IsModulus t N) :
        (SamplerRequest.unit t N).sampler.exhaustion ≤ (chainRequestError lam : ℝ≥0∞) := by
      refine ((lem_samplers.2.1 t N ht hN).2.1).trans ?_
      rw [neg_mul]
      apply exp_le_chainRequestError lam
      have h : (logLam lam : ℝ) ≤ t := by exact_mod_cast hv
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg (logLam lam)) h 2
      nlinarith only [hs, sq_nonneg (t : ℝ)]
    have hf r (hr : r.Prime) (hr_lt : r < 2 ^ t) :
        (SamplerRequest.field t r).sampler.exhaustion ≤ (chainRequestError lam : ℝ≥0∞) := by
      rw [coe_chainRequestError]
      refine ((lem_samplers.2.2.1 t r ht hr hr_lt).2.1.le).trans ?_
      exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hv 2))
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, mul_comm, budget] using
      closeTo_securityDraws hp hu hf hsim

end LevelledHE

end
