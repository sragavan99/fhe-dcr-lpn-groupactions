module

public import LevelledHE.Lib.SecurityFill.MaskCapped
import LevelledHE.Lib.MajorityAlt.MaskAdviceBounds
import LevelledHE.Lib.EvidenceAlt.ChainCapped
import LevelledHE.Lib.Security.Capped
import LevelledHE.Proofs.lem_admissible
import LevelledHE.Proofs.lem_param_asymptotics
import CslibFrontier.Crypto.Negligible.Dyadic

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.Security Lib.Secure
open Lib.EvidenceAlt (maskJointOutput maskJointOutput_supported exactEval_chainHybrid_map_maskJointOutput)
open scoped NNReal ENNReal

/-- The capped mask simulator's two outputs use the same factor table. The ordinary chain draw
budget bounds its distance from the exact joint auxiliary law, uniformly in the cut and bit. -/
theorem exists_chainMaskSimulator (S : LevelledSetup)
    {εD δ εL : ℝ} (hT : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) :
    ∃ (sim : ChainInput → ProbComp (List Bool × List ℕ))
      (auxAdvice : ℕ → MaskSlot → Bool → List Bool) (bound : ℕ → ℕ) (loss : ℕ → ℝ≥0),
      IsPPTOn encAdvisedInput (encProd encBits (encList encNat)) sim ∧
      PolynomiallyBounded bound ∧ Negligible loss ∧
      ∀ lam s b, S.Tests lam → s.Valid (S.prm lam) (L lam) →
      let P := S.prm lam
      let adv := encMaskTestAdvice ((s.layer, s.transition, s.primeIndex), auxAdvice lam s b)
      let out := (sim ((lam, adv), [])).eval
      adv.length ≤ bound lam ∧
      (∀ x ∈ out.support, x.2.length = 4 * P.t ∧ (∀ z ∈ x.2, z ≤ 1) ∧
        ∃ v : View, x.1 = encChainView (v.setChainMask s.layer s.transition s.primeIndex [] [])) ∧
      CloseTo ((drawMaskAux S lam (L lam) b s).exactEval.map (maskOutput s)) out (loss lam : ℝ≥0∞) := by
  obtain ⟨sim, hsim, hrun⟩ := exists_chainMaskMachine
  obtain ⟨bound, hbound, hadvice⟩ := Lib.MajorityAlt.exists_polynomiallyBounded_maskAdvice_uniform S hT L hL
  let auxAdvice lam s b := encMaskPlan (maskMachinePlan (S.prm lam) (logLam lam) (L lam) b s)
  let budget lam := chainDrawBudget (S.prm lam) (L lam)
  have hbudget : PolynomiallyBounded budget :=
    chainDrawBudget_polynomiallyBounded lem_admissible lem_param_asymptotics S hT L hL
  let loss lam : ℝ≥0 := chainRequestError lam * (budget lam : ℝ≥0)
  refine ⟨sim, auxAdvice, bound, loss, hsim, hbound,
    negligible_chainRequestError.mul_polynomiallyBounded hbudget, ?_⟩
  intro lam s b hTests hs
  let P := S.prm lam
  have hw := (hrun lam (maskCoordinates s) (maskMachinePlan P (logLam lam) (L lam) b s)).trans
    (eval_drawMaskMachine_eq S lam (L lam) b s hTests hs)
  change (encMaskTestAdvice (maskCoordinates s, auxAdvice lam s b)).length ≤ bound lam ∧
    (∀ x ∈ (sim ((lam, encMaskTestAdvice (maskCoordinates s, auxAdvice lam s b)), [])).eval.support,
      x.2.length = 4 * P.t ∧ (∀ z ∈ x.2, z ≤ 1) ∧
        ∃ v : View, x.1 = encChainView (v.setChainMask s.layer s.transition s.primeIndex [] [])) ∧
    CloseTo ((drawMaskAux S lam (L lam) b s).exactEval.map (maskOutput s))
      (sim ((lam, encMaskTestAdvice (maskCoordinates s, auxAdvice lam s b)), [])).eval (loss lam : ℝ≥0∞)
  rw [show auxAdvice lam s b = encMaskPlan (maskMachinePlan P (logLam lam) (L lam) b s) from rfl, hw]
  refine ⟨hadvice lam s b hs, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact maskJointOutput_supported P s v
  · rw [← exactEval_chainHybrid_map_maskJointOutput S lam (L lam) b s hTests hs]
    have h := ((Lib.EvidenceAlt.closeTo_chainHybrid_capped_exact lem_samplers
      S hT.one_le_theta lam (L lam) b (s.index P) hTests).map (maskJointOutput P s)).symm
    simpa only [loss, budget, ENNReal.coe_mul, ENNReal.coe_natCast, mul_comm] using h

end LevelledHE.Lib.SecurityFill

end
