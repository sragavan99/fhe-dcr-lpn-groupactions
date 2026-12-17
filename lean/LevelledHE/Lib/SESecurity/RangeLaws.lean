module

public import LevelledHE.Lib.SESecurity.SetupSupport
import LevelledHE.Lib.Samplers.Field
import Cslib.Foundations.Control.Monad.IsMonadHom.List
import CslibFrontier.Foundations.Control.Monad.MapM

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability SE
open scoped ENNReal

theorem eval_fairNumber_eq_uniformRange (k : ℕ) :
    ProbComp.eval (fairNumber k) = uniformRange (2 ^ k) := by
  have hne : (Finset.range (2 ^ k)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by positivity)⟩
  ext x
  rw [Sanity.Samplers.eval_fairNumber, uniformRange, dite_eq_left hne, PMF.uniformOfFinset_apply]
  simp only [Finset.mem_range, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat]

theorem exact_drawBits_eq_uniformRange (k : ℕ) :
    SE.DrawComp.exactEval (SE.drawBits k) = uniformRange (2 ^ k) := by
  rw [← eval_fairNumber_eq_uniformRange k, ← Sanity.Samplers.exactEval_drawBits k]
  rfl

theorem capped_drawBits_eq_uniformRange (k : ℕ) :
    ProbComp.eval (SE.DrawComp.run (SE.drawBits k)) = uniformRange (2 ^ k) := by
  rw [← eval_fairNumber_eq_uniformRange k, ← Lib.Samplers.eval_run_drawBits k]
  rfl

theorem ofReal_rangeDrawError (t : ℕ) :
    ENNReal.ofReal (rangeDrawError t) = ((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹ := by
  rw [rangeDrawError, Real.rpow_neg (by norm_num), ← Nat.cast_pow, Real.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem rangeDrawError_nonneg (t : ℕ) : 0 ≤ rangeDrawError t := by
  unfold rangeDrawError
  positivity

theorem closeTo_capped_drawRange_uniformRange (hs : LevelledHE.Statements.lem_se_samplers)
    {t m : ℕ} (ht : 64 ≤ t) (hm : 2 ≤ m) :
    CloseTo (ProbComp.eval (SE.DrawComp.run (SE.drawRange t m))) (uniformRange m)
      (ENNReal.ofReal (rangeDrawError t)) := by
  rw [← (hs.2.2.1 t m ht hm).2.2]
  rw [ofReal_rangeDrawError]
  have h : DrawsAtMost SE.SamplerRequest.sampler (((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹)
      (SE.drawRange t m) 1 := by
    rw [SE.drawRange, ite_eq_right (show ¬ m ≤ 1 from by omega)]
    exact .queryBind (SE.SamplerRequest.range t m) _ 0 (hs.2.2.1 t m ht hm).1.le fun _ _ => .pure _ 0
  simpa only [SE.DrawComp.run, SE.DrawComp.exactEval, Nat.cast_one, one_mul] using
    Lib.Samplers.closeTo_cappedRun_exactRun h

theorem evalWith_sampleChain (o : SE.SamplerRequest → PMF (Option ℕ))
    (p : SE.SchemeParams) (L cut : ℕ) (b : Bool)
    (N g : ℕ) (exponent : SE.DrawComp ℕ) (below : ℕ → SE.DrawComp ℕ) :
    OracleComp.evalWith o
      (sampleChain p L cut b (SE.dictionaryList p.toTransitionParams) N g exponent below) =
    sampleChain p L cut b (SE.dictionaryList p.toTransitionParams) N g
      (OracleComp.evalWith o exponent) (fun m => OracleComp.evalWith o (below m)) := by
  have hom : IsMonadHom SE.DrawComp PMF (fun {α : Type} (program : SE.DrawComp α) => OracleComp.evalWith o program) :=
    OracleComp.isMonadHom_evalWith o
  simp only [sampleChain, OracleComp.evalWith_bind, OracleComp.evalWith_pure, hom.map_listMapM,
    PMF.monad_bind_eq_bind]
  congr 1
  funext x
  congr 1
  apply List.mapM_congr_left
  rintro ⟨pos, i⟩ _
  simp only [Function.comp_apply]
  by_cases hi : i < cut
  · simp only [ite_eq_left hi, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
      PMF.monad_pure_eq_pure]
  · simp only [ite_eq_right hi, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
      PMF.monad_pure_eq_pure]

theorem setupError_nonneg (P : PrimeSampler) {t : ℕ} (ht : t ∈ P.lengths) :
    0 ≤ setupError P t := by
  have hdelta : 0 ≤ P.delta t := ENNReal.toReal_nonneg.trans (P.failure_le t ht)
  have heps : 0 ≤ P.epsilon t := ENNReal.toReal_nonneg.trans (P.atom_le t ht 2 Nat.prime_two)
  unfold setupError PrimeSampler.dummyBound
  positivity

end LevelledHE.Lib.SESecurity

end
