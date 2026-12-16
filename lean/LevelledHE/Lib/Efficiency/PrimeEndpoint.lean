module

public import LevelledHE.Lib.Efficiency.ParameterInput
public import LevelledHE.Lib.EfficiencyAlt.ParametersPrimes
import LevelledHE.Sanity.LevelledMachines

/-! The field-prime search interval is polynomially bounded at a template. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Turing.MultiTapeTM EfficiencyAlt

theorem polynomiallyBounded_y' (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    PolynomiallyBounded (fun lam => (S.prm lam).y') := by
  have h := (unary_param_y' S hθ).comp unary_logLam
  have hr (lam : ℕ) : S.prm (paramSize (logLam lam)) = S.prm lam := by
    apply Sanity.LevelledMachines.params_eq_of_logLam
    exact (logLam_paramSize _).trans (max_eq_right (logLam_pos lam))
  have hy : ComputableInPolyTime (fun lam => (S.prm lam).y') encUnary encUnary :=
    h.of_enc_eq fun lam => congrArg (fun p : SchemeParams => encUnary p.y') (hr lam).symm
  have hb : PolyBounded (fun lam : ℕ => lam) (fun lam => (S.prm lam).y') := by
    simpa only [encUnary_apply, List.length_replicate] using hy.polyBounded_length
  exact hb.polynomiallyBounded

end LevelledHE.Lib.Efficiency

end
