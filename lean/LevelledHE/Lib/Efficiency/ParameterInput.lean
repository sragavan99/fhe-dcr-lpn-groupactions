module

public import LevelledHE.Lib.Efficiency.SizeBounds
public import LevelledHE.Lib.Efficiency.SamplerMachine
import LevelledHE.Sanity.LevelledMachines
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime

/-! Reuse the parameter-table machine at the security parameter supplied in unary.
Adapted from the first version's `Lib/Efficiency/ParameterInput.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Turing.MultiTapeTM

theorem unary_logLam : ComputableInPolyTime logLam encUnary encUnary :=
  binary_clog_two.comp
    (by polytime : ComputableInPolyTime (fun lam : ℕ => lam + 2) encUnary encNat)

theorem unary_of_polyBounded {α : Type} {ei : α ↪ List Bool} {u size : α → ℕ}
    (hu : ComputableInPolyTime u ei encNat) (hs : ComputableInPolyTime size ei encUnary)
    (hbound : PolyBounded size u) : ComputableInPolyTime u ei encUnary := by
  obtain ⟨c, d, hd⟩ := hbound.exists_le
  have hpow (k : ℕ) :
      ComputableInPolyTime (fun a => (size a + 1) ^ k) ei encUnary := by
    induction k with
    | zero => simpa only [pow_zero] using
        (ComputableInPolyTime.const (encIn := ei) (encOut := encUnary) 1)
    | succ k ih =>
      simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih
        (ComputableInPolyTime.unary_add' hs (.const 1))
  exact ComputableInPolyTime.binary_to_unary_bounded hu
    (ComputableInPolyTime.unary_mul' (.const c) (hpow d)) hd

theorem paramTable_retract (S : LevelledSetup) (lam : ℕ) :
    S.paramTable (2 ^ logLam lam - 2) = S.paramTable lam := by
  have hl := Sanity.Params.logLam_two_pow_sub_two _ (logLam_pos lam)
  have hp := Sanity.LevelledMachines.params_eq_of_logLam S.alpha S.theta S.delta' hl
  have hT : S.Tests (2 ^ logLam lam - 2) ↔ S.Tests lam :=
    ⟨Sanity.LevelledMachines.setupTests_of_logLam _ _ _ hl,
      Sanity.LevelledMachines.setupTests_of_logLam _ _ _ hl.symm⟩
  simp only [LevelledSetup.paramTable, LevelledSetup.prm, LevelledSetup.tp, hp]
  congr 1
  exact decide_eq_decide.mpr hT

theorem paramTable_at_lambda (S : LevelledSetup)
    (h : ComputableInPolyTime (fun v => S.paramTable (2 ^ v - 2)) encUnary encParamTable) :
    ComputableInPolyTime S.paramTable encUnary encParamTable :=
  (h.comp unary_logLam).of_enc_eq fun lam =>
    congrArg encParamTable (paramTable_retract S lam).symm

theorem unary_t_at_lambda (S : LevelledSetup)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => (S.prm lam).t) encUnary encUnary :=
  unary_of_polyBounded (encParamTable_t_polyTime h) .id' (polyBounded_t S)

end LevelledHE.Lib.Efficiency

end
