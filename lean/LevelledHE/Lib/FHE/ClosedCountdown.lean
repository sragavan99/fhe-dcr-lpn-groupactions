module

public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import Cslib.Foundations.Data.Polynomial.Monotone

/-! Polynomial encoded-input bounds for the two closed Eval countdowns. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open Lib.EfficiencyAlt

theorem tidy_countdown_polynomial {σ : Type} {enc : σ ↪ List Bool} {step : σ → ProbComp σ}
    {remaining : σ → ℕ} {U : Set σ} {p B : Polynomial ℕ}
    (hStep : TidyTimedOn enc enc step (fun _ : Unit => U) (fun _ a => p.eval (enc a).length))
    (hTest : ComputableInPolyTime (fun a => if remaining a = 0 then [] else [true]) enc encBits)
    (hne : ∀ a, enc a ≠ [])
    (hdec : ∀ a, 0 < remaining a → ∀ b ∈ (ProbComp.eval (step a)).support,
      remaining b + 1 = remaining a)
    (hcount : ∀ a ∈ U, remaining a ≤ (enc a).length)
    (hprefix : ∀ a ∈ U, ∀ i ≤ remaining a,
      ∀ s ∈ (ProbComp.eval (OracleComp.iterate i step a)).support,
        s ∈ U ∧ (enc s).length ≤ B.eval (enc a).length) :
    ∃ q : Polynomial ℕ, TidyTimedOn enc enc
      (fun a => OracleComp.iterate (remaining a) step a) (fun _ : Unit => U)
      (fun _ a => q.eval (enc a).length) := by
  obtain ⟨tStep, hStep, hStep_le⟩ := hStep
  obtain ⟨ct, dt, hTest⟩ := (IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
    hTest).exists_tidy_clock
  obtain ⟨t, ht, hbound⟩ := tidy_countdown hStep hne hTest hdec
  let R := Polynomial.C 2 * (Polynomial.C ct * (B + 1) ^ dt) + p.comp B
  let q := (Polynomial.X + 1) * (R + Polynomial.C 10 * B + Polynomial.C 33) +
    Polynomial.C 8 * B + Polynomial.C 17
  refine ⟨q, t, ht, ?_⟩
  intro _ a ha
  let n := (enc a).length
  have hsize (i : ℕ) (hi : i ≤ remaining a) (b : σ)
      (hb : b ∈ (ProbComp.eval (OracleComp.iterate i step a)).support) :
      2 * (ct * ((enc b).length + 1) ^ dt) + tStep b ≤ R.eval n ∧
        (enc b).length ≤ B.eval n := by
    obtain ⟨hbReady, hbSize⟩ := hprefix a ha i hi b hb
    have hs := (hStep_le () b hbReady).trans (Polynomial.eval_mono p hbSize)
    have htest := Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (Nat.add_le_add_right hbSize 1) dt)
    simp only [R, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_comp]
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ htest) hs, hbSize⟩
  refine (hbound a (R.eval n) (B.eval n) hsize).trans ?_
  simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hcount a ha) 1)) _) _

end LevelledHE.Lib.FHE

end
