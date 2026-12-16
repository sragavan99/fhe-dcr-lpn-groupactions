module

public import LevelledHE.Lib.GSetup.ParamGrowth
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Cslib Cslib.Probability Filter
open Turing.MultiTapeTM (encSilentOption_some)
open scoped ENNReal

/-- Setup's positive-length error bound guarantees some supported successful word. -/
theorem setupSucceeds_of_setupBound (F : ActionFamily) {b : ℕ} (hb : 1 ≤ b)
    (h : SetupBound F.setup b) : F.SetupSucceeds b := by
  by_contra hn
  let law := ProbComp.eval (F.setup b)
  have hs' : law.support ⊆ {none} := by
    intro o ho
    cases o with
    | none => exact Set.mem_singleton _
    | some pp =>
      exact False.elim (hn ⟨pp, ho⟩)
  have hs : law.support = {none} := Set.Subset.antisymm hs' (by
    obtain ⟨o, ho⟩ := law.support_nonempty
    have ho' : o = none := hs' ho
    simpa only [← ho', Set.singleton_subset_iff] using ho)
  have hm := (law.apply_eq_one_iff none).mpr hs
  have hlt : setupError b < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by
      exact_mod_cast (show 0 < b from hb))))
  change (law none).toReal ≤ setupError b at h
  rw [hm, ENNReal.toReal_one] at h
  exact (not_le_of_gt hlt) h

/-- Setup succeeds at every sufficiently large bit length. -/
theorem setupSucceeds_eventually (F : ActionFamily) : ∀ᶠ b in atTop, F.SetupSucceeds b := by
  filter_upwards [F.eventualSetupBound, eventually_ge_atTop (1 : ℕ)] with b h hb
  exact setupSucceeds_of_setupBound F hb h

/-- The setup clock bounds the length of the public description whenever Setup succeeds. -/
theorem descriptionBits_le_polynomial (F : ActionFamily) :
    ∃ P : Polynomial ℕ, ∀ b, F.SetupSucceeds b → F.descriptionBits b + 1 ≤ P.eval b := by
  obtain ⟨P, T, htime, hle⟩ := F.setupTime
  refine ⟨P, fun b hb => ?_⟩
  obtain ⟨pp, hpp⟩ := hb
  have hlen := htime.length_le b hpp
  rw [encSilentOption_some, List.length_cons] at hlen
  change pp.length + 1 ≤ T b at hlen
  rw [F.descriptionWidth b pp hpp] at hlen
  exact hlen.trans (hle b b rfl)

/-- Setup's advertised width is polynomially bounded after its eventual success threshold. -/
theorem descriptionBits_polynomiallyBounded (F : ActionFamily) :
    PolynomiallyBounded F.descriptionBits := by
  obtain ⟨P, hP⟩ := descriptionBits_le_polynomial F
  apply (PolynomiallyBounded.polynomial_eval P).mono
  filter_upwards [setupSucceeds_eventually F] with b hb
  exact (Nat.le_succ _).trans (hP b hb)

/-- The bit-length schedule is polynomially bounded as a function of the security parameter. -/
theorem params_b_polynomiallyBounded :
    PolynomiallyBounded (fun lam : ℕ => (G.params lam).b) := by
  have hP : PolynomiallyBounded (fun lam : ℕ => (2 * (lam + 2)) ^ 12 + 8) := by fun_prop
  apply hP.mono_of_le
  intro lam
  let p := G.params lam
  have hpow : 2 ^ p.v ≤ 2 * (lam + 2) := Params.pow_clog_le_two_mul (by omega)
  change p.b ≤ (2 * (lam + 2)) ^ 12 + 8
  apply (params_finite lam).2.1.trans
  rw [Nat.mul_comm 12 p.v, pow_mul]
  exact Nat.add_le_add_right (Nat.pow_le_pow_left hpow 12) 8

/-- The total encoded DDH input width remains polynomial at the parameter schedule. -/
theorem ddhInputWidth_polynomiallyBounded (F : ActionFamily) :
    PolynomiallyBounded (fun lam : ℕ => ddhInputWidth F (G.params lam).b) := by
  have hb := params_b_polynomiallyBounded
  have hp := (descriptionBits_polynomiallyBounded F).add ((PolynomiallyBounded.const 4).mul F.pointSize)
  exact hp.comp hb

end LevelledHE.Lib.GSetup
end
