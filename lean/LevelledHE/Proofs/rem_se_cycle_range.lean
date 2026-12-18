module

public import LevelledHE.Statements.rem_se_cycle_range
public import LevelledHE.Lib.SEInfra.FactoringCircuit
public import LevelledHE.Lib.SECycle.Advice
public import LevelledHE.Lib.SECycle.FactoringLaw
public import LevelledHE.Lib.Efficiency.SizeBounds
public import LevelledHE.Lib.SEParams.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Filter Asymptotics
open scoped NNReal

private theorem cycle_support_width (P : SE.PrimeSampler) (lam : ℕ)
    (h : SE.KeyCycleDefined P lam) (z : Bool) :
    ∀ word ∈ (SE.keyCycleGame P lam z).support,
      word.length = SE.keyCycleViewWidth (SE.params lam).t (SE.params lam).J := by
  intro word hw
  exact Lib.SECycle.length_of_mem_keyCycleGameWith
    (P := P) (lam := lam) (π := (SE.params lam).toTransitionParams) h.1 h.2 hw

private theorem exists_cycleFactoringTest :
    ∃ overhead : Polynomial ℕ, ∀ (P : SE.PrimeSampler) (lam : ℕ), SE.KeyCycleDefined P lam →
      let p := SE.params lam
      ∀ F : SE.ModulusFactoringCircuit p.t,
        ∃ D : Circuit Boolean.signature (SE.keyCycleViewWidth p.t p.J) 1,
          D.size ≤ F.size + overhead.eval p.t ∧
          (∀ word ∈ (SE.keyCycleGame P lam false).support ∪ (SE.keyCycleGame P lam true).support,
            SE.cycleCircuitTest D word = pure (SE.factoringChallengeTest p.t F word)) ∧
          (SE.factoringCircuitSuccess P p.t F : ℝ) * (1 - 1 / (p.Nstar : ℝ)) ≤
            (SE.keyCycleAdvantage P lam (SE.cycleCircuitTest D) : ℝ) := by
  obtain ⟨overhead, hoverhead⟩ := Lib.SEInfra.exists_factoringChallengeCircuits
  refine ⟨overhead, ?_⟩
  intro P lam h p F
  have hw : 4 * p.t ≤ SE.keyCycleViewWidth p.t p.J := by unfold SE.keyCycleViewWidth; omega
  obtain ⟨D, hsize, htest⟩ := hoverhead p.t (SE.keyCycleViewWidth p.t p.J) hw F
  have hspec : ∀ w ∈ (SE.keyCycleGame P lam false).support ∪ (SE.keyCycleGame P lam true).support,
      SE.cycleCircuitTest D w = pure (SE.factoringChallengeTest p.t F w) := by
    intro w hw
    rcases hw with hreal | hrand
    · exact htest w (cycle_support_width P lam h false w hreal)
    · exact htest w (cycle_support_width P lam h true w hrand)
  refine ⟨D, hsize, hspec, ?_⟩
  change _ ≤ (SE.wordAdvantage _ _ _ : ℝ)
  rw [Lib.SECycle.wordAdvantage_congr
    (fun w hw => congrArg ProbComp.eval (hspec w hw))]
  exact Lib.SECycle.keyCycle_factoring_advantage P lam h F

private theorem factoring_success_negligible (P : SE.PrimeSampler)
    (F : (lam : ℕ) → SE.ModulusFactoringCircuit (SE.params lam).t)
    (hF : PolynomiallyBounded (fun lam => 4 * (SE.params lam).t + (F lam).size))
    (hP : SE.KeyCycleAssumption P) :
    Negligible (fun lam => open Classical in
      if SE.KeyCycleDefined P lam then SE.factoringCircuitSuccess P (SE.params lam).t (F lam) else 0) := by
  classical
  obtain ⟨overhead, hs⟩ := exists_cycleFactoringTest
  choose D hsize _ hgap using fun lam h => hs P lam h (F lam)
  let p := SE.params
  let domain := SE.KeyCycleDefined P
  let width lam := SE.keyCycleViewWidth (p lam).t (p lam).J
  have hwidthpos (lam : ℕ) : 0 < width lam := by
    have ht : 0 < (p lam).t := pow_pos (Lib.Efficiency.logLam_pos lam) _
    unfold width SE.keyCycleViewWidth
    omega
  let C (lam : ℕ) : Circuit Boolean.signature (width lam) 1 :=
    if h : domain lam then D lam h
    else Circuit.wiring Boolean.signature (fun _ => ⟨0, hwidthpos lam⟩)
  have hp : PolynomiallyBounded (fun lam => (p lam).t) := Lib.Efficiency.polynomiallyBounded_logLam.pow 4
  have hJ : PolynomiallyBounded (fun lam => if domain lam then (p lam).J else 0) := by
    have hlin : PolynomiallyBounded (fun lam : ℕ => 2 * (lam + 2)) := by fun_prop
    apply hlin.mono_of_le
    intro lam
    change (if domain lam then (p lam).J else 0) ≤ 2 * (lam + 2)
    by_cases h : domain lam
    · rw [ite_eq_left h]
      exact h.1.dictionary_budget.trans (Lib.Params.pow_clog_le_two_mul (n := lam + 2) (by omega))
    · simp only [ite_eq_right h, Nat.zero_le]
  have hF' : PolynomiallyBounded (fun lam => (F lam).size) := hF.mono_of_le fun _ => Nat.le_add_left _ _
  have hpoly : PolynomiallyBounded (fun lam => if domain lam then width lam + (C lam).size else 0) := by
    have hwB := ((PolynomiallyBounded.const 20).mul hp).add
      (((PolynomiallyBounded.const 8).mul hp).mul hJ)
    have hsum := hwB.add (hF'.add ((PolynomiallyBounded.polynomial_eval overhead).comp hp))
    apply hsum.mono_of_le
    intro lam
    by_cases h : domain lam
    · simp only [width, SE.keyCycleViewWidth, ite_eq_left h]
      have hC : C lam = D lam h := by simp only [C, dite_eq_left h]
      rw [hC]
      exact Nat.add_le_add_left (hsize lam h) _
    · simp only [ite_eq_right h, Nat.zero_le]
  have hn := Lib.SECycle.negligible_wordAdvantage_of_circuits hP domain C hpoly (by
    intro lam h w hw
    rcases hw with hr | hs
    · exact cycle_support_width P lam h false w hr
    · exact cycle_support_width P lam h true w hs) (by
    intro lam h
    have h' := Lib.SECycle.keyCycleGameWith_off_domain (P := P) (lam := lam)
      (π := (p lam).toTransitionParams) h
    exact (h' (SE.keyCycleChallenge false)).trans (h' (SE.keyCycleChallenge true)).symm)
  apply negligible_of_eventually_le (hn.const_mul 2)
  filter_upwards with lam
  by_cases h : SE.KeyCycleDefined P lam
  · have hd : domain lam := h
    have hC : C lam = D lam h := by simp only [C, dite_eq_left hd]
    simp only [hC, ite_eq_left h]
    have hN : 2 ≤ (p lam).Nstar := by
      have ht : 64 ≤ (p lam).t := h.1.t_ge
      change 2 ≤ 2 ^ (2 * (p lam).t - 2)
      exact Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2)
        (show 1 ≤ 2 * (p lam).t - 2 by omega)
    have hN' : (2 : ℝ) ≤ (p lam).Nstar := by exact_mod_cast hN
    have hnonneg : 0 ≤ (SE.factoringCircuitSuccess P (p lam).t (F lam) : ℝ) := by positivity
    have hm := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hN'
    have hi := mul_le_mul_of_nonneg_left
      (show (1 / 2 : ℝ) ≤ 1 - 1 / ((p lam).Nstar : ℝ) by linarith) hnonneg
    have hb := hi.trans (hgap lam h)
    apply NNReal.coe_le_coe.mp
    push_cast
    change (SE.factoringCircuitSuccess P (p lam).t (F lam) : ℝ) ≤
      2 * (SE.keyCycleAdvantage P lam (SE.cycleCircuitTest (D lam h)) : ℝ)
    linarith only [hb]
  · simp only [ite_eq_right h, zero_le]

private theorem modulus_size (lam : ℕ) (_ : SE.SetupTests lam) (N : ℕ)
    (hN : IsModulus (SE.params lam).t N) :
    N.size = 2 * (SE.params lam).t - 1 ∨ N.size = 2 * (SE.params lam).t := by
  have ⟨hlo, hhi⟩ := Lib.SECycle.modulus_bounds_of_isModulus hN
  have hlo' := Nat.lt_size.mpr hlo
  have hhi' := Nat.size_le.mpr hhi
  omega

private theorem log_modulus_bounds {t N : ℕ} (ht : 3 ≤ t) (h : IsModulus t N) :
    Real.log 2 * (t : ℝ) ≤ Real.log N ∧ Real.log N ≤ (2 * Real.log 2) * (t : ℝ) := by
  obtain ⟨hlo, hhi⟩ := Lib.SECycle.modulus_bounds_of_isModulus h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have hb : (2 : ℝ) ^ (2 * t - 2 : ℕ) ≤ N := by
      exact_mod_cast (show 2 ^ (2 * t - 2) ≤ N from hlo)
    have h := Real.log_le_log (by positivity) hb
    rw [Real.log_pow] at h
    have ht' : t ≤ 2 * t - 2 := by omega
    have ht'' : (t : ℝ) ≤ (↑(2 * t - 2 : ℕ) : ℝ) := by exact_mod_cast ht'
    exact (by nlinarith only [mul_le_mul_of_nonneg_right ht'' hlog2.le] :
      Real.log 2 * (t : ℝ) ≤ (↑(2 * t - 2 : ℕ) : ℝ) * Real.log 2).trans h
  · have hb : (N : ℝ) ≤ 2 ^ (2 * t : ℕ) := by exact_mod_cast hhi.le
    have hN : (0 : ℝ) < N := by
      exact_mod_cast (Lib.Paillier.one_lt_and_odd_of_isModulus ht h).1.pos
    have h := Real.log_le_log hN hb
    rw [Real.log_pow] at h
    push_cast at h
    nlinarith only [h]

private theorem factor_cost_scale (N : ℕ → ℕ)
    (hN : ∀ᶠ lam in atTop, IsModulus (SE.params lam).t (N lam)) :
    (fun lam => Real.sqrt (Real.log (N lam) * Real.log (Real.log (N lam)))) =Θ[atTop]
      (fun lam => ((SE.params lam).v : ℝ) ^ 2 * Real.sqrt (Real.log (SE.params lam).v)) := by
  let v (lam : ℕ) := ((SE.params lam).v : ℝ)
  let L (lam : ℕ) := Real.log (N lam)
  have hv : ∀ᶠ lam in atTop, 2 ≤ v lam := by
    filter_upwards [Lib.Params.logLam_bounds, Lib.Params.tendsto_logSize.eventually_ge_atTop 2]
      with lam hv hlog
    exact hlog.trans hv.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : ∀ᶠ lam in atTop, Real.log 2 * v lam ^ 4 ≤ L lam ∧
      L lam ≤ (2 * Real.log 2) * v lam ^ 4 := by
    filter_upwards [hN, hv] with lam hN hv
    change (2 : ℝ) ≤ ((SE.params lam).v : ℝ) at hv
    have ht₀ : 2 ≤ (SE.params lam).v := by exact_mod_cast hv
    have ht : 3 ≤ (SE.params lam).t :=
      (show 3 ≤ (2 : ℕ) ^ 4 by decide).trans (Nat.pow_le_pow_left ht₀ 4)
    have hb := log_modulus_bounds ht hN
    change Real.log 2 * (↑((SE.params lam).v ^ 4) : ℝ) ≤ L lam ∧
      L lam ≤ 2 * Real.log 2 * (↑((SE.params lam).v ^ 4) : ℝ) at hb
    simpa only [Nat.cast_pow, v] using hb
  have hLL : ∀ᶠ lam in atTop, Real.log (v lam) ≤ Real.log (L lam) ∧
      Real.log (L lam) ≤ 5 * Real.log (v lam) := by
    filter_upwards [hv, hL] with lam hv hl
    have hvpos : 0 < v lam := by linarith
    have hpow₁ : 2 * v lam ≤ v lam ^ 4 := by
      calc
        _ ≤ v lam ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hv hvpos.le]
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    have hlo : v lam ≤ L lam := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hm := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ v lam ^ 4)
      linarith only [hpow₁, hm, hl.1]
    have hhi : L lam ≤ v lam ^ 5 := by
      rw [pow_succ]
      have hh : 2 * Real.log 2 ≤ v lam := by linarith only [Real.log_two_lt_d9, hv]
      exact hl.2.trans (by simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ v lam ^ 4))
    refine ⟨Real.log_le_log hvpos hlo, ?_⟩
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (hvpos.trans_le hlo) hhi
  have hlog : L =Θ[atTop] (fun lam => v lam ^ 4) := by
    refine Lib.Params.isTheta_of_eventually_bounds (C := 2 * Real.log 2) hlog2 ?_
    filter_upwards [hL] with lam h
    exact ⟨by positivity, h.1, h.2⟩
  have hloglog : (fun lam => Real.log (L lam)) =Θ[atTop] (fun lam => Real.log (v lam)) := by
    refine Lib.Params.isTheta_of_eventually_bounds (c := 1) (C := 5) (by norm_num) ?_
    filter_upwards [hv, hLL] with lam hv hh
    exact ⟨Real.log_nonneg (by linarith), by simpa only [one_mul] using hh.1, hh.2⟩
  have hprod := hlog.mul hloglog
  have hnonneg : ∀ᶠ lam in atTop, 0 ≤ L lam * Real.log (L lam) := by
    filter_upwards [hv, hL, hLL] with lam hv hl hll
    exact mul_nonneg ((by positivity : 0 ≤ Real.log 2 * v lam ^ 4).trans hl.1)
      ((Real.log_nonneg (by linarith)).trans hll.1)
  have hnonneg' : ∀ᶠ lam in atTop, 0 ≤ v lam ^ 4 * Real.log (v lam) := by
    filter_upwards [hv] with lam hv
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hs := Asymptotics.IsTheta.rpow (r := (1 : ℝ) / 2) hnonneg hnonneg' hprod
  have he (lam : ℕ) : Real.sqrt (v lam ^ 4 * Real.log (v lam)) =
      v lam ^ 2 * Real.sqrt (Real.log (v lam)) := by
    rw [Real.sqrt_mul (by positivity), show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sqrt_sq (by positivity)]
  simpa only [← Real.sqrt_eq_rpow, he, v, L] using hs

private theorem nfs_exponent_superlinear (u : ℕ → ℝ) (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun v : ℕ => (v : ℝ) ^ ((4 : ℝ) / 3 + u v) / (v : ℝ)) atTop atTop := by
  have hpow : Tendsto (fun v : ℕ => (v : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hu.eventually (lt_mem_nhds (show -(1 : ℝ) / 6 < 0 by norm_num))] with v hv hu
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hpos : (0 : ℝ) < v := by linarith
  calc
    _ ≤ (v : ℝ) ^ ((4 : ℝ) / 3 + u v - 1) :=
      Real.rpow_le_rpow_of_exponent_le hv' (by linarith)
    _ = _ := by rw [Real.rpow_sub hpos, Real.rpow_one]

theorem rem_se_cycle_range : Statements.rem_se_cycle_range := by
  refine ⟨exists_cycleFactoringTest, ?_, modulus_size, factor_cost_scale, nfs_exponent_superlinear, ?_, ?_⟩
  · intro P F hF
    dsimp only
    refine ⟨fun h hn => h (factoring_success_negligible P F hF hn), ?_⟩
    intro hcov hP
    refine negligible_of_eventually_le (factoring_success_negligible P F hF hP) ?_
    filter_upwards [Lib.SECycle.keyCycleDefined_eventually P hcov] with lam hlam
    rw [ite_eq_left hlam]
  · intro lam p
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right
      (Lib.SEParams.ell_real_bounds p.v).1 (by norm_num))
  · refine Lib.Params.isTheta_of_eventually_bounds (c := 1 / 2) (C := 1)
      (by norm_num) ?_
    filter_upwards [Lib.Params.logLam_bounds] with lam ⟨hl, hu⟩
    change Real.logb 2 (lam : ℝ) ≤ (logLam lam : ℝ) at hl
    change (logLam lam : ℝ) ≤ 2 * Real.logb 2 (lam : ℝ) at hu
    change 0 ≤ (logLam lam : ℝ) ∧ 1 / 2 * (logLam lam : ℝ) ≤ Real.logb 2 (lam : ℝ) ∧
      Real.logb 2 (lam : ℝ) ≤ 1 * (logLam lam : ℝ)
    exact ⟨by positivity, by linarith only [hu], by simpa only [one_mul] using hl⟩

end LevelledHE

end
