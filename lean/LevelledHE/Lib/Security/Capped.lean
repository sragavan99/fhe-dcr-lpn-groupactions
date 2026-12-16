module

public import LevelledHE.Lib.Secure.Adaptive
public import LevelledHE.Lib.Secure.DrawCount
public import LevelledHE.Statements.lem_admissible
public import LevelledHE.Statements.lem_param_asymptotics
public import LevelledHE.Statements.lem_samplers
import LevelledHE.Lib.Efficiency.MonomialStructure
import LevelledHE.Lib.Params.Scale
import LevelledHE.Lib.Reductions.Paillier
import LevelledHE.Sanity.Params
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Statistical cost of capped draws

The sampler hypotheses give one negligible bound per request. The number of requests
in the chain view is polynomial, including its matrix and mask draws. Adapted from
the first version’s `Lib/Secure/Capped.lean` to the dictionary and revised parameters.
-/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto Cslib.Probability Filter Asymptotics Lib.Secure
open scoped ENNReal NNReal

/-- The transition primes are drawn from the defining prime-filtered list. -/
theorem prime_of_mem_transition_rList (S : LevelledSetup) (n r : ℕ) (hr : r ∈ rList (S.tp n)) :
    r.Prime := by
  change r ∈ ((S.prm n).toTransitionParams.R.sort (· ≤ ·)) at hr
  rw [Finset.mem_sort] at hr
  change r ∈ (params S.alpha S.theta S.delta' n).Rlist.toFinset at hr
  rw [List.mem_toFinset, Sanity.Params.Rlist_eq] at hr
  have h := (Sanity.Params.takeUntilProductExceeds_prefix _ _).sublist.subset hr
  exact (of_decide_eq_true (List.mem_filter.mp h).2).1

theorem mem_parameter_Rlist_iff (S : LevelledSetup) (n r : ℕ) :
    r ∈ rList (S.tp n) ↔ r ∈ (S.prm n).Rlist := by
  change r ∈ (((S.prm n).Rlist.toFinset).sort (· ≤ ·)) ↔ _
  rw [Finset.mem_sort, List.mem_toFinset]

theorem tests_eventually
    (hAsymptotics : Statements.lem_param_asymptotics)
    (S : LevelledSetup) {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    ∀ᶠ n in atTop, S.Tests n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTests, _⟩ :=
    hAsymptotics εD δ εL S.alpha S.theta S.delta' ht
  exact hTests

theorem numVars_polynomiallyBounded
    (hAsymptotics : Statements.lem_param_asymptotics)
    (S : LevelledSetup) {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    PolynomiallyBounded (fun n => numVars (S.tp n)) := by
  obtain ⟨_, _, _, _, _, _, hV, _⟩ :=
    hAsymptotics εD δ εL S.alpha S.theta S.delta' ht
  obtain ⟨d, hd⟩ := exists_nat_ge ((S.alpha : ℝ) + 2)
  obtain ⟨C, hC, hbound⟩ := hV.exists_pos
  have hpoly : PolynomiallyBounded (fun n : ℕ => ⌈C⌉₊ * (n + 2) ^ d) := by fun_prop
  apply hpoly.mono
  filter_upwards [hbound.bound] with n hn
  let v := logLam n
  have hv : (1 : ℝ) ≤ v := by exact_mod_cast Lib.Params.one_le_logLam n
  have hvn : v ≤ n + 2 := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  have hl0 : 0 ≤ Real.logb 2 (v : ℝ) := Real.logb_nonneg (by norm_num) hv
  have hlv : Real.logb 2 (v : ℝ) ≤ v :=
    (Lib.Params.logb_le_clog v).trans
      (by exact_mod_cast Nat.clog_le_of_le_pow (b := 2) (Nat.le_of_lt (Nat.lt_two_pow_self (n := v))))
  have hg : 0 ≤ (v : ℝ) ^ (S.alpha : ℝ) * Real.logb 2 (v : ℝ) ^ 2 := by positivity
  change ‖(numVars (S.tp n) : ℝ)‖ ≤ C * ‖(v : ℝ) ^ (S.alpha : ℝ) * Real.logb 2 (v : ℝ) ^ 2‖ at hn
  rw [Real.norm_natCast, Real.norm_of_nonneg hg] at hn
  suffices h : (numVars (S.tp n) : ℝ) ≤ (⌈C⌉₊ : ℝ) * ((n : ℝ) + 2) ^ d by exact_mod_cast h
  calc
    (numVars (S.tp n) : ℝ) ≤ C * ((v : ℝ) ^ (S.alpha : ℝ) * Real.logb 2 (v : ℝ) ^ 2) := hn
    _ ≤ C * ((v : ℝ) ^ (S.alpha : ℝ) * (v : ℝ) ^ 2) := by
      gcongr
    _ = C * (v : ℝ) ^ ((S.alpha : ℝ) + 2) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hv), Real.rpow_two]
    _ ≤ C * (v : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hv hd) hC.le
    _ ≤ (⌈C⌉₊ : ℝ) * ((n : ℝ) + 2) ^ d := by
      gcongr
      · exact Nat.le_ceil C
      · exact_mod_cast hvn

private theorem length_rList_le_numVars (S : LevelledSetup) (n : ℕ) :
    (rList (S.tp n)).length ≤ numVars (S.tp n) := by
  let π := S.tp n
  rw [rList, Finset.length_sort, Sanity.Params.numVars_eq]
  change π.R.card ≤ ∑ r ∈ π.R, π.d r * (r - 1)
  calc
    π.R.card = ∑ r ∈ π.R, 1 := by simp
    _ ≤ ∑ r ∈ π.R, π.d r * (r - 1) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hp := prime_of_mem_transition_rList S n r ((Finset.mem_sort _).mpr hr)
      have hd : 1 ≤ π.d r := by
        change 1 ≤ 4 * (S.prm n).n r + 1
        omega
      exact Nat.mul_pos (by omega) (by have := hp.two_le; omega)

private theorem d_le_numVars_of_mem (S : LevelledSetup) (n r : ℕ) (hr : r ∈ rList (S.tp n)) :
    (S.prm n).d r ≤ numVars (S.tp n) := by
  let π := S.tp n
  have hp := prime_of_mem_transition_rList S n r hr
  have hr' : r ∈ π.R := (Finset.mem_sort _).mp hr
  rw [Sanity.Params.numVars_eq]
  change π.d r ≤ ∑ s ∈ π.R, π.d s * (s - 1)
  calc
    π.d r ≤ π.d r * (r - 1) := Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega)
    _ ≤ ∑ s ∈ π.R, π.d s * (s - 1) := Finset.single_le_sum (s := π.R) (f := fun s => π.d s * (s - 1))
      (fun _ _ => Nat.zero_le _) hr'

private theorem maskedDrawBudget_le (S : LevelledSetup) (n : ℕ) :
    maskedDrawBudget (S.prm n) ≤ (numVars (S.tp n)) * ((4 * (S.prm n).t + 2) * numVars (S.tp n)) := by
  unfold maskedDrawBudget
  change ((rList (S.tp n)).map fun r => (4 * (S.prm n).t + 2) * (S.prm n).d r).sum ≤ _
  refine le_trans (List.sum_le_length_nsmul _ ((4 * (S.prm n).t + 2) * numVars (S.tp n)) ?_) ?_
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact Nat.mul_le_mul_left _ (d_le_numVars_of_mem S n r hr)
  · rw [List.length_map, nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (length_rList_le_numVars S n)

/-- The depth and parameter bounds control the whole chain's draw budget. -/
theorem chainDrawBudget_polynomiallyBounded
    (hAdmissible : Statements.lem_admissible) (hAsymptotics : Statements.lem_param_asymptotics)
    (S : LevelledSetup) {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) :
    PolynomiallyBounded (fun n => chainDrawBudget (S.prm n) (L n)) := by
  have hθ : 0 < (S.theta : ℝ) := by exact_mod_cast zero_lt_one.trans_le ht.one_le_theta
  have ht' : PolynomiallyBounded (fun n => (S.prm n).t) :=
    Lib.Reductions.polynomiallyBounded_paillier_t S.alpha S.theta S.delta' hθ
  have hV : PolynomiallyBounded (fun n => numVars (S.tp n)) :=
    numVars_polynomiallyBounded hAsymptotics S ht
  have hTests : ∀ᶠ n in atTop, S.Tests n :=
    tests_eventually hAsymptotics S ht
  have hΓ : PolynomiallyBounded (fun n => (S.prm n).Gamma) := by
    have hpoly : PolynomiallyBounded (fun n => 2 * (S.prm n).t) := by fun_prop
    apply hpoly.mono
    filter_upwards [hTests] with n hn
    have hp := hn.precision
    have hB : 1 ≤ Nat.clog 2 (B0 (S.tp n) + 1) := by
      apply Nat.clog_pos (by decide)
      unfold B0
      omega
    have hG : (S.prm n).Gamma + 1 ≤
        ((S.prm n).Gamma + 1) * Nat.clog 2 (B0 (S.tp n) + 1) :=
      Nat.le_mul_of_pos_right _ hB
    change (S.prm n).Gamma ≤ 2 * (S.prm n).t
    change (S.prm n).Gamma + 1 ≤ _ at hG
    change ((S.prm n).Gamma + 1) * Nat.clog 2 (B0 (S.tp n) + 1) +
      Nat.clog 2 (numMonomials (S.tp n) + (S.prm n).Kstar ^ 2 + 2) + 6 ≤
      2 * (S.prm n).t - 2 at hp
    omega
  have hJ : PolynomiallyBounded (fun n => (monomialSets (S.tp n)).length) := by
    have hz : PolynomiallyBounded (fun n : ℕ => 2 * (n + 2)) := by fun_prop
    apply hz.mono
    filter_upwards [hTests] with n hn
    have ⟨_, _, hj₁, hj₂⟩ := (hAdmissible S.alpha S.theta S.delta' n).2 hn
    rw [Lib.Efficiency.length_monomialSets]
    exact hj₁.trans hj₂.le
  have hA : PolynomiallyBounded (fun n => maskedDrawBudget (S.prm n)) :=
    (show PolynomiallyBounded
      (fun n => numVars (S.tp n) * ((4 * (S.prm n).t + 2) * numVars (S.tp n))) by fun_prop).mono_of_le
      (maskedDrawBudget_le S)
  unfold chainDrawBudget chainBodyDrawBudget
  change PolynomiallyBounded (fun n => (L n + 1) * 2 + L n * ((S.prm n).Gamma * 2) +
    (1 + L n * (4 * (S.prm n).t +
      (S.prm n).Gamma * (maskedDrawBudget (S.prm n) + (monomialSets (S.tp n)).length))))
  fun_prop

/-- A common upper bound on the probability of exhausting any one supported request. -/
noncomputable def chainRequestError (n : ℕ) : ℝ≥0 :=
  Real.toNNReal ((2 : ℝ) ^ (-((logLam n : ℝ) ^ 2)))

theorem coe_chainRequestError (n : ℕ) :
    (chainRequestError n : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (logLam n ^ 2))⁻¹ := by
  rw [chainRequestError, ENNReal.ofNNReal_toNNReal, Real.rpow_neg (by norm_num),
    ← Nat.cast_pow, Real.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem negligible_chainRequestError : Negligible chainRequestError := by
  apply Lib.Reductions.negligible_rpow_neg_of_eventually_mul_logb_le (by norm_num)
  intro c
  filter_upwards [Lib.Params.logLam_bounds, Lib.Params.tendsto_logSize.eventually_ge_atTop (max c 0)]
    with n hn hc
  have hv : Real.logb 2 (n : ℝ) ≤ (logLam n : ℝ) := hn.1
  change max c 0 ≤ Real.logb 2 (n : ℝ) at hc
  have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) := (le_max_right c 0).trans hc
  calc
    c * Real.logb 2 (n : ℝ) ≤ (logLam n : ℝ) * Real.logb 2 (n : ℝ) :=
      mul_le_mul_of_nonneg_right ((le_max_left c 0).trans (hc.trans hv)) hlog0
    _ ≤ (logLam n : ℝ) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)

theorem exp_le_chainRequestError (n : ℕ) {a : ℝ} (ha : (logLam n : ℝ) ^ 2 ≤ a) :
    ENNReal.ofReal (Real.exp (-a)) ≤ (chainRequestError n : ℝ≥0∞) := by
  rw [chainRequestError, ENNReal.ofNNReal_toNNReal]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
  have h := mul_le_mul_of_nonneg_right hlog (sq_nonneg (logLam n : ℝ))
  nlinarith only [ha, h]

/-- At every successful setup, coupling the two sampler conventions costs the total request
budget times the per-request failure bound. -/
theorem closeTo_chainView_capped_exact
    (hSamplers : Statements.lem_samplers) (S : LevelledSetup) (hθ : 1 ≤ S.theta)
    (n L : ℕ) (b : Bool) (hTests : S.Tests n) :
    CloseTo (ProbComp.eval (DrawComp.run (S.chainView n L b))) (DrawComp.exactEval (S.chainView n L b))
      ((chainDrawBudget (S.prm n) L : ℝ≥0∞) * chainRequestError n) := by
  let t := (S.prm n).t
  have ht : 64 ≤ t := hTests.t_ge
  have hv : logLam n ≤ t := Lib.Params.logLam_le_t hθ S.alpha S.delta' n
  have hp avoid : (SamplerRequest.prime t (logLam n) avoid).sampler.exhaustion ≤
      (chainRequestError n : ℝ≥0∞) := by
    refine ((hSamplers.1 t (logLam n) ht).2.2.1 avoid).trans ?_
    rw [neg_mul]
    apply exp_le_chainRequestError n
    nlinarith only [sq_nonneg (logLam n : ℝ)]
  have hu N (hN : IsModulus t N) :
      (SamplerRequest.unit t N).sampler.exhaustion ≤ (chainRequestError n : ℝ≥0∞) := by
    refine ((hSamplers.2.1 t N ht hN).2.1).trans ?_
    rw [neg_mul]
    apply exp_le_chainRequestError n
    have h : (logLam n : ℝ) ≤ t := by exact_mod_cast hv
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (logLam n)) h 2
    nlinarith only [hs, sq_nonneg (t : ℝ)]
  have hf r (hr : r ∈ rList (S.tp n)) :
      (SamplerRequest.field t r).sampler.exhaustion ≤ (chainRequestError n : ℝ≥0∞) := by
    rw [coe_chainRequestError]
    have hr' := (mem_parameter_Rlist_iff S n r).mp hr
    have hl := Sanity.Params.Rlist_lt_two_pow_t S.alpha S.theta S.delta' n ht r hr'
    refine ((hSamplers.2.2.1 t r ht (prime_of_mem_transition_rList S n r hr) hl).2.1.le).trans ?_
    exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hv 2))
  exact (hSamplers.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _
    (drawsAtMost_chainView S n L b (by omega) hp hu hf)).2

/-- For each fixed challenge bit, the capped and exact chain views are indistinguishable. -/
theorem chain_capped_exact
    (hSamplers : Statements.lem_samplers) (hAdmissible : Statements.lem_admissible)
    (hAsymptotics : Statements.lem_param_asymptotics)
    (S : LevelledSetup) {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (b : Bool) :
    NonuniformlyIndistinguishable
      (fun n => (ProbComp.eval (DrawComp.run (S.chainView n (L n) b))).map encodeView)
      (fun n => (DrawComp.exactEval (S.chainView n (L n) b)).map encodeView) := by
  intro advice _ D _
  apply negligible_of_eventually_le
    (negligible_chainRequestError.mul_polynomiallyBounded
      (chainDrawBudget_polynomiallyBounded hAdmissible hAsymptotics S ht L hL))
  have hTests : ∀ᶠ n in atTop, S.Tests n :=
    tests_eventually hAsymptotics S ht
  filter_upwards [hTests] with n hn
  have h := (closeTo_chainView_capped_exact hSamplers S ht.one_le_theta n (L n) b hn).map encodeView
  change Game.advantage
    (((S.chainView n (L n) b).run.eval.map encodeView).bind fun x => (D ((n, advice n), x)).eval)
    (((S.chainView n (L n) b).exactEval.map encodeView).bind fun x => (D ((n, advice n), x)).eval)
    ≤ _
  apply ENNReal.coe_le_coe.mp
  simpa only [mul_comm, ENNReal.coe_mul, ENNReal.coe_natCast] using
    Game.coe_advantage_bind_le_of_closeTo h (fun x => (D ((n, advice n), x)).eval)

end LevelledHE.Lib.Security

end
