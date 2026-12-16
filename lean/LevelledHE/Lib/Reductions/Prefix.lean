module

public import LevelledHE.Statements.lem_amplification
public import LevelledHE.Statements.lem_param_asymptotics
public import LevelledHE.Statements.lem_prefix
public import LevelledHE.Sanity.Assumptions
public import LevelledHE.Sanity.Amplifier
public import LevelledHE.Sanity.Params
public import LevelledHE.Lib.Reductions.Decay
import LevelledHE.Lib.Params.Growth
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! The quantitative estimates and machine bounds for the prefix reduction. -/

@[expose] public section

namespace LevelledHE.Lib.Reductions

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal

theorem prime_and_ne_two_of_mem_Rlist {α θ δ' : ℚ} {lam r : ℕ}
    (hr : r ∈ (params α θ δ' lam).Rlist) : r.Prime ∧ r ≠ 2 := by
  rw [Sanity.Params.Rlist_eq] at hr
  have hm := (Sanity.Params.takeUntilProductExceeds_prefix _ _).subset hr
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem params_tau_pos (α θ δ' : ℚ) (lam r : ℕ) :
    0 < (params α θ δ' lam).tau r := by
  rw [Sanity.Params.tau_eq]
  positivity

theorem params_replacement_rate {εD δ εL : ℝ} {α θ δ' : ℚ}
    (hT : IsTemplate εD δ εL α θ δ') {lam r : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ (params α θ δ' lam).n r)
    (hτ : (params α θ δ' lam).tau r ≤ 1 / 8) :
    let n := (params α θ δ' lam).n r
    let τ := (params α θ δ' lam).tau r
    let η := (n : ℝ) ^ (-δ)
    let τη := (r : ℝ) * η / ((r : ℝ) - 1)
    0 ≤ η ∧ η ≤ 1 - 1 / (r : ℝ) ∧ 0 ≤ τη ∧ τη ≤ τ ∧ 1 / (n : ℝ) ≤ tauBar r τ := by
  dsimp only
  set n := (params α θ δ' lam).n r
  set τ := (params α θ δ' lam).tau r
  set η := (n : ℝ) ^ (-δ)
  set τη := (r : ℝ) * η / ((r : ℝ) - 1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hη : 0 ≤ η := by positivity
  have hτη : 0 ≤ τη := by positivity
  have hα : (0 : ℝ) < α := by
    have h := le_trans hT.one_le_theta hT.theta_le_alpha
    exact_mod_cast (show 0 < α by linarith)
  have hδ : δ < 1 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hα.le (show 1 - δ ≤ 0 by linarith)
    linarith [hT.one_lt_alpha_mul]
  set ζ := (n : ℝ) ^ (-(δ' : ℝ))
  have hζ : 0 < ζ := by positivity
  have hηζ : η ≤ ζ := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hT.delta'_le_delta)
  have hlow : (r : ℝ) / ((r : ℝ) - 1) * ζ ≤ τ := by
    let x := (r : ℝ) / ((r : ℝ) - 1) * ζ
    have hx : 0 < x := by dsimp [x]; positivity
    have h : x ≤ (2 : ℝ) ^ ⌈Real.logb 2 x⌉ := by
      rw [← Real.rpow_intCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) hx).mp (Int.le_ceil _)
    simpa only [x, ζ, n, τ, Sanity.Params.tau_eq] using h
  have hτητ : τη ≤ τ := by
    calc
      τη = (r : ℝ) / ((r : ℝ) - 1) * η := by dsimp only [τη]; ring
      _ ≤ (r : ℝ) / ((r : ℝ) - 1) * ζ := by gcongr
      _ ≤ τ := hlow
  have hcoef : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 := (div_le_iff₀ hr0).mpr (by linarith)
    linarith
  have heq : (1 - 1 / (r : ℝ)) * τη = η := by
    dsimp only [τη]
    field_simp
  have hη1 : η ≤ 1 - 1 / (r : ℝ) := by
    rw [← heq]
    exact mul_le_of_le_one_right hcoef (hτητ.trans (hτ.trans (by norm_num)))
  have hnη : 1 / (n : ℝ) ≤ η := by
    rw [show 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) by
      rw [Real.rpow_neg hn0.le, Real.rpow_one, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact ⟨hη, hη1, hτη, hτητ, hnη.trans (heq ▸ mul_le_mul_of_nonneg_left hτητ hcoef)⟩

private theorem logb_le_natCast {m : ℕ} (hm : 0 < m) : Real.logb 2 (m : ℝ) ≤ m := by
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hm)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self : m ≤ 2 ^ m)

theorem prefix_parameter_growth (hParams : Statements.lem_param_asymptotics)
    {εD δ εL : ℝ} {α θ δ' : ℚ} (hT : IsTemplate εD δ εL α θ δ')
    (r : ℕ → ℕ) (hr : ∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) :
    let n := fun lam => (params α θ δ' lam).n (r lam)
    PolynomiallyBounded n ∧ PolynomiallyBounded r ∧ Tendsto n atTop atTop ∧
      (∀ M : ℝ, ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ (n lam : ℝ)) ∧
      (∀ M : ℝ, ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ (n lam : ℝ) ^ εL) ∧
      (∀ᶠ lam in atTop, (r lam : ℝ) ≤ Real.logb 2 (n lam : ℝ) ^ 2) ∧
      (∀ᶠ lam in atTop, SetupTests α θ δ' lam) := by
  obtain ⟨-, -, -, ⟨c, C, hc, hn⟩, -, -, -, -, -, -, -, -, hsetup,
    -, hsecond, hfirst, -, hrn⟩ := hParams εD δ εL α θ δ' hT
  dsimp only
  let n := fun lam => (params α θ δ' lam).n (r lam)
  have hrmem : ∀ᶠ lam in atTop, r lam ∈ (params α θ δ' lam).Rlist := hsetup.mono (fun lam h => hr lam h)
  have hfirst' (M : ℝ) :
      ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ (n lam : ℝ) := by
    apply eventually_mul_logb_le_of_le_div
    filter_upwards [hfirst M, hrmem, eventually_gt_atTop 0,
      tendsto_logb_two_nat.eventually_gt_atTop 0] with lam hlam hmem hl hlog
    exact (hlam _ hmem).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlog
      (Lib.Params.logSize_le_logLam lam hl))
  have hsecond' (M : ℝ) :
      ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ (n lam : ℝ) ^ εL := by
    apply eventually_mul_logb_le_of_le_div
    filter_upwards [hsecond M, hrmem, eventually_gt_atTop 0,
      tendsto_logb_two_nat.eventually_gt_atTop 0] with lam hlam hmem hl hlog
    exact (hlam _ hmem).trans (div_le_div_of_nonneg_left (by positivity) hlog
      (Lib.Params.logSize_le_logLam lam hl))
  have hnt : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [hfirst' 1, tendsto_logb_two_nat.eventually_ge_atTop (N : ℝ)] with lam hn hN
    have hn' : Real.logb 2 (lam : ℝ) ≤ (n lam : ℝ) := by simpa only [one_mul] using hn
    exact_mod_cast hN.trans hn'
  have hrn' : ∀ᶠ lam in atTop, (r lam : ℝ) ≤ Real.logb 2 (n lam : ℝ) ^ 2 := by
    filter_upwards [hrn, hrmem] with lam hlam hmem
    exact hlam _ hmem
  have hp : PolynomiallyBounded n := by
    have hα : (0 : ℝ) ≤ α := by
      have := hT.one_le_theta.trans hT.theta_le_alpha
      exact_mod_cast (show 0 ≤ α by linarith)
    obtain ⟨j, hj⟩ := exists_nat_ge (α : ℝ)
    have hbound : PolynomiallyBounded (fun lam : ℕ => ⌈C⌉₊ * (2 * lam) ^ j) := by fun_prop
    apply hbound.mono
    filter_upwards [hn, hrmem, eventually_gt_atTop 0, Lib.Params.logLam_bounds]
      with lam hn hmem hpos hv
    have h1 : (1 : ℝ) ≤ 2 * (lam : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * lam by omega)
    have hlog : (logLam lam : ℝ) ≤ 2 * (lam : ℝ) :=
      hv.2.trans (mul_le_mul_of_nonneg_left (logb_le_natCast hpos) (by norm_num))
    have hmono1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hlog hα
    have hmono2 := Real.rpow_le_rpow_of_exponent_le h1 hj
    have hmul :=
      mul_le_mul (Nat.le_ceil C) (hmono1.trans hmono2) (by positivity) (by positivity)
    have := (hn _ hmem).2.trans hmul
    rw [Real.rpow_natCast] at this
    exact_mod_cast this
  have hpr : PolynomiallyBounded r := by
    have hp2 : PolynomiallyBounded (fun lam => n lam ^ 2) := hp.pow 2
    apply hp2.mono
    filter_upwards [hrn', hnt.eventually_gt_atTop 0,
      tendsto_logb_two_nat.comp hnt |>.eventually_ge_atTop 0] with lam hrn hn hlog
    have hpow := pow_le_pow_left₀ hlog (logb_le_natCast hn) 2
    exact_mod_cast hrn.trans hpow
  exact ⟨hp, hpr, hnt, hfirst', hsecond', hrn', hsetup⟩

private theorem length_encLPNInput_le (r k d : ℕ) [NeZero r]
    (p : Matrix (Fin k) (Fin d) (ZMod r) × (Fin k → ZMod r)) :
    (encLPNInput r k d p).length ≤
      2 * (k * (2 * (d * (2 * (r + 1) + 1)) + 1)) + 1 + k * (2 * (r + 1) + 1) := by
  have hentry (x : ZMod r) : (encIntBin (ZMod.cast x)).length ≤ r + 1 := by
    simp only [length_encIntBin, ZMod.cast_eq_val, Int.natAbs_natCast]
    have h := Nat.size_le.mpr (x.val_lt.trans Nat.lt_two_pow_self)
    omega
  have hrow {m : ℕ} (v : Fin m → ZMod r) :
      (encList encIntBin (List.ofFn fun i => ZMod.cast (v i))).length ≤ m * (2 * (r + 1) + 1) := by
    simpa using length_encList_le encIntBin (List.ofFn fun i => ZMod.cast (v i))
      (b := r + 1) (by
        intro y hy
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
        exact hentry _)
  rw [length_encProd]
  change 2 * (encList (encList encIntBin)
      (List.ofFn fun i : Fin k => List.ofFn fun j : Fin d => ZMod.cast (p.1 i j))).length + 1 +
      (encList encIntBin (List.ofFn fun i : Fin k => ZMod.cast (p.2 i))).length ≤ _
  have hm := length_encList_le (encList encIntBin)
    (List.ofFn fun i : Fin k => List.ofFn fun j : Fin d => ZMod.cast (p.1 i j))
    (b := d * (2 * (r + 1) + 1)) (by
      intro y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact hrow (fun j => p.1 i j))
  simp only [List.length_ofFn] at hm
  have hv := hrow p.2
  omega

theorem prefix_sizeAtMostOn (A : AdvisedTest)
    (hA : PolyBounded (fun p => (encAdvisedInput p).length) A.time)
    (r n : ℕ → ℕ) [∀ lam, NeZero (r lam)] (hr : PolynomiallyBounded r) (hn : PolynomiallyBounded n)
    (advice : ℕ → List Bool) (ha : PolynomiallyBounded (fun lam => (advice lam).length)) :
    ∃ S : ℕ → ℕ, PolynomiallyBounded S ∧
      ∀ lam, lam ≤ S lam ∧ A.SizeAtMostOn lam (advice lam)
        (Set.range (encPrefixInput (r lam) (2 * n lam + 1) (4 * n lam + 1))) (S lam : ℝ) := by
  obtain ⟨c, e, htime⟩ := hA.exists_le
  let B := fun lam =>
    2 * ((2 * n lam + 1) * (2 * ((4 * n lam + 1) * (2 * (r lam + 1) + 1)) + 1)) +
      1 + (2 * n lam + 1) * (2 * (r lam + 1) + 1)
  let L := fun lam => 4 * lam + 2 * (advice lam).length + 3 + B lam
  have hB : PolynomiallyBounded B := by
    dsimp only [B]
    fun_prop
  have hL : PolynomiallyBounded L := by
    dsimp only [L]
    fun_prop
  refine ⟨fun lam => lam + (advice lam).length + c * (L lam + 1) ^ e, by fun_prop, fun lam => ?_⟩
  refine ⟨by dsimp only; omega, ?_, ?_⟩
  · exact_mod_cast (show (advice lam).length ≤ lam + (advice lam).length + c * (L lam + 1) ^ e by omega)
  · rintro _ ⟨p, rfl⟩
    have hword : (encPrefixInput (r lam) (2 * n lam + 1) (4 * n lam + 1) p).length ≤ B lam :=
      length_encLPNInput_le _ _ _ p
    have hlen : (encAdvisedInput
        ((lam, advice lam), encPrefixInput (r lam) (2 * n lam + 1) (4 * n lam + 1) p)).length ≤ L lam := by
      simp only [encAdvisedInput, encAdvisedInputWith, length_encProd, encUnary_apply,
        List.length_replicate, encBits_apply, L]
      rw [length_encProd] at hword
      omega
    have ht := (htime _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) e))
    exact_mod_cast (ht.trans (Nat.le_add_left _ _))

private theorem eventually_pow_mul_neg_rpow_lt {b : ℝ} (hb : 1 < b) {f : ℕ → ℝ}
    (hdom : ∀ M : ℝ, ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ f lam)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam : ℕ in atTop, (lam : ℝ) ^ k * b ^ (-(f lam)) < ε := by
  have hn := negligible_rpow_neg_of_eventually_mul_logb_le hb hdom
  let ε' : ℝ≥0 := ⟨ε, hε.le⟩
  obtain ⟨m, hm⟩ := (negligible_iff _).mp hn k ε' hε
  filter_upwards [eventually_ge_atTop m] with lam hlam
  have h : ((lam : ℝ≥0) ^ k * Real.toNNReal (b ^ (-(f lam))) : ℝ) < (ε' : ℝ) :=
    NNReal.coe_lt_coe.mpr (hm lam hlam)
  have hcast : (ε' : ℝ) = ε := rfl
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, hcast,
    Real.coe_toNNReal _ (Real.rpow_nonneg (zero_le_one.trans hb.le) _)] using h

theorem eventually_exp_prefix_le {n : ℕ → ℕ}
    (hdom : ∀ M : ℝ, ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ (n lam : ℝ))
    (k : ℕ) :
    ∀ᶠ lam : ℕ in atTop, Real.exp (-((4 * n lam + 1 : ℕ) : ℝ) / 32) ≤
      ((lam : ℝ) ^ k)⁻¹ / 8 := by
  have hdom' (M : ℝ) :
      ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ (n lam : ℝ) / 8 := by
    filter_upwards [hdom (8 * M)] with lam h
    linarith only [h]
  have hsmall := eventually_pow_mul_neg_rpow_lt
    (b := Real.exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one) hdom' k
    (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [hsmall, eventually_gt_atTop 0] with lam hs hlam
  have hl : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hp := pow_pos hl k
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_mul] at hs
  calc
    Real.exp (-((4 * n lam + 1 : ℕ) : ℝ) / 32) ≤ Real.exp (-((n lam : ℝ) / 8)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only
    _ ≤ ((lam : ℝ) ^ k)⁻¹ / 8 := by
      rw [show ((lam : ℝ) ^ k)⁻¹ / 8 = (1 / 8) / (lam : ℝ) ^ k by ring,
        le_div_iff₀ hp]
      rw [mul_comm]
      exact hs.le

private theorem exp_neg_le_two_rpow_neg {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-y) := by
  have hlog : Real.log 2 ≤ 1 := by
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hlog hy, hxy]

theorem eventually_ampDelta_lt {n : ℕ → ℕ} (hpoly : PolynomiallyBounded n)
    (hnt : Tendsto n atTop atTop)
    (hdom : ∀ M : ℝ, ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ (n lam : ℝ))
    (k q : ℕ) :
    ∀ᶠ lam : ℕ in atTop, ∀ r : ℕ, 2 ≤ r → ∀ S : ℝ, S ≤ (lam : ℝ) ^ q →
      ampDelta r (n lam) ((lam : ℝ) ^ k)⁻¹ S < 45 / 100 := by
  have hD : PolynomiallyBounded (fun lam => 4 * n lam + 1) := by fun_prop
  obtain ⟨j, hD⟩ := hD
  let dec := fun lam => (2 : ℝ) ^ (-(n lam : ℝ))
  have hs (a : ℕ) : ∀ᶠ lam : ℕ in atTop, (lam : ℝ) ^ a * dec lam < 1 / 10000 :=
    eventually_pow_mul_neg_rpow_lt (by norm_num) hdom a (by norm_num)
  filter_upwards [hD, hs 0, hs (j + k * 3), hs q, hnt.eventually_ge_atTop 16]
    with lam hD h₀ h₁ h₂ hN r hr S hS
  have hdec : 0 ≤ dec lam := Real.rpow_nonneg (by norm_num) _
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (16 : ℝ) ≤ n lam := by exact_mod_cast hN
  have hd' : ((4 * n lam + 1 : ℕ) : ℝ) ≤ (lam : ℝ) ^ j := by
    exact_mod_cast hD
  have hpow : (r : ℝ) ^ (-(n lam : ℤ)) ≤ dec lam := by
    dsimp only [dec]
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hr' _)
  have hn5 : (n lam : ℝ) ≤ (n lam : ℝ) ^ 5 / 75 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 75)).mpr
    calc
      (n lam : ℝ) * 75 ≤ (n lam : ℝ) * (n lam : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left
          ((by norm_num : (75 : ℝ) ≤ 16 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hn' 4)) (by positivity)
      _ = (n lam : ℝ) ^ 5 := by ring
  have hn8 : (n lam : ℝ) ≤ (n lam : ℝ) ^ 8 := le_self_pow₀ (by linarith) (by decide)
  have he₀ := exp_neg_le_two_rpow_neg (by positivity) hn5
  have he₁ := exp_neg_le_two_rpow_neg (by positivity) hn8
  have hterm : ((4 * n lam + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n lam : ℤ)) *
      ((lam : ℝ) ^ k) ^ 3 ≤ (lam : ℝ) ^ (j + k * 3) * dec lam := by
    rw [pow_add, pow_mul]
    calc
      _ ≤ (lam : ℝ) ^ j * dec lam * ((lam : ℝ) ^ k) ^ 3 := by
        gcongr
      _ = _ := by ring
  have hlast : S * (2 : ℝ) ^ (-(n lam : ℤ)) ≤ (lam : ℝ) ^ q * dec lam := by
    have hz : (2 : ℝ) ^ (-(n lam : ℤ)) = dec lam := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    rw [hz]
    exact mul_le_mul_of_nonneg_right hS hdec
  simp only [pow_zero, one_mul] at h₀
  unfold ampDelta
  rw [inv_inv]
  linarith only [he₀, he₁, hterm, hlast, h₀, h₁, h₂]

/-- Eventual bounds by every inverse natural power imply negligible advantage. -/
theorem negligible_of_eventually_le_inv_pow {f : ℕ → ℝ≥0}
    (h : ∀ k : ℕ, ∀ᶠ lam : ℕ in atTop, (f lam : ℝ) ≤ ((lam : ℝ) ^ k)⁻¹) :
    Negligible f := by
  rw [negligible_iff]
  intro k δ hδ
  have hlarge : ∀ᶠ lam : ℕ in atTop, (δ : ℝ)⁻¹ < (lam : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  refine eventually_atTop.mp ?_
  filter_upwards [h (k + 1), hlarge, eventually_gt_atTop 0] with lam hn hl hpos
  have hlpos : (0 : ℝ) < lam := by exact_mod_cast hpos
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  apply NNReal.coe_lt_coe.mp
  push_cast
  calc
    (lam : ℝ) ^ k * (f lam : ℝ) ≤ (lam : ℝ) ^ k * (((lam : ℝ) ^ (k + 1))⁻¹) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = (lam : ℝ)⁻¹ := by
      rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_comm ((lam : ℝ) ^ k), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hlpos.ne'), mul_one]
    _ < (δ : ℝ) := (inv_lt_comm₀ hlpos hδpos).mpr hl

end LevelledHE.Lib.Reductions

end
