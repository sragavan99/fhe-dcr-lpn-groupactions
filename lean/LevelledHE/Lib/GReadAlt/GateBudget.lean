module

public import LevelledHE.Lib.GInfraAlt.GateExpansionMachine
import LevelledHE.Lib.GRead.SizeEstimates
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Params.Growth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open G Lib.GRead Lib.GInfraAlt Lib.GSetupAlt Cslib Turing.MultiTapeTM ComputableInPolyTime
open Filter Asymptotics
open scoped BigOperators

set_option exponentiation.threshold 12000

private theorem grid_prime_product (p : Grid) : (∏ i : Fin p.r, p.prime i) = p.Q :=
  Fin.prod_univ_getElem p.primes

theorem grid_twoPow_r_le_Q (p : Grid) : 2 ^ p.r ≤ p.Q := by
  rw [← grid_prime_product]
  calc
    2 ^ p.r = ∏ _ : Fin p.r, (2 : ℕ) := by simp
    _ ≤ _ := Finset.prod_le_prod fun i _ => (grid_prime p i).two_le

/-- Distinct primes in the upper half of the first grid charge its number of formal bits
to the logarithm of the modulus product. -/
theorem grid_upper_half_product (p : Grid) (hb : 1 ≤ p.b) :
    (p.r / 2 + 2) ^ (p.r - p.r / 2) ≤ p.Q := by
  let start : Fin p.r := ⟨p.r / 2, by have h := grid_r_pos p hb; omega⟩
  let tail := Finset.Ici start
  have hcard : tail.card = p.r - p.r / 2 := Fin.card_Ici start
  rw [← grid_prime_product]
  calc
    _ = ∏ _ ∈ tail, (p.r / 2 + 2) := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ i ∈ tail, p.prime i := by
      apply Finset.prod_le_prod
      intro i hi
      have h := (Finset.mem_Ici.mp hi : start ≤ i)
      change p.r / 2 ≤ i.val at h
      rw [prime_eq_nth]
      exact (Nat.add_le_add_right h _).trans (Nat.add_two_le_nth_prime i.val)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ tail)
      (fun i _ _ => (grid_prime p i).one_lt.le)

private theorem grid_U_le_half (p : Grid) (hb : 1 ≤ p.b) :
    p.U ≤ 2 ^ 26 * (p.r / 2 + 2) := by
  have hr := grid_r_pos p hb
  have hsize : 1 ≤ 2 ^ 24 * p.r := by omega
  have hc : 1 ≤ Nat.clog 2 (2 ^ 24 * p.r) :=
    Nat.clog_pos (by decide) (by omega)
  have hu : p.uBits ≤ Nat.clog 2 (2 ^ 24 * p.r) := by unfold Grid.uBits; omega
  calc
    p.U ≤ 2 ^ Nat.clog 2 (2 ^ 24 * p.r) := Nat.pow_le_pow_right (by decide) hu
    _ ≤ 2 * (2 ^ 24 * p.r) := Lib.Params.pow_clog_le_two_mul hsize
    _ ≤ 2 ^ 26 * (p.r / 2 + 2) := by omega

/-- The full Boolean expansion has polynomial size in the action bit length. -/
theorem grid_twoPowW_le_Q_pow (p : Grid) (hb : 1 ≤ p.b) : 2 ^ p.W ≤ p.Q ^ 11256 := by
  let u := p.r / 2 + 2
  let h := p.r - p.r / 2
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hr : p.r ≤ h * 2 := by dsimp [h]; omega
  have hprod : u ^ h ≤ p.Q := grid_upper_half_product p hb
  have hU : p.U ^ p.r ≤ p.Q ^ 28 := calc
    _ ≤ (2 ^ 26 * u) ^ p.r := Nat.pow_le_pow_left (grid_U_le_half p hb) _
    _ = (2 ^ p.r) ^ 26 * u ^ p.r := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 26]
    _ ≤ p.Q ^ 26 * (u ^ h) ^ 2 := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_left (grid_twoPow_r_le_Q p) 26)
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu hr
    _ ≤ p.Q ^ 26 * p.Q ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod 2)
    _ = _ := (pow_add p.Q 26 2).symm
  calc
    2 ^ p.W = (p.U ^ p.r) ^ 402 := by
      unfold Grid.W Grid.U Grid.c
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ (p.Q ^ 28) ^ 402 := Nat.pow_le_pow_left hU _
    _ = _ := (pow_mul p.Q 28 402).symm

theorem grid_twoPowW_polynomial : PolynomiallyBounded (fun b => 2 ^ (Grid.mk b).W) := by
  let bound (b : ℕ) := (2 ^ 14 * b * (32 * (14 + b) ^ 2)) ^ 11256
  have hBound : PolynomiallyBounded bound := by dsimp only [bound]; fun_prop
  apply hBound.mono
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb
  let p := Grid.mk b
  have hr : p.r ≤ 14 + b := (grid_r_le p).trans (Nat.add_le_add_left (grid_j_le p) 14)
  have hq : p.Q ≤ 2 ^ 14 * b * (32 * (14 + b) ^ 2) :=
    (grid_Q_lt p hb).le.trans (Nat.mul_le_mul_left _ ((grid_lastPrime_le p hb).trans (by gcongr)))
  exact (grid_twoPowW_le_Q_pow p hb).trans (Nat.pow_le_pow_left hq _)

private theorem grid_j_tendsto : Tendsto (fun b => ((Grid.mk b).j : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ ?_ Lib.Params.tendsto_logSize
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb
  exact grid_log_b_le_j ⟨b⟩ hb

private theorem grid_degree_le_twoPow_j : ∀ᶠ b in atTop, (Grid.mk b).g ≤ 2 ^ (Grid.mk b).j := by
  have hlog := Lib.Params.isLittleO_logb_pow_rpow (s := 1 / 2) (by norm_num) 1
  have hlog' : (fun t : ℝ => 120000000 * Real.logb 2 t) =o[atTop] Real.sqrt := by
    refine (hlog.const_mul_left (120000000 : ℝ)).congr (fun x => ?_) (fun x => ?_)
    · rw [pow_one]
    · exact (Real.sqrt_eq_rpow x).symm
  have hsmall := (hlog'.bound (show 0 < (1 : ℝ) by norm_num))
  filter_upwards [grid_j_tendsto.eventually hsmall, grid_j_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℕ)] with b hsmall hj hb
  let p := Grid.mk b
  have hj' : 2 ≤ p.j := by exact_mod_cast hj
  have hnonneg := logb_nat_nonneg (show 1 ≤ p.j by omega)
  have hreal : 120000000 * Real.logb 2 p.j ≤ Real.sqrt p.j := by
    change ‖120000000 * Real.logb 2 p.j‖ ≤ 1 * ‖Real.sqrt p.j‖ at hsmall
    rwa [one_mul, Real.norm_of_nonneg (mul_nonneg (by norm_num) hnonneg),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsmall
  have hG : p.g ≤ p.j * p.g := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p.g (show 1 ≤ p.j by omega)
  have hlogG : Real.logb 2 p.g ≤ Real.logb 2 (p.j * p.g : ℕ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast grid_g_pos p hb) (by exact_mod_cast hG)
  have hprod : 120000000 * Real.sqrt p.j * Real.logb 2 p.j ≤ (p.j : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hreal (Real.sqrt_nonneg (p.j : ℝ))
    rw [← pow_two, Real.sq_sqrt (by positivity : 0 ≤ (p.j : ℝ))] at h
    convert h using 1; ring
  have hout := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (show 0 < (p.g : ℝ) by exact_mod_cast grid_g_pos p hb)).mp
      (hlogG.trans ((grid_log_jg_le p hb hj').trans hprod))
  rw [Real.rpow_natCast] at hout
  exact_mod_cast hout

theorem grid_lastKappa_polynomial :
    PolynomiallyBounded (fun b => (Grid.mk b).kappa ((Grid.mk b).c * (Grid.mk b).U)) := by
  have hBound : PolynomiallyBounded (fun b : ℕ => 2 * (b + 1)) := by fun_prop
  apply hBound.mono
  filter_upwards [grid_degree_le_twoPow_j, eventually_ge_atTop (1 : ℕ)] with b hg hb
  exact (grid_kappa_le_g ⟨b⟩ hb).trans (hg.trans (Lib.Params.pow_clog_le_two_mul (Nat.succ_pos b)))

/-- The part of the gate budget beyond the dictionary length. -/
def gatePhaseBudget (b : ℕ) : ℕ := gateClock ⟨b⟩ - (Grid.mk b).J

theorem gatePhaseBudget_eq (p : Grid) :
    gatePhaseBudget p.b = 2 ^ p.W + p.b + p.lastPrime + p.U + p.kappa (p.c * p.U) := by
  have he : Grid.mk p.b = p := by cases p; rfl
  unfold gatePhaseBudget
  rw [he]
  let extra := 2 ^ p.W + p.b + p.lastPrime + p.U + p.kappa (p.c * p.U)
  have hb : gateClock p = extra + p.J := by unfold gateClock extra; ac_rfl
  rw [hb, Nat.add_sub_cancel]

theorem gatePhaseBudget_unary : ComputableInPolyTime gatePhaseBudget encUnary encUnary := by
  have hW := grid_twoPowW_polynomial
  have hk := grid_lastKappa_polynomial
  let lastBound (b : ℕ) := 32 * (14 + b) ^ 2
  have hlast : PolynomiallyBounded (fun b => (Grid.mk b).lastPrime) := by
    have h : PolynomiallyBounded lastBound := by dsimp [lastBound]; fun_prop
    apply h.mono
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb
    have hr := (grid_r_le ⟨b⟩).trans (Nat.add_le_add_left (grid_j_le ⟨b⟩) 14)
    exact (grid_lastPrime_le ⟨b⟩ hb).trans (by dsimp [lastBound]; gcongr)
  let UBound (b : ℕ) := 2 ^ 26 * (14 + b + 2)
  have hU : PolynomiallyBounded (fun b => (Grid.mk b).U) := by
    have h : PolynomiallyBounded UBound := by dsimp [UBound]; fun_prop
    apply h.mono
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb
    have hr := (grid_r_le ⟨b⟩).trans (Nat.add_le_add_left (grid_j_le ⟨b⟩) 14)
    apply (grid_U_le_half ⟨b⟩ hb).trans
    dsimp [UBound]
    gcongr
    exact (Nat.div_le_self _ _).trans hr
  have hbudget : PolynomiallyBounded gatePhaseBudget := by
    simp only [show gatePhaseBudget = fun b => 2 ^ (Grid.mk b).W + b + (Grid.mk b).lastPrime +
        (Grid.mk b).U + (Grid.mk b).kappa ((Grid.mk b).c * (Grid.mk b).U) from
      funext (fun b => gatePhaseBudget_eq ⟨b⟩)]
    fun_prop
  exact Lib.Efficiency.unary_of_polyBounded (binary_sub' polyTime_gridGateClock gridJ_binary) id'
    (PolyBounded.of_polynomiallyBounded _ hbudget)

theorem gatePhaseBudget_add_dictionary (p : Grid) :
    p.dictionaryList.length + gatePhaseBudget p.b = gateClock p := by
  rw [dictionaryList_length, gatePhaseBudget_eq]
  unfold gateClock
  ring

end LevelledHE.Lib.GReadAlt

end
