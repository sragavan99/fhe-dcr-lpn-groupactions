module

public import LevelledHE.Lib.Primes.Estimates
public import LevelledHE.Defs.Params
import LevelledHE.Sanity.Params
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The prime searches in paper-v2 app_primes.tex. Adapted from the first version's
`LevelledHE.Lib.Primes.Estimates` and `LevelledHE.Lib.Primes.Search`. -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Finset Nat Real
open LevelledHE.Lib.Primes (filter_prime_Ico_pow_eq_Ioc)
open LevelledHE.Sanity.Params (go_of_lt go_cons_of_le takeUntilProductExceeds_prefix
  y_eq Kstar_eq Plist_eq T_eq y'_eq Rlist_eq)

private theorem logb_prod_primes_Ioc_ge (hdy : Statements.lem_dyadic_primes) {n : ℕ}
    (hn : 3 ≤ n) :
    (2 * n : ℝ) / 3 - (Real.sqrt (2 * n) + 1) * logb 2 (2 * n) ≤
      logb 2 (∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)) := by
  have hnR : (0 : ℝ) < 2 * n := by
    have hn' : 0 < n := by omega
    positivity
  have hpos : 0 < (2 : ℝ) ^ ((2 * n : ℝ) / 3) / (2 * n : ℝ) ^ (Real.sqrt (2 * n) + 1) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hnR _)
  have hprod : 0 < ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos hprod).2 (hdy n hn)
  rw [Real.logb_div (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hnR _).ne',
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hnR] at h
  exact h

private theorem mul_le_two_rpow_half {t : ℕ} (ht : 64 ≤ t) :
    256 * (t : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) / 2) := by
  induction t, ht using Nat.le_induction with
  | base =>
    norm_num [show (64 : ℝ) / 2 = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  | succ t ht ih =>
    have hstep : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by norm_num)
    have htR : (64 : ℝ) ≤ t := by exact_mod_cast ht
    rw [Nat.cast_succ, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc
      256 * ((t : ℝ) + 1) ≤ (256 * t) * (4 / 3) := by linarith
      _ ≤ (2 : ℝ) ^ ((t : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) := by gcongr

private theorem sq_two_rpow_half (t : ℕ) :
    ((2 : ℝ) ^ ((t : ℝ) / 2)) ^ (2 : ℕ) = (2 : ℝ) ^ t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : ((t : ℝ) / 2) * ((2 : ℕ) : ℝ) = (t : ℝ) := by norm_num
  rw [he, Real.rpow_natCast]

/-- The same dyadic estimate gives a product above the CRT search threshold. -/
private theorem crt_primes_prod_gt_v2 (hdy : Statements.lem_dyadic_primes) {t e : ℕ} (ht : 64 ≤ t)
    (hylo : 4096 * t ^ 2 ≤ 2 ^ e) (hyhi : 2 ^ e < 8192 * t ^ 2) :
    2 ^ (32 * t ^ 2) < ∏ p ∈ (Ico (2 ^ e) (2 * 2 ^ e)).filter Nat.Prime, p := by
  let y : ℕ := 2 ^ e
  have ht₁ : 1 ≤ t := by omega
  have ht₂ : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
  have hy : 4096 ≤ y := (Nat.le_mul_of_pos_right _ (by omega)).trans hylo
  have he : 2 ≤ e := by
    by_contra! h
    have hh : y ≤ 2 ^ (1 : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [filter_prime_Ico_pow_eq_Ioc e he]
  let S := (Ioc y (2 * y)).filter Nat.Prime
  have htR : (64 : ℝ) ≤ t := by exact_mod_cast ht
  have hyloR : 4096 * (t : ℝ) ^ 2 ≤ y := by exact_mod_cast hylo
  have hyhiR : (y : ℝ) < 8192 * (t : ℝ) ^ 2 := by exact_mod_cast hyhi
  have h₂y : (0 : ℝ) < 2 * y := by
    have hy' : 0 < y := by omega
    positivity
  have hsq : Real.sqrt (2 * y) < 128 * (t : ℝ) :=
    (Real.sqrt_lt' (by linarith)).2 (by linarith)
  have hpow : 16384 * (t : ℝ) ^ 2 ≤ (2 : ℝ) ^ t := by
    have ha := mul_le_two_rpow_half ht
    rw [← sq_two_rpow_half t]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (t : ℝ) by linarith)]
  have hlog : logb 2 (2 * y) ≤ t := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) h₂y, Real.rpow_natCast]
    exact (show (2 * y : ℝ) ≤ 16384 * (t : ℝ) ^ 2 by linarith).trans hpow
  have hsmall : (Real.sqrt (2 * y) + 1) * logb 2 (2 * y) ≤ 129 * (t : ℝ) ^ 2 := by
    calc
      (Real.sqrt (2 * y) + 1) * logb 2 (2 * y) ≤ (129 * (t : ℝ)) * t :=
        mul_le_mul (by linarith) hlog (by
          apply Real.logb_nonneg (by norm_num)
          have : (4096 : ℝ) ≤ y := by exact_mod_cast hy
          linarith) (by positivity)
      _ = 129 * (t : ℝ) ^ 2 := by ring
  have hlogprod := logb_prod_primes_Ioc_ge hdy (show 3 ≤ y by omega)
  have h : (32 * t ^ 2 : ℝ) < logb 2 (∏ p ∈ S, (p : ℝ)) := by
    change (2 * y : ℝ) / 3 - (Real.sqrt (2 * y) + 1) * logb 2 (2 * y) ≤
      logb 2 (∏ p ∈ S, (p : ℝ)) at hlogprod
    nlinarith [sq_nonneg (t : ℝ)]
  have hprod : 0 < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  have hp := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hprod).1 h
  rw [← Nat.cast_prod] at hp
  have hp' : (2 : ℝ) ^ (32 * t ^ 2 : ℕ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    simpa only [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hp
  exact_mod_cast hp'

private theorem sqrt_mul_logb_lt {z : ℝ} (hz : 2048 ≤ z) :
    (Real.sqrt z + 1) * logb 2 z < 1 / 4 * z := by
  have hs : (45 : ℝ) ≤ Real.sqrt z :=
    (Real.le_sqrt' (by norm_num)).2 (by linarith)
  have hs₀ : (45 : ℝ) ≤ Real.sqrt 2048 :=
    (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have hlog₀ : logb 2 2048 ≤ 11 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num),
      show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hexp : Real.exp 2 ≤ 2048 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr Real.exp_one_lt_three.le)]
  have hratio := Real.log_div_sqrt_antitoneOn
    (show (2048 : ℝ) ∈ Set.Ici (Real.exp 2) from hexp)
    (show z ∈ Set.Ici (Real.exp 2) from hexp.trans hz) hz
  have hratio' : logb 2 z / Real.sqrt z ≤ logb 2 2048 / Real.sqrt 2048 := by
    simpa only [Real.logb, div_right_comm _ (Real.log 2) (_ : ℝ)] using
      div_le_div_of_nonneg_right hratio (Real.log_pos (by norm_num)).le
  have hratio'' : logb 2 z ≤ (11 / 45 : ℝ) * Real.sqrt z := by
    apply (div_le_iff₀ (show 0 < Real.sqrt z by linarith)).1
    refine hratio'.trans (div_le_div_of_nonneg_right hlog₀ (by positivity) |>.trans ?_)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs₀
  have hsSq : Real.sqrt z ^ 2 = z := Real.sq_sqrt (by linarith)
  calc
    (Real.sqrt z + 1) * logb 2 z ≤ (46 / 45 * Real.sqrt z) * (11 / 45 * Real.sqrt z) :=
      mul_le_mul (by linarith) hratio'' (Real.logb_nonneg (by norm_num) (by linarith))
        (by positivity)
    _ = (46 * 11 / 45 ^ 2) * Real.sqrt z ^ 2 := by ring
    _ = (46 * 11 / 45 ^ 2) * z := by rw [hsSq]
    _ < 1 / 4 * z := by nlinarith

/-- The interval for the small-prime search has product above the threshold and an upper
endpoint below sixty-five times the binary logarithm of the threshold. -/
private theorem small_primes_prod_gt_v2 (hdy : Statements.lem_dyadic_primes) {T : ℕ}
    (hT : 32 < logb 2 T) :
    let n := ⌈32 * logb 2 T⌉₊
    3 ≤ n ∧ (2 * n : ℝ) < 65 * logb 2 T ∧
      T < ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p := by
  let L := logb 2 (T : ℝ)
  let n := ⌈32 * L⌉₊
  have hceil : 32 * L ≤ (n : ℝ) := Nat.le_ceil _
  have hceil' : (n : ℝ) < 32 * L + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 32 * L)
  have hn : 3 ≤ n := by
    have h : (3 : ℝ) ≤ n := by linarith
    exact_mod_cast h
  have hz : (2048 : ℝ) ≤ 2 * n := by linarith
  refine ⟨hn, by linarith, ?_⟩
  let S := (Ioc n (2 * n)).filter Nat.Prime
  have hlogprod := logb_prod_primes_Ioc_ge hdy hn
  have hsmall := sqrt_mul_logb_lt hz
  have hlog : L < logb 2 (∏ p ∈ S, (p : ℝ)) := by linarith
  have hTpos : (0 : ℝ) < T := by
    by_contra! h
    have hzero : (T : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hzero, Real.logb_zero] at hT
    norm_num at hT
  have hProdPos : 0 < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  have hp := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hTpos hProdPos).1 hlog
  rw [← Nat.cast_prod] at hp
  exact_mod_cast hp

private theorem go_product_cutoff {B k : ℕ} (l : List ℕ) (acc : ℕ)
    (hs : l.Pairwise (· < ·)) (h : B < acc * (l.filter (· ≤ k)).prod) :
    B < acc * (takeUntilProductExceeds.go B acc l).prod ∧
      ∀ p ∈ takeUntilProductExceeds.go B acc l, p ≤ k := by
  induction l generalizing acc with
  | nil => simpa [takeUntilProductExceeds.go] using h
  | cons a l ih =>
    by_cases hacc : B < acc
    · simp [go_of_lt hacc, hacc]
    · obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hs
      have ha : a ≤ k := by
        by_contra! hka
        have hf : l.filter (· ≤ k) = [] := List.filter_eq_nil_iff.mpr fun p hp => by
          have hp' := hlt p hp
          simp only [decide_eq_true_eq]
          omega
        have : ¬a ≤ k := by omega
        simp [this, hf] at h
        exact hacc h
      have htail : B < (acc * a) * (l.filter (· ≤ k)).prod := by
        simpa [ha, mul_assoc] using h
      obtain ⟨hu, hv⟩ := ih (acc * a) hs htail
      rw [go_cons_of_le (Nat.le_of_not_gt hacc)]
      refine ⟨by simpa [mul_assoc] using hu, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ha
      · exact hv p hp

/-- A sorted prime search crosses the threshold using only entries up to the cutoff whenever
the product of those entries exceeds the threshold. -/
theorem takeUntilProductExceeds_spec {B k : ℕ} {l : List ℕ} (hs : l.Pairwise (· < ·))
    (h : B < (l.filter (· ≤ k)).prod) :
    B < (takeUntilProductExceeds B l).prod ∧
      ∀ p ∈ takeUntilProductExceeds B l, p ≤ k := by
  simpa only [takeUntilProductExceeds, one_mul] using
    go_product_cutoff l 1 hs (by simpa only [one_mul] using h)

private theorem pow_clog_two_lt_double {m : ℕ} (hm : 1 < m) :
    2 ^ Nat.clog 2 m < 2 * m := by
  have hc : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm
  have h := Nat.pow_pred_clog_lt_self 2 hm
  rw [Nat.pred_eq_sub_one] at h
  rw [← show Nat.clog 2 m - 1 + 1 = Nat.clog 2 m by omega, pow_succ']
  omega

/-- The CRT prime search crosses its threshold while respecting its size and prime bounds. -/
theorem crt_search_spec (hdy : Statements.lem_dyadic_primes)
    (α θ δ' : ℚ) (lam : ℕ) (ht : 64 ≤ (params α θ δ' lam).t) :
    let p := params α θ δ' lam
    TransitionParams.crtProductBound p.t p.Kstar < p.Plist.prod ∧
      p.Plist.length < p.Kstar ∧ ∀ q ∈ p.Plist, q < p.Kstar := by
  let p := params α θ δ' lam
  let t := p.t
  change 64 ≤ t at ht
  let y := p.y
  let l := (List.range' y y).filter Nat.Prime
  let B : ℕ := TransitionParams.crtProductBound t p.Kstar
  have hPlist : p.Plist = takeUntilProductExceeds B l := Plist_eq α θ δ' lam
  have hsorted : l.Pairwise (· < ·) :=
    (List.pairwise_lt_range' (s := y) (n := y)).filter _
  have hnodup : l.Nodup := hsorted.imp (ne_of_lt)
  have hlo : 4096 * t ^ 2 ≤ y := by
    change _ ≤ p.y
    rw [y_eq]
    exact Nat.le_pow_clog (by decide) _
  have hhi : y < 8192 * t ^ 2 := by
    change p.y < _
    rw [y_eq]
    have ht₂ : 0 < t ^ 2 := Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < 64) ht)
    change 2 ^ Nat.clog 2 (4096 * t ^ 2) < 8192 * t ^ 2
    have h := pow_clog_two_lt_double (by omega : 1 < 4096 * t ^ 2)
    omega
  have hl : l.toFinset = (Ico y (2 * y)).filter Nat.Prime := by
    ext q
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_range'_1,
      mem_filter, mem_Ico, two_mul]
  have hprod : B < l.prod := by
    have hy : y = 2 ^ Nat.clog 2 (4096 * t ^ 2) := y_eq α θ δ' lam
    have h := crt_primes_prod_gt_v2 hdy ht (by rwa [← hy]) (by rwa [← hy])
    rw [← hy, ← hl, List.prod_toFinset _ hnodup, List.map_id'] at h
    have hsize : 2 ^ 14 * t ^ 2 ≤ 2 ^ t := by
      have ha := mul_le_two_rpow_half ht
      have hR : (2 : ℝ) ^ 14 * (t : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((t : ℝ) / 2)) ^ 2 :=
        calc
          _ ≤ (256 * (t : ℝ)) ^ 2 := by nlinarith
          _ ≤ _ := pow_le_pow_left₀ (by positivity) ha 2
      rw [sq_two_rpow_half t] at hR
      exact_mod_cast hR
    have hclog : Nat.clog 2 (2 ^ 14 * t ^ 2 + 1) ≤ t + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have hpos : 0 < 2 ^ t := Nat.pow_pos (by decide)
      omega
    have hexp : 4 * t * (4 * t + Nat.clog 2 (p.Kstar + 1)) ≤ 32 * t ^ 2 := by
      rw [show p.Kstar = 2 ^ 14 * t ^ 2 from Kstar_eq α θ δ' lam]
      calc
        _ ≤ 4 * t * (4 * t + 4 * t) := by
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (hclog.trans (by omega)) _)
        _ = _ := by ring
    exact (Nat.pow_le_pow_right (by decide) hexp).trans_lt h
  have hmem (q : ℕ) (hq : q ∈ l) : q < 2 * y := by
    have hlq : q ∈ l.toFinset := List.mem_toFinset.mpr hq
    rw [hl] at hlq
    exact (mem_Ico.mp (mem_filter.mp hlq).1).2
  have hfilter : l.filter (· ≤ 2 * y) = l := List.filter_eq_self.mpr fun q hq =>
    decide_eq_true_eq.mpr (hmem q hq).le
  have hcross := takeUntilProductExceeds_spec hsorted (k := 2 * y) (by rwa [hfilter])
  have hcap : 2 * y < p.Kstar := by
    rw [Kstar_eq]
    change 2 * y < 2 ^ 14 * t ^ 2
    omega
  have hprefix : p.Plist <+: l := by
    rw [hPlist]
    exact takeUntilProductExceeds_prefix _ _
  have hlength : l.length ≤ y :=
    (List.length_filter_le _ _).trans (by simp)
  refine ⟨hPlist ▸ hcross.1, ?_, fun q hq => (hmem q (hprefix.subset hq)).trans hcap⟩
  have hpLen := hprefix.sublist.length_le.trans hlength
  change p.Plist.length < p.Kstar
  omega

/-- The increasing small-prime search reaches its product threshold below the stated bound. -/
theorem small_prime_search_spec (hdy : Statements.lem_dyadic_primes)
    (α θ δ' : ℚ) (lam : ℕ) (ht : 64 ≤ (params α θ δ' lam).t) :
    let p := params α θ δ' lam
    p.T < p.Rlist.prod ∧ ∀ r ∈ p.Rlist, (r : ℝ) < 65 * Real.logb 2 p.T := by
  let p := params α θ δ' lam
  let y := p.y'
  let T := p.T
  let l := (List.range' 3 (2 * y - 3)).filter fun r => r.Prime ∧ r ≠ 2
  let n := ⌈32 * Real.logb 2 T⌉₊
  let S := (Ioc n (2 * n)).filter Nat.Prime
  let c := Nat.clog 2 (T + 2)
  have hRlist : p.Rlist = takeUntilProductExceeds T l := Rlist_eq α θ δ' lam
  have hsorted : l.Pairwise (· < ·) :=
    (List.pairwise_lt_range' (s := 3) (n := 2 * y - 3)).filter _
  have hbigT : 2 ^ 32 < T := by
    have ht' : (64 : ℕ) ≤ p.t := ht
    have hylo : 2 ^ 24 ≤ p.y := by
      rw [show p.y = 2 ^ Nat.clog 2 (4096 * p.t ^ 2) from y_eq α θ δ' lam]
      calc
        _ = 4096 * (64 : ℕ) ^ 2 := by norm_num
        _ ≤ 4096 * p.t ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht' _)
        _ ≤ _ := Nat.le_pow_clog (by decide) _
    change 2 ^ 32 < p.T
    rw [show p.T = 4 * p.t * (2 * p.y - 2) from T_eq α θ δ' lam]
    exact (by decide : 2 ^ 32 < (4 * 64) * (2 * 2 ^ 24 - 2)).trans_le
      (Nat.mul_le_mul (by omega) (by omega))
  have hTpos : (0 : ℝ) < T := by
    have : 0 < T := by omega
    positivity
  have hlogT : 32 < Real.logb 2 T := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hTpos,
      show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hbigT
  obtain ⟨hn, hcap, hprod⟩ := small_primes_prod_gt_v2 hdy hlogT
  have hn' : 3 ≤ n := hn
  have hprod' : T < ∏ r ∈ S, r := hprod
  have hlogUpper : Real.logb 2 T ≤ c := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hTpos, Real.rpow_natCast]
    have h : T ≤ 2 ^ c := (Nat.le_add_right T 2).trans (Nat.le_pow_clog (by decide) _)
    exact_mod_cast h
  have hylo : 128 * (64 + c) ^ 2 ≤ y := by
    change _ ≤ p.y'
    rw [y'_eq]
    exact Nat.le_pow_clog (by decide) _
  have hnyR : (2 * n : ℝ) < y := by
    calc
      (2 * n : ℝ) < 65 * Real.logb 2 T := hcap
      _ ≤ 65 * (c : ℝ) := by gcongr
      _ ≤ y := by
        have hsquare : 64 + c ≤ (64 + c) ^ 2 := by
          rw [pow_two]
          exact Nat.le_mul_of_pos_left _ (by omega)
        have hc : 65 * c ≤ 128 * (64 + c) ^ 2 :=
          (show 65 * c ≤ 128 * (64 + c) by omega).trans (Nat.mul_le_mul_left _ hsquare)
        exact_mod_cast hc.trans hylo
  have hny : 2 * n < y := by exact_mod_cast hnyR
  let L := l.filter (· ≤ 2 * n)
  have hincl : S ⊆ L.toFinset := by
    intro r hr
    obtain ⟨hr, hprime⟩ := mem_filter.mp hr
    obtain ⟨hrlo, hrhi⟩ := mem_Ioc.mp hr
    simp only [L, l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_range'_1]
    exact ⟨⟨⟨by omega, by omega⟩, hprime, by omega⟩, hrhi⟩
  have hnodup : L.Nodup := (hsorted.filter _).imp (ne_of_lt)
  have hLprod : T < L.prod := by
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := fun r : ℕ => r) hincl (fun r hr _ => by
      have hr' := List.mem_toFinset.mp hr
      simp only [L, l, List.mem_filter, decide_eq_true_eq, List.mem_range'_1] at hr'
      omega)
    rw [List.prod_toFinset _ hnodup, List.map_id'] at hle
    exact hprod'.trans_le hle
  obtain ⟨hcross, hrange⟩ := takeUntilProductExceeds_spec hsorted hLprod
  change T < p.Rlist.prod ∧ ∀ r ∈ p.Rlist, (r : ℝ) < 65 * Real.logb 2 T
  rw [hRlist]
  refine ⟨hcross, fun r hr => ?_⟩
  exact (show (r : ℝ) ≤ 2 * n by exact_mod_cast hrange r hr).trans_lt hcap

end LevelledHE.Lib.Params

end
