module

public import LevelledHE.Statements.lem_se_admissible
public import LevelledHE.Lib.SEParams.Canonical
public import LevelledHE.Lib.GRead.Dictionary
public import LevelledHE.Lib.Paillier.Algebra
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open SE Lib.SEParams Finset

set_option maxHeartbeats 250000 in
private theorem se_precision_of_tests (v : ℕ) (hs : SetupTestsOn (paramsAtV v)) :
    SE.errorBound (paramsAtV v).toTransitionParams (paramsAtV v).Gamma ≤ 1 / 64 := by
  let p := paramsAtV v
  let a := p.B0 + 1
  let b := p.J + p.Kstar ^ 2 + 2
  let A := (p.Gamma + 1) * Nat.clog 2 a + Nat.clog 2 b
  have ha := Nat.le_pow_clog (by decide : 1 < 2) a
  have hb := Nat.le_pow_clog (by decide : 1 < 2) b
  have hab : a ^ (p.Gamma + 1) * b ≤ 2 ^ A := by
    unfold A
    conv_rhs => rw [pow_add, mul_comm (p.Gamma + 1), pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha _) hb
  have hexp : 64 * 2 ^ A ≤ p.Nstar := by
    change 64 * 2 ^ A ≤ 2 ^ (2 * p.t - 2)
    rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add, add_comm]
    exact Nat.pow_le_pow_right (by decide) hs.precision
  have hNpos : (0 : ℝ) < p.Nstar := by change 0 < ((2 ^ (2 * p.t - 2) : ℕ) : ℝ); positivity
  change (a : ℝ) ^ (p.Gamma + 1) * ((b : ℝ) / p.Nstar) ≤ 1 / 64
  rw [← mul_div_assoc, div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 64), one_mul]
  exact_mod_cast (show a ^ (p.Gamma + 1) * b * 64 ≤ p.Nstar by
    rw [mul_comm _ 64]
    exact (Nat.mul_le_mul_left 64 hab).trans hexp)

set_option maxHeartbeats 250000 in
private theorem se_caps_of_tests (v : ℕ) (hv : 1 ≤ v) (hs : SetupTestsOn (paramsAtV v))
    (hRpos : 0 < (paramsAtV v).Rlist.length) :
    let p := paramsAtV v
    let π := p.toTransitionParams
    2 * (p.H : ℝ) * π.K * π.R.card * (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) <
      1 / (2 : ℝ) ^ (16 : ℕ) + 1 / (2 : ℝ) ^ (12 : ℕ) := by
  let p := paramsAtV v
  have hKy : p.K < p.y := K_lt_y_atV hv
  have hK : (p.K : ℝ) < p.Kstar := by
    exact_mod_cast (show p.K < p.Kstar from hKy.trans_le (by change p.y ≤ 2 * p.y; omega))
  have hHnat : 0 < p.H := by
    have ht : 0 < p.t := Nat.pow_pos (by omega)
    change 0 < 1201 * p.t * paramΛ p.t ^ 3 * paramΓ p.t
    unfold paramΛ paramΓ
    positivity
  have hH : (0 : ℝ) < p.H := by exact_mod_cast hHnat
  have hR : (0 : ℝ) < p.Rlist.length := by exact_mod_cast hRpos
  have hKstar : (0 : ℝ) < p.Kstar := (Nat.cast_nonneg p.K).trans_lt hK
  have hXi : (p.Xi : ℝ) = (2 : ℝ) ^ (18 : ℕ) * p.H * p.Kstar * p.Rlist.length := by
    exact_mod_cast (show p.Xi = 2 ^ 18 * p.H * p.Kstar * p.Rlist.length from rfl)
  have hXiPos : (0 : ℝ) < p.Xi := by rw [hXi]; positivity
  have h1 : 2 * (p.H : ℝ) * p.K * p.Rlist.length * (2 / p.Xi) < 1 / (2 : ℝ) ^ (16 : ℕ) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hXiPos (by positivity), one_mul, hXi]
    have hstrict : (p.H : ℝ) * p.K * p.Rlist.length < (p.H : ℝ) * p.Kstar * p.Rlist.length :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hK hH) hR
    nlinarith only [hstrict]
  have hcap : (4096 : ℝ) * (3 * (p.H : ℝ) * p.Kstar * p.Rlist.length * p.ell) <
      (2 : ℝ) ^ (p.t ^ 2) := by exact_mod_cast hs.sampler_caps
  have hle : (2 : ℝ) * p.H * p.K * p.Rlist.length * p.ell ≤
      3 * (p.H : ℝ) * p.Kstar * p.Rlist.length * p.ell := by
    have h : (2 : ℝ) * p.H * p.K ≤ 3 * (p.H : ℝ) * p.Kstar := by
      gcongr; norm_num
    gcongr
  have h2 : 2 * (p.H : ℝ) * p.K * p.Rlist.length * (p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) <
      1 / (2 : ℝ) ^ (12 : ℕ) := by
    rw [← mul_assoc, ← mul_div_assoc, mul_one,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [show (2 : ℝ) ^ (12 : ℕ) = 4096 by norm_num]
    exact (mul_le_mul_of_nonneg_right hle (by norm_num)).trans_lt
      (by simpa only [mul_comm _ (4096 : ℝ)] using hcap)
  change 2 * (p.H : ℝ) * p.K * p.toTransitionParams.R.card *
    (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) < _
  have hcard : p.toTransitionParams.R.card = p.Rlist.length := (canonical_list_data v).2.2.2
  rw [hcard, mul_add]
  exact add_lt_add h1 h2

private theorem admissibility_from_tests (lam : ℕ) (p : SE.SchemeParams) (hs : SetupTestsOn p)
    (hell : 1 ≤ p.ell) (hKy : p.K < p.y)
    (hQ : p.Q = p.Plist.prod)
    (hRprod : (∏ r ∈ p.toTransitionParams.R, r) = p.Rlist.prod)
    (hprimeP : ∀ P ∈ p.toTransitionParams.P, P.Prime ∧ p.y ≤ P ∧ P < p.Kstar)
    (hprimeR : ∀ r ∈ p.toTransitionParams.R, r.Prime ∧ 3 ≤ r)
    (hKstar : p.Kstar = 2 * p.y) (hTeq : p.T = (p.ell + 1) * (2 * p.y - 2))
    (hW : ∀ r, (r - 1) / 2 ≤ p.W r)
    (hdegree : p.d = 4 * (p.Rlist.map p.W).sum)
    (hy : 64 * p.ell * p.t ≤ p.y)
    (hvupper : 2 ^ p.v < 2 * (lam + 2))
    (hprec : SE.errorBound p.toTransitionParams p.Gamma ≤ 1 / 64)
    (hcaps : 0 < p.Rlist.length →
      2 * (p.H : ℝ) * p.K * p.toTransitionParams.R.card *
        (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) <
      1 / (2 : ℝ) ^ (16 : ℕ) + 1 / (2 : ℝ) ^ (12 : ℕ)) :
    let π := p.toTransitionParams
    π.Admissible ∧
    (∀ P ∈ π.P, π.K < p.y ∧ p.y ≤ P ∧ P < p.Kstar ∧ p.Kstar < 2 ^ (p.t - 1)) ∧
    2 ^ p.B < π.Q ∧
    (∀ N : ℕ, IsModulus p.t N → IsKeyModulus π N) ∧
    (∀ N : ℕ, IsKeyModulus π N →
      IsUnit (π.Q : ZMod (N ^ 2)) ∧ ∀ P ∈ π.P, IsUnit (P : ZMod (N ^ 2))) ∧
    1 ≤ p.d ∧ p.J ≤ 2 ^ p.v ∧ 2 ^ p.v < 2 * (lam + 2) ∧
    (∀ i : SE.Var π, {i} ∈ SE.dictionary π) ∧
    2 ^ 126 ≤ p.Nstar ∧ SE.errorBound π p.Gamma ≤ 1 / 64 ∧
    (∀ P ∈ π.P, (p.ell + 1) * (P - 2) ≤ p.T) ∧ p.T < (∏ r ∈ π.R, r) ∧
    2 * (p.H : ℝ) * π.K * π.R.card * (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) <
      (1 / (2 : ℝ) ^ (16 : ℕ) + 1 / (2 : ℝ) ^ (12 : ℕ)) ∧
    (1 / (2 : ℝ) ^ (16 : ℕ) + 1 / (2 : ℝ) ^ (12 : ℕ)) < 1 / 2048 := by
  intro π
  have hwidth := hs.arity_le
  have hQgt : 2 ^ p.B < π.Q := by
    change 2 ^ p.B < p.Q
    rw [hQ]
    exact hs.P_prod
  have hRgt : p.T < ∏ r ∈ π.R, r := by
    change p.T < ∏ r ∈ p.toTransitionParams.R, r
    rw [hRprod]
    exact hs.R_prod
  have hPlt (P : ℕ) (hP : P ∈ π.P) : π.K < p.y ∧ p.y ≤ P ∧ P < p.Kstar ∧
      p.Kstar < 2 ^ (p.t - 1) :=
    ⟨hKy, (hprimeP P hP).2.1, (hprimeP P hP).2.2, hs.Kstar_lt⟩
  have hPnonempty : π.P.Nonempty := by
    by_contra! h
    change π.P = ∅ at h
    change 2 ^ p.B < ∏ P ∈ π.P, P at hQgt
    rw [h, prod_empty] at hQgt
    exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) hQgt
  have hT (P : ℕ) (hP : P ∈ π.P) : (p.ell + 1) * (P - 2) ≤ p.T := by
    have h := (hprimeP P hP).2.2
    rw [hKstar] at h
    rw [hTeq]
    exact Nat.mul_le_mul_left _ (by omega)
  have hRlen : 0 < p.Rlist.length := by
    have ht : 1 ≤ p.t := hs.t_ge.trans' (by decide)
    have hy64 : 64 ≤ p.y :=
      (by linarith [Nat.mul_le_mul (Nat.mul_le_mul_left 64 hell) ht] :
        64 ≤ 64 * p.ell * p.t).trans hy
    have hT1 : 1 ≤ p.T := by
      rw [hTeq]
      exact Nat.mul_pos (by omega) (by omega)
    apply List.length_pos_iff.mpr
    intro hnil
    have h := hs.R_prod
    change p.T < p.Rlist.prod at h
    rw [hnil, List.prod_nil] at h
    omega
  have hd : 1 ≤ p.d := by
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil p.Rlist (List.length_pos_iff.mp hRlen)
    have hr' : r ∈ π.R := List.mem_toFinset.mpr hr
    have h3 := (hprimeR r hr').2
    have hWr : 1 ≤ p.W r := (by omega : 1 ≤ (r - 1) / 2).trans (hW r)
    have hsum := List.le_sum_of_mem (List.mem_map_of_mem (f := p.W) hr)
    rw [hdegree]
    omega
  have hkey (N : ℕ) (hN : IsModulus p.t N) : IsKeyModulus π N := by
    have ht : 3 ≤ p.t := hs.t_ge.trans' (by decide)
    have hodd := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hN).2
    obtain ⟨u, w, hu, hw, -, huLo, huHi, hwLo, hwHi, rfl⟩ := hN
    change Odd (u * w) ∧ 2 ^ (2 * p.t - 2) ≤ u * w ∧ u * w < 2 ^ (2 * p.t) ∧
      Nat.Coprime (u * w) π.Q
    refine ⟨hodd, ?_, ?_, ?_⟩
    · rw [show 2 * p.t - 2 = (p.t - 1) + (p.t - 1) by omega, pow_add]
      exact Nat.mul_le_mul huLo hwLo
    · rw [two_mul, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt huHi hwHi
    · apply Nat.coprime_prod_right_iff.mpr
      intro P hP
      have hprime := (hprimeP P hP).1
      have hsmall := (hPlt P hP).2.2.1.trans hs.Kstar_lt
      exact (Nat.coprime_of_lt_prime hprime.ne_zero (hsmall.trans_le huLo) hu).mul_left
        (Nat.coprime_of_lt_prime hprime.ne_zero (hsmall.trans_le hwLo) hw)
  have hunit (N : ℕ) (hN : IsKeyModulus π N) :
      IsUnit (π.Q : ZMod (N ^ 2)) ∧ ∀ P ∈ π.P, IsUnit (P : ZMod (N ^ 2)) := by
    have hc := hN.2.2.2.symm.pow_right 2
    refine ⟨(ZMod.isUnit_iff_coprime _ _).mpr hc, fun P hP => ?_⟩
    exact (ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_left (Finset.dvd_prod_of_mem id hP))
  have hNstar : 2 ^ 126 ≤ p.Nstar :=
    Nat.pow_le_pow_right (by decide) (by have := hs.t_ge; omega)
  have hadm : π.Admissible := by
    refine ⟨hPnonempty, ?_, ?_, hs.t_ge, hell, hwidth, ?_, ?_, hs.Kstar_lt, ?_, hT, hRgt,
      hd, fun r _ => hW r⟩
    · exact fun P hP => (hprimeP P hP).1
    · intro r hr
      have h := hprimeR r hr
      exact ⟨h.1, by omega⟩
    · exact fun P hP => hKy.trans_le (hPlt P hP).2.1
    · exact fun P hP => (hPlt P hP).2.2.1.le
    · exact hQgt
  have hsing (i : SE.Var π) : {i} ∈ SE.dictionary π := by
    rw [SE.dictionary, Lib.GRead.mem_monomialDictionary, Finset.card_singleton]
    exact hd
  have hlast : (1 : ℝ) / 2 ^ (16 : ℕ) + 1 / 2 ^ (12 : ℕ) < 1 / 2048 := by norm_num
  exact ⟨hadm, hPlt, hQgt, hkey, hunit, hd, hs.dictionary_budget, hvupper, hsing,
    hNstar, hprec, hT, hRgt, hcaps hRlen, hlast⟩

set_option maxHeartbeats 350000 in
/-- Assemble the admissibility and numerical guarantees for the canonical setup tests.
The prime interval count and coprimality steps follow Part I's `lem_admissible`. -/
theorem admissible_canonical : Statements.lem_se_admissible := by
  intro lam hlam p π
  let v := logLam lam
  have hv : 1 ≤ v := (by decide : 1 ≤ 2).trans (two_le_logLam hlam)
  have hell := ell_pos_arity_atV hv
  have hKy := K_lt_y_atV hv
  refine ⟨hKy, hell.2, fun hs => ?_⟩
  have hdata := canonical_list_data v
  have hprimeP (P : ℕ) (hP : P ∈ π.P) := prime_mem_P_atV v hP
  have hprimeR (r : ℕ) (hr : r ∈ π.R) : r.Prime ∧ 3 ≤ r :=
    ⟨(prime_mem_R_atV v hr).1, (prime_mem_R_atV v hr).2.1⟩
  have hW (r : ℕ) : (r - 1) / 2 ≤ p.W r := by
    simp only [p, SE.params, paramsAtV]
    exact Nat.le_add_right _ _
  have hvupper : 2 ^ p.v < 2 * (lam + 2) := pow_clog_two_lt (n := lam + 2) (by omega)
  have hKstar : p.Kstar = 2 * p.y := rfl
  have hTeq : p.T = (p.ell + 1) * (2 * p.y - 2) := rfl
  have hdegree : p.d = 4 * (p.Rlist.map p.W).sum := by
    simp only [p, SE.params, paramsAtV]
  have hy : 64 * p.ell * p.t ≤ p.y := Nat.le_pow_clog (by decide) _
  have hprec := se_precision_of_tests v hs
  have hcaps := se_caps_of_tests v hv hs
  exact admissibility_from_tests lam p hs hell.1 hKy hdata.1 hdata.2.2.1 hprimeP hprimeR
    hKstar hTeq hW hdegree hy hvupper hprec hcaps

end LevelledHE.Lib.SEPairsAlt

end
