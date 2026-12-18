module

public import LevelledHE.Lib.SESecurity.Threshold
import LevelledHE.Lib.Efficiency.SizeBounds

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open SE

private theorem block_le_two_pow {k : ℕ} (hk : 16 ≤ k) : 32 * (k + 1) ≤ 2 ^ k := by
  obtain ⟨steps, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction steps with
  | zero => decide
  | succ steps ih =>
    change 32 * ((16 + steps) + 1 + 1) ≤ 2 ^ ((16 + steps) + 1)
    rw [pow_succ]
    omega

private theorem poly_le_preceding_dyadic {v : ℕ} (hv : 512 ≤ v) :
    2 ^ 25 * v ^ 12 ≤ 2 ^ (v - 1) := by
  have hk : 16 ≤ v / 32 := by omega
  have hbase : v ≤ 2 ^ (v / 32) :=
    (show v ≤ 32 * (v / 32 + 1) by omega).trans (block_le_two_pow hk)
  calc
    _ ≤ 2 ^ 25 * (2 ^ (v / 32)) ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = 2 ^ (25 + v / 32 * 12) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem simWordWidth_le_preceding_dyadic {v : ℕ} (hv : 512 ≤ v) :
    simWordWidth (v ^ 4) ≤ 2 ^ (v - 1) := by
  change 16 * v ^ 4 ≤ _
  apply le_trans _ (poly_le_preceding_dyadic hv)
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

private theorem gamma_le_preceding_dyadic {v : ℕ} (hv : 512 ≤ v) :
    paramΓ (v ^ 4) + 1 ≤ 2 ^ (v - 1) := by
  let z := 64 * (v ^ 4 + 1)
  have hz : z ≤ 2 ^ 7 * v ^ 4 := by
    have hv4 : 1 ≤ v ^ 4 := Nat.one_le_pow _ _ (by omega)
    change 64 * (v ^ 4 + 1) ≤ _
    omega
  have hclog : Nat.clog 2 z ≤ 2 ^ 7 * v ^ 4 := (Efficiency.clog_two_le_self z).trans hz
  have h₃ : (Nat.clog 2 z) ^ 3 ≤ 2 ^ 21 * v ^ 12 := by
    calc
      _ ≤ (2 ^ 7 * v ^ 4) ^ 3 := Nat.pow_le_pow_left hclog _
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hpos : 1 ≤ v ^ 12 := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ 2 ^ 21 * v ^ 12 := by omega
  calc
    paramΓ (v ^ 4) + 1 = 9 * Nat.clog 2 z ^ 3 + 2 := by simp only [paramΓ, z]
    _ ≤ 2 ^ 25 * v ^ 12 := by omega
    _ ≤ _ := poly_le_preceding_dyadic hv

/-- Step 2 of the quantitative proof. The formal circuit input budget has room
for the interpreter's unary exponent-length parameter. -/
theorem simulator_reduction_sizes {lam L Dsize R : ℕ} (hv : 512 ≤ logLam lam)
    (ht : SE.SetupTests lam) (hR : R = 2 ^ 12 + lam + L + Dsize) :
    let p := SE.params lam
    Dsize + simulatorGateBudget p L ≤ R ^ 40 ∧
    1 + p.ell ≤ R ^ 40 ∧ 2 * p.U L ≤ R ^ 4 := by
  let v := logLam lam
  let p := SE.params lam
  have hR12 : 2 ^ 12 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hR5 : 5 ≤ R := by omega
  have hD : Dsize ≤ R := by omega
  have hL : L ≤ R := by omega
  have hVm : v - 1 < logLam lam := by change v - 1 < v; omega
  have hRPM : 2 ^ (v - 1) < R := by
    apply lt_of_lt_of_le _ (show lam + 2 ≤ R by omega)
    change v - 1 < Nat.clog 2 (lam + 2) at hVm
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 hVm
  have hw : simWordWidth p.t ≤ R := (simWordWidth_le_preceding_dyadic hv).trans hRPM.le
  have hΓ : p.Gamma + 1 ≤ R := (gamma_le_preceding_dyadic hv).trans hRPM.le
  have hJ : p.J ≤ 2 * R := by
    have hj := ht.dictionary_budget
    change p.J ≤ 2 ^ v at hj
    have hv' : v = v - 1 + 1 := by omega
    rw [hv', pow_succ'] at hj
    exact hj.trans (Nat.mul_le_mul_left _ hRPM.le)
  have hboundM : p.M L - 1 ≤ R ^ 2 := by
    simp only [SE.SchemeParams.M, Nat.add_sub_cancel_left]
    simpa only [pow_two] using Nat.mul_le_mul hL hΓ
  have hboundU : p.U L - 1 ≤ 2 * R ^ 3 := by
    simp only [SE.SchemeParams.U, Nat.add_sub_cancel_left]
    simpa only [pow_succ, Nat.mul_left_comm] using Nat.mul_le_mul hboundM hJ
  have hRPow2 : R ^ 2 ≤ R ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hRpow4 : 5 * R ^ 3 ≤ R ^ 4 := by
    rw [show R ^ 4 = R * R ^ 3 from pow_succ' R 3]
    exact Nat.mul_le_mul_right _ hR5
  have hRpow1 : R ≤ R ^ 3 := by
    conv_lhs => rw [← pow_one R]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hMpos : 1 ≤ p.M L := by simp [SE.SchemeParams.M]
  have hUpos : 1 ≤ p.U L := by simp [SE.SchemeParams.U]
  have hsum : 1 + p.M L + p.U L ≤ R ^ 4 := by omega
  have h2U : 2 * p.U L ≤ R ^ 4 := by omega
  have hconst : 2 ^ 30 ≤ R ^ 3 := by
    exact (by decide : 2 ^ 30 ≤ (2 ^ 12) ^ 3).trans (Nat.pow_le_pow_left hR12 _)
  have hSim : simulatorGateBudget p L ≤ R ^ 12 := by
    unfold simulatorGateBudget
    calc
      _ ≤ R ^ 3 * R ^ 4 * R ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul hconst hsum)
        (Nat.pow_le_pow_left hw _)
      _ = _ := by rw [← pow_add, ← pow_add]
  have hR12' : R ≤ R ^ 12 := by
    conv_lhs => rw [← pow_one R]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hR13 : 2 * R ^ 12 ≤ R ^ 13 := by
    rw [show R ^ 13 = R * R ^ 12 from pow_succ' R 12]
    exact Nat.mul_le_mul_right _ hR2
  have hDSize : Dsize + simulatorGateBudget p L ≤ R ^ 40 :=
    (Nat.add_le_add (hD.trans hR12') hSim).trans
      ((by omega : R ^ 12 + R ^ 12 ≤ 2 * R ^ 12).trans
        (hR13.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  have hEll : 1 + p.ell ≤ R := by
    have hArity := ht.arity_le
    change p.ell + 1 ≤ 4 * p.t at hArity
    have hw' : 16 * p.t ≤ R := hw
    omega
  exact ⟨hDSize, hEll.trans (hR12'.trans (Nat.pow_le_pow_right (by omega) (by decide))), h2U⟩

theorem reduction_sizes_le_hardness {R U cD v : ℕ} {eta : ℝ}
    (hR : R ≤ 2 ^ (cD * v)) (hU : 2 * U ≤ R ^ 4)
    (hmargin : ((128 * cD * v : ℕ) : ℝ) ≤ eta) :
    ((R ^ 40 : ℕ) : ℝ) ≤ (2 : ℝ) ^ eta ∧ ((R ^ 128 : ℕ) : ℝ) ≤ (2 : ℝ) ^ eta ∧
      (2 : ℝ) * U ≤ (2 : ℝ) ^ (eta / 2) := by
  have hs (e : ℕ) : ((R ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((e * cD * v : ℕ) : ℝ) := by
    have hn : R ^ e ≤ 2 ^ (e * cD * v) := by
      calc
        _ ≤ (2 ^ (cD * v)) ^ e := Nat.pow_le_pow_left hR _
        _ = _ := by rw [← pow_mul]; congr 1; ring
    rw [Real.rpow_natCast]
    exact_mod_cast hn
  have hm40 : ((40 * cD * v : ℕ) : ℝ) ≤ eta := by
    push_cast at hmargin ⊢
    nlinarith [mul_nonneg (show 0 ≤ (cD : ℝ) by positivity) (show 0 ≤ (v : ℝ) by positivity)]
  have hm4 : ((4 * cD * v : ℕ) : ℝ) ≤ eta / 2 := by
    push_cast at hmargin ⊢
    nlinarith [mul_nonneg (show 0 ≤ (cD : ℝ) by positivity) (show 0 ≤ (v : ℝ) by positivity)]
  exact ⟨(hs 40).trans ((Real.rpow_le_rpow_left_iff (by norm_num)).2 hm40),
    (hs 128).trans ((Real.rpow_le_rpow_left_iff (by norm_num)).2 hmargin),
    (by exact_mod_cast hU : (2 : ℝ) * U ≤ ((R ^ 4 : ℕ) : ℝ)).trans
      ((hs 4).trans ((Real.rpow_le_rpow_left_iff (by norm_num)).2 hm4))⟩

end LevelledHE.Lib.SESecurity

end
