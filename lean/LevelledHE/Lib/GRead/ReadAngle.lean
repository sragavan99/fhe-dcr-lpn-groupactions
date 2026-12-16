module

public import LevelledHE.Lib.GRead.QuarterTurn
public import LevelledHE.Lib.GRead.GridBounds

@[expose] public section

namespace LevelledHE.Lib.GRead

open G
open P2 (bitNat equatorialDensity)

private theorem grid_four_dvd (p : Grid) (hb : 1 ≤ p.b) : 4 ∣ p.U := by
  have hr := grid_r_pos p hb
  have hu : 1 < p.uBits := by
    rw [uBits_eq_clog, Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)]
    norm_num
    omega
  exact pow_dvd_pow 2 (show 2 ≤ p.uBits from hu)

private theorem offset_turns (U : ℕ) (hU : 0 < U) (hfour : 4 ∣ U) (theta : Fin 4) :
    (laneOffset U theta : ℝ) / U = 1 / 4 - (theta.val : ℝ) / 4 := by
  obtain ⟨a, ha⟩ := hfour
  have hdvd : (4 : ℤ) ∣ (1 - (theta.val : ℤ)) * (U : ℤ) := by
    refine ⟨(1 - theta.val) * (a : ℤ), ?_⟩
    rw [ha, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h := Int.ediv_mul_cancel hdvd
  change laneOffset U theta * 4 = (1 - (theta.val : ℤ)) * (U : ℤ) at h
  have h' : (laneOffset U theta : ℝ) * 4 = (1 - (theta.val : ℝ)) * (U : ℝ) := by exact_mod_cast h
  have hPos : (0 : ℝ) < U := by exact_mod_cast hU
  field_simp
  linarith only [h']

private theorem cos_grid_sign (p : Grid) (hb : 1 ≤ p.b) (theta : Fin 4) (total : ℕ) :
    let c := Real.cos (2 * Real.pi * ((total : ℝ) / p.U - (theta.val : ℝ) / 4))
    (if gridMSB p.U (laneOffset p.U theta + total) then -1 else 1) * c = |c| := by
  let x : ℤ := laneOffset p.U theta + total
  let r := res x p.U
  let y := 2 * Real.pi * ((r : ℝ) / p.U)
  let z := 2 * Real.pi * ((total : ℝ) / p.U - (theta.val : ℝ) / 4)
  have hU : (0 : ℝ) < p.U := by exact_mod_cast p.U_pos
  have hUI : (0 : ℤ) < p.U := by exact_mod_cast p.U_pos
  have hr : (r : ℤ) = x % (p.U : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hUI.ne')
  have hlt : r < p.U := by exact_mod_cast (hr ▸ Int.emod_lt_of_pos x hUI)
  have hq : (r : ℤ) + p.U * (x / (p.U : ℤ)) = x := by rw [hr, Int.emod_add_mul_ediv]
  have hqR : (r : ℝ) + p.U * (↑(x / (p.U : ℤ)) : ℝ) = (x : ℝ) := by exact_mod_cast hq
  have hphase : (x : ℝ) / p.U = ((r : ℝ) / p.U) + (↑(x / (p.U : ℤ)) : ℝ) := by
    field_simp
    linarith only [hqR]
  have hoffset : (x : ℝ) / p.U = (total : ℝ) / p.U + 1 / 4 - (theta.val : ℝ) / 4 := by
    simp only [x, Int.cast_add, Int.cast_natCast, add_div,
      offset_turns _ p.U_pos (grid_four_dvd p hb)]
    ring
  have hs : Real.cos z = Real.sin y := by
    have he : z = y + (↑(x / (p.U : ℤ)) : ℝ) * (2 * Real.pi) - Real.pi / 2 := by
      unfold z y
      linear_combination 2 * Real.pi * (hphase - hoffset)
    rw [he, Real.cos_sub_pi_div_two, Real.sin_add_int_mul_two_pi]
  have hy₀ : 0 ≤ y := by unfold y; positivity
  have hy₂ : y < 2 * Real.pi := by
    unfold y
    apply mul_lt_of_lt_one_right (by positivity)
    exact (div_lt_one hU).mpr (by exact_mod_cast hlt)
  change (if gridMSB p.U x then (-1 : ℝ) else 1) * Real.cos z = |Real.cos z|
  simp only [gridMSB, hs, decide_eq_true_eq]
  change (if p.U ≤ 2 * r then (-1 : ℝ) else 1) * Real.sin y = |Real.sin y|
  split_ifs with h
  · have h' : (p.U : ℝ) ≤ 2 * r := by exact_mod_cast h
    have hy₁ : Real.pi ≤ y := by
      have hdiv : 1 / 2 ≤ (r : ℝ) / p.U := (le_div_iff₀ hU).2 (by linarith only [h'])
      dsimp [y]
      nlinarith only [mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2 * Real.pi by positivity)]
    have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (show y - 2 * Real.pi ≤ 0 by linarith only [hy₂])
      (show -Real.pi ≤ y - 2 * Real.pi by linarith only [hy₁])
    rw [Real.sin_sub_two_pi] at hsin
    simp [abs_of_nonpos hsin]
  · have h' : 2 * (r : ℝ) < p.U := by exact_mod_cast lt_of_not_ge h
    have hy₁ : y ≤ Real.pi := by
      have hdiv : (r : ℝ) / p.U ≤ 1 / 2 := (div_le_iff₀ hU).2 (by linarith only [h'])
      dsimp [y]
      nlinarith only [mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2 * Real.pi by positivity)]
    simp [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy₀ hy₁)]

private theorem cos_phase_change (x delta : ℝ) (winding : ℤ) :
    |Real.cos (2 * Real.pi * (x + delta + winding)) - Real.cos (2 * Real.pi * x)| ≤
      2 * Real.pi * |delta| := by
  rw [show 2 * Real.pi * (x + delta + winding) =
    2 * Real.pi * (x + delta) + (winding : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]
  refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
  rw [show 2 * Real.pi * (x + delta) - 2 * Real.pi * x = 2 * Real.pi * delta by ring,
    abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]

private theorem angle_success (p : Grid) (hb : 1 ≤ p.b) (D : GroupAction p.b)
    (total : ℕ) (theta : Fin 4) (bit : Bool) (φ delta : ℝ) (winding : ℤ)
    (hφ : φ = (total : ℝ) / p.U + (bitNat bit : ℝ) / 2 + delta + winding) :
    let top := gridMSB p.U (laneOffset p.U theta + total)
    let c := Real.cos (2 * Real.pi * ((total : ℝ) / p.U - (theta.val : ℝ) / 4))
    (1 + |c|) / 2 - Real.pi * |delta| ≤
      (quarterTurnLaw p D (equatorialDensity φ) theta (bit ^^ top)).toReal := by
  let top := gridMSB p.U (laneOffset p.U theta + total)
  let x := (total : ℝ) / p.U - (theta.val : ℝ) / 4
  let c := Real.cos (2 * Real.pi * x)
  let c' := Real.cos (2 * Real.pi * (x + (bitNat bit : ℝ) / 2))
  have hdiff : |Real.cos (2 * Real.pi * (φ - (theta.val : ℝ) / 4)) - c'| ≤ 2 * Real.pi * |delta| := by
    rw [show φ - (theta.val : ℝ) / 4 = x + (bitNat bit : ℝ) / 2 + delta + winding by
      unfold x
      rw [hφ]
      ring]
    exact cos_phase_change _ _ _
  have hsign := cos_grid_sign p hb theta total
  change (if top then (-1 : ℝ) else 1) * c = |c| at hsign
  have hshift : c' = (if bit then (-1 : ℝ) else 1) * c := by
    cases bit
    · simp [c', c, bitNat]
    · simp only [c', c, bitNat, Nat.cast_one, ↓reduceIte, neg_one_mul]
      rw [show 2 * Real.pi * (x + 1 / 2) = 2 * Real.pi * x + Real.pi by ring, Real.cos_add_pi]
  dsimp only
  change (1 + |c|) / 2 - Real.pi * |delta| ≤
    (quarterTurnLaw p D (equatorialDensity φ) theta (bit ^^ top)).toReal
  rw [quarterTurnLaw_apply]
  rw [abs_le] at hdiff
  cases bit <;> cases htop : top <;>
    simp only [htop, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul] at hshift hsign ⊢ <;>
    linarith only [hdiff.1, hdiff.2, hshift, hsign]

private theorem sum_four_abs_cos (x : ℝ) :
    2 ≤ ∑ theta : Fin 4, |Real.cos (2 * Real.pi * (x - (theta.val : ℝ) / 4))| := by
  rw [Fin.sum_univ_four]
  have hθ (theta : Fin 4) :
      2 * Real.pi * (x - (theta.val : ℝ) / 4) = 2 * Real.pi * x - (theta.val : ℝ) * (Real.pi / 2) := by ring
  simp only [hθ]
  have h₀ : ((0 : Fin 4).val : ℝ) = 0 := by norm_num
  have h₁ : ((1 : Fin 4).val : ℝ) = 1 := by norm_num
  have h₂ : ((2 : Fin 4).val : ℝ) = 2 := by norm_num
  have h₃ : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
  rw [h₀, h₁, h₂, h₃, zero_mul, sub_zero, one_mul, Real.cos_sub_pi_div_two,
    show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_sub_pi, abs_neg,
    show 2 * Real.pi * x - 3 * (Real.pi / 2) = (2 * Real.pi * x - Real.pi) - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi, abs_neg]
  have hc' := mul_le_of_le_one_right (abs_nonneg (Real.cos (2 * Real.pi * x))) (Real.abs_cos_le_one (2 * Real.pi * x))
  have hs' := mul_le_of_le_one_right (abs_nonneg (Real.sin (2 * Real.pi * x))) (Real.abs_sin_le_one (2 * Real.pi * x))
  rw [← sq, sq_abs] at hc' hs'
  linarith only [hc', hs', Real.sin_sq_add_cos_sq (2 * Real.pi * x)]

/-- Averaging the four possible angles bounds the read error by the phase discrepancy in turns. -/
theorem angle_success_average (p : Grid) (hb : 1 ≤ p.b) (D : GroupAction p.b) (total : ℕ)
    (bit : Bool) (φ delta : ℝ) (winding : ℤ)
    (hφ : φ = (total : ℝ) / p.U + (bitNat bit : ℝ) / 2 + delta + winding) :
    3 / 4 - Real.pi * |delta| ≤
      (∑ theta : Fin 4, (quarterTurnLaw p D (equatorialDensity φ) theta
        (bit ^^ gridMSB p.U (laneOffset p.U theta + total))).toReal) / 4 := by
  have h := Finset.sum_le_sum (fun theta (_ : theta ∈ Finset.univ) =>
    angle_success p hb D total theta bit φ delta winding hφ)
  simp only [add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith only [h, sum_four_abs_cos ((total : ℝ) / p.U)]

end LevelledHE.Lib.GRead

end
