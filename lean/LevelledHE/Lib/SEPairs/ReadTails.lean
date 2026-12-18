module

public import LevelledHE.Lib.SEPairs.ReadLaws
public import LevelledHE.Lib.SEPairs.Parameters
public import LevelledHE.Lib.SEParams.Scale
public import LevelledHE.Proofs.lem_hoeffding

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open Cslib Cslib.Probability
open scoped ENNReal

/-- A fixed read's tail follows Part I's `Lib.IntervalFailure.fixed_read_failure_le`.
Here every exponent bit has a coordinate, and an inactive bit contributes zero. -/
theorem exact_read_failure_le {π : SE.TransitionParams} (hell : 1 ≤ π.ell)
    {r : ℕ} (hr : r.Prime) (hodd : r ≠ 2)
    (hwidth : ((r : ℝ) - 1) / 2 < π.W r)
    (x : ℕ) (weights : Fin (π.ell + 1) → ℕ) :
    Pr[SE.DrawComp.exactEval (SE.drawReadCoins π r),
      {u | ¬ SE.IntervalEvent x r (SE.liftedRead r weights u)}] ≤
      SE.readFailureBound π r := by
  let : NeZero r := ⟨hr.ne_zero⟩
  let Δ : ℝ := (π.W r : ℝ) - ((r : ℝ) - 1) / 2
  let c : ℝ := (weights 0 : ZMod r).valMinAbs
  let Z (i : SE.Var π) (u : Fin (max r 1)) : ℝ :=
    if SE.truePoint x i then (liftCoeff r (weights i.succ % r) u : ℝ) else 0
  let p (_ : SE.Var π) := PMF.uniformOfFintype (Fin (max r 1))
  have hΔ : 0 < Δ := sub_pos.mpr hwidth
  have hR : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hcard : 1 ≤ Fintype.card (SE.Var π) := by simpa only [Fintype.card_fin] using hell
  have hmax : max r 1 = r := max_eq_left hr.one_lt.le
  have hc : |c| ≤ ((r : ℝ) - 1) / 2 := by
    have hodd' := hr.mod_two_eq_one_iff_ne_two.mpr hodd
    have hhalf : ((r / 2 : ℕ) : ℝ) = ((r : ℝ) - 1) / 2 := by
      have he : 2 * (r / 2) + 1 = r := by omega
      have he' : 2 * ((r / 2 : ℕ) : ℝ) + 1 = r := by exact_mod_cast he
      linarith only [he']
    dsimp only [c]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← hhalf]
    exact_mod_cast ZMod.natAbs_valMinAbs_le (weights 0 : ZMod r)
  have hbounds (i : SE.Var π) : ∃ a : ℝ, ∀ u ∈ (p i).support, a ≤ Z i u ∧ Z i u ≤ a + r := by
    by_cases hi : SE.truePoint x i
    · let κ := weights i.succ % r
      refine ⟨(κ : ℝ) - r, fun u _ => ?_⟩
      simp only [Z, hi, ite_true]
      rcases (Reads.liftCoeff_pair_and_modEq r κ u).1 with h | h
      · change _ ≤ ((liftCoeff r κ u : ℤ) : ℝ) ∧ ((liftCoeff r κ u : ℤ) : ℝ) ≤ _
        rw [h, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        exact ⟨le_rfl, le_add_of_nonneg_right hR.le⟩
      · change _ ≤ ((liftCoeff r κ u : ℤ) : ℝ) ∧ ((liftCoeff r κ u : ℤ) : ℝ) ≤ _
        rw [h, Int.cast_natCast, sub_add_cancel]
        exact ⟨sub_le_self _ hR.le, le_rfl⟩
    · exact ⟨0, fun u _ => by simp [Z, hi, hR.le]⟩
  have hmean : ∑ u : SE.ReadCoins π r, (PMF.pi p u).toReal * ∑ i, Z i (u i) = 0 := by
    rw [PMF.sum_pi_mul_sum p Z]
    apply Finset.sum_eq_zero
    intro i _
    simp only [p, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum]
    have hz : ∑ u : Fin (max r 1), Z i u = 0 := by
      by_cases hi : SE.truePoint x i
      · simp only [Z, hi, ite_true, ← Int.cast_sum]
        rw [Fin.sum_univ_eq_sum_range, hmax,
          Reads.sum_liftCoeff_eq_zero (Nat.mod_lt (weights i.succ) hr.pos).le, Int.cast_zero]
      · simp [Z, hi]
    rw [hz, mul_zero]
  have htail := (lem_hoeffding.1 (SE.Var π) (fun _ => Fin (max r 1)) p Z r
    hcard hR hbounds Δ hΔ).2
  simp only [hmean, sub_zero] at htail
  have hsub : {u : SE.ReadCoins π r | ¬ SE.IntervalEvent x r (SE.liftedRead r weights u)} ⊆
      {u | Δ ≤ |∑ i, Z i (u i)|} := by
    intro u hu
    change Δ ≤ |∑ i, Z i (u i)|
    have hfail : (π.W r : ℝ) <
        |((boolEval (SE.truePoint x) (SE.liftedRead r weights u) : ℤ) : ℝ)| := by
      exact_mod_cast (lt_of_not_ge hu :
        (π.W r : ℤ) < |boolEval (SE.truePoint x) (SE.liftedRead r weights u)|)
    have hval : ((boolEval (SE.truePoint x) (SE.liftedRead r weights u) : ℤ) : ℝ) =
        c + ∑ i, Z i (u i) := by
      simp only [boolEval_liftedRead, SE.liftedValue, c, Int.cast_add, Int.cast_sum, Z]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by cases SE.truePoint x i <;> simp
    rw [hval] at hfail
    have htriangle := abs_add_le c (∑ i, Z i (u i))
    dsimp only [Δ]
    linarith only [hfail, hc, htriangle]
  rw [exactEval_drawReadCoins π r hr.two_le, ← PMF.pi_uniformOfFintype (α := fun _ : SE.Var π => Fin (max r 1))]
  refine (PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
  simpa only [Fintype.card_fin, SE.readFailureBound, neg_mul, Δ] using htail

/-- The ceiling-square-root width in section 6 supplies the Hoeffding deviation.
The logarithm in the same parameter formula controls the exponential tail. -/
private theorem read_width_of_parameters (p : SE.SchemeParams) (hell : 1 ≤ p.ell)
    {r : ℕ} (hr : r.Prime) (ho : r ≠ 2)
    (hW : p.W r = (r - 1) / 2 + r * G.ceilSqrt (p.ell * p.A))
    (hA : p.A = Nat.clog 2 p.Xi) (hXi : 2 ≤ p.Xi) :
    ((r : ℝ) - 1) / 2 < p.W r ∧
      SE.readFailureBound p.toTransitionParams r ≤ 2 * Real.exp (-2 * (p.A : ℝ)) ∧
      2 * Real.exp (-2 * (p.A : ℝ)) ≤ 2 / (p.Xi : ℝ) := by
  have hApos : 0 < p.A := by
    rw [hA]
    exact Nat.clog_pos (by decide) (by omega)
  have hsize : 0 < ((p.ell : ℝ) * p.A) :=
    mul_pos (by exact_mod_cast (show 0 < p.ell by omega)) (by exact_mod_cast hApos)
  let a : ℝ := G.ceilSqrt (p.ell * p.A)
  have ha : Real.sqrt ((p.ell : ℝ) * p.A) ≤ a := by
    simpa only [Nat.cast_mul] using (SEParams.ceilSqrt_bounds (p.ell * p.A)).1
  have ha0 : 0 < a := (Real.sqrt_pos.2 hsize).trans_le ha
  have hasq : (p.ell : ℝ) * p.A ≤ a ^ 2 := by
    calc
      _ = (Real.sqrt ((p.ell : ℝ) * p.A)) ^ 2 := (Real.sq_sqrt hsize.le).symm
      _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha _
  have hhalf : (((r - 1) / 2 : ℕ) : ℝ) = ((r : ℝ) - 1) / 2 := by
    have hrmod := hr.mod_two_eq_one_iff_ne_two.mpr ho
    have he : 2 * ((r - 1) / 2) + 1 = r := by omega
    have he' : 2 * (((r - 1) / 2 : ℕ) : ℝ) + 1 = r := by exact_mod_cast he
    linarith only [he']
  have hdiff : (p.W r : ℝ) - ((r : ℝ) - 1) / 2 = (r : ℝ) * a := by
    rw [hW, Nat.cast_add, Nat.cast_mul, hhalf, add_sub_cancel_left]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  refine ⟨sub_pos.mp (hdiff.symm ▸ mul_pos hrR ha0), ?_, ?_⟩
  · change 2 * Real.exp (-2 * ((p.W r : ℝ) - ((r : ℝ) - 1) / 2) ^ 2 /
        ((p.ell : ℝ) * (r : ℝ) ^ 2)) ≤ _
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [hdiff, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hasq (sq_nonneg (r : ℝ))]
  · have hA' : p.Xi ≤ 2 ^ p.A := hA.symm ▸ Nat.le_pow_clog (by decide : 1 < 2) p.Xi
    have hexp : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    rw [show -2 * (p.A : ℝ) = -(p.A * (2 : ℝ)) by ring, Real.exp_neg,
      Real.exp_natCast_mul, ← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [one_div]
    exact inv_anti₀ (by exact_mod_cast (show 0 < p.Xi by omega))
      ((by exact_mod_cast hA' : (p.Xi : ℝ) ≤ (2 : ℝ) ^ p.A).trans
        (pow_le_pow_left₀ (by norm_num) hexp _))

theorem read_width_and_tail (lam : ℕ) (tests : SE.SetupTests lam)
    (hell : 1 ≤ (SE.params lam).ell) {r : ℕ}
    (hr : r.Prime) (ho : r ≠ 2) (hrmem : r ∈ (SE.params lam).toTransitionParams.R) :
    let p := SE.params lam
    ((r : ℝ) - 1) / 2 < p.W r ∧
      SE.readFailureBound p.toTransitionParams r ≤ 2 * Real.exp (-2 * (p.A : ℝ)) ∧
      2 * Real.exp (-2 * (p.A : ℝ)) ≤ 2 / (p.Xi : ℝ) := by
  let p := SE.params lam
  apply read_width_of_parameters p hell hr ho
  · simp only [p, SE.params, SE.paramsAtV]
  · simp only [p, SE.params, SE.paramsAtV]
  · have hH : 0 < p.H := by
      have hHp : p.H = paramH p.t := by simp only [p, SE.params, SE.paramsAtV]
      rw [hHp]
      have ht : 0 < p.t := (by decide : 0 < 64).trans_le tests.t_ge
      unfold paramH paramΛ paramΓ
      positivity
    have hK : 0 < p.Kstar := by
      have hKp : p.Kstar = 2 * 2 ^ Nat.clog 2 (64 * p.ell * p.t) := by
        simp only [p, SE.params, SE.paramsAtV]
      rw [hKp]
      positivity
    have hR (l : List ℕ) (h : r ∈ l.toFinset) : 0 < l.length :=
      List.length_pos_of_mem (List.mem_toFinset.mp h)
    have hlen := hR p.Rlist hrmem
    have hXi : p.Xi = 2 ^ 18 * p.H * p.Kstar * p.Rlist.length := by
      simp only [p, SE.params, SE.paramsAtV]
    rw [hXi]
    calc
      2 ≤ 2 ^ 18 * 1 * 1 * 1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hH) hK) hlen

/-- A bounded retry changes a read event by at most the sum of its per-coordinate
exhaustion probabilities. -/
theorem capped_read_failure_le {π : SE.TransitionParams} (ht : 64 ≤ π.t) {r : ℕ}
    (hr : r.Prime) (bad : Set (SE.ReadCoins π r)) (b : ℝ)
    (hb : Pr[SE.DrawComp.exactEval (SE.drawReadCoins π r), bad] ≤ b) :
    Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)), bad] ≤
      b + (π.ell : ℝ) * (1 / (2 : ℝ) ^ (π.t ^ 2)) := by
  let ε := (π.ell : ℝ) * (1 / (2 : ℝ) ^ (π.t ^ 2))
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hc : CloseTo (ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)))
      (SE.DrawComp.exactEval (SE.drawReadCoins π r)) (ENNReal.ofReal ε) := by
    dsimp only [ε]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num only [ENNReal.ofReal_ofNat]
    exact closeTo_drawReadCoins ht hr
  have hdiff := (abs_le.mp (hc.abs_toReal_sub_le hε bad)).2
  linarith only [hdiff, hb]

end LevelledHE.Lib.SEPairs

end
