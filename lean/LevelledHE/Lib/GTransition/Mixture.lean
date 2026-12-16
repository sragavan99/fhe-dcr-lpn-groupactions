module

public import LevelledHE.Defs.G.TransitionLaws
public import LevelledHE.Lib.GSetup.Adaptive
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace LevelledHE.Lib.GTransition

open Cslib Cslib.Probability Cslib.Quantum Matrix G
open P2 (Density QWord PrimitiveCode)
open scoped ENNReal ComplexOrder

/-- Every entry of a density matrix is bounded by one in magnitude. -/
theorem density_entry_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (state : Density ι) (x y : ι) : ‖state.val x y‖ ≤ 1 := by
  let h := state.property.posSemidef.isHermitian
  rw [hermitian_eq_sum_pureState h, Matrix.sum_apply]
  calc
    _ ≤ ∑ j : ι, ‖(((h.eigenvalues j : ℝ) : ℂ) • pureState (h.eigenvectorBasis j)) x y‖ := norm_sum_le _ _
    _ ≤ ∑ j : ι, h.eigenvalues j := by
      apply Finset.sum_le_sum
      intro j _
      let v := h.eigenvectorBasis j
      have hv₀ : ‖v.ofLp x‖ ≤ 1 := (PiLp.norm_apply_le v x).trans (h.eigenvectorBasis.orthonormal.norm_eq_one j).le
      have hv₁ : ‖v.ofLp y‖ ≤ 1 := (PiLp.norm_apply_le v y).trans (h.eigenvectorBasis.orthonormal.norm_eq_one j).le
      have hEigen : 0 ≤ h.eigenvalues j := state.property.posSemidef.eigenvalues_nonneg j
      rw [Matrix.smul_apply, smul_eq_mul, pureState_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hEigen, norm_mul]
      change h.eigenvalues j * (‖v.ofLp x‖ * ‖star (v.ofLp y)‖) ≤ h.eigenvalues j
      rw [norm_star]
      exact mul_le_of_le_one_right hEigen ((mul_le_of_le_one_right (norm_nonneg _) hv₁).trans hv₀)
    _ = _ := by
      have hs := h.trace_eq_sum_eigenvalues
      rw [state.property.trace_eq_one] at hs
      have ht : ((∑ j, h.eigenvalues j : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]
        exact hs.symm
      exact Complex.ofReal_injective (ht.trans Complex.ofReal_one.symm)

private theorem summable_recorded_entries {A ι : Type*} [Fintype ι] [DecidableEq ι]
    (law : PMF (A × Density ι)) (a : A) (x y : ι) :
    Summable (fun state : Density ι => ((law (a, state)).toReal : ℂ) * state.val x y) := by
  have inject : Function.Injective (Prod.mk a : Density ι → A × Density ι) := fun _ _ h => congrArg Prod.snd h
  refine Summable.of_norm_bounded ((PMF.summable_toReal law).comp_injective inject) fun state => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (density_entry_norm_le_one state x y)

set_option backward.isDefEq.respectTransparency false in
/-- Recording a classical mixture gives the same weighted sum of the recorded matrices. -/
theorem recordedState_coin {A ι : Type*} [DecidableEq A] [Fintype ι] [DecidableEq ι]
    (p : Set.Icc (0 : ℝ) 1) (bad good : PMF (A × Density ι)) :
    PrimitiveCode.recordedState ((PMF.coin p).bind fun z => if z then bad else good) =
      ((1 - (p : ℝ) : ℝ) : ℂ) • PrimitiveCode.recordedState good +
        ((p : ℝ) : ℂ) • PrimitiveCode.recordedState bad := by
  classical
  ext x y
  by_cases h : x.1 = y.1
  · simp only [PrimitiveCode.recordedState, Matrix.of_apply, h, ite_true, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hm (state : Density ι) :
        ((((PMF.coin p).bind fun z => if z then bad else good) (y.1, state)).toReal : ℂ) * state.val x.2 y.2 =
          ((1 - (p : ℝ) : ℝ) : ℂ) * (((good (y.1, state)).toReal : ℂ) * state.val x.2 y.2) +
          ((p : ℝ) : ℂ) * (((bad (y.1, state)).toReal : ℂ) * state.val x.2 y.2) := by
      rw [PMF.bind_bool_apply]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, PMF.coin_apply_toReal, PMF.coin_apply_toReal]
      simp only [ite_true]
      push_cast
      ring
    refine (tsum_congr hm).trans ?_
    rw [Summable.tsum_add ((summable_recorded_entries good y.1 x.2 y.2).mul_left _)
          ((summable_recorded_entries bad y.1 x.2 y.2).mul_left _), tsum_mul_left, tsum_mul_left]
  · simp [PrimitiveCode.recordedState, h]

/-- The exact phase ensemble survives a further coin mixture with at most the added bad weight. -/
theorem phaseMixture_coin {order : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (good bad : PMF (Option (ZMod order) × Density (QWord 1))) (actor : ZMod order) (target tol err : ℝ)
    (h : PhaseMixture good actor target tol err) :
    PhaseMixture ((PMF.coin p).bind fun z => if z then bad else good) actor target tol (err + (p : ℝ)) := by
  obtain ⟨e, ensemble, residual, he₀, he₁, he, heValid, heq⟩ := h
  let weight : ℝ := (p : ℝ) + (1 - (p : ℝ)) * e
  have hp₀ := p.property.1
  have hp₁ := p.property.2
  have hweight : (p : ℝ) ≤ weight := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp₁) he₀)
  have hcomplement : 1 - weight = (1 - (p : ℝ)) * (1 - e) := by dsimp only [weight]; ring
  have hw₀ : 0 ≤ weight := hp₀.trans hweight
  have hw₁ : weight ≤ 1 := by
    apply sub_nonneg.mp
    rw [hcomplement]
    exact mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr he₁)
  let normBad : Set.Icc (0 : ℝ) 1 := ⟨(p : ℝ) / weight, div_nonneg hp₀ hw₀, by
    by_cases hz : weight = 0
    · simp [hz]
    · exact (div_le_one (lt_of_le_of_ne hw₀ (Ne.symm hz))).mpr hweight⟩
  have hnew : weight * (normBad : ℝ) = (p : ℝ) := by
    by_cases hz : weight = 0
    · have hpz : (p : ℝ) = 0 := le_antisymm (hweight.trans_eq hz) hp₀
      rw [hz, hpz, zero_mul]
    · change weight * ((p : ℝ) / weight) = (p : ℝ)
      field_simp
  have hrest : weight * (1 - (normBad : ℝ)) = (1 - (p : ℝ)) * e := by
    rw [mul_sub, mul_one, hnew]
    dsimp only [weight]
    ring
  refine ⟨weight, ensemble, (PMF.coin normBad).bind fun z => if z then bad else residual,
    hw₀, hw₁, ?_, heValid, ?_⟩
  · have hpE := mul_nonneg hp₀ he₀
    dsimp only [weight]
    nlinarith only [he, hpE]
  · rw [recordedState_coin, heq, recordedState_coin, smul_add, smul_smul, smul_smul,
      smul_add, smul_smul, smul_smul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← hcomplement, ← hrest, hnew, add_assoc]

/-- The full-record marginal used by `runQubitOutput` factors through the controller record. -/
theorem runQubitOutput_eq_runController_map {b n : ℕ} {A : Type} (D : GroupAction b)
    (schedule : FixedSchedule b D.pointBits) (prog : P2.Program b D.pointBits n (Option A))
    (wire : Fin n) (ρ : Density (QWord n)) :
    runQubitOutput D schedule prog wire ρ =
      (G.Program.runController D schedule prog ρ).map fun (_, result, final) =>
        (result, if result.isSome then retainQubit wire final else Density.basis (fun _ => false)) := by
  rw [runQubitOutput, G.Program.runController, PMF.map_comp]
  rfl

/-- In Phase, installing fresh coherent-action tapes adds their per-call error allowance to
any mixture bound proved for the exact run. -/
theorem phaseMixture_of_tapes {b n : ℕ} (F : ActionFamily) (D : GroupAction b)
    (valid : F.ValidDescription D) (hcoh : CohBound F.coh (F.tapeBits b) D)
    (prog : P2.Program b D.pointBits n (Option D.Group)) (ρ : Density (QWord n)) (wire : Fin n)
    (M : ℕ) (honly : G.Program.OnlyAction prog) (hM : prog.maxOperations true ≤ M)
    (hs : prog.SupportedCalls D.toGroupAction ρ) (actor : D.Group) (target tol err : ℝ)
    (h : PhaseMixture (runQubitOutput D .exact prog wire ρ) actor target tol err) :
    PhaseMixture (runQubitOutput D (FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)) prog wire ρ)
      actor target tol (err + (M : ℝ) * actionError b) := by
  obtain ⟨p, bad, hweight, hlaw⟩ := Lib.GSetup.controller_coin_of_coh F D valid hcoh prog ρ M honly hM hs
  let forget : (List Bool × Option D.Group × Density (QWord n)) → Option D.Group × Density (QWord 1) :=
    fun (_, header, state) => (header, if header.isSome then retainQubit wire state else Density.basis (fun _ => false))
  rw [runQubitOutput_eq_runController_map] at h ⊢
  change PhaseMixture ((G.Program.runController D _ prog ρ).map forget) _ _ _ _
  rw [hlaw, PMF.map_bind]
  have he (z : Bool) : PMF.map forget (if z then bad else G.Program.runController D .exact prog ρ) =
      if z then bad.map forget else (G.Program.runController D .exact prog ρ).map forget := by cases z <;> rfl
  simp_rw [he]
  obtain ⟨error, good, residual, h₀, h₁, herror, hphase, hRecorded⟩ := phaseMixture_coin p
    ((G.Program.runController D .exact prog ρ).map forget) (bad.map forget) actor target tol err h
  exact ⟨error, good, residual, h₀, h₁, herror.trans (add_le_add_right hweight err), hphase, hRecorded⟩

end LevelledHE.Lib.GTransition

end
