module

public import LevelledHE.Lib.GRead.LaneLaw
public import LevelledHE.Lib.GTransition.Fusion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace LevelledHE.Lib.GRead

open G P2 Cslib Cslib.Probability Cslib.Quantum Lib.GTransition Matrix
open scoped ENNReal

private theorem place_one (U : Gate 1) : place (oneWire (0 : Fin 1)) U = U := by
  apply Subtype.ext
  ext y x
  rw [place_apply, ite_eq_left]
  · have hr (w : QWord 1) : w ∘ oneWire 0 = w := by
      funext i
      exact congrArg w (Subsingleton.elim _ _)
    rw [hr, hr]
  · intro j h
    exact (h ⟨0, Subsingleton.elim _ _⟩).elim

private theorem amp_add (φ ψ : ℝ) (b : Bool) :
    phaseAmplitude (φ + ψ) b = phaseAmplitude φ b * phaseAmplitude ψ b := by
  cases b
  · simp [phaseAmplitude]
  · simp only [phaseAmplitude, ↓reduceIte, turnPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private theorem phaseT_diagonal :
    Gate.phaseT.val = diagonal (fun w : QWord 1 => phaseAmplitude (1 / 8) (w 0)) := by
  ext x y
  rw [Gate.phaseT_apply, diagonal_apply]
  have h : x = y ↔ x 0 = y 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  by_cases hx : x 0 = y 0
  · rw [ite_eq_left hx, ite_eq_left (h.mpr hx), hx]
    cases y 0
    · rfl
    · simp only [phaseAmplitude, ↓reduceIte, turnPhase]
      congr 1
      push_cast
      ring
  · rw [ite_eq_right hx, ite_eq_right (fun he => hx (h.mp he))]

private theorem phaseT_apply_equatorial (φ : ℝ) :
    (equatorialDensity φ).applyUnitary Gate.phaseT = equatorialDensity (φ + 1 / 8) := by
  apply Subtype.ext
  ext x y
  change (Gate.phaseT.val * (equatorialDensity φ).val * star Gate.phaseT.val) x y = _
  rw [phaseT_diagonal, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, equatorialDensity_entry, equatorialDensity_entry, amp_add, amp_add, star_mul]
  change phaseAmplitude (1 / 8) (x 0) * _ * star (phaseAmplitude (1 / 8) (y 0)) = _
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem runQuarterTurn_core (p : Grid) (D : G.GroupAction p.b) (φ : ℝ) (ticks : List ℕ) :
    let prog : P2.Program p.b D.pointBits 1 Bool := do
      ticks.forM fun _ => P2.Program.applyGate (.t 0) (show 0 < 1 by decide)
      P2.Program.applyGate (.h 0) (show 0 < 1 by decide)
      P2.Program.measureBit 0
    runResult D.coherentGate .exact prog (equatorialDensity φ) =
      ((equatorialDensity (φ + (ticks.length : ℝ) / 8)).applyUnitary Gate.hadamard).measure (fun w => w 0) := by
  induction ticks generalizing φ with
  | nil =>
    change runResult D.coherentGate .exact (.gate (.h 0) _ (.measure 0 .done)) (equatorialDensity φ) = _
    simp only [List.length_nil, Nat.cast_zero, zero_div, add_zero]
    unfold runResult
    rw [G.Program.runJointFrom.eq_def]
    change ((G.Program.runJointFrom _ _ (.measure 0 .done)
      ((equatorialDensity φ).applyUnitary (place (oneWire 0) Gate.hadamard)) [] []).map _) = _
    rw [place_one, G.Program.runJointFrom.eq_def, PMF.map_bind]
    symm
    conv_lhs => rw [← PMF.bind_pure (((equatorialDensity φ).applyUnitary Gate.hadamard).measure (fun w => w 0))]
    congr 1
    funext x
    rcases x with ⟨b, ρ⟩
    simp only [G.Program.runJointFrom.eq_def, PMF.pure_map]
  | cons head tail ih =>
    change runResult D.coherentGate .exact (.gate (.t 0) _ _) (equatorialDensity φ) = _
    unfold runResult
    rw [G.Program.runJointFrom.eq_def]
    change runResult _ _ _ ((equatorialDensity φ).applyUnitary (place (oneWire 0) Gate.phaseT)) = _
    rw [place_one, phaseT_apply_equatorial]
    simp only [P2.Program.bind]
    refine (ih _).trans ?_
    have h : φ + 1 / 8 + (tail.length : ℝ) / 8 = φ + ((head :: tail).length : ℝ) / 8 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [h]

private theorem measure_fst (ρ : Density (QWord 1)) :
    (ρ.measure (fun w => w 0)).map Prod.fst =
      (POVM.basis.measureDensity ρ.val ρ.property).map (fun w => w 0) := by
  unfold Density.measure PMF.map
  rw [← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.pure_bindOnSupport, Function.comp_apply, PMF.bindOnSupport_pure]

private theorem sumQubit (F : QWord 1 → ℂ) :
    ∑ w, F w = F (fun _ => false) + F (fun _ => true) := by
  let e := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e F (F ∘ e.symm) (by simp), Fintype.sum_bool]
  exact add_comm _ _

private theorem star_turnPhase (φ : ℝ) : star (turnPhase φ) = turnPhase (-φ) := by
  unfold turnPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  push_cast
  simp [map_ofNat]

private theorem turnPhase_mul (φ ψ : ℝ) : turnPhase φ * turnPhase ψ = turnPhase (φ + ψ) := by
  simpa only [phaseAmplitude, ↓reduceIte] using (amp_add φ ψ true).symm

private theorem turnPhase_re (φ : ℝ) : (turnPhase φ).re = Real.cos (2 * Real.pi * φ) := by
  simp [turnPhase, Complex.exp_re, Complex.mul_im]

private theorem hadamard_equatorial_diag (φ : ℝ) (b : Bool) :
    (((equatorialDensity φ).applyUnitary Gate.hadamard).val (fun _ => b) (fun _ => b)).re =
      (1 + (if b then -1 else 1) * Real.cos (2 * Real.pi * φ)) / 2 := by
  let h : ℂ := (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hconj : star h = h := by simp [h]
  have hmul : h * h = 1 / 2 := by
    dsimp only [h]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hunit : turnPhase φ * star (turnPhase φ) = 1 := by
    rw [star_turnPhase, turnPhase_mul, add_neg_cancel]
    simp [turnPhase]
  change ((Gate.hadamard.val * (equatorialDensity φ).val * star Gate.hadamard.val)
    (fun _ => b) (fun _ => b)).re = _
  rw [Matrix.mul_apply, sumQubit]
  simp only [Matrix.mul_apply, sumQubit, Matrix.star_apply, Gate.hadamard_apply, equatorialDensity_entry]
  replace hconj : star (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = h := hconj
  have heq : (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = h := rfl
  let B : ℂ := 1 + (if b then -1 else 1) * (turnPhase φ + star (turnPhase φ)) / 2
  have hB : (B / 2).re = (1 + (if b then -1 else 1) * Real.cos (2 * Real.pi * φ)) / 2 := by
    cases b <;> simp [B, Complex.div_ofNat_re, Complex.add_re, turnPhase_re]
  rw [← hB]
  apply congrArg Complex.re
  cases b <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
      phaseAmplitude, one_mul, mul_one, star_one, heq, star_mul, star_neg, show star h = h from hconj, hunit, B]
  · linear_combination (1 + (turnPhase φ + star (turnPhase φ)) / 2) * hmul
  · linear_combination (1 - (turnPhase φ + star (turnPhase φ)) / 2) * hmul

set_option backward.isDefEq.respectTransparency false in
/-- Conditional on the classical angle, the measured bit has a cosine law in turns. -/
theorem quarterTurnLaw_apply (p : Grid) (D : G.GroupAction p.b) (φ : ℝ) (theta : Fin 4) (b : Bool) :
    (quarterTurnLaw p D (equatorialDensity φ) theta b).toReal =
      (1 + (if b then -1 else 1) * Real.cos (2 * Real.pi * (φ - (theta.val : ℝ) / 4))) / 2 := by
  unfold quarterTurnLaw quarterTurnMeasurement
  change ((runResult D.coherentGate .exact (do
    (List.range (6 * theta.val % 8)).forM fun _ => P2.Program.applyGate (.t 0) (show 0 < 1 by decide)
    P2.Program.applyGate (.h 0) (show 0 < 1 by decide)
    P2.Program.measureBit 0) (equatorialDensity φ)).map Prod.fst b).toReal = _
  rw [runQuarterTurn_core, measure_fst]
  rw [PMF.map_apply, tsum_eq_single (fun _ => b)]
  · rw [ite_eq_left rfl]
    let ρ := (equatorialDensity (φ + ((List.range (6 * theta.val % 8)).length : ℝ) / 8)).applyUnitary
      Gate.hadamard
    rw [POVM.measureDensity_apply]
    change (ENNReal.ofReal (POVM.basis.densityProb ρ.val (fun _ => b))).toReal = _
    rw [ENNReal.toReal_ofReal (POVM.basis.densityProb_nonneg ρ.property.posSemidef _),
      POVM.densityProb_basis]
    dsimp only [ρ]
    rw [hadamard_equatorial_diag, List.length_range]
    have h (t : Fin 4) : ((6 * t.val % 8 : ℕ) : ℝ) / 8 =
        -(t.val : ℝ) / 4 + ((6 * t.val % 8 + 2 * t.val : ℕ) / 8 : ℕ) := by
      fin_cases t <;> norm_num
    rw [h theta]
    have he : 2 * Real.pi * (φ + (-(theta.val : ℝ) / 4 + ↑((6 * theta.val % 8 + 2 * theta.val) / 8))) =
        2 * Real.pi * (φ - (theta.val : ℝ) / 4) +
          (↑((6 * theta.val % 8 + 2 * theta.val) / 8) : ℝ) * (2 * Real.pi) := by ring
    rw [he, Real.cos_add_nat_mul_two_pi]
  · intro y hy
    apply ite_eq_right
    intro h
    exact hy (funext fun i => by rw [Fin.eq_zero i, ← h])

end LevelledHE.Lib.GRead

end
