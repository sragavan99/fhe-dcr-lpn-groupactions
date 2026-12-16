module

public import LevelledHE.Lib.GTransition.Fusion
public import LevelledHE.Lib.GTransition.Concentration
public import CslibFrontier.Foundations.Quantum.Fourier

@[expose] public section

namespace LevelledHE.Lib.GTransition

open Cslib.Probability Cslib.Quantum Matrix
open P2 (QWord groupTurns turnPhase equatorialDensity fusionSign)

theorem stdAddChar_eq_turnPhase {order : ℕ} [NeZero order] (g : ZMod order) :
    ZMod.stdAddChar g = turnPhase (groupTurns g) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp]
  rfl

/-- In Phase the accumulator phase can be tracked by a group residue on every fusion,
using the canonical phase representative of that residue after each update. -/
theorem equatorialDensity_groupTurns_fusion {order : ℕ} [NeZero order]
    (current label shift : ZMod order) (sign : Bool) :
    equatorialDensity (groupTurns current + fusionSign sign (groupTurns (label * shift))) =
      equatorialDensity (groupTurns (current + fusionSign sign label * shift)) := by
  apply equatorialDensity_turnPhase_congr
  rw [turnPhase_add, ← stdAddChar_eq_turnPhase, ← stdAddChar_eq_turnPhase, AddChar.map_add_eq_mul]
  congr 1
  cases sign
  · exact (stdAddChar_eq_turnPhase _).symm
  · simp only [fusionSign, ite_true, neg_mul, turnPhase_neg, ← stdAddChar_eq_turnPhase, Complex.star_def,
      AddChar.map_neg_eq_conj]

/-- A point measurement retains the two actors associated with the same target point. -/
noncomputable def trialPointVector {order : ℕ} (reference shift : ZMod order) :
    ZMod order × QWord 1 → ℂ := fun x =>
  if x.1 = reference - (if x.2 0 then shift else 0) then ((Real.sqrt 2)⁻¹ : ℝ) else 0

private theorem qftAdjoint_entry {order : ℕ} [NeZero order] (label actor : ZMod order) :
    (star (qft order)).val label actor = ((Real.sqrt order)⁻¹ : ℝ) * ZMod.stdAddChar (-(actor * label)) := by
  rw [Unitary.coe_star, star_apply, qft_apply, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  exact mul_comm _ _

/-- In the Fourier basis, the actor's reference point contributes only a global phase to
each label. The dependence on the retained bit gives the phase of its equatorial qubit. -/
theorem trialPointVector_fourier {order : ℕ} [NeZero order]
    (reference shift label : ZMod order) (word : QWord 1) :
    ((onFirst (κ := QWord 1) (star (qft order))).val *ᵥ trialPointVector reference shift) (label, word) =
      (((Real.sqrt order)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (-(reference * label)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseAmplitude (groupTurns (label * shift)) (word 0)) := by
  classical
  let actor := reference - (if word 0 then shift else 0)
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [onFirst_apply]
  have hsum (g : ZMod order) :
      (∑ w : QWord 1, (star (qft order)).val label g *
          (if word = w then 1 else 0) * trialPointVector reference shift (g, w)) =
        (star (qft order)).val label g * trialPointVector reference shift (g, word) := by
    rw [Finset.sum_eq_single word]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · simp
  simp_rw [hsum]
  rw [Finset.sum_eq_single actor]
  · rw [qftAdjoint_entry]
    have hpoint : trialPointVector reference shift (actor, word) = ((Real.sqrt 2)⁻¹ : ℝ) := by
      exact ite_eq_left rfl
    rw [hpoint]
    cases h : word 0
    · simp [actor, h, phaseAmplitude]
    · simp only [actor, h, ite_true, phaseAmplitude]
      rw [show -((reference - shift) * label) = -(reference * label) + label * shift by ring,
        AddChar.map_add_eq_mul, stdAddChar_eq_turnPhase (label * shift)]
      ring
  · intro g _ hg
    have he : trialPointVector reference shift (g, word) = 0 := ite_eq_right hg
    rw [he, mul_zero]
  · simp

/-- Multiplying a Fourier component by the product of its test amplitudes scales its
qubit block by the squared norm of those amplitudes. Tracing out the Fourier label
deletes all cross terms. -/
theorem trialFourier_weighted_partialTrace {order : ℕ} [NeZero order]
    (reference shift : ZMod order) (weight : ZMod order → ℂ) :
    let amplitudes := (onFirst (κ := QWord 1) (star (qft order))).val *ᵥ trialPointVector reference shift
    partialTraceLeft (pureState (WithLp.toLp 2 fun x : ZMod order × QWord 1 => weight x.1 * amplitudes x)) =
      ∑ label : ZMod order, (((order : ℂ)⁻¹ * (weight label * star (weight label)))) •
        (equatorialDensity (groupTurns (label * shift))).val := by
  classical
  dsimp only
  ext x y
  rw [partialTraceLeft_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun label _ => ?_
  have hchar :
      ZMod.stdAddChar (-(reference * label)) * star (ZMod.stdAddChar (-(reference * label))) = 1 := by
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  have hhalf :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    simpa only [Complex.star_def, Complex.conj_ofReal, Nat.cast_ofNat] using sqrt_inv_mul_sqrt_inv 2
  have horder :
      (((Real.sqrt order)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt order)⁻¹ : ℝ) : ℂ) = (order : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, sqrt_inv_mul_sqrt_inv order]
  rw [pureState_apply, Matrix.smul_apply, smul_eq_mul, equatorialDensity_entry]
  change (weight label * ((onFirst (κ := QWord 1) (star (qft order))).val *ᵥ
      trialPointVector reference shift) (label, x)) *
    star (weight label * ((onFirst (κ := QWord 1) (star (qft order))).val *ᵥ
      trialPointVector reference shift) (label, y)) = _
  rw [trialPointVector_fourier, trialPointVector_fourier]
  let n : ℂ := ((Real.sqrt order)⁻¹ : ℝ)
  let h : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let c := ZMod.stdAddChar (-(reference * label))
  let a := weight label
  let vx := phaseAmplitude (groupTurns (label * shift)) (x 0)
  let vy := phaseAmplitude (groupTurns (label * shift)) (y 0)
  change a * (n * c * (h * vx)) * star (a * (n * c * (h * vy))) = _
  calc
    _ = (n * star n) * (c * star c) * (h * star h) * (a * star a) * (vx * star vy) := by
      simp only [star_mul]
      ring
    _ = _ := by
      rw [show n * star n = _ from horder, show c * star c = 1 from hchar,
        show h * star h = _ from hhalf]
      simp only [mul_one, div_eq_mul_inv, a, vx, vy]
      ring


/-- Subtracting a group element on the basis words multiplies the corresponding Fourier
column by the positive character of that element. -/
theorem qft_translation_eigenvector {order : ℕ} [NeZero order] (actor label offset : ZMod order) :
    (qft order).val (actor + offset) label =
      turnPhase (groupTurns (label * offset)) * (qft order).val actor label := by
  rw [qft_apply, qft_apply, add_mul, AddChar.map_add_eq_mul, mul_comm offset label,
    stdAddChar_eq_turnPhase (label * offset)]
  ring

/-- For a hidden-shift pair, the measured point singles out one actor for each value of
the retained bit, and the second actor is the first minus the shift. -/
theorem pointTrial_matching_actor {b : ℕ} (D : G.GroupAction b) (pair : P2.PointPair D.Point)
    (shift reference actor : D.Group) (bit : Bool) (hidden : G.HasHiddenShift D pair shift) :
    D.act actor (if bit then pair.2 else pair.1) = D.act reference pair.1 ↔
      actor = reference - (if bit then shift else 0) := by
  cases bit
  · simp only [Bool.false_eq_true, ite_false, sub_zero]
    exact (D.act_bijective pair.1).injective.eq_iff
  · simp only [ite_true]
    rw [← hidden, D.act_add, (D.act_bijective pair.1).injective.eq_iff, eq_sub_iff_add_eq]

/-- A Hadamard test multiplies the translation eigenvector by the corresponding signed
sum of the two control amplitudes. The sine test first rotates the active branch by `-i`. -/
noncomputable def labelTestAmplitude (φ : ℝ) (sine bit : Bool) : ℂ :=
  (1 + (if bit then -1 else 1) * (if sine then -Complex.I else 1) * turnPhase φ) / 2

/-- The tests' scalar amplitudes give exactly the independent-test outcome probabilities
used by the label estimator. -/
theorem labelTestAmplitude_probability (φ : ℝ) (sine bit : Bool) :
    ‖labelTestAmplitude φ sine bit‖ ^ 2 = (G.labelTestLaw φ sine bit).toReal := by
  let angle := 2 * Real.pi * φ
  have hcos : -1 ≤ Real.cos angle ∧ Real.cos angle ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hsin : -1 ≤ Real.sin angle ∧ Real.sin angle ≤ 1 :=
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hsquare := Real.sin_sq_add_cos_sq angle
  rw [Complex.sq_norm, G.labelTestLaw, PMF.ofFintype_apply]
  cases sine <;> cases bit <;>
    simp only [labelTestAmplitude, turnPhase, ← show angle = 2 * Real.pi * φ from rfl,
      Bool.false_eq_true, ite_false, ite_true, mul_one, one_mul] <;>
    rw [ENNReal.toReal_ofReal (by linarith [hcos.1, hcos.2, hsin.1, hsin.2])] <;>
    norm_num [Complex.normSq_div, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
    nlinarith only [hsquare]


/-- The amplitude accumulated on one Fourier component under the complete test record. -/
noncomputable def trialTestWeight {order : ℕ} (b : ℕ) (label : ZMod order)
    (outcomes : Fin (b + 1) × Bool → Fin (G.trialRepetitions b) → Bool) : ℂ :=
  ∏ k : Fin (b + 1) × Bool, ∏ j : Fin (G.trialRepetitions b),
    labelTestAmplitude (G.labelTurns label k.1.val) k.2 (outcomes k j)

/-- The probability of a recorded test sequence at a fixed true label is the product
of the individual Born probabilities. -/
theorem trialTestWeight_probability {order : ℕ} (b : ℕ) (label : ZMod order)
    (outcomes : Fin (b + 1) × Bool → Fin (G.trialRepetitions b) → Bool) :
    ‖trialTestWeight b label outcomes‖ ^ 2 =
      ((PMF.pi fun k : Fin (b + 1) × Bool =>
        PMF.iid (G.labelTestLaw (G.labelTurns label k.1.val) k.2) (G.trialRepetitions b))
        outcomes).toReal := by
  simp only [trialTestWeight, PMF.pi_apply, PMF.iid_apply]
  simp_rw [Complex.norm_prod, ← Finset.prod_pow, labelTestAmplitude_probability, ENNReal.toReal_prod]

/-- After a fixed record of translation tests, each surviving diagonal Fourier block
contributes its conditional record probability times the corresponding trial qubit. -/
theorem trialFourier_testRecord_partialTrace {order : ℕ} [NeZero order] (b : ℕ)
    (reference shift : ZMod order)
    (outcomes : Fin (b + 1) × Bool → Fin (G.trialRepetitions b) → Bool) :
    let amplitudes := (onFirst (κ := QWord 1) (star (qft order))).val *ᵥ trialPointVector reference shift
    let scores (label : ZMod order) := PMF.pi fun k : Fin (b + 1) × Bool =>
      PMF.iid (G.labelTestLaw (G.labelTurns label k.1.val) k.2) (G.trialRepetitions b)
    partialTraceLeft (pureState (WithLp.toLp 2 fun x : ZMod order × QWord 1 =>
      trialTestWeight b x.1 outcomes * amplitudes x)) =
      ∑ label : ZMod order, ((order : ℂ)⁻¹ * ((scores label outcomes).toReal : ℂ)) •
        (equatorialDensity (groupTurns (label * shift))).val := by
  dsimp only
  rw [trialFourier_weighted_partialTrace reference shift (fun label => trialTestWeight b label outcomes)]
  apply Finset.sum_congr rfl
  intro label _
  rw [← trialTestWeight_probability, Complex.sq_norm, Complex.star_def, Complex.mul_conj]

end LevelledHE.Lib.GTransition

end
