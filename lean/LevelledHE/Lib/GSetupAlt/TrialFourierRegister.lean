module

public import LevelledHE.Lib.GSetupAlt.TrialTestPlacement
public import LevelledHE.Lib.GRead.Independent
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open G P2 Cslib.Quantum Matrix
open Lib.GRead (splitPlaced splitPlaced_eq_splitWord outsideWireEquiv)
open Lib.GTransition (labelTestAmplitude trialPointVector trialPointVector_fourier phaseAmplitude
  equatorialDensity_entry)
open scoped Kronecker

/-- The test wires follow the retained trial qubit. -/
def trialTestWires (b : ℕ) : Fin (trialTestQubits b) ↪ Fin (1 + trialTestQubits b) :=
  Fin.natAddEmb 1

def trialRetainedWire (b : ℕ) : Fin (1 + trialTestQubits b) :=
  Fin.castAdd (trialTestQubits b) (0 : Fin 1)

/-- Split the actor and control from the retained trial qubit. -/
def trialReadoutSplit (b : ℕ) :
    QWord (1 + trialTestQubits b) ≃ QWord (trialTestQubits b) × QWord 1 :=
  (splitWord 1 (trialTestQubits b)).trans (Equiv.prodComm (QWord 1) (QWord (trialTestQubits b)))

/-- At the start of the tests the test control and work wires are zero. -/
def trialReadoutWord {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group) :
    QWord (1 + trialTestQubits b) :=
  (trialReadoutSplit b).symm (testWord D.orderUpper.le false actor, fun _ => bit)

private theorem trialWires_disjoint (b : ℕ) (i : Fin 1) (j : Fin (trialTestQubits b)) :
    Fin.castAdd (trialTestQubits b) i ≠ trialTestWires b j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 1 + j.val at hv
  have := i.isLt
  omega

private theorem trialWires_cover (b : ℕ) (k : Fin (1 + trialTestQubits b)) :
    (∃ i : Fin 1, Fin.castAdd (trialTestQubits b) i = k) ∨
      (∃ j, trialTestWires b j = k) := by
  by_cases hk : k.val = 0
  · exact Or.inl ⟨0, Fin.ext hk.symm⟩
  · have := k.isLt
    refine Or.inr ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
    change 1 + (k.val - 1) = k.val
    omega

private theorem trialRetained_oneWire (b : ℕ) :
    oneWire (trialRetainedWire b) = (Fin.castAddEmb (trialTestQubits b) : Fin 1 ↪ _) := by
  ext i
  rw [Fin.eq_zero i]
  rfl

/-- The retained-wire marginal in coordinates with the test register first. -/
noncomputable def trialRetainedMatrix (b : ℕ)
    (M : Matrix (QWord (1 + trialTestQubits b)) (QWord (1 + trialTestQubits b)) ℂ) :
    Matrix (QWord 1) (QWord 1) ℂ :=
  partialTraceLeft (M.submatrix (trialReadoutSplit b).symm (trialReadoutSplit b).symm)

theorem trialRetainedMatrix_density (b : ℕ) (ρ : Density (QWord (1 + trialTestQubits b))) :
    trialRetainedMatrix b ρ.val = (retainQubit (trialRetainedWire b) ρ).val := by
  classical
  let outside : OutsideWires (Fin.castAddEmb (trialTestQubits b) : Fin 1 ↪ _) ≃
      QWord (trialTestQubits b) :=
    Equiv.arrowCongr (outsideWireEquiv _ _ (trialWires_disjoint b) (trialWires_cover b)).symm
      (Equiv.refl Bool)
  have he :
      splitWord 1 (trialTestQubits b) =
        (splitEquiv (Fin.castAddEmb (trialTestQubits b))).trans
          (Equiv.prodCongr (Equiv.refl _) outside) :=
    (splitPlaced_eq_splitWord (trialWires_disjoint b) (trialWires_cover b)).symm
  change trialRetainedMatrix b ρ.val =
    ((ρ.reindex (splitEquiv (oneWire (trialRetainedWire b))).symm).discardSecond).val
  rw [trialRetained_oneWire]
  ext x y
  simp only [trialRetainedMatrix, Density.discardSecond,
    Density.reindex, partialTraceLeft_apply, partialTraceRight_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv outside.symm _ _ fun w => ?_
  rw [trialReadoutSplit, he]
  rfl

theorem trialRetainedMatrix_smul (b : ℕ) (c : ℂ)
    (M : Matrix (QWord (1 + trialTestQubits b)) (QWord (1 + trialTestQubits b)) ℂ) :
    trialRetainedMatrix b (c • M) = c • trialRetainedMatrix b M := by
  ext x y
  simp only [trialRetainedMatrix, partialTraceLeft_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, Finset.smul_sum]

private theorem placedHadamardTestKraus_readout (b order constant : ℕ) (sine bit : Bool) :
    placedHadamardTestKraus (trialTestWires b) order constant sine bit =
      ((hadamardTestKraus b order constant sine bit) ⊗ₖ (1 : Matrix (QWord 1) (QWord 1) ℂ)).submatrix
        (trialReadoutSplit b) (trialReadoutSplit b) := by
  classical
  let outside : OutsideWires (trialTestWires b) ≃ QWord 1 :=
    Equiv.arrowCongr ((outsideWireEquiv (trialTestWires b) (Fin.castAddEmb (trialTestQubits b))
      (fun i j => (trialWires_disjoint b j i).symm) (fun k => (trialWires_cover b k).symm)).symm)
        (Equiv.refl Bool)
  have he : trialReadoutSplit b = (splitEquiv (trialTestWires b)).trans
      (Equiv.prodCongr (Equiv.refl _) outside) := by
    ext w <;> rfl
  rw [placedHadamardTestKraus_kronecker]
  ext x y
  simp only [he, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply, outside.apply_eq_iff_eq]

variable {b order : ℕ} [NeZero order]

/-- Insert a vector in the Fourier label basis into the padded test register. -/
noncomputable def trialDecode (hb : order ≤ 2 ^ b) (ψ : ZMod order × QWord 1 → ℂ) :
    QWord (1 + trialTestQubits b) → ℂ := fun w =>
  ∑ label, testFourierColumn hb false label (trialReadoutSplit b w).1 *
    ψ (label, (trialReadoutSplit b w).2)

/-- On an entangled vector the test multiplies the Fourier coefficients while leaving
each coefficient's retained-qubit coordinate alone. -/
theorem placedHadamardTestKraus_trialDecode (hb : order ≤ 2 ^ b) (constant : ℕ)
    (sine bit : Bool) (ψ : ZMod order × QWord 1 → ℂ) :
    placedHadamardTestKraus (trialTestWires b) order constant sine bit *ᵥ trialDecode hb ψ =
      trialDecode hb (fun p =>
        labelTestAmplitude (groupTurns (p.1 * (constant : ZMod order))) sine bit * ψ p) := by
  rw [placedHadamardTestKraus_readout, submatrix_mulVec_equiv]
  funext w
  change (_ *ᵥ (trialDecode hb ψ ∘ (trialReadoutSplit b).symm)) (trialReadoutSplit b w) = _
  rw [kronecker_one_mulVec_apply]
  have h (x : QWord 1) :
      (fun y => (trialDecode hb ψ ∘ (trialReadoutSplit b).symm) (y, x)) =
        ∑ label, ψ (label, x) • testFourierColumn hb false label := by
    funext y
    simp only [Function.comp_apply, trialDecode, Equiv.apply_symm_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [h, mulVec_sum]
  simp only [mulVec_smul, hadamardTestKraus_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    trialDecode]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private noncomputable def testEncodingMatrix (hb : order ≤ 2 ^ b) :
    Matrix (QWord (trialTestQubits b)) (ZMod order) ℂ := by
  classical
  exact Matrix.of fun w a => if w = testWord hb false a then 1 else 0

private theorem testEncodingMatrix_isometry (hb : order ≤ 2 ^ b) :
    (testEncodingMatrix hb)ᴴ * testEncodingMatrix hb = 1 := by
  classical
  ext a a'
  simp only [testEncodingMatrix, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (testWord hb false a)]
  · have he : testWord hb false a = testWord hb false a' ↔ a = a' :=
      (testWord_injective hb false).eq_iff
    simp [he, Matrix.one_apply]
  · intro w _ hw
    simp [hw]
  · simp

private noncomputable def testFourierMatrix (hb : order ≤ 2 ^ b) :
    Matrix (QWord (trialTestQubits b)) (ZMod order) ℂ :=
  testEncodingMatrix hb * (qft order).val

private theorem testFourierMatrix_apply (hb : order ≤ 2 ^ b)
    (w : QWord (trialTestQubits b)) (label : ZMod order) :
    testFourierMatrix hb w label = testFourierColumn hb false label w := by
  classical
  simp only [testFourierMatrix, testEncodingMatrix, Matrix.mul_apply, Matrix.of_apply,
    testFourierColumn, ite_mul, one_mul, zero_mul]

private theorem qft_star_mul_self :
    (star (qft order)).val * (qft order).val = 1 := by
  rw [Unitary.coe_star]
  exact (Unitary.mem_iff.mp (qft order).property).1

private theorem qft_mul_star_self :
    (qft order).val * (star (qft order)).val = 1 := by
  rw [Unitary.coe_star]
  exact (Unitary.mem_iff.mp (qft order).property).2

private theorem testFourierMatrix_isometry (hb : order ≤ 2 ^ b) :
    (testFourierMatrix hb)ᴴ * testFourierMatrix hb = 1 := by
  unfold testFourierMatrix
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((testEncodingMatrix hb)ᴴ),
    testEncodingMatrix_isometry, Matrix.one_mul, ← star_eq_conjTranspose, ← Unitary.coe_star,
    qft_star_mul_self]

private theorem trialDecode_eq_mulVec (hb : order ≤ 2 ^ b)
    (ψ : ZMod order × QWord 1 → ℂ) (w : QWord (1 + trialTestQubits b)) :
    trialDecode hb ψ w =
      (testFourierMatrix hb *ᵥ fun label => ψ (label, (trialReadoutSplit b w).2))
        (trialReadoutSplit b w).1 := by
  simp only [trialDecode, mulVec, dotProduct, testFourierMatrix_apply]

/-- Tracing out the encoded Fourier register retains the diagonal Fourier blocks. -/
theorem trialRetainedMatrix_trialDecode (hb : order ≤ 2 ^ b) (ψ : ZMod order × QWord 1 → ℂ) :
    trialRetainedMatrix b (pureState (WithLp.toLp 2 (trialDecode hb ψ))) =
      ∑ label, pureState (WithLp.toLp 2 fun x => ψ (label, x)) := by
  classical
  ext x y
  simp only [trialRetainedMatrix, partialTraceLeft_apply, Matrix.submatrix_apply,
    pureState_apply, Matrix.sum_apply, trialDecode_eq_mulVec, Equiv.apply_symm_apply]
  let F := testFourierMatrix hb
  let u := fun label => ψ (label, x)
  let v := fun label => ψ (label, y)
  change (∑ w, (F *ᵥ u) w * star ((F *ᵥ v) w)) = ∑ label, u label * star (v label)
  simp_rw [mul_comm (_ : ℂ) (star (_ : ℂ))]
  change star (F *ᵥ v) ⬝ᵥ (F *ᵥ u) = star v ⬝ᵥ u
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, testFourierMatrix_isometry, vecMul_one]

/-- The two-point postmeasurement vector expressed in the Fourier label basis. -/
noncomputable def trialInputAmplitudes (reference shift : ZMod order) : ZMod order × QWord 1 → ℂ :=
  (onFirst (κ := QWord 1) (star (qft order))).val *ᵥ trialPointVector reference shift

private theorem trialInputAmplitudes_eq_mulVec (reference shift label : ZMod order) (x : QWord 1) :
    trialInputAmplitudes reference shift (label, x) =
      ((star (qft order)).val *ᵥ fun a => trialPointVector reference shift (a, x)) label := by
  rw [trialInputAmplitudes, coe_onFirst, kronecker_one_mulVec_apply]

private theorem trialReadoutWord_iff {b : ℕ} (D : G.GroupAction b) (bit : Bool) (a : D.Group)
    (w : QWord (1 + trialTestQubits b)) :
    w = trialReadoutWord D bit a ↔
      (trialReadoutSplit b w).1 = testWord D.orderUpper.le false a ∧
        (trialReadoutSplit b w).2 0 = bit := by
  rw [trialReadoutWord, Equiv.eq_symm_apply, Prod.ext_iff]
  have h : (trialReadoutSplit b w).2 = (fun _ => bit) ↔ (trialReadoutSplit b w).2 0 = bit :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  exact and_congr_right (fun _ => h)

private theorem trialDecode_trialInputAmplitudes {b : ℕ} (D : G.GroupAction b)
    (reference shift : D.Group) (w : QWord (1 + trialTestQubits b)) :
    trialDecode D.orderUpper.le (trialInputAmplitudes reference shift) w =
      if w = trialReadoutWord D false reference ∨ w = trialReadoutWord D true (reference - shift)
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  classical
  let x := (trialReadoutSplit b w).2
  let y := (trialReadoutSplit b w).1
  let a := reference - (if x 0 then shift else 0)
  rw [trialDecode_eq_mulVec]
  change (testFourierMatrix D.orderUpper.le *ᵥ (fun label => trialInputAmplitudes reference shift
    (label, x))) y = _
  simp_rw [trialInputAmplitudes_eq_mulVec]
  rw [mulVec_mulVec, testFourierMatrix, Matrix.mul_assoc, qft_mul_star_self, Matrix.mul_one]
  change (∑ g, testEncodingMatrix D.orderUpper.le y g * trialPointVector reference shift (g, x)) = _
  rw [Finset.sum_eq_single a]
  · have he : (y = testWord D.orderUpper.le false a) ↔
        w = trialReadoutWord D false reference ∨ w = trialReadoutWord D true (reference - shift) := by
      rw [trialReadoutWord_iff, trialReadoutWord_iff]
      change _ ↔ (_ ∧ x 0 = false) ∨ (_ ∧ x 0 = true)
      cases h : x 0 <;> simp [h, a, y]
    simp only [testEncodingMatrix, Matrix.of_apply, trialPointVector, a, ite_true, he,
      ite_mul, one_mul, zero_mul]
  · intro g _ hg
    have hz : trialPointVector reference shift (g, x) = 0 := ite_eq_right hg
    rw [hz, mul_zero]
  · simp

/-- The exact two-point input of the tests is the encoding of the trial's Fourier amplitudes. -/
theorem trialDecode_input_density {b : ℕ} (D : G.GroupAction b) (reference shift : D.Group)
    (ρ : Density (QWord (1 + trialTestQubits b)))
    (hρ : ∀ x y,
      ρ.val x y = if (x = trialReadoutWord D false reference ∨ x = trialReadoutWord D true (reference - shift)) ∧
        (y = trialReadoutWord D false reference ∨ y = trialReadoutWord D true (reference - shift))
        then 1 / 2 else 0) :
    ρ.val = pureState (WithLp.toLp 2 (trialDecode D.orderUpper.le (trialInputAmplitudes reference shift))) := by
  classical
  ext x y
  rw [hρ, pureState_apply]
  change _ = trialDecode D.orderUpper.le (trialInputAmplitudes reference shift) x *
    star (trialDecode D.orderUpper.le (trialInputAmplitudes reference shift) y)
  rw [trialDecode_trialInputAmplitudes, trialDecode_trialInputAmplitudes]
  let supports (w : QWord (1 + trialTestQubits b)) :=
    w = trialReadoutWord D false reference ∨ w = trialReadoutWord D true (reference - shift)
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  change (if supports x ∧ supports y then (1 : ℂ) / 2 else 0) =
    (if supports x then c else 0) * star (if supports y then c else 0)
  have hhalf : c * star c = 1 / 2 := by
    dsimp only [c]
    rw [Complex.star_def, Complex.conj_ofReal]
    simpa only [Nat.cast_ofNat, one_div] using sqrt_inv_mul_sqrt_inv 2
  by_cases hx : supports x
  · by_cases hy : supports y
    · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hx, ite_eq_left hy, hhalf]
    · simp [hx, hy]
  · simp [hx]

/-- Each Fourier diagonal at the start of the tests has weight the reciprocal of the order. -/
theorem trialInputAmplitudes_block (reference shift label : ZMod order) :
    pureState (WithLp.toLp 2 fun x => trialInputAmplitudes reference shift (label, x)) =
      (order : ℂ)⁻¹ • (equatorialDensity (groupTurns (label * shift))).val := by
  ext x y
  rw [pureState_apply, Matrix.smul_apply, smul_eq_mul, equatorialDensity_entry]
  change trialInputAmplitudes reference shift (label, x) *
      star (trialInputAmplitudes reference shift (label, y)) = _
  simp only [trialInputAmplitudes, trialPointVector_fourier]
  let n : ℂ := ((Real.sqrt order)⁻¹ : ℝ)
  let h : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let c := ZMod.stdAddChar (-(reference * label))
  let px := phaseAmplitude (groupTurns (label * shift)) (x 0)
  let py := phaseAmplitude (groupTurns (label * shift)) (y 0)
  have hn : n * star n = (order : ℂ)⁻¹ := by
    dsimp only [n]
    rw [Complex.star_def, Complex.conj_ofReal, sqrt_inv_mul_sqrt_inv order]
  have hh : h * star h = 1 / 2 := by
    dsimp only [h]
    rw [Complex.star_def, Complex.conj_ofReal]
    simpa only [Nat.cast_ofNat, one_div] using sqrt_inv_mul_sqrt_inv 2
  have hc : c * star c = 1 := by
    dsimp only [c]
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  change n * c * (h * px) * star (n * c * (h * py)) = (order : ℂ)⁻¹ * (px * star py / 2)
  calc
    _ = (n * star n) * (c * star c) * (h * star h) * (px * star py) := by
      simp only [star_mul]
      ring
    _ = _ := by rw [hn, hc, hh]; ring

end LevelledHE.Lib.GSetupAlt

end
