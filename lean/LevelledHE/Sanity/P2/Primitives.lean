module

public import LevelledHE.Defs.P2.Primitives
public import LevelledHE.Defs.P2.Procedures
public import LevelledHE.Sanity.P2.Quantum
public import LevelledHE.Sanity.P2.Family
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Sanity checks of the three exact primitives

At order four the Fourier coefficient at (1, 1) distinguishes the two signs. At order three
the unused two-bit word checks the extension outside the group subspace. The coherent action
uses a nonzero target to test XOR, and the rotated measurement uses a quarter turn.
-/

@[expose] public section

namespace LevelledHE.Sanity.P2.Primitives

open LevelledHE.P2 Cslib.Quantum Matrix
open LevelledHE.Sanity.P2.Quantum (apply_basis basis_entry hadamard_place_entry measure_basis tensor_basis)
open LevelledHE.Sanity.P2.Family (two)
open scoped Kronecker

section Fourier

abbrev fitFour : 4 ≤ 2 ^ (2 : ℕ) := by decide

abbrev fitThree : 3 ≤ 2 ^ (2 : ℕ) := by decide

abbrev outside : QWord 2 := ![true, true]

private noncomputable def fourierEquiv {N κ : ℕ} [NeZero N] (fit : N ≤ 2 ^ κ) :
    ZMod N ⊕ {w // w ∉ groupBasis fit} ≃ QWord κ := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective (groupEncoding fit) (groupEncoding fit).injective)
    (Equiv.refl {w // w ∉ groupBasis fit})).trans (Equiv.Set.sumCompl (groupBasis fit))

private theorem fourierEquiv_apply_inl {N κ : ℕ} [NeZero N] (fit : N ≤ 2 ^ κ) (j : ZMod N) :
    fourierEquiv fit (Sum.inl j) = groupEncoding fit j := rfl

private theorem fourierEquiv_apply_inr {N κ : ℕ} [NeZero N] (fit : N ≤ 2 ^ κ)
    (w : {w // w ∉ groupBasis fit}) : fourierEquiv fit (Sum.inr w) = w.val := rfl

private theorem fourier_entry {N κ : ℕ} [NeZero N] (fit : N ≤ 2 ^ κ) (j k : ZMod N) :
    (fourierGate fit).val (groupEncoding fit j) (groupEncoding fit k) = (qft N).val j k := by
  classical
  have hj : (fourierEquiv fit).symm (groupEncoding fit j) = Sum.inl j := by
    rw [← fourierEquiv_apply_inl fit j, Equiv.symm_apply_apply]
  have hk : (fourierEquiv fit).symm (groupEncoding fit k) = Sum.inl k := by
    rw [← fourierEquiv_apply_inl fit k, Equiv.symm_apply_apply]
  change (fromBlocks (qft N).val 0 0 1) ((fourierEquiv fit).symm (groupEncoding fit j))
    ((fourierEquiv fit).symm (groupEncoding fit k)) = _
  rw [hj, hk, fromBlocks_apply₁₁]

private theorem fourier_outside_column {N κ : ℕ} [NeZero N] (fit : N ≤ 2 ^ κ)
    (w : QWord κ) (hw : w ∉ groupBasis fit) (z : QWord κ) :
    (fourierGate fit).val z w = if z = w then 1 else 0 := by
  classical
  have hw' : (fourierEquiv fit).symm w = Sum.inr ⟨w, hw⟩ := by
    apply (fourierEquiv fit).injective
    rw [Equiv.apply_symm_apply]
    exact (fourierEquiv_apply_inr fit ⟨w, hw⟩).symm
  change (fromBlocks (qft N).val 0 0 1) ((fourierEquiv fit).symm z)
    ((fourierEquiv fit).symm w) = _
  rw [hw']
  cases hz : (fourierEquiv fit).symm z with
  | inl k =>
    have hne : z ≠ w := fun h => by simp [h, hw'] at hz
    simp [fromBlocks_apply₁₂, hne]
  | inr r =>
    have hiff : r = ⟨w, hw⟩ ↔ z = w := by
      rw [← Sum.inr.injEq, ← hz, ← hw', (fourierEquiv fit).symm.injective.eq_iff]
    simp [fromBlocks_apply₂₂, Matrix.one_apply, hiff]

theorem group_word_order : groupEncoding fitFour 2 = ![false, true] ∧
    wordNat (groupEncoding fitFour 2) = 2 := by decide

theorem three_excludes_unused_word : outside ∉ groupBasis fitThree := by
  rintro ⟨g, hg⟩
  have h : ∀ g : ZMod 3, groupEncoding fitThree g ≠ outside := by decide
  exact h g hg

theorem outside_density_rejected :
    ¬ (Density.basis outside).SupportedOn (groupBasis fitThree) := by
  intro h
  have hzero := h outside outside (Or.inl three_excludes_unused_word)
  simp [basis_entry] at hzero

theorem inside_density_supported :
    (Density.basis (groupEncoding fitThree 2)).SupportedOn (groupBasis fitThree) := by
  intro i j h
  have hin : groupEncoding fitThree 2 ∈ groupBasis fitThree := ⟨2, rfl⟩
  simp only [basis_entry]
  split_ifs with hsame
  · exact (h.elim (hsame.1 ▸ · <| hin) (hsame.2 ▸ · <| hin)).elim
  · rfl

private theorem exp_quarter_turn :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Positive Fourier sign at order four. The opposite sign gives `-I/2`. -/
theorem fourier_sign :
    (fourierGate fitFour).val (groupEncoding fitFour 1) (groupEncoding fitFour 1) =
      Complex.I / 2 := by
  rw [fourier_entry, qft_apply_eq_exp]
  rw [show (1 : ZMod 4).val = 1 by decide]
  push_cast
  rw [show (2 * Real.pi * Complex.I * 1 * 1 / 4 : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    exp_quarter_turn, show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num)
      (by norm_num)).2 (by norm_num)]
  norm_num

theorem fourier_sign_control :
    (fourierGate fitFour).val (groupEncoding fitFour 1) (groupEncoding fitFour 1) ≠
      -Complex.I / 2 := by
  rw [fourier_sign]
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.div_im] at hi

theorem fourier_outside_identity :
    (fourierGate fitThree).val outside outside = 1 ∧
    (fourierGate fitThree).val (groupEncoding fitThree 1) outside = 0 := by
  simp [fourier_outside_column fitThree outside three_excludes_unused_word,
    show groupEncoding fitThree 1 ≠ outside by decide]

theorem fourier_sample_outside :
    fourierSample fitThree (Density.basis (outside, true)) =
      PMF.pure (outside, Density.basis (outside, true)) := by
  rw [fourierSample]
  have hfixed : (Density.basis (outside, true)).applyUnitary (onFirst (fourierGate fitThree)) =
      Density.basis (outside, true) := by
    apply apply_basis
    rintro ⟨z, b⟩
    by_cases hz : z = outside <;> cases b <;>
      simp [onFirst_apply, fourier_outside_column fitThree outside three_excludes_unused_word, hz]
  rw [hfixed, measure_basis]

abbrev fitTwo : 2 ≤ 2 ^ (1 : ℕ) := by decide

private theorem measure_outcome {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (ρ : Density I) (read : I → A) :
    (ρ.measure read).map Prod.fst = (POVM.basis.measureDensity ρ.val ρ.property).map read := by
  rw [Density.measure, PMF.map, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
  simp_rw [PMF.pure_bindOnSupport, Function.comp_apply, PMF.bindOnSupport_pure]

/-- Fourier sampling of zero in the order-two group assigns mass one half to zero. -/
theorem fourier_sample_zero :
    ((fourierSample fitTwo (Density.basis (groupEncoding fitTwo 0, ()))).map Prod.fst)
      (groupEncoding fitTwo 0) = 1 / 2 := by
  classical
  let x : QWord 1 × Unit := (groupEncoding fitTwo 0, ())
  let U := onFirst (κ := Unit) (fourierGate fitTwo)
  let ρ := (Density.basis x).applyUnitary U
  rw [fourierSample, measure_outcome]
  change ((POVM.basis.measureDensity ρ.val ρ.property).map Prod.fst) x.1 = _
  rw [PMF.map_apply, tsum_eq_single x]
  · rw [ite_eq_left rfl, POVM.measureDensity_apply, POVM.densityProb_basis]
    have hleft (i j : QWord 1 × Unit) :
        (U.val * (Density.basis x).val) i j = if j = x then U.val i x else 0 := by
      rw [Matrix.mul_apply]
      by_cases hj : j = x <;> simp [basis_entry, hj]
    have hdiag : ρ.val x x = U.val x x * star (U.val x x) := by
      change (U.val * (Density.basis x).val * star U.val) x x = _
      rw [Matrix.mul_apply]
      simp [hleft, Matrix.star_apply]
    have hentry : U.val x x = (Real.sqrt 2 : ℂ)⁻¹ := by
      change (onFirst (κ := Unit) (fourierGate fitTwo)).val
        (groupEncoding fitTwo 0, ()) (groupEncoding fitTwo 0, ()) = _
      rw [onFirst_apply, fourier_entry, qft_apply_eq_exp]
      simp
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hdiag, hentry, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv, hsq,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp [one_div]
  · intro z hz
    have hne : x.1 ≠ z.1 := fun h => hz (Prod.ext h.symm (Subsingleton.elim _ _))
    simp [hne]

theorem fourier_sample_zero_control :
    ((fourierSample fitTwo (Density.basis (groupEncoding fitTwo 0, ()))).map Prod.fst)
      (groupEncoding fitTwo 0) ≠ 1 := by
  rw [fourier_sample_zero]
  norm_num

private theorem two_basis_iff (word : QWord 2) :
    word ∈ groupBasis two.orderUpper.le ↔ word 1 = false := by
  have enc0 : groupEncoding two.orderUpper.le 0 = (![false, false] : QWord 2) := by decide
  have enc1 : groupEncoding two.orderUpper.le 1 = (![true, false] : QWord 2) := by decide
  constructor
  · rintro ⟨g, rfl⟩
    have hg : g = 0 ∨ g = 1 := (by decide : ∀ g : ZMod 2, g = 0 ∨ g = 1) g
    rcases hg with rfl | rfl <;> simp [enc0, enc1]
  · intro high
    cases low : word 0 with
    | false =>
      refine ⟨0, ?_⟩
      rw [enc0]
      funext j
      fin_cases j
      · exact low.symm
      · exact high.symm
    | true =>
      refine ⟨1, ?_⟩
      rw [enc1]
      funext j
      fin_cases j
      · exact low.symm
      · exact high.symm

private theorem two_qft_entries (a b : ZMod 2) :
    (qft 2).val a b = (if a = 1 ∧ b = 1 then -1 else 1) * (↑((Real.sqrt 2)⁻¹) : ℂ) := by
  have bits : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  have hzero : (0 : ZMod 2).val = 0 := by decide
  have hone : (1 : ZMod 2).val = 1 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;> rw [qft_apply_eq_exp]
  · simp [hzero, Complex.ofReal_inv, div_eq_mul_inv]
  · simp [hzero, Complex.ofReal_inv, div_eq_mul_inv]
  · simp [hzero, Complex.ofReal_inv, div_eq_mul_inv]
  · push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ↑(1 : ZMod 2).val * ↑(1 : ZMod 2).val / 2 =
        (Real.pi : ℂ) * Complex.I by rw [hone]; push_cast; ring, Complex.exp_pi_mul_I]
    simp [div_eq_mul_inv]

private theorem low_group_bit (a : ZMod 2) : groupEncoding two.orderUpper.le a 0 = decide (a = 1) := by
  decide +revert

/-- The order-two Fourier transform agrees with H on the low wire for every supported column. -/
theorem two_fourier_hadamard_column (y x : QWord 2) (hx : x ∈ groupBasis two.orderUpper.le) :
    (fourierGate two.orderUpper.le).val y x =
      ((PaperGate.h 0).matrix (n := 2) (by simp [PaperGate.WellFormed])).val y x := by
  classical
  have off_low : (∀ k : Fin 2, k ≠ 0 → y k = x k) ↔ y 1 = x 1 := by
    refine ⟨fun h => h 1 (by decide), ?_⟩
    intro h k hk
    fin_cases k
    · exact (hk rfl).elim
    · exact h
  simp only [show ((PaperGate.h 0).matrix (n := 2) (by simp [PaperGate.WellFormed])).val y x = _ from
    hadamard_place_entry (0 : Fin 2) y x, off_low, (two_basis_iff x).mp hx]
  obtain ⟨g, rfl⟩ := hx
  by_cases hy : y ∈ groupBasis two.orderUpper.le
  · have high := (two_basis_iff y).mp hy
    obtain ⟨f, rfl⟩ := hy
    rw [ite_eq_left high, fourier_entry, two_qft_entries, low_group_bit, low_group_bit]
    by_cases hf : f = 1 <;> by_cases hg : g = 1 <;> simp [hf, hg]
  · have high : y 1 ≠ false := fun hz => hy ((two_basis_iff y).mpr hz)
    rw [ite_eq_right high]
    have hy' : (fourierEquiv two.orderUpper.le).symm y = Sum.inr ⟨y, hy⟩ := by
      apply (fourierEquiv two.orderUpper.le).injective
      rw [Equiv.apply_symm_apply, fourierEquiv_apply_inr]
    have hg' : (fourierEquiv two.orderUpper.le).symm (groupEncoding two.orderUpper.le g) = Sum.inl g := by
      rw [← fourierEquiv_apply_inl two.orderUpper.le g, Equiv.symm_apply_apply]
    change (fromBlocks (qft 2).val 0 0 1) ((fourierEquiv two.orderUpper.le).symm y)
      ((fourierEquiv two.orderUpper.le).symm (groupEncoding two.orderUpper.le g)) = 0
    rw [hy', hg', fromBlocks_apply₂₁, Matrix.zero_apply]

/-- Equal unitary columns on a density's support induce equal evolutions of that density. -/
theorem apply_eq_on_supported_columns {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (allowed : Set I) (support : ρ.SupportedOn allowed)
    (U V : unitaryGroup I ℂ) (columns : ∀ i j, j ∈ allowed → U.val i j = V.val i j) :
    ρ.applyUnitary U = ρ.applyUnitary V := by
  classical
  have left : U.val * ρ.val = V.val * ρ.val := by
    ext i j
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∈ allowed
    · rw [columns i k h]
    · simp [support k j (Or.inl h)]
  apply Subtype.ext
  change U.val * ρ.val * star U.val = V.val * ρ.val * star V.val
  rw [left]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k ∈ allowed
  · rw [columns j k h]
  · simp [support _ k (Or.inr h)]

/-- The order-two Fourier and low-wire Hadamard produce the same state on the subspace
jointly with any finite reference. -/
theorem two_fourier_hadamard {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Density (QWord 2 × R)) (support : ρ.SupportedOn {x | x.1 ∈ groupBasis two.orderUpper.le}) :
    ρ.applyUnitary (onFirst (fourierGate two.orderUpper.le)) =
      ρ.applyUnitary (onFirst ((PaperGate.h 0).matrix (n := 2) (by simp [PaperGate.WellFormed]))) := by
  apply apply_eq_on_supported_columns ρ _ support
  intro i j hj
  simp [onFirst_apply, two_fourier_hadamard_column _ _ hj]

end Fourier

section Action

abbrev toyGroup (a : ZMod 2) : QWord 2 := groupEncoding two.orderUpper.le a

abbrev toyPoint (a : ZMod 2) : QWord 2 := two.pointEncoding a

abbrev toyTarget : QWord 2 := ![true, false]

abbrev toyChangedTarget : QWord 2 := ![false, true]

private theorem toy_mask (a x : ZMod 2) :
    actionMask two.orderUpper.le two.pointEncoding two.act (toyGroup a) (toyPoint x) =
      toyPoint (a + x) := by
  unfold actionMask
  have ha : ∃ a', toyGroup a' = toyGroup a := ⟨a, rfl⟩
  have hx : ∃ x', toyPoint x' = toyPoint x := ⟨x, rfl⟩
  rw [dite_eq_left ha, dite_eq_left hx,
    (groupEncoding two.orderUpper.le).injective (Classical.choose_spec ha),
    two.pointEncoding.injective (Classical.choose_spec hx)]

set_option backward.isDefEq.respectTransparency false in
theorem action_xor_target :
    coherentActionBasis two.orderUpper.le two.pointEncoding two.act
      (toyGroup 1, toyPoint 0, toyTarget) = (toyGroup 1, toyPoint 0, toyChangedTarget) := by
  change (toyGroup 1, toyPoint 0, fun i => toyTarget i ^^ actionMask two.orderUpper.le
    two.pointEncoding two.act (toyGroup 1) (toyPoint 0) i) = _
  rw [toy_mask]
  decide

theorem action_target_control :
    coherentActionBasis two.orderUpper.le two.pointEncoding two.act
      (toyGroup 1, toyPoint 0, toyTarget) ≠ (toyGroup 1, toyPoint 0, toyPoint 1) := by
  rw [action_xor_target]
  decide

theorem action_point_support :
    toyPoint 0 ∈ pointBasis two.pointEncoding ∧
      toyTarget ∉ pointBasis two.pointEncoding := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hb := congrFun hx 1
  change true = false at hb
  cases hb

theorem coherent_word_split :
    coherentBasisEquiv 2 2 ![true, false, false, true, true, false] =
      (toyGroup 1, toyPoint 0, toyTarget) := by decide

theorem coherent_word_supported :
    ![true, false, false, true, true, false] ∈
      coherentBasis two.orderUpper.le two.pointEncoding := by
  change (coherentBasisEquiv 2 2 _).1 ∈ groupBasis two.orderUpper.le ∧
    (coherentBasisEquiv 2 2 _).2.1 ∈ pointBasis two.pointEncoding
  rw [coherent_word_split]
  exact ⟨⟨1, rfl⟩, action_point_support.1⟩

/-- The actual coherent unitary's entry for a nonzero target flipped by XOR. -/
theorem coherent_gate_entry :
    (coherentActionGate two.orderUpper.le two.pointEncoding two.act).val
      ![true, false, false, true, false, true] ![true, false, false, true, true, false] = 1 := by
  let E := coherentBasisEquiv 2 2
  let x : QWord 6 := ![true, false, false, true, true, false]
  let y : QWord 6 := ![true, false, false, true, false, true]
  have hy : y = E.symm (coherentActionBasis two.orderUpper.le two.pointEncoding two.act (E x)) := by
    apply E.injective
    rw [Equiv.apply_symm_apply]
    change E y = coherentActionBasis two.orderUpper.le two.pointEncoding two.act (E x)
    rw [show E x = (toyGroup 1, toyPoint 0, toyTarget) from coherent_word_split, action_xor_target]
    decide
  have h : (coherentActionGate two.orderUpper.le two.pointEncoding two.act).val y x =
      if y = E.symm (coherentActionBasis two.orderUpper.le two.pointEncoding two.act (E x))
      then 1 else 0 := Gate.ofPerm_apply _ y x
  exact h.trans (ite_eq_left hy)

end Action

section Rotation

abbrev bit (b : Bool) : QWord 1 := fun _ => b

theorem turn_quarter : turnPhase (1 / 4) = Complex.I := by
  rw [turnPhase, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, exp_quarter_turn]

private theorem inverse_phase (φ : ℝ) : turnPhaseGate (-φ) * turnPhaseGate φ = 1 := by
  apply Subtype.ext
  change diagonal (fun x : QWord 1 => if x 0 then turnPhase (-φ) else 1) *
    diagonal (fun x : QWord 1 => if x 0 then turnPhase φ else 1) = 1
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1 with x
  cases x 0
  · simp
  · simp only [↓reduceIte, turnPhase, ← Complex.exp_add]
    rw [show (↑(2 * Real.pi * -φ) * Complex.I + ↑(2 * Real.pi * φ) * Complex.I : ℂ) = 0 by
      push_cast
      ring, Complex.exp_zero]

private theorem rotate_preparation (φ : ℝ) :
    rotatedGate φ * (turnPhaseGate φ * Gate.hadamard) = 1 := by
  rw [rotatedGate]
  calc
    (Gate.hadamard * turnPhaseGate (-φ)) * (turnPhaseGate φ * Gate.hadamard) =
      (Gate.hadamard * (turnPhaseGate (-φ) * turnPhaseGate φ)) * Gate.hadamard := by
        simp only [mul_assoc]
    _ = 1 := by rw [inverse_phase, mul_one, Gate.hadamard_mul_self]

theorem equatorial_norm (φ : ℝ) (minus : Bool) : ‖equatorial φ minus‖ = 1 := by
  simp [equatorial, norm_ket]

noncomputable def equatorialDensity (φ : ℝ) (minus : Bool) : Density (QWord 1) :=
  ⟨pureState (equatorial φ minus), isDensityMatrix_pureState (equatorial_norm φ minus)⟩

private theorem equatorial_prepared (φ : ℝ) (minus : Bool) :
    equatorialDensity φ minus =
      (Density.basis (bit minus)).applyUnitary (turnPhaseGate φ * Gate.hadamard) := by
  apply Subtype.ext
  simp only [equatorialDensity, equatorial, Density.applyUnitary, Density.basis,
    star_eq_conjTranspose, mul_pureState_mul_conjTranspose]
  rfl

private theorem apply_tensor {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype R] [DecidableEq R] (U : unitaryGroup ι ℂ) (ρ : Density ι) (σ : Density R) :
    (ρ.tensor σ).applyUnitary (onFirst U) = (ρ.applyUnitary U).tensor σ := by
  apply Subtype.ext
  simp only [Density.applyUnitary, Density.tensor, coe_onFirst, star_eq_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, mul_one]

private theorem apply_twice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Density ι) (U V : unitaryGroup ι ℂ) :
    (ρ.applyUnitary U).applyUnitary V = ρ.applyUnitary (V * U) := by
  apply Subtype.ext
  simp only [Density.applyUnitary, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

private theorem apply_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Density ι) :
    ρ.applyUnitary 1 = ρ := by
  apply Subtype.ext
  simp [Density.applyUnitary]

/-- Quarter-turn rotation retains a basis-state reference of any finite type. -/
private theorem rotated_eigenstate_with_reference {R : Type*} [Fintype R] [DecidableEq R]
    (minus : Bool) (reference : R) :
    rotatedMeasurement (1 / 4)
        ((equatorialDensity (1 / 4) minus).tensor (Density.basis reference)) =
      PMF.pure (minus, Density.basis reference) := by
  rw [rotatedMeasurement, apply_tensor, equatorial_prepared, apply_twice, rotate_preparation,
    apply_identity, tensor_basis, measure_basis, PMF.pure_map]
  have href : (Density.basis (bit minus, reference)).discardFirst = Density.basis reference := by
    rw [← tensor_basis]
    apply Subtype.ext
    simp [Density.discardFirst, Density.tensor, partialTraceLeft_kronecker,
      (Density.basis (bit minus)).property.trace_eq_one]
  simp [href, bit]

/-- With angle one-quarter turn, the equatorial eigenstates return their bits and leave
the nonzero reference register intact. -/
theorem rotated_eigenstates (minus : Bool) :
    rotatedMeasurement (1 / 4) ((equatorialDensity (1 / 4) minus).tensor (Density.basis true)) =
      PMF.pure (minus, Density.basis true) :=
  rotated_eigenstate_with_reference minus true

theorem rotated_bit_control :
    rotatedMeasurement (1 / 4) ((equatorialDensity (1 / 4) false).tensor (Density.basis true)) ≠
      PMF.pure (true, Density.basis true) := by
  rw [rotated_eigenstates]
  intro h
  have hmass := congrArg (fun law : PMF (Bool × Density Bool) => law (false, Density.basis true)) h
  simp at hmass

/-- An exactly placed rotation reads either quarter-turn eigenstate and resets its input slot. -/
theorem placed_exact_rotated_eigenstate (minus : Bool) :
    (PrimitiveCode.rotated 2 (1 : Fin (2 ^ 2)) : PrimitiveCode 2 2 1 0 1).placeExact two
      (oneWire 0) (equatorialDensity (1 / 4) minus) =
      PMF.pure (bit minus, Density.basis (bit false)) := by
  classical
  let wires := (oneWire 0 : Fin 1 ↪ Fin 1)
  let e := splitEquiv wires
  let reference : OutsideWires wires := fun _ => false
  let ρ := equatorialDensity (1 / 4) minus
  have outside (x : OutsideWires wires) : x = reference := by
    funext i
    exact (i.2 ⟨0, Subsingleton.elim _ _⟩).elim
  have stitched (x : QWord 1) (r : OutsideWires wires) : e.symm (x, r) = x := by
    funext i
    fin_cases i
    exact splitEquiv_symm_apply_wire wires x r 0
  have hsplit : ρ.reindex e.symm = ρ.tensor (Density.basis reference) := by
    apply Subtype.ext
    ext ⟨i, ri⟩ ⟨j, rj⟩
    change ρ.val (e.symm (i, ri)) (e.symm (j, rj)) =
      (ρ.tensor (Density.basis reference)).val (i, ri) (j, rj)
    rw [stitched, stitched, outside ri, outside rj]
    simp [Density.tensor, basis_entry]
  rw [PrimitiveCode.placeExact, PrimitiveCode.placeRun]
  change ((rotatedMeasurement (PrimitiveCode.gridAngle 2 (1 : Fin (2 ^ 2)))
      (ρ.reindex e.symm)).map _).map _ = _
  have hangle : PrimitiveCode.gridAngle 2 (1 : Fin (2 ^ 2)) = 1 / 4 := by
    norm_num [PrimitiveCode.gridAngle]
  rw [hsplit, hangle, rotated_eigenstate_with_reference, PMF.pure_map, PMF.pure_map]
  have href : ((Density.basis (Fin.elim0 : QWord 0)).tensor (Density.basis reference)).discardFirst =
      Density.basis reference := by
    apply Subtype.ext
    simp [Density.discardFirst, Density.tensor, partialTraceLeft_kronecker,
      (Density.basis (Fin.elim0 : QWord 0)).property.trace_eq_one]
  change PMF.pure (bit minus, (((Density.basis (bit false)).tensor
    ((Density.basis (Fin.elim0 : QWord 0)).tensor (Density.basis reference)).discardFirst).reindex e)) =
    PMF.pure (bit minus, Density.basis (bit false))
  rw [href, tensor_basis, LevelledHE.Sanity.P2.Quantum.reindex_basis, stitched]

end Rotation

end LevelledHE.Sanity.P2.Primitives

end
