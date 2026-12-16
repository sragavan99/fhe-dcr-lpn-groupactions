module

public import LevelledHE.Lib.GSetup.POVM

@[expose] public section

namespace LevelledHE.Lib.GSetup

open Cslib.Quantum P2 Matrix
open scoped ENNReal MatrixOrder ComplexOrder

variable {A ι : Type*} [Fintype ι] [DecidableEq A]

/-- The subnormalized density matrix for one classical record. -/
noncomputable def recordedBlock (law : PMF (A × Density ι)) (a : A) : Matrix ι ι ℂ :=
  (PrimitiveCode.recordedState law).submatrix (Prod.mk a) (Prod.mk a)

theorem recordedBlock_eq_sum (law : PMF (A × Density ι)) (a : A) (T : Finset (Density ι))
    (hT : ∀ σ, (a, σ) ∈ law.support → σ ∈ T) :
    recordedBlock law a = ∑ σ ∈ T, ((law (a, σ)).toReal : ℝ) • σ.val := by
  ext i j
  simp only [recordedBlock, submatrix_apply, PrimitiveCode.recordedState, Matrix.of_apply, ite_true,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  exact tsum_eq_sum fun σ hn => by
    rw [(PMF.apply_eq_zero_iff law (a, σ)).mpr fun hs => hn (hT σ hs)]
    simp

theorem recordedBlock_eq_zero (law : PMF (A × Density ι)) (a : A)
    (h : ∀ σ, (a, σ) ∉ law.support) : recordedBlock law a = 0 := by
  rw [recordedBlock_eq_sum law a ∅ (fun σ hs => (h σ hs).elim), Finset.sum_empty]

theorem recordedBlock_posSemidef (law : PMF (A × Density ι)) (a : A) (T : Finset (Density ι))
    (hT : ∀ σ, (a, σ) ∈ law.support → σ ∈ T) : (recordedBlock law a).PosSemidef := by
  rw [recordedBlock_eq_sum law a T hT]
  exact posSemidef_sum _ fun σ _ => σ.property.posSemidef.smul ENNReal.toReal_nonneg

variable [DecidableEq ι]

theorem testLaw_true_toReal_eq_sum (law : PMF (A × Density ι)) (M : A → POVM Bool ι)
    (S : Finset A) (T : Finset (Density ι))
    (hST : ∀ a σ, (a, σ) ∈ law.support → a ∈ S ∧ σ ∈ T) :
    (testLaw law M true).toReal =
      ∑ a ∈ S, ((M a).effect true * recordedBlock law a).trace.re := by
  classical
  have htsum : testLaw law M true = ∑ x ∈ S ×ˢ T, law x *
      (M x.1).measureDensity x.2.val x.2.property true := by
    rw [testLaw, PMF.bind_apply]
    apply tsum_eq_sum
    intro x hx
    rw [(PMF.apply_eq_zero_iff law x).mpr (fun hs => hx (Finset.mem_product.mpr (hST _ _ hs)))]
    exact zero_mul _
  rw [htsum, ENNReal.toReal_sum (fun x _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  rw [recordedBlock_eq_sum law a T (fun σ hσ => (hST a σ hσ).2), Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ENNReal.toReal_mul, POVM.measureDensity_apply,
    ENNReal.toReal_ofReal ((M a).densityProb_nonneg σ.property.posSemidef true)]
  simp only [POVM.densityProb, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

omit [DecidableEq ι] in
theorem sum_recordedBlock_trace_re (law : PMF (A × Density ι))
    (S : Finset A) (T : Finset (Density ι))
    (hST : ∀ a σ, (a, σ) ∈ law.support → a ∈ S ∧ σ ∈ T) :
    ∑ a ∈ S, (recordedBlock law a).trace.re = 1 := by
  classical
  have htsum : (∑ x ∈ S ×ˢ T, law x) = 1 := by
    rw [← law.tsum_coe]
    symm
    exact tsum_eq_sum fun x hx => (PMF.apply_eq_zero_iff law x).mpr
      fun hs => hx (Finset.mem_product.mpr (hST _ _ hs))
  rw [← ENNReal.toReal_one, ← htsum,
    ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ x), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  rw [recordedBlock_eq_sum law a T (fun σ hσ => (hST a σ hσ).2), Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Matrix.trace_smul, Complex.smul_re, σ.property.trace_eq_one, Complex.one_re, smul_eq_mul,
    mul_one]

/-- A binary measurement with acceptance effect `E`. -/
noncomputable def binaryPOVM (E : Matrix ι ι ℂ) (h₀ : 0 ≤ E) (h₁ : E ≤ 1) : POVM Bool ι where
  effect b := if b then E else 1 - E
  posSemidef b := by
    cases b
    · exact Matrix.le_iff.mp h₁
    · exact Matrix.nonneg_iff_posSemidef.mp h₀
  sum_effect := by rw [Fintype.sum_bool]; simp

omit [DecidableEq A] [DecidableEq ι] in
private theorem exists_support_cover (P Q : PMF (A × Density ι))
    (hP : P.support.Finite) (hQ : Q.support.Finite) :
    ∃ (S : Finset A) (T : Finset (Density ι)), ∀ a σ,
      (a, σ) ∈ P.support ∪ Q.support → a ∈ S ∧ σ ∈ T := by
  classical
  let U := hP.union hQ
  refine ⟨(U.image Prod.fst).toFinset, (U.image Prod.snd).toFinset, fun a σ h => ?_⟩
  simp only [Set.Finite.mem_toFinset]
  exact ⟨⟨(a, σ), h, rfl⟩, ⟨(a, σ), h, rfl⟩⟩

/-- Optimizing each classical branch over its binary measurement gives the sum of the
trace distances of the subnormalized blocks. -/
theorem recordedBlocks_traceDistance_le_of_testLaw (P Q : PMF (A × Density ι))
    (hP : P.support.Finite) (hQ : Q.support.Finite) (ε : ℝ)
    (h : ∀ M : A → POVM Bool ι, (testLaw P M true).toReal - (testLaw Q M true).toReal ≤ ε) :
    (∑' a, traceDistance (recordedBlock P a) (recordedBlock Q a)) ≤ ε := by
  classical
  obtain ⟨S, T, hST⟩ := exists_support_cover P Q hP hQ
  have hSP : ∀ a σ, (a, σ) ∈ P.support → a ∈ S ∧ σ ∈ T :=
    fun a σ hp => hST a σ (Or.inl hp)
  have hSQ : ∀ a σ, (a, σ) ∈ Q.support → a ∈ S ∧ σ ∈ T :=
    fun a σ hq => hST a σ (Or.inr hq)
  have hHerm (a) : (recordedBlock P a - recordedBlock Q a).IsHermitian :=
    (recordedBlock_posSemidef P a T (fun σ hs => (hSP _ _ hs).2)).isHermitian.sub
      (recordedBlock_posSemidef Q a T (fun σ hs => (hSQ _ _ hs).2)).isHermitian
  let M (a : A) := binaryPOVM (hHerm a).nonnegProj
    (hHerm a).nonnegProj_nonneg (hHerm a).nonnegProj_le_one
  have htest := h M
  rw [testLaw_true_toReal_eq_sum P M S T hSP, testLaw_true_toReal_eq_sum Q M S T hSQ,
    ← Finset.sum_sub_distrib] at htest
  have hblock (a) :
      ((M a).effect true * recordedBlock P a).trace.re -
          ((M a).effect true * recordedBlock Q a).trace.re =
        ((recordedBlock P a).trace.re - (recordedBlock Q a).trace.re) / 2 +
          traceDistance (recordedBlock P a) (recordedBlock Q a) := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
    change ((hHerm a).nonnegProj * (recordedBlock P a - recordedBlock Q a)).trace.re = _
    rw [(hHerm a).re_trace_nonnegProj_mul, Matrix.trace_sub, Complex.sub_re, traceDistance]
    ring
  simp_rw [hblock] at htest
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_recordedBlock_trace_re P S T hSP, sum_recordedBlock_trace_re Q S T hSQ,
    sub_self, zero_div, zero_add] at htest
  refine (tsum_eq_sum (s := S) (fun a ha => ?_)).trans_le htest
  rw [recordedBlock_eq_zero P a (fun σ hs => ha (hSP _ _ hs).1),
    recordedBlock_eq_zero Q a (fun σ hs => ha (hSQ _ _ hs).1)]
  exact (traceDistance_eq_zero_iff _ _).mpr rfl

omit [DecidableEq A] in
theorem testLaw_unit_abs_sub_le (P Q : PMF (Unit × Density ι))
    (hP : P.support.Finite) (hQ : Q.support.Finite) (M : POVM Bool ι) :
    |(testLaw P (fun _ => M) true).toReal - (testLaw Q (fun _ => M) true).toReal| ≤
      traceDistance (recordedBlock P ()) (recordedBlock Q ()) := by
  classical
  obtain ⟨_, T, hST⟩ := exists_support_cover P Q hP hQ
  have hSP : ∀ a σ, (a, σ) ∈ P.support → a ∈ ({()} : Finset Unit) ∧ σ ∈ T :=
    fun a σ hp => ⟨by cases a; simp, (hST a σ (Or.inl hp)).2⟩
  have hSQ : ∀ a σ, (a, σ) ∈ Q.support → a ∈ ({()} : Finset Unit) ∧ σ ∈ T :=
    fun a σ hq => ⟨by cases a; simp, (hST a σ (Or.inr hq)).2⟩
  rw [testLaw_true_toReal_eq_sum P _ _ T hSP, testLaw_true_toReal_eq_sum Q _ _ T hSQ]
  simp only [Finset.sum_singleton]
  have htr : (recordedBlock P ()).trace.re = (recordedBlock Q ()).trace.re := by
    simpa only [Finset.sum_singleton] using
      (sum_recordedBlock_trace_re P _ T hSP).trans (sum_recordedBlock_trace_re Q _ T hSQ).symm
  have hlo := Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef true)
  have hhi : M.effect true ≤ 1 := by
    apply Matrix.le_iff.mpr
    have he := M.sum_effect
    rw [Fintype.sum_bool] at he
    rw [← he, add_sub_cancel_left]
    exact M.posSemidef false
  apply abs_sub_le_iff.mpr
  constructor
  · rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
    exact re_trace_mul_sub_le_traceDistance hlo hhi htr
  · rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, traceDistance_comm]
    exact re_trace_mul_sub_le_traceDistance hlo hhi htr.symm

end LevelledHE.Lib.GSetup
end
