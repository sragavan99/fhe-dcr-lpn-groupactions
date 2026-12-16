module

public import LevelledHE.Lib.GSetup.Recorded
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing

@[expose] public section

namespace LevelledHE.Lib.GTransition

open Cslib.Quantum Matrix
open P2 (Density PrimitiveCode)
open GSetup (testLaw HasPOVMSemantics recordedBlock testLaw_true_toReal_eq_sum
  recordedBlocks_traceDistance_le_of_testLaw recordedBlock_eq_zero)
open scoped ENNReal MatrixOrder ComplexOrder Kronecker

private theorem testLaw_true_eq_of_recordedState {A ι : Type*} [DecidableEq A] [Fintype ι] [DecidableEq ι]
    (P Q : PMF (A × Density ι)) (hP : P.support.Finite) (hQ : Q.support.Finite)
    (heq : PrimitiveCode.recordedState P = PrimitiveCode.recordedState Q) (M : A → POVM Bool ι) :
    (testLaw P M true).toReal = (testLaw Q M true).toReal := by
  classical
  let hU := hP.union hQ
  let S := (hU.image Prod.fst).toFinset
  let T := (hU.image Prod.snd).toFinset
  have hST (a : A) (σ : Density ι) (h : (a, σ) ∈ P.support ∪ Q.support) : a ∈ S ∧ σ ∈ T := by
    simp only [S, T, Set.Finite.mem_toFinset]
    exact ⟨⟨(a, σ), h, rfl⟩, ⟨(a, σ), h, rfl⟩⟩
  have hblock (a : A) : recordedBlock P a = recordedBlock Q a :=
    congrArg (fun m : Matrix (A × ι) (A × ι) ℂ => m.submatrix (Prod.mk a) (Prod.mk a)) heq
  rw [testLaw_true_toReal_eq_sum P M S T (fun a σ h => hST a σ (Or.inl h)),
    testLaw_true_toReal_eq_sum Q M S T (fun a σ h => hST a σ (Or.inr h))]
  simp_rw [hblock]

private theorem recordedState_eq_of_testLaw_true {A ι : Type*} [DecidableEq A] [Fintype ι] [DecidableEq ι]
    (P Q : PMF (A × Density ι)) (hP : P.support.Finite) (hQ : Q.support.Finite)
    (heq : ∀ M : A → POVM Bool ι, (testLaw P M true).toReal = (testLaw Q M true).toReal) :
    PrimitiveCode.recordedState P = PrimitiveCode.recordedState Q := by
  classical
  have hdistance := recordedBlocks_traceDistance_le_of_testLaw P Q hP hQ 0 (fun M => by rw [heq M, sub_self])
  let S := ((hP.union hQ).image Prod.fst).toFinset
  have hzero (a : A) (ha : a ∉ S) :
      traceDistance (recordedBlock P a) (recordedBlock Q a) = 0 := by
    have ha' : a ∉ Prod.fst '' (P.support ∪ Q.support) := by
      simpa only [S, Set.Finite.mem_toFinset] using ha
    rw [recordedBlock_eq_zero P a (fun σ hp => ha' ⟨(a, σ), Or.inl hp, rfl⟩),
      recordedBlock_eq_zero Q a (fun σ hq => ha' ⟨(a, σ), Or.inr hq, rfl⟩)]
    exact (traceDistance_eq_zero_iff _ _).mpr rfl
  have hblock (a : A) : recordedBlock P a = recordedBlock Q a := by
    apply (traceDistance_eq_zero_iff _ _).mp
    by_cases ha : a ∈ S
    · rw [tsum_eq_sum (s := S) hzero] at hdistance
      exact le_antisymm ((Finset.single_le_sum (fun j _ => traceDistance_nonneg _ _) ha).trans hdistance)
        (traceDistance_nonneg _ _)
    · exact hzero a ha
  ext ⟨a, x⟩ ⟨a', y⟩
  by_cases ha : a = a'
  · subst a'
    exact congrFun (congrFun (hblock a) x) y
  · simp [PrimitiveCode.recordedState, ha]

/-- A continuation acting only on the recorded classical output and its quantum state
preserves equality of recorded states, even when their density ensembles differ. -/
theorem recordedState_bind_congr {A B ι κ : Type*}
    [DecidableEq A] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P Q : PMF (A × Density ι)) (hP : P.support.Finite) (hQ : Q.support.Finite)
    (heq : PrimitiveCode.recordedState P = PrimitiveCode.recordedState Q)
    (next : A → Density ι → PMF (B × Density κ)) (hnext : ∀ a, HasPOVMSemantics (next a))
    (hfin : ∀ a state, (next a state).support.Finite) :
    PrimitiveCode.recordedState (P.bind fun (a, state) => next a state) =
      PrimitiveCode.recordedState (Q.bind fun (a, state) => next a state) := by
  classical
  let kernel (x : A × Density ι) := next x.1 x.2
  have hfinite (R : PMF (A × Density ι)) (hR : R.support.Finite) : (R.bind kernel).support.Finite := by
    rw [PMF.support_bind]
    exact hR.biUnion (fun x _ => hfin x.1 x.2)
  apply recordedState_eq_of_testLaw_true _ _ (hfinite P hP) (hfinite Q hQ)
  intro M
  choose N hN using fun a => hnext a M
  have htest (R : PMF (A × Density ι)) : testLaw (R.bind kernel) M = testLaw R N := by
    rw [testLaw, PMF.bind_bind]
    unfold testLaw
    congr 1
    funext x
    exact hN x.1 x.2
  change (testLaw (P.bind kernel) M true).toReal = (testLaw (Q.bind kernel) M true).toReal
  rw [htest, htest]
  exact testLaw_true_eq_of_recordedState P Q hP hQ heq N


/-- Adding a fixed independent reference of arbitrary density preserves the semantics
of pulling output POVMs back to the local register. -/
theorem appendDensity_hasPOVMSemantics {A ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : A) (outside : Density κ) :
    HasPOVMSemantics (fun (state : Density ι) => PMF.pure (a, state.tensor outside)) := by
  intro M
  let R := CFC.sqrt outside.val
  let W : Matrix (ι × κ) (ι × κ) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ R
  have hR : R * R = outside.val := CFC.sqrt_mul_sqrt_self _ outside.property.posSemidef.nonneg
  have hW : Wᴴ = W := by
    have hr : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    simp only [W, conjTranspose_kronecker, conjTranspose_one, hr.eq]
  let N : POVM Bool ι :=
    { effect := fun bit => partialTraceRight (W * (M a).effect bit * W)
      posSemidef := fun bit => by
        apply posSemidef_partialTraceRight
        simpa only [hW] using ((M a).posSemidef bit).conjTranspose_mul_mul_same W
      sum_effect := by
        rw [Fintype.sum_bool, ← partialTraceRight_add, ← add_mul, ← mul_add,
          ← Fintype.sum_bool, (M a).sum_effect, mul_one]
        simp only [W, ← mul_kronecker_mul, one_mul, hR, partialTraceRight_kronecker,
          outside.property.trace_eq_one, one_smul] }
  refine ⟨N, fun state => ?_⟩
  rw [testLaw, PMF.pure_bind]
  ext bit
  simp only [POVM.measureDensity_apply, POVM.densityProb, N, Density.tensor]
  have hTensor :
      W * (state.val ⊗ₖ (1 : Matrix κ κ ℂ)) * W = state.val ⊗ₖ outside.val := by
    simp only [W, ← mul_kronecker_mul, one_mul, mul_one, hR]
  congr 2
  rw [trace_mul_comm (partialTraceRight _) state.val, ← trace_kronecker_one_mul, ← hTensor]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle', trace_mul_cycle']
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm W]
  simp only [Matrix.mul_assoc]

/-- A finite classical mixture preserves recorded-state equality of the component ensembles. -/
theorem recordedState_bind_congr_kernel {A ι B : Type*}
    [DecidableEq A] [Fintype ι] [DecidableEq ι]
    (draw : PMF B) (f g : B → PMF (A × Density ι)) (hdraw : draw.support.Finite)
    (hf : ∀ b ∈ draw.support, (f b).support.Finite)
    (hg : ∀ b ∈ draw.support, (g b).support.Finite)
    (he : ∀ b ∈ draw.support, PrimitiveCode.recordedState (f b) = PrimitiveCode.recordedState (g b)) :
    PrimitiveCode.recordedState (draw.bind f) = PrimitiveCode.recordedState (draw.bind g) := by
  have hfinite (K : B → PMF (A × Density ι))
      (hK : ∀ b ∈ draw.support, (K b).support.Finite) : (draw.bind K).support.Finite := by
    rw [PMF.support_bind]
    exact hdraw.biUnion hK
  apply recordedState_eq_of_testLaw_true _ _ (hfinite f hf) (hfinite g hg)
  intro M
  have hprob (b : B) (hb : b ∈ draw.support) : testLaw (f b) M true = testLaw (g b) M true := by
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    exact testLaw_true_eq_of_recordedState _ _ (hf b hb) (hg b hb) (he b hb) M
  simp only [testLaw, PMF.bind_bind, PMF.bind_apply]
  congr 1
  apply tsum_congr
  intro b
  by_cases hb : b ∈ draw.support
  · rw [show (∑' a, f b a * ((M a.1).measureDensity a.2.val a.2.property) true) =
      testLaw (f b) M true by rw [testLaw, PMF.bind_apply],
      show (∑' a, g b a * ((M a.1).measureDensity a.2.val a.2.property) true) =
      testLaw (g b) M true by rw [testLaw, PMF.bind_apply], hprob b hb]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hb, zero_mul, zero_mul]

end LevelledHE.Lib.GTransition

end
