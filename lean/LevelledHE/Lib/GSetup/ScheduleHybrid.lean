module

public import LevelledHE.Lib.GSetup.Recorded
public import LevelledHE.Lib.GSetup.SchedulePOVM
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import LevelledHE.Defs.G.TransitionLaws
import LevelledHE.Lib.GLevelled.FiniteSupport
import LevelledHE.Sanity.P2.Quantum
import CslibFrontier.Foundations.Quantum.POVM.Mixture

@[expose] public section

namespace LevelledHE.Lib.GSetup

open Cslib.Crypto Cslib.Probability Cslib.Quantum P2 Matrix
open scoped ENNReal NNReal MatrixOrder ComplexOrder

theorem hasError_nonneg {b : ℕ} (D : G.GroupAction b)
    (s : G.FixedSchedule b D.pointBits) {ε : ℝ} (h : s.HasError (D := D) ε) :
    0 ≤ ε := by
  classical
  let w := (coherentBasisEquiv b D.pointBits).symm
    (D.groupEncoding 0, D.pointEncoding D.basePoint, fun _ => false)
  have hw : w ∈ D.coherentBasis := by
    simp only [G.GroupAction.coherentBasis, coherentBasis, Set.mem_ofPred_eq, w, Equiv.apply_symm_apply]
    exact ⟨⟨0, rfl⟩, ⟨D.basePoint, rfl⟩⟩
  let σ := Density.basis (w, ())
  have hs : σ.SupportedOn {x | x.1 ∈ D.coherentBasis} := by
    intro i j hij
    rw [Sanity.P2.Quantum.basis_entry]
    split
    · rename_i e
      rcases hij with hi | hj
      · exact False.elim (hi (by change i.1 ∈ D.coherentBasis; rw [e.1]; exact hw))
      · exact False.elim (hj (by change j.1 ∈ D.coherentBasis; rw [e.2]; exact hw))
    · rfl
  cases s with
  | exact => exact h
  | implemented I =>
    have h' := h Unit σ hs
    exact (traceDistance_nonneg _ _).trans h'
  | taped n select =>
    have h' := h Unit σ hs
    exact (traceDistance_nonneg _ _).trans h'

private theorem traceDistance_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (A B : Matrix ι ι ℂ) :
    traceDistance (A.submatrix e e) (B.submatrix e e) = traceDistance A B := by
  let P : Matrix κ ι ℂ := of fun i j => if j = e i then 1 else 0
  have hP : P.conjTranspose * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul, eq_comm]
    · intro k _ hk
      have hne : i ≠ e k := fun h => hk (by simp [h])
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsub (C : Matrix ι ι ℂ) : C.submatrix e e = densityConj P C := by
    rw [densityConj_apply]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsub A, hsub B, traceDistance_densityConj hP]

private noncomputable def localState {b : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (D : G.GroupAction b) (s : G.FixedSchedule b D.pointBits)
    (ρ : Density (QWord (b + D.pointBits + D.pointBits) × R)) :=
  (s.runLocal D.coherentGate ρ).map fun result => ((), result.2)

private theorem localState_advantage {b : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (D : G.GroupAction b) (s : G.FixedSchedule b D.pointBits) {ε : ℝ}
    (h : s.HasError (D := D) ε) (ρ : Density (QWord (b + D.pointBits + D.pointBits) × R))
    (hρ : ρ.SupportedOn {x | x.1 ∈ D.coherentBasis})
    (M : POVM Bool (QWord (b + D.pointBits + D.pointBits) × R)) :
    (Game.advantage (testLaw (localState D s ρ) (fun _ => M))
      (testLaw (localState D .exact ρ) (fun _ => M)) : ℝ) ≤ ε := by
  have hfinite (t : G.FixedSchedule b D.pointBits) : (localState D t ρ).support.Finite := by
    rw [localState, PMF.support_map]
    exact (GLevelled.finite_runLocal_support t D.coherentGate ρ).image _
  have hvar := testLaw_unit_abs_sub_le _ _ (hfinite s) (hfinite .exact) M
  let e := (Equiv.uniqueProd (QWord (b + D.pointBits + D.pointBits) × R) Unit).symm
  change _ ≤ traceDistance ((PrimitiveCode.recordedState (localState D s ρ)).submatrix e e)
    ((PrimitiveCode.recordedState (localState D .exact ρ)).submatrix e e) at hvar
  rw [traceDistance_submatrix_equiv] at hvar
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  cases s with
  | exact => simp only [sub_self, abs_zero]; exact h
  | implemented I =>
    exact hvar.trans (h R ρ hρ)
  | taped n select =>
    exact hvar.trans (h R ρ hρ)

private theorem actionState_advantage {b n : ℕ} (D : G.GroupAction b)
    (s : G.FixedSchedule b D.pointBits) {ε : ℝ} (h : s.HasError (D := D) ε)
    (wires : Fin (b + D.pointBits + D.pointBits) ↪ Fin n) (ρ : Density (QWord n))
    (hρ : (ρ.reindex (splitEquiv wires).symm).SupportedOn {x | x.1 ∈ D.coherentBasis})
    (M : POVM Bool (QWord n)) :
    (Game.advantage
      ((actionState D s wires ρ).bind fun σ => M.measureDensity σ.val σ.property)
      ((actionState D .exact wires ρ).bind fun σ => M.measureDensity σ.val σ.property) : ℝ) ≤ ε := by
  classical
  obtain ⟨N, hN⟩ := HasPOVMSemantics.reindex () (splitEquiv wires) (fun _ => M)
  have htest (t : G.FixedSchedule b D.pointBits) :
      ((actionState D t wires ρ).bind fun σ => M.measureDensity σ.val σ.property) =
        testLaw (localState D t (ρ.reindex (splitEquiv wires).symm)) (fun _ => N) := by
    simp only [testLaw, actionState, localState, PrimitiveCode.placeRun, PrimitiveCode.restore,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    congr 1
    funext x
    simpa only [testLaw, PMF.pure_bind] using hN x.2
  rw [htest s, htest .exact]
  exact localState_advantage D s h _ hρ N

/-- Test the controller record, returned value, and retained quantum register. -/
noncomputable def projectedTest {b n : ℕ} {A : Type} (D : G.GroupAction b)
    (s : G.FixedSchedule b D.pointBits) (p : Program b D.pointBits n A)
    (ρ : Density (QWord n)) (history : List Bool) (M : (List Bool × A) → POVM Bool (QWord n)) :
    Game := (runProjected D s p ρ history).bind fun (h, a, σ) =>
      (M (h, a)).measureDensity σ.val σ.property

theorem projectedTest_advantage_le {b n : ℕ} {A : Type} (D : G.GroupAction b)
    (s : G.FixedSchedule b D.pointBits) {ε : ℝ} (hεs : s.HasError (D := D) ε)
    (p : Program b D.pointBits n A) (honly : G.Program.OnlyAction p)
    (ρ : Density (QWord n)) (hs : p.SupportedCalls D.toGroupAction ρ)
    (history : List Bool) (M : (List Bool × A) → POVM Bool (QWord n)) :
    (Game.advantage (projectedTest D s p ρ history M) (projectedTest D .exact p ρ history M) : ℝ) ≤
      (p.maxOperations true : ℝ) * ε := by
  classical
  have hε := hasError_nonneg D s hεs
  induction p generalizing ρ history with
  | done a => simp [projectedTest, runProjected, Program.maxOperations, Game.advantage]
  | gate g valid p ih =>
    simpa only [projectedTest, runProjected, Program.maxOperations, ite_true, zero_add] using
      ih honly (ρ.applyUnitary (g.matrix valid)) hs history
  | measure i next ih =>
    simp only [projectedTest, runProjected, PMF.bind_bind]
    let m := ρ.measure fun w => w i
    have hnonneg : 0 ≤ ((Program.measure i next).maxOperations true : ℝ) * ε :=
      mul_nonneg (Nat.cast_nonneg _) hε
    apply (NNReal.coe_le_coe.mpr (Game.advantage_bind_le_of_support m _ _
      (ε := Real.toNNReal (((Program.measure i next).maxOperations true : ℕ) * ε)) ?_)).trans
      (Real.coe_toNNReal _ hnonneg).le
    rintro ⟨bit, σ⟩ hσ
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hnonneg]
    apply (ih bit (honly bit) σ (hs _ hσ) _).trans
    apply mul_le_mul_of_nonneg_right _ hε
    exact_mod_cast (show (next bit).maxOperations true ≤ (Program.measure i next).maxOperations true by
      cases bit <;> simp [Program.maxOperations])
  | primitive code wires next ih =>
    cases code with
    | fourier => exact False.elim honly
    | rotated => exact False.elim honly
    | action =>
      let q := next Fin.elim0
      let f := fun σ => projectedTest D s q σ history M
      let g := fun σ => projectedTest D .exact q σ history M
      let actual := actionState D s wires ρ
      let ideal := actionState D .exact wires ρ
      have hstep (t : G.FixedSchedule b D.pointBits) :
          projectedTest D t (.primitive .action wires next) ρ history M =
            (actionState D t wires ρ).bind fun σ => projectedTest D t q σ history M := by
        simp only [projectedTest, runProjected, PMF.bind_bind, q]
      rw [hstep s, hstep .exact]
      change (Game.advantage (actual.bind f) (ideal.bind g) : ℝ) ≤ _
      obtain ⟨N, hN⟩ := runProjected_hasPOVMSemantics D s q history honly M
      have hf (σ) : f σ = N.measureDensity σ.val σ.property := by
        simpa only [testLaw, PMF.bind_map, Function.comp_def, f, projectedTest] using hN σ
      have hfirst : (Game.advantage (actual.bind f) (ideal.bind f) : ℝ) ≤ ε := by
        rw [show f = _ from funext hf]
        exact actionState_advantage D s hεs wires ρ hs.1 N
      have hnonneg : 0 ≤ (q.maxOperations true : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
      have hrest : (Game.advantage (ideal.bind f) (ideal.bind g) : ℝ) ≤ (q.maxOperations true : ℝ) * ε := by
        apply (NNReal.coe_le_coe.mpr (Game.advantage_bind_le_of_support ideal f g
          (ε := Real.toNNReal ((q.maxOperations true : ℝ) * ε)) ?_)).trans
          (Real.coe_toNNReal _ hnonneg).le
        intro σ hσ
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal _ hnonneg]
        have hSupport : q.SupportedCalls D.toGroupAction σ := by
          change σ ∈ (actionState D .exact wires ρ).support at hσ
          rw [exactActionState, PMF.mem_support_map_iff] at hσ
          obtain ⟨⟨bits, σ'⟩, hx, rfl⟩ := hσ
          have hb : bits = (Fin.elim0 : QWord 0) := Subsingleton.elim _ _
          rw [hb] at hx
          exact hs.2 (Fin.elim0, σ') hx
        exact ih Fin.elim0 honly σ hSupport history
      have htri := NNReal.coe_le_coe.mpr (Game.advantage_triangle (actual.bind f) (ideal.bind f) (ideal.bind g))
      rw [NNReal.coe_add] at htri
      refine htri.trans ((add_le_add hfirst hrest).trans ?_)
      have hsup : q.maxOperations true ≤ Finset.univ.sup (fun bits => (next bits).maxOperations true) :=
        Finset.le_sup (f := fun bits => (next bits).maxOperations true) (Finset.mem_univ Fin.elim0)
      simp only [Program.maxOperations, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsup) hε) ε

/-- At most `K` supported action calls incur a controller-record and output error
of at most `K * ε`. -/
theorem controller_closeTo_of_hasError {b n : ℕ} {A : Type} (D : G.GroupAction b)
    (s : G.FixedSchedule b D.pointBits) {ε : ℝ} (hεs : s.HasError (D := D) ε)
    (p : Program b D.pointBits n A) (honly : G.Program.OnlyAction p)
    (ρ : Density (QWord n)) (hs : p.SupportedCalls D.toGroupAction ρ)
    (K : ℕ) (hK : p.maxOperations true ≤ K) :
    CloseTo ((G.Program.runJoint D .exact p ρ).map fun (h, _, a, _) => (h, a))
      ((G.Program.runJoint D s p ρ).map fun (h, _, a, _) => (h, a))
      (ENNReal.ofReal ((K : ℝ) * ε)) := by
  classical
  intro event
  let E (x : List Bool × A) : Matrix (QWord n) (QWord n) ℂ := if x ∈ event then 1 else 0
  let M (x : List Bool × A) := binaryPOVM (E x)
    (by unfold E; split <;> simp) (by unfold E; split <;> simp)
  have htest (t : G.FixedSchedule b D.pointBits) :
      projectedTest D t p ρ [] M true =
        ((G.Program.runJoint D t p ρ).map fun (h, _, a, _) => (h, a)).toOuterMeasure event := by
    have hmap :
        ((G.Program.runJoint D t p ρ).map fun (h, _, a, _) => (h, a)) =
          (runProjected D t p ρ []).map (fun (h, a, _) => (h, a)) := by
      rw [← runJointFrom_map_eq_projected D t p ρ [] [], PMF.map_comp]
      rfl
    rw [hmap]
    rw [projectedTest, PMF.bind_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    apply tsum_congr
    rintro ⟨h, a, σ⟩
    by_cases hx : (h, a) ∈ event
    · simp [Set.indicator, hx, M, E, binaryPOVM, POVM.measureDensity_apply, POVM.densityProb,
        σ.property.trace_eq_one]
    · simp [Set.indicator, hx, M, E, binaryPOVM, POVM.measureDensity_apply, POVM.densityProb]
  rw [← htest .exact, ← htest s]
  have hε := hasError_nonneg D s hεs
  have hnonneg : 0 ≤ (K : ℝ) * ε := mul_nonneg (Nat.cast_nonneg K) hε
  apply (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnonneg]
  have h := (projectedTest_advantage_le D s hεs p honly ρ hs [] M).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hε)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h
  linarith only [(abs_sub_le_iff.mp h).2]

/-- The same per-call bound applies to the recorded quantum output after any
branch-dependent quantum postprocessing that pulls tests back to the input. -/
theorem controller_block_error_of_hasError {b n : ℕ} {A κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq A] (D : G.GroupAction b) (s : G.FixedSchedule b D.pointBits) {ε : ℝ}
    (hεs : s.HasError (D := D) ε) (p : Program b D.pointBits n A) (honly : G.Program.OnlyAction p)
    (ρ : Density (QWord n)) (hs : p.SupportedCalls D.toGroupAction ρ)
    (post : (List Bool × A) → Density (QWord n) → Density κ)
    (hpost : ∀ x, HasPOVMSemantics (fun σ => PMF.pure ((), post x σ)))
    (K : ℕ) (hK : p.maxOperations true ≤ K) :
    let law := fun t => (G.Program.runController D t p ρ).map fun (h, a, σ) => ((h, a), post (h, a) σ)
    (∑' x, traceDistance (recordedBlock (law s) x) (recordedBlock (law .exact) x)) ≤
      (K : ℝ) * ε := by
  classical
  let law := fun t => (G.Program.runController D t p ρ).map fun (h, a, σ) => ((h, a), post (h, a) σ)
  change (∑' x, traceDistance (recordedBlock (law s) x) (recordedBlock (law .exact) x)) ≤ _
  have hfinite (t : G.FixedSchedule b D.pointBits) : (law t).support.Finite := by
    dsimp only [law, G.Program.runController, G.Program.runJoint]
    rw [PMF.map_comp, PMF.support_map]
    exact (GLevelled.finite_runJointFrom_support D.coherentGate t p ρ [] []).image _
  apply recordedBlocks_traceDistance_le_of_testLaw _ _ (hfinite s) (hfinite .exact)
  intro M
  choose N hN using fun x => hpost x (fun _ => M x)
  have htest (t : G.FixedSchedule b D.pointBits) :
      testLaw (law t) M = projectedTest D t p ρ [] N := by
    simp only [law, G.Program.runController, G.Program.runJoint, runJointFrom_map_eq_projected,
      testLaw, projectedTest, PMF.bind_map, Function.comp_def]
    congr 1
    funext ⟨h, a, σ⟩
    simpa only [testLaw, PMF.pure_bind] using hN (h, a) σ
  rw [htest s, htest .exact]
  have h := (projectedTest_advantage_le D s hεs p honly ρ hs [] N).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) (hasError_nonneg D s hεs))
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h
  exact (le_abs_self _).trans h

/-- Retaining one wire on success and returning a fixed zero qubit on failure gives
an admissible quantum postprocessing of the controller output. -/
theorem optionalQubit_hasPOVMSemantics {n : ℕ} {A : Type} (wire : Fin n) (header : Option A) :
    HasPOVMSemantics (fun σ => PMF.pure
      ((), if header.isSome then G.retainQubit wire σ else Density.basis (fun _ => false))) := by
  classical
  cases header with
  | none =>
    intro M
    let state := Density.basis (fun _ : Fin 1 => false)
    let P := (M ()).measureDensity state.val state.property
    refine ⟨POVM.mixture P (fun b => binaryPOVM (if b then 1 else 0)
      (by cases b <;> simp) (by cases b <;> simp)), fun ρ => ?_⟩
    simp only [testLaw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
      POVM.measureDensity_mixture, P, state]
    conv_lhs => rw [← PMF.bind_pure ((M ()).measureDensity state.val state.property)]
    congr 1
    funext b
    ext bit
    cases b <;> cases bit <;>
      simp [binaryPOVM, POVM.measureDensity_apply, POVM.densityProb, ρ.property.trace_eq_one,
        PMF.pure_apply]
  | some a =>
    simp only [Option.isSome_some, ite_true, G.retainQubit]
    simpa only [PMF.pure_bind] using
      (HasPOVMSemantics.reindex () (splitEquiv (oneWire wire)).symm).bind
        (fun _ => HasPOVMSemantics.discardSecond ())

end LevelledHE.Lib.GSetup
end
