module

public import LevelledHE.Lib.GSetupAlt.TrialEstimateTree
import LevelledHE.Lib.GTransition.TrialEstimateControlLaw

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open G P2 Cslib Cslib.Quantum Cslib.Probability Matrix
open Lib.GSetup (recordedBlock)
open scoped ENNReal

private theorem trialUniform_toReal {b : ℕ} (D : G.GroupAction b) (label : D.Group) :
    (((ProbComp.eval (ProbComp.uniform D.Group)) label).toReal : ℂ) = (D.order : ℂ)⁻¹ := by
  rw [ProbComp.eval_uniform, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, ZMod.card]

/-- The placed trial estimate produces the exact joint state of the estimate and the
retained trial qubit from the two-point postmeasurement input. -/
theorem trialEstimateProgram_recordedState {b : ℕ} (D : G.GroupAction b)
    (reference shift : D.Group) (ρ : Density (QWord (1 + trialTestQubits b)))
    (hρ : ∀ x y,
      ρ.val x y = if (x = trialReadoutWord D false reference ∨ x = trialReadoutWord D true (reference - shift)) ∧
        (y = trialReadoutWord D false reference ∨ y = trialReadoutWord D true (reference - shift))
        then 1 / 2 else 0) :
    PrimitiveCode.recordedState (G.runQubitOutput D .exact
      (((G.trialEstimateProgram b D.order D.pointBits).rewire (Fin.natAddEmb 1)).bind
        (fun e => .done (some e))) (Fin.castAdd (trialTestQubits b) (0 : Fin 1)) ρ) =
      PrimitiveCode.recordedState (G.trialSuccessEnsemble b shift) := by
  classical
  let tree := (trialEstimateTree b D.order).bind (fun e => TrialTestTree.done (some e))
  let core := (G.trialEstimateProgram b D.order D.pointBits).rewire (trialTestWires b)
  let finish : D.Group → P2.Program b D.pointBits (1 + trialTestQubits b) (Option D.Group) :=
    fun e => .done (some e)
  have ht : (tree.toProgram b D.order D.pointBits).rewire (trialTestWires b) = core.bind finish := by
    dsimp only [tree]
    rw [TrialTestTree.toProgram_bind, trialEstimateTree_toProgram, Lib.GRead.program_rewire_bind]
    rfl
  have hrun :
      tree.runReadout D ρ = G.runQubitOutput D .exact (core.bind finish) (trialRetainedWire b) ρ := by
    rw [TrialTestTree.runReadout, ht]
    unfold G.runQubitOutput G.Program.runJoint Lib.GRead.runResult
    rw [PMF.map_comp, Lib.GInfra.runJointFrom_bind, PMF.map_bind, PMF.map_bind]
    congr 1
    funext u
    rcases u with ⟨h, r, estimate, post⟩
    simp only [finish, G.Program.runJointFrom, PMF.pure_map, Function.comp_apply,
      Option.isSome_some, ite_true]
  have hcl (label : D.Group) :
      tree.classicalLaw label = (G.labelEstimateLaw b label).map some := by
    dsimp only [tree]
    rw [TrialTestTree.classicalLaw_bind, Lib.GTransition.trialEstimateTree_classicalLaw]
    rfl
  let ρout := G.runQubitOutput D .exact (core.bind finish) (trialRetainedWire b) ρ
  change PrimitiveCode.recordedState ρout = _
  have hblock (result : Option D.Group) :
      recordedBlock ρout result = recordedBlock (G.trialSuccessEnsemble b shift) result := by
    have hstate : (1 : ℂ) • ρ.val =
        pureState (WithLp.toLp 2 (trialDecode D.orderUpper.le (trialInputAmplitudes reference shift))) := by
      simpa only [one_smul] using trialDecode_input_density D reference shift ρ hρ
    have h := TrialTestTree.runReadout_recordedBlock D tree ρ 1
      (trialInputAmplitudes reference shift) hstate result
    simp only [one_smul, hcl, trialInputAmplitudes_block] at h
    dsimp only [ρout]
    rw [← hrun, h, trialSuccessEnsemble, recordedBlock_bind_finite]
    apply Finset.sum_congr rfl
    intro label _
    let q := equatorialDensity (groupTurns (label * shift))
    have he :
      (G.labelEstimateLaw b label).map (fun estimate => (some estimate, q)) =
        ((G.labelEstimateLaw b label).map some).map (fun e => (e, q)) := by
      rw [PMF.map_comp]
      rfl
    rw [trialUniform_toReal D, he, recordedBlock_map_const, smul_comm]
  ext ⟨a, x⟩ ⟨a', y⟩
  by_cases he : a = a'
  · subst a'
    exact congrFun (congrFun (hblock a) x) y
  · simp only [PrimitiveCode.recordedState, Matrix.of_apply, he, ite_false]

end LevelledHE.Lib.GSetupAlt

end
