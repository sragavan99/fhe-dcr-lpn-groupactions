module

public import LevelledHE.Lib.GTransition.LatentTerm
public import LevelledHE.Lib.GTransition.TrialContinuation

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib Cslib.Probability
open P2 (Density QWord groupTurns equatorialDensity)

noncomputable def actorFailureProbability {b : ℕ} (D : G.GroupAction b) (pair : P2.PointPair D.Point) :
    Set.Icc (0 : ℝ) 1 :=
  let law := (rawTrialOutputLaw D pair).map Prod.fst
  ⟨(law none).toReal, ENNReal.toReal_nonneg, by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one law none)⟩

/-- Label and estimate for one ideal replacement trial. The true label can be sampled
even on actor exhaustion because that branch ignores its value. -/
noncomputable def latentTrial {order : ℕ} [NeZero order] (b : ℕ) (failure : Set.Icc (0 : ℝ) 1) :
    PMF (ZMod order × Option (ZMod order)) :=
  (PMF.uniformOfFintype (ZMod order)).bind fun label =>
    ((PMF.coin failure).bind fun failed =>
      if failed then PMF.pure none else (labelEstimateLaw b label).map some).map (label, ·)

/-- The checked term draws exactly the projection that flags correct estimates. -/
theorem latentTrial_map_checked {order : ℕ} [NeZero order] (b : ℕ) (failure : Set.Icc (0 : ℝ) 1) :
    (latentTrial (order := order) b failure).map (fun (label, estimate) => (label, estimate == some label)) =
      checkedLabel b failure := by
  unfold latentTrial checkedLabel
  rw [PMF.map_bind]
  congr 1
  funext label
  rw [PMF.map_comp]
  simp only [PMF.map_bind]
  congr 1
  funext failed
  cases failed
  · simp only [Bool.false_eq_true, ite_false, PMF.map_comp]
    congr 1
  · simp only [ite_true, PMF.pure_map]
    rfl

/-- The installed state depends on the true label while the controller sees its estimate. -/
noncomputable def latentTrialOutput {order : ℕ} (shift : ZMod order) (event :
    ZMod order × Option (ZMod order)) : Option (ZMod order) × Density (QWord 1) :=
  match event.2 with
  | none => (none, Density.basis (fun _ => false))
  | some estimate => (some estimate, equatorialDensity (groupTurns (event.1 * shift)))

theorem latentTrial_map_output {order : ℕ} [NeZero order] (b : ℕ) (failure : Set.Icc (0 : ℝ) 1)
    (shift : ZMod order) :
    (latentTrial b failure).map (latentTrialOutput shift) =
      (PMF.coin failure).bind fun failed =>
        if failed then PMF.pure (none, Density.basis (fun _ => false)) else trialSuccessEnsemble b shift := by
  unfold latentTrial trialSuccessEnsemble
  rw [ProbComp.eval_uniform, PMF.map_bind]
  simp_rw [PMF.map_comp, PMF.map_bind]
  rw [PMF.bind_comm]
  congr 1
  funext failed
  cases failed
  · simp only [Bool.false_eq_true, ite_false, PMF.map_comp]
    rfl
  · simp only [ite_true, PMF.pure_map, Function.comp_apply, latentTrialOutput, PMF.bind_const]

end LevelledHE.Lib.GTransition

end
