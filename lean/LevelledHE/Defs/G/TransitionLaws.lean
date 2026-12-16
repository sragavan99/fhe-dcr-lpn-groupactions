module

public import LevelledHE.Defs.G.Procedures
public import LevelledHE.Defs.G.Transition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The retained quantum output and labelled trial ensemble -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Probability Cslib.Quantum P2

/-- Discard all wires other than the indicated qubit. -/
noncomputable def retainQubit {n : ℕ} (wire : Fin n) (state : Density (QWord n)) : Density (QWord 1) := by
  classical
  exact (state.reindex (splitEquiv (oneWire wire)).symm).discardSecond

/-- The classical result and retained qubit of a procedure. On failure the qubit slot is
filled with a fixed zero state; callers only receive the failure indication. -/
noncomputable def runQubitOutput {b n : ℕ} {A : Type} (D : GroupAction b)
    (schedule : FixedSchedule b D.pointBits) (program : P2.Program b D.pointBits n (Option A))
    (wire : Fin n) (state : Density (QWord n)) : PMF (Option A × Density (QWord 1)) :=
  (G.Program.runJoint D schedule program state).map fun (_, _, result, final) =>
    (result, if result.isSome then retainQubit wire final else Density.basis (fun _ => false))

/-- The classical estimate and trial qubit, or failure, using the exact coherent action. -/
noncomputable def rawTrialOutputLaw {b : ℕ} (D : GroupAction b) (pair : PointPair D.Point) :
    PMF (Option D.Group × Density (QWord 1)) :=
  let proc := rawTrialProcedure D pair
  runQubitOutput D .exact proc.program (rawTrialWire b D.pointBits) proc.initialState

/-- The representative turns of position `i` in the label's sequence of doublings. -/
noncomputable def labelTurns {order : ℕ} (label : ZMod order) (i : ℕ) : ℝ :=
  groupTurns ((2 : ZMod order) ^ i * label)

/-- The probability of a wrong estimate conditional on a true label in `lem:g-label`. -/
noncomputable def trialLabelError (b : ℕ) : ℝ :=
  4 * ((b : ℝ) + 1) * Real.exp (-128 * ((b : ℝ) + 1) ^ 2)

/-- The outcome probabilities of a test on a translation eigenvector of the given phase. -/
noncomputable def labelTestLaw (φ : ℝ) (sine : Bool) : PMF Bool := by
  let mean := if sine then Real.sin (2 * Real.pi * φ) else Real.cos (2 * Real.pi * φ)
  have bounds : -1 ≤ mean ∧ mean ≤ 1 := by
    by_cases kind : sine
    · simp only [mean, kind, ite_true]
      exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    · simp only [mean, kind]
      exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  exact PMF.ofFintype (fun bit => ENNReal.ofReal ((1 + (if bit then -mean else mean)) / 2)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (by linarith [bounds.2]) (by linarith [bounds.1])]
    convert ENNReal.ofReal_one using 2; ring)

/-- The estimate law at a fixed true label. Conditional on that label, all the measurements
of each type, at all doublings, are independent. -/
noncomputable def labelEstimateLaw (b : ℕ) {order : ℕ} (label : ZMod order) : PMF (ZMod order) :=
  let scores := PMF.pi fun key : Fin (b + 1) × Bool =>
    PMF.iid (labelTestLaw (labelTurns label key.1.val) key.2) (trialRepetitions b)
  scores.map fun outcomes =>
    let mean := fun i t =>
      ((∑ j : Fin (trialRepetitions b), hadamardScore (outcomes (i, t) j) : ℤ) : ℚ) /
        trialRepetitions b
    estimateLabel b order fun i => (mean i false, mean i true)

/-- The successful raw-trial ensemble. The latent label is uniform and the retained state
at that label is a pure equatorial qubit. This ensemble is compared as a cq matrix. -/
noncomputable def trialSuccessEnsemble {order : ℕ} [NeZero order] (b : ℕ) (shift : ZMod order) :
    PMF (Option (ZMod order) × Density (QWord 1)) :=
  (ProbComp.eval (ProbComp.uniform (ZMod order))).bind fun label =>
    (labelEstimateLaw b label).map fun estimate =>
      (some estimate, equatorialDensity (groupTurns (label * shift)))

/-- Phase's output as a classical header and one retained qubit, or failure. -/
noncomputable def phaseOutputLaw {b : ℕ} (D : GroupAction b) (schedule : FixedSchedule b D.pointBits)
    (J v : ℕ) (terms : List (PointPair D.Point × ℚ)) : PMF (Option D.Group × Density (QWord 1)) :=
  let raw := terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient)
  let prog := phaseProgramRaw b D.order D.pointBits J v raw
  runQubitOutput D schedule prog (phaseAccumulator b D.pointBits J v raw.length)
    (Density.basis (fun _ => false))

/-- The public polynomial evaluated at the hidden shift bits. -/
noncomputable def phaseTarget {m : ℕ} (coefficients : Fin m → ℚ) (bits : Fin m → Bool) : ℝ :=
  ∑ k : Fin m, (coefficients k : ℝ) * (bitNat (bits k) : ℝ)

/-- The permitted circular distance from the coefficient when a term ends. -/
noncomputable def phaseFilterWidth (J order : ℕ) : ℝ := 1 / ((2 : ℝ) ^ 14 * J) + 1 / (order : ℝ)

/-- The final error allowance of `lem:g-phase`. -/
noncomputable def phaseTolerance (J order : ℕ) : ℝ := 1 / (2 : ℝ) ^ 14 + (J : ℝ) / order

/-- The error allowance of the exact Phase run, prior to including imperfect coherent actions. -/
noncomputable def phaseExactError (b J v : ℕ) : ℝ :=
  (phaseTrialCap J v : ℝ) * (actionError b + trialLabelError b) +
    (J : ℝ) * Real.exp (-64 * ((v : ℝ) ^ 2 + 1))

/-- A good Phase ensemble can have any header law. Each good component has the prescribed
phase modulo one, within the given tolerance. Equality is of classical-quantum states, where
ensembles with different state decompositions can describe the same physical state. -/
def PhaseMixture {order : ℕ} (law : PMF (Option (ZMod order) × Density (QWord 1)))
    (actor : ZMod order) (target tolerance errorBound : ℝ) : Prop :=
  ∃ (error : ℝ) (good : PMF (ZMod order × ℝ))
    (bad : PMF (Option (ZMod order) × Density (QWord 1))),
    0 ≤ error ∧ error ≤ 1 ∧ error ≤ errorBound ∧
    (∀ result ∈ good.support, ∃ (ζ : ℝ) (period : ℤ),
      |ζ| ≤ tolerance ∧ result.2 = groupTurns (result.1 * actor) + target + ζ + period) ∧
    PrimitiveCode.recordedState law =
      ((1 - error : ℝ) : ℂ) • (PrimitiveCode.recordedState
        (good.map fun (header, φ) => (some header, equatorialDensity φ))) +
      (error : ℂ) • PrimitiveCode.recordedState bad

/-- The sum of the labels fused into one term up to the indicated prefix, with their recorded
signs. Term positions and fusion positions have separate indices. -/
def phaseRunningSum {order m fusions : ℕ} (terms : Fin fusions → Fin m) (labels : Fin fusions → ZMod order)
    (signs : List Bool) (term : Fin m) : ZMod order :=
  ∑ i : Fin fusions, if terms i = term then fusionSign (signs[i.val]?.getD false) (labels i) else 0

end LevelledHE.G
