module

public import LevelledHE.Lib.GRead.LaneProgram
public import LevelledHE.Lib.GSetup.SchedulePOVM
public import LevelledHE.Lib.GTransition.Mixture
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.GSetup Lib.GTransition Cslib.Probability Cslib.Quantum Matrix
open P2 (Density QWord PrimitiveCode splitWord groupTurns equatorialDensity)

private theorem testLaw_const_eq_map {A ι : Type*} [Fintype ι] [DecidableEq ι]
    (law : PMF (A × Density ι)) (read : A → Bool) :
    testLaw law (fun a => POVM.const (read a)) = law.map (read ∘ Prod.fst) := by
  unfold testLaw PMF.map
  congr 1
  funext x
  rcases x with ⟨a, state⟩
  exact POVM.measureDensity_const (read a) state.val state.property

private theorem formLaneLaw_readPOVM (p : Grid) (D : GroupAction p.b)
    (header : D.Group) (read : Lane p → Bool) :
    ∃ N : POVM Bool (QWord 1), ∀ ρ, (formLaneLaw p D header ρ).map read =
      N.measureDensity ρ.val ρ.property := by
  let coins := laneCoinQubits p
  let prog := formLaneProgram p D.order D.pointBits header.val
  have hz : prog.maxOperations true = 0 := zero_primitives_completeLane _ _ _ _ _
  have h := (HasPOVMSemantics.appendBasis (ι := QWord 1) () (fun _ : Fin coins => false)).bind
    (fun _ => HasPOVMSemantics.reindex () (splitWord 1 coins))
  have h' := h.bind (fun _ => runProjected_hasPOVMSemantics D .exact prog [] (onlyAction_of_zero_primitives hz))
  let accepted := fun record : List Bool × Lane p => POVM.const (ι := QWord (1 + coins)) (read record.2)
  obtain ⟨N, hN⟩ := h' accepted
  refine ⟨N, fun ρ => ?_⟩
  rw [← hN]
  simp only [PMF.pure_bind, accepted, testLaw_const_eq_map]
  unfold formLaneLaw G.Program.runController G.Program.runJoint
  dsimp only
  rw [runJointFrom_map_eq_projected, PMF.map_comp, PMF.map_comp]
  rfl

/-- The continuation that forms a lane from the Phase header and retained qubit. -/
noncomputable def laneFromPhase (p : Grid) (D : GroupAction p.b) :
    Option D.Group × Density (QWord 1) → PMF (Lane p)
  | (none, _) => PMF.pure (zeroLane p)
  | (some header, state) => formLaneLaw p D header state

private theorem laneFromPhase_readPOVM (p : Grid) (D : GroupAction p.b) (read : Lane p → Bool) :
    ∃ N : Option D.Group → POVM Bool (QWord 1), ∀ header ρ,
      (laneFromPhase p D (header, ρ)).map read = (N header).measureDensity ρ.val ρ.property := by
  choose M hM using fun header => formLaneLaw_readPOVM p D header read
  refine ⟨fun header => Option.elim header (POVM.const (read (zeroLane p))) M, ?_⟩
  rintro (_ | header) ρ
  · simp [laneFromPhase]
  · exact hM header ρ

private theorem summable_recorded_entry {A ι : Type*} [Fintype ι] [DecidableEq ι]
    (law : PMF (A × Density ι)) (a : A) (x y : ι) :
    Summable (fun state : Density ι => ((law (a, state)).toReal : ℂ) * state.val x y) := by
  have hinj : Function.Injective (Prod.mk a : Density ι → A × Density ι) :=
    fun _ _ h => congrArg Prod.snd h
  refine Summable.of_norm_bounded ((PMF.summable_toReal law).comp_injective hinj) fun state => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (density_entry_norm_le_one state x y)

private theorem testLaw_true_toReal_eq_blocks {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (law : PMF (A × Density ι)) (N : A → POVM Bool ι) :
    (testLaw law N true).toReal =
      ∑ a, ((N a).effect true * (PrimitiveCode.recordedState law).submatrix (Prod.mk a) (Prod.mk a)).trace.re := by
  let w (a : A) (s : Density ι) := (law (a, s)).toReal
  let E (a : A) := (N a).effect true
  let f (a : A) (s : Density ι) := w a s * ((N a).measureDensity s.val s.property true).toReal
  have hprob (a : A) (s : Density ι) : ((N a).measureDensity s.val s.property true).toReal =
      (E a * s.val).trace.re := by
    rw [POVM.measureDensity_apply, ENNReal.toReal_ofReal ((N a).densityProb_nonneg s.property.posSemidef true)]
    rfl
  have hs : Summable (fun x : A × Density ι => f x.1 x.2) := by
    apply Summable.of_norm_bounded (PMF.summable_toReal law)
    rintro ⟨a, s⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    apply mul_le_of_le_one_right ENNReal.toReal_nonneg
    exact (ENNReal.toReal_mono (by simp) (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
  unfold testLaw
  rw [PMF.bind_apply_toReal_tsum]
  change (∑' x : A × Density ι, f x.1 x.2) = _
  rw [hs.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f, hprob, PrimitiveCode.recordedState, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    submatrix_apply, Matrix.of_apply, ite_true]
  have hsum (i j : ι) : Summable (fun s : Density ι => E a i j * ((w a s : ℂ) * s.val j i)) :=
    (summable_recorded_entry law a j i).mul_left _
  have hre (i j : ι) : Summable (fun s : Density ι => (E a i j * ((w a s : ℂ) * s.val j i)).re) :=
    Complex.reCLM.summable (hsum i j)
  change (∑' s : Density ι, w a s * (∑ i, ∑ j, E a i j * s.val j i).re) =
    (∑ i, ∑ j, E a i j * (∑' s : Density ι, (w a s : ℂ) * s.val j i)).re
  simp only [Complex.re_sum, Finset.mul_sum]
  have hscale (s : Density ι) (i j : ι) :
      w a s * (E a i j * s.val j i).re = (E a i j * ((w a s : ℂ) * s.val j i)).re := by
    rw [mul_left_comm]
    exact (Complex.re_ofReal_mul _ _).symm
  simp only [hscale]
  rw [Summable.tsum_finsetSum (fun i _ => summable_sum (s := Finset.univ) (fun j _ => hre i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Summable.tsum_finsetSum (fun j _ => hre i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← tsum_mul_left, Complex.re_tsum (hsum i j)]

set_option backward.isDefEq.respectTransparency false in
private theorem laneReadProbability_eq_testLaw (p : Grid) (D : GroupAction p.b)
    (actor : D.Group) (bit : Bool) (N : Option D.Group → POVM Bool (QWord 1))
    (hN : ∀ header ρ, (laneFromPhase p D (header, ρ)).map (fun lane => lane.read actor.val == bit) =
      (N header).measureDensity ρ.val ρ.property)
    (law : PMF (Option D.Group × Density (QWord 1))) :
    laneReadProbability (law.bind (laneFromPhase p D)) actor.val bit = (testLaw law N true).toReal := by
  unfold laneReadProbability testLaw
  rw [PMF.map_bind]
  congr 1
  apply congrArg (fun f => law.bind f true)
  funext x
  rcases x with ⟨header, state⟩
  exact hN header state

/-- A read on the good Phase ensemble loses at most the bad weight. -/
theorem phaseMixture_lane_read_bound (p : Grid) (D : GroupAction p.b)
    (actor : D.Group) (bit : Bool) (target tolerance error lower : ℝ)
    (law : PMF (Option D.Group × Density (QWord 1)))
    (hmix : PhaseMixture law actor target tolerance error) (hlower : lower ≤ 1)
    (hgood : ∀ (header : D.Group) (φ ζ : ℝ) (period : ℤ),
      |ζ| ≤ tolerance → φ = groupTurns (header * actor) + target + ζ + period →
      lower ≤ laneReadProbability (formLaneLaw p D header (equatorialDensity φ)) actor.val bit) :
    lower - error ≤ laneReadProbability (law.bind (laneFromPhase p D)) actor.val bit := by
  classical
  obtain ⟨weight, good, bad, hw₀, hw₁, hw, hwgood, hmixture⟩ := hmix
  let goodLaw := good.map fun (header, φ) => (some header, equatorialDensity φ)
  obtain ⟨N, hN⟩ := laneFromPhase_readPOVM p D (fun lane => lane.read actor.val == bit)
  have hr := laneReadProbability_eq_testLaw p D actor bit N hN
  have heq :
      laneReadProbability (law.bind (laneFromPhase p D)) actor.val bit =
        (1 - weight) * laneReadProbability (goodLaw.bind (laneFromPhase p D)) actor.val bit +
          weight * laneReadProbability (bad.bind (laneFromPhase p D)) actor.val bit := by
    rw [hr, hr, hr, testLaw_true_toReal_eq_blocks, testLaw_true_toReal_eq_blocks,
      testLaw_true_toReal_eq_blocks]
    change PrimitiveCode.recordedState law =
      ((1 - weight : ℝ) : ℂ) • PrimitiveCode.recordedState goodLaw +
        (weight : ℂ) • PrimitiveCode.recordedState bad at hmixture
    rw [hmixture]
    have hblock (a : Option D.Group) :
        (((1 - weight : ℝ) : ℂ) • PrimitiveCode.recordedState goodLaw +
          ((weight : ℝ) : ℂ) • PrimitiveCode.recordedState bad).submatrix (Prod.mk a) (Prod.mk a) =
        ((1 - weight : ℝ) : ℂ) • (PrimitiveCode.recordedState goodLaw).submatrix (Prod.mk a) (Prod.mk a) +
          ((weight : ℝ) : ℂ) • (PrimitiveCode.recordedState bad).submatrix (Prod.mk a) (Prod.mk a) := rfl
    simp only [hblock, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hgoodLaw : lower ≤ laneReadProbability (goodLaw.bind (laneFromPhase p D)) actor.val bit := by
    let read (lane : Lane p) := lane.read actor.val == bit
    let k (result : D.Group × ℝ) := (formLaneLaw p D result.1 (equatorialDensity result.2)).map read
    unfold laneReadProbability
    rw [PMF.map_bind, PMF.bind_map]
    change lower ≤ (good.bind k true).toReal
    rw [PMF.bind_apply_toReal_tsum, ← mul_one lower, ← PMF.tsum_toReal good, ← tsum_mul_left]
    have hsum : Summable (fun result => (good result).toReal * (k result true).toReal) := by
      apply Summable.of_norm_bounded (PMF.summable_toReal good)
      intro result
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      apply mul_le_of_le_one_right ENNReal.toReal_nonneg
      exact (ENNReal.toReal_mono (by simp) (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
    simp only [mul_comm lower _]
    exact PMF.tsum_toReal_mul_mono_support good ((PMF.summable_toReal good).mul_right lower) hsum
      (fun result hresult => by
        obtain ⟨ζ, period, hζ, hφ⟩ := hwgood result hresult
        exact hgood result.1 result.2 ζ period hζ hφ)
  rw [heq]
  have hbad : 0 ≤ laneReadProbability (bad.bind (laneFromPhase p D)) actor.val bit :=
    ENNReal.toReal_nonneg
  have hle := mul_le_mul_of_nonneg_left hgoodLaw (sub_nonneg.mpr hw₁)
  nlinarith only [hle, mul_nonneg hw₀ hbad, mul_nonneg hw₀ (sub_nonneg.mpr hlower), hw]

end LevelledHE.Lib.GRead

end
