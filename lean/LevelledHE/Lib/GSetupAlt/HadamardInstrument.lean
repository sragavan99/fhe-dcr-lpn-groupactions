module

public import LevelledHE.Lib.GSetupAlt.HadamardTest

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open G G.TransitionArithmetic P2 Cslib.Quantum Matrix
open Lib.GTransition (reversibleProgramUnitary reversibleProgramUnitary_mulVec_ket labelTestAmplitude
  readWire setWire flip_apply)

theorem density_applyUnitary_one {X : Type*} [Fintype X] [DecidableEq X] (ρ : Density X) :
    ρ.applyUnitary 1 = ρ := by
  apply Subtype.ext
  change (1 : Matrix X X ℂ) * ρ.val * star 1 = ρ.val
  simp

/-- The reset applies NOT to outcome one and acts trivially at outcome zero. -/
noncomputable def testResetUnitary (b : ℕ) (bit : Bool) : Gate (trialTestQubits b) :=
  if bit then reversibleProgramUnitary (trialTestQubits b) [.flip 0] else 1

theorem flip_testControl_eq (b width : ℕ) :
    (P2.Program.flip (testControl b) : P2.Program b width (trialTestQubits b) Unit) =
      applyReversible [.flip 0] := by
  have h : (ReversibleGate.flip 0).WellFormed (trialTestQubits b) := (testControl b).isLt
  unfold applyReversible
  change P2.Program.flip (testControl b) =
    (if valid : (ReversibleGate.flip 0).WellFormed (trialTestQubits b) then
      (ReversibleGate.flip 0).expand.attach.forM fun gate =>
        P2.Program.applyGate gate.val (ReversibleGate.expand_wellFormed valid gate.property)
    else pure ()).bind (fun _ => pure ())
  rw [dite_eq_left h]
  rfl

/-- The exact suffix law, with its reported bit and the physical reset of the control. -/
theorem runJointFrom_hadamardTestSuffix {b width : ℕ} (ideal : Gate (b + width + width))
    (s : G.FixedSchedule b width) (ρ : Density (QWord (trialTestQubits b)))
    (history record : List Bool) :
    G.Program.runJointFrom ideal s (hadamardTestSuffix b width) ρ history record =
      (ρ.measure fun w => w (testControl b)).map fun (bit, post) =>
        (history ++ [bit], record ++ [bit], bit, post.applyUnitary (testResetUnitary b bit)) := by
  classical
  change ((ρ.measure fun w => w (testControl b)).bind fun (bit, post) =>
    G.Program.runJointFrom ideal s (if bit then (P2.Program.flip (testControl b)).bind (fun _ => pure bit)
      else pure bit) post (history ++ [bit]) (record ++ [bit])) = _
  unfold PMF.map
  congr 1
  funext x
  rcases x with ⟨bit, post⟩
  cases bit
  · simp only [Function.comp_apply, Bool.false_eq_true, ite_false,
      testResetUnitary, density_applyUnitary_one]
    rfl
  · simp only [ite_true, flip_testControl_eq, Lib.GInfra.runJointFrom_bind,
      Lib.GTransition.runJointFrom_applyReversible, PMF.pure_bind, testResetUnitary]
    rfl

/-- Run the frozen Hadamard test, retaining its outcome in both interpreter records. -/
theorem runJointFrom_hadamardTest {b width : ℕ} (ideal : Gate (b + width + width))
    (s : G.FixedSchedule b width) (order constant : ℕ) (sine : Bool)
    (ρ : Density (QWord (trialTestQubits b))) (history record : List Bool) :
    G.Program.runJointFrom ideal s (G.hadamardTest b order width constant sine) ρ history record =
      ((ρ.applyUnitary (hadamardTestUnitary b order constant sine)).measure
          fun w => w (testControl b)).map fun (bit, post) =>
        (history ++ [bit], record ++ [bit], bit, post.applyUnitary (testResetUnitary b bit)) := by
  rw [hadamardTest_eq_prefix_suffix]
  change G.Program.runJointFrom ideal s ((hadamardTestPrefix b order width constant sine).bind
    fun _ => hadamardTestSuffix b width) ρ history record = _
  rw [Lib.GInfra.runJointFrom_bind, runJointFrom_hadamardTestPrefix, PMF.pure_bind]
  exact runJointFrom_hadamardTestSuffix ideal s _ history record

/-- The diagonal projector used by the computational measurement of the control. -/
noncomputable def testOutcomeProjector (b : ℕ) (bit : Bool) :
    Matrix (QWord (trialTestQubits b)) (QWord (trialTestQubits b)) ℂ :=
  diagonal fun w => if w (testControl b) = bit then 1 else 0

/-- The unnormalized branch applies the prefix, the projector, and the conditional reset. -/
noncomputable def hadamardTestKraus (b order constant : ℕ) (sine bit : Bool) :
    Matrix (QWord (trialTestQubits b)) (QWord (trialTestQubits b)) ℂ :=
  (testResetUnitary b bit).val * (testOutcomeProjector b bit *
    (hadamardTestUnitary b order constant sine).val)

private theorem classicalDensityBranch_control {b : ℕ} (bit : Bool)
    (M : Matrix (QWord (trialTestQubits b)) (QWord (trialTestQubits b)) ℂ) :
    classicalDensityBranch (fun w => w (testControl b)) bit M =
      testOutcomeProjector b bit * M * star (testOutcomeProjector b bit) := by
  classical
  ext x y
  simp only [classicalDensityBranch_apply, testOutcomeProjector, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul, mul_diagonal]
  by_cases hx : x (testControl b) = bit <;>
    by_cases hy : y (testControl b) = bit <;> simp [hx, hy]

/-- The Kraus matrix gives the projected and reset density matrix before normalization. -/
theorem hadamardTestKraus_branch {b order constant : ℕ} (sine bit : Bool)
    (ρ : Density (QWord (trialTestQubits b))) :
    let ρ' := ρ.applyUnitary (hadamardTestUnitary b order constant sine)
    let R := (testResetUnitary b bit).val
    let K := hadamardTestKraus b order constant sine bit
    R * classicalDensityBranch (fun w => w (testControl b)) bit ρ'.val * star R =
      K * ρ.val * star K := by
  dsimp only [Density.applyUnitary, hadamardTestKraus]
  simp only [classicalDensityBranch_control, star_mul, mul_assoc]

variable {b order : ℕ} [NeZero order]

theorem testFourierColumn_eq_zero_of_control_ne (hb : order ≤ 2 ^ b)
    (bit : Bool) (label : ZMod order) (w : QWord (trialTestQubits b))
    (hw : w (testControl b) ≠ bit) : testFourierColumn hb bit label w = 0 := by
  classical
  unfold testFourierColumn
  apply Finset.sum_eq_zero
  intro a _
  exact ite_eq_right fun h => hw ((congrFun h _).trans (testWord_control hb bit a))

private theorem testOutcomeProjector_mulVec (hb : order ≤ 2 ^ b)
    (bit sector : Bool) (label : ZMod order) :
    testOutcomeProjector b bit *ᵥ testFourierColumn hb sector label =
      if bit = sector then testFourierColumn hb sector label else 0 := by
  funext w
  rw [testOutcomeProjector, mulVec_diagonal]
  by_cases hw : w (testControl b) = sector
  · by_cases h : bit = sector <;> simp [hw, h, eq_comm]
  · by_cases h : bit = sector <;>
      simp [h, testFourierColumn_eq_zero_of_control_ne hb sector label w hw]

private theorem flip_testWord (hb : order ≤ 2 ^ b) (a : ZMod order) :
    (ReversibleGate.flip 0).apply (testWord hb true a) = testWord hb false a := by
  funext i
  rw [flip_apply]
  have h : readWire (testWord hb true a) 0 = true := rfl
  rw [h]
  by_cases hi : i.val = 0 <;> simp [setWire, testWord, hi]

private theorem testResetUnitary_mulVec (hb : order ≤ 2 ^ b) (bit : Bool) (label : ZMod order) :
    (testResetUnitary b bit).val *ᵥ testFourierColumn hb bit label =
      testFourierColumn hb false label := by
  cases bit
  · simp [testResetUnitary]
  · have well_formed : ∀ g ∈ [ReversibleGate.flip 0], g.WellFormed (trialTestQubits b) := by
      intro g hg
      simp only [List.mem_singleton] at hg
      subst g
      exact (testControl b).isLt
    simp only [testResetUnitary, ite_true, testFourierColumn_eq_sum, mulVec_sum, mulVec_smul,
      reversibleProgramUnitary_mulVec_ket _ well_formed, List.foldl_cons, List.foldl_nil, flip_testWord]

/-- In each outcome branch the control is back at zero and the Fourier coefficient is
multiplied by the amplitude for the measured bit. -/
theorem hadamardTestKraus_mulVec (hb : order ≤ 2 ^ b) (constant : ℕ) (sine bit : Bool)
    (label : ZMod order) :
    hadamardTestKraus b order constant sine bit *ᵥ testFourierColumn hb false label =
      labelTestAmplitude (groupTurns (label * (constant : ZMod order))) sine bit •
        testFourierColumn hb false label := by
  have h := hadamardTestUnitary_mulVec hb constant sine label
  have hsum :
      (hadamardTestUnitary b order constant sine).val *ᵥ testFourierColumn hb false label =
        ∑ k : Bool, labelTestAmplitude (groupTurns (label * (constant : ZMod order))) sine k •
          testFourierColumn hb k label := by
    rw [h]
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hadamardTestKraus, ← mulVec_mulVec, ← mulVec_mulVec, hsum, Fintype.sum_bool]
  simp only [mulVec_add, mulVec_smul, testOutcomeProjector_mulVec]
  cases bit <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
    smul_zero, zero_add, add_zero, mulVec_zero, testResetUnitary_mulVec]

/-- An outer product of two Fourier columns with zero control. -/
noncomputable def testFourierOuter (hb : order ≤ 2 ^ b) (label label' : ZMod order) :
    Matrix (QWord (trialTestQubits b)) (QWord (trialTestQubits b)) ℂ :=
  vecMulVec (testFourierColumn hb false label) (star (testFourierColumn hb false label'))

/-- The measured and reset instrument retains the off-diagonal Fourier terms in each
branch with the product of the left amplitude and the conjugate of the right amplitude. -/
theorem hadamardTestKraus_fourierOuter (hb : order ≤ 2 ^ b) (constant : ℕ) (sine bit : Bool)
    (label label' : ZMod order) :
    let K := hadamardTestKraus b order constant sine bit
    let c (a : ZMod order) := labelTestAmplitude (groupTurns (a * (constant : ZMod order))) sine bit
    K * testFourierOuter hb label label' * star K =
      (c label * star (c label')) • testFourierOuter hb label label' := by
  dsimp only [testFourierOuter]
  rw [mul_vecMulVec, vecMulVec_mul, star_eq_conjTranspose, ← star_mulVec,
    hadamardTestKraus_mulVec, hadamardTestKraus_mulVec]
  ext x y
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Matrix.smul_apply, star_mul]
  ring

theorem densityMeasure_branches {X A : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
    (ρ : Density X) (readout : X → A) :
    ∃ (law : PMF A) (post : A → Density X),
      ρ.measure readout = law.map (fun a => (a, post a)) ∧
      ∀ a, classicalDensityBranch readout a ρ.val = (law a).toReal • (post a).val := by
  classical
  let law := (POVM.basis.measureDensity ρ.val ρ.property).map readout
  let post (a : A) : Density X :=
    if h : a ∈ law.support then
      ⟨normalizeDensity (classicalDensityBranch readout a ρ.val),
        isDensityMatrix_normalize_classicalDensityBranch readout ρ.val ρ.property a h⟩
    else ρ
  have branches a : classicalDensityBranch readout a ρ.val = (law a).toReal • (post a).val := by
    by_cases h : a ∈ law.support
    · simp only [post, dite_eq_left h, law, map_measureDensity_basis_apply,
        ENNReal.toReal_ofReal
          (trace_classicalDensityBranch_pos_of_mem_support readout ρ.val ρ.property a h).le]
      exact (trace_smul_normalizeDensity
        (classicalDensityBranch_posSemidef readout a ρ.property.posSemidef)).symm
    · have hz : law a = 0 := (PMF.apply_eq_zero_iff law a).mpr h
      rw [hz, ENNReal.toReal_zero, zero_smul]
      exact classicalDensityBranch_eq_zero_of_not_mem_support readout ρ.val ρ.property a h
  exact ⟨law, post, Sanity.P2.Quantum.measure_of_branches ρ readout law post branches, branches⟩

/-- The exact frozen program's subnormalized joint branch is the conjugation by its
Kraus matrix, including at zero-probability outcomes. -/
theorem runJointFrom_hadamardTest_branches {b width : ℕ} (ideal : Gate (b + width + width))
    (s : G.FixedSchedule b width) (order constant : ℕ) (sine : Bool)
    (ρ : Density (QWord (trialTestQubits b))) (history record : List Bool) :
    ∃ (law : PMF Bool) (post : Bool → Density (QWord (trialTestQubits b))),
      G.Program.runJointFrom ideal s (G.hadamardTest b order width constant sine) ρ history record =
        law.map (fun bit => (history ++ [bit], record ++ [bit], bit, post bit)) ∧
      ∀ bit,
        let K := hadamardTestKraus b order constant sine bit
        K * ρ.val * star K = (law bit).toReal • (post bit).val := by
  obtain ⟨law, measured, hmeasure, hbranch⟩ :=
    densityMeasure_branches (ρ.applyUnitary (hadamardTestUnitary b order constant sine))
      (fun w => w (testControl b))
  refine ⟨law, fun bit => (measured bit).applyUnitary (testResetUnitary b bit), ?_, ?_⟩
  · rw [runJointFrom_hadamardTest, hmeasure, PMF.map_comp]
    rfl
  · intro bit
    dsimp only
    rw [← hadamardTestKraus_branch sine bit ρ, hbranch, Matrix.mul_smul, Matrix.smul_mul]
    rfl

end LevelledHE.Lib.GSetupAlt

end
