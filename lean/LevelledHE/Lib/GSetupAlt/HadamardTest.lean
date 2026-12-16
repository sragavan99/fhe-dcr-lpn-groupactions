module

public import LevelledHE.Lib.GLevelledAlt.TrialTranslation
import LevelledHE.Lib.GLevelled.ProgramFacts
public import LevelledHE.Lib.GTransition.Reversible
public import LevelledHE.Lib.GTransition.TrialFourier

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open G G.TransitionArithmetic P2 Cslib.Quantum Matrix
open Lib.GLevelledAlt (controlledTranslation_apply controlledTranslation_wellFormed)
open Lib.GTransition (readWire reversibleProgramUnitary reversibleProgramUnitary_mulVec_ket
  qft_translation_eigenvector labelTestAmplitude)

def testControl (b : ℕ) : Fin (trialTestQubits b) :=
  ⟨0, by unfold trialTestQubits; omega⟩

/-- Embed the control and actor and initialize the translation workspace to zero. -/
def testWord {b order : ℕ} [NeZero order] (hb : order ≤ 2 ^ b) (bit : Bool)
    (a : ZMod order) : QWord (trialTestQubits b) :=
  fun i => if i.val = 0 then bit else
    if h : i.val - 1 < b then groupEncoding hb a ⟨i.val - 1, h⟩ else false

@[simp] theorem testWord_control {b order : ℕ} [NeZero order] (hb : order ≤ 2 ^ b)
    (bit : Bool) (a : ZMod order) : testWord hb bit a (testControl b) = bit := rfl

private theorem testWord_off_control {b order : ℕ} [NeZero order] (hb : order ≤ 2 ^ b)
    (a : ZMod order) (bit bit' : Bool) (i : Fin (trialTestQubits b))
    (hi : i ≠ testControl b) : testWord hb bit a i = testWord hb bit' a i := by
  have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
  simp only [testWord, ite_eq_right hval]

theorem actorWire_lt {b : ℕ} (i : Fin b) : 1 + i.val < trialTestQubits b := by
  have := i.isLt
  unfold trialTestQubits
  omega

@[simp] theorem testWord_actor {b order : ℕ} [NeZero order] (hb : order ≤ 2 ^ b)
    (bit : Bool) (a : ZMod order) (i : Fin b) :
    testWord hb bit a ⟨1 + i.val, actorWire_lt i⟩ = groupEncoding hb a i := by
  have hs : 1 + i.val - 1 = i.val := by omega
  simp [testWord, hs, i.isLt]

private theorem testWord_work {b order : ℕ} [NeZero order] (hb : order ≤ 2 ^ b)
    (bit : Bool) (a : ZMod order) (i : Fin (trialTestQubits b)) (hi : 1 + b ≤ i.val) :
    testWord hb bit a i = false := by
  simp only [testWord, ite_eq_right (show i.val ≠ 0 by omega),
    dite_eq_right (show ¬i.val - 1 < b by omega)]

private theorem read_testWord_work {b order : ℕ} [NeZero order] (hb : order ≤ 2 ^ b)
    (bit : Bool) (a : ZMod order) (i : ℕ) (hi : 1 + b ≤ i) :
    readWire (testWord hb bit a) i = false := by
  by_cases h : i < trialTestQubits b
  · rw [readWire, dite_eq_left h]
    exact testWord_work hb bit a ⟨i, h⟩ hi
  · simp only [readWire, dite_eq_right h]

theorem testWord_injective {b order : ℕ} [NeZero order] (hb : order ≤ 2 ^ b) (bit : Bool) :
    Function.Injective (testWord hb bit) := by
  intro a a' h
  apply (groupEncoding hb).injective
  funext i
  simpa only [testWord_actor] using congrFun h ⟨1 + i.val, actorWire_lt i⟩

/-- On the test words the reversible circuit subtracts the constant precisely when the
control is set, and returns all work wires to zero. -/
theorem controlledTranslation_testWord {b order : ℕ} [NeZero order]
    (hb : order ≤ 2 ^ b) (constant : ℕ) (bit : Bool) (a : ZMod order) :
    (controlledTranslation b order constant).gates.foldl (fun w g => g.apply w)
        (testWord hb bit a) =
      testWord hb bit (if bit then a - (constant : ZMod order) else a) := by
  let w := testWord hb bit a
  have hcontrol : readWire w 0 = bit := rfl
  have hactor (i : Fin b) : readWire w (1 + i.val) = groupEncoding hb a i := by
    rw [readWire, dite_eq_left (actorWire_lt i)]
    exact testWord_actor hb bit a i
  have h := controlledTranslation_apply (constant := constant) hb a w hactor
    (read_testWord_work hb bit a)
  dsimp only at h
  rw [hcontrol] at h
  obtain ⟨hc, ha, hz⟩ := h
  funext i
  by_cases h0 : i.val = 0
  · have hi : i = testControl b := Fin.ext h0
    subst i
    rw [testWord_control]
    exact hc
  · by_cases hi : i.val - 1 < b
    · let j : Fin b := ⟨i.val - 1, hi⟩
      have hij : (⟨1 + j.val, actorWire_lt j⟩ : Fin (trialTestQubits b)) = i :=
        Fin.ext (by change 1 + (i.val - 1) = i.val; omega)
      rw [← hij, testWord_actor]
      simpa only [readWire, dite_eq_left (actorWire_lt j)] using ha j
    · rw [testWord_work hb _ _ i (by omega)]
      simpa only [readWire, dite_eq_left i.isLt] using hz i.val (by omega)

variable {b order : ℕ} [NeZero order]

/-- The group Fourier column, with the test control fixed and workspace blank. -/
noncomputable def testFourierColumn (hb : order ≤ 2 ^ b) (bit : Bool) (label : ZMod order) :
    QWord (trialTestQubits b) → ℂ := fun w => by
  classical
  exact ∑ a, if w = testWord hb bit a then (qft order).val a label else 0

theorem testFourierColumn_eq_sum (hb : order ≤ 2 ^ b) (bit : Bool) (label : ZMod order) :
    testFourierColumn hb bit label =
      ∑ a, (qft order).val a label • (ket (testWord hb bit a)).ofLp := by
  classical
  funext w
  simp only [testFourierColumn, Finset.sum_apply, Pi.smul_apply, ket_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- The circuit acts diagonally on the Fourier columns in the active control sector. -/
theorem controlledTranslation_testFourierColumn (hb : order ≤ 2 ^ b) (constant : ℕ)
    (bit : Bool) (label : ZMod order) :
    (reversibleProgramUnitary (trialTestQubits b) (controlledTranslation b order constant).gates).val *ᵥ
        testFourierColumn hb bit label =
      (if bit then turnPhase (groupTurns (label * (constant : ZMod order))) else 1) •
        testFourierColumn hb bit label := by
  classical
  simp only [testFourierColumn_eq_sum, mulVec_sum, mulVec_smul,
    reversibleProgramUnitary_mulVec_ket _ (controlledTranslation_wellFormed b order constant),
    controlledTranslation_testWord]
  cases bit
  · simp
  · simp only [ite_true, Finset.smul_sum]
    let offset : ZMod order := constant
    refine Fintype.sum_equiv (Equiv.subRight offset) _ _ fun a => ?_
    change (qft order).val a label • (ket (testWord hb true (a - offset))).ofLp =
      turnPhase (groupTurns (label * offset)) •
        ((qft order).val (a - offset) label • (ket (testWord hb true (a - offset))).ofLp)
    rw [smul_smul, ← qft_translation_eigenvector, sub_add_cancel]

private theorem matrix_mulVec_ket {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℂ) (x y : X) : (M *ᵥ (ket x).ofLp) y = M y x := by
  simp [mulVec, dotProduct, ket_apply, mul_ite]

private theorem control_place_mulVec_ket (hb : order ≤ 2 ^ b)
    (U : Gate 1) (bit : Bool) (a : ZMod order) :
    (place (oneWire (testControl b)) U).val *ᵥ (ket (testWord hb bit a)).ofLp =
      ∑ k : Bool, U.val (fun _ => k) (fun _ => bit) • (ket (testWord hb k a)).ofLp := by
  classical
  funext w
  rw [matrix_mulVec_ket, place_apply]
  change (if ∀ j, (¬∃ _ : Fin 1, testControl b = j) → w j = testWord hb bit a j then
    U.val (fun _ => w (testControl b)) (fun _ => bit) else 0) = _
  have hoff : (∀ j, (¬∃ _ : Fin 1, testControl b = j) → w j = testWord hb bit a j) ↔
      ∀ j, j ≠ testControl b → w j = testWord hb bit a j := by
    simp [ne_comm]
  have heq (k : Bool) :
      w = testWord hb k a ↔
        (∀ j, j ≠ testControl b → w j = testWord hb bit a j) ∧ w (testControl b) = k := by
    constructor
    · intro h
      refine ⟨fun j hj => (congrFun h j).trans ?_, ?_⟩
      · exact testWord_off_control hb a k bit j hj
      · rw [h, testWord_control]
    · rintro ⟨h, hk⟩
      funext j
      by_cases hj : j = testControl b
      · simpa only [hj, testWord_control] using hk
      · exact (h j hj).trans (testWord_off_control hb a bit k j hj)
  rw [if_congr hoff rfl rfl]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply, heq, Fintype.sum_bool]
  by_cases h : ∀ j, j ≠ testControl b → w j = testWord hb bit a j
  · cases hk : w (testControl b) <;> simp_all
  · simp [h]

/-- A one-wire gate acts on the Fourier columns by its two-by-two control matrix. -/
theorem control_place_mulVec_testFourierColumn (hb : order ≤ 2 ^ b)
    (U : Gate 1) (bit : Bool) (label : ZMod order) :
    (place (oneWire (testControl b)) U).val *ᵥ testFourierColumn hb bit label =
      ∑ k : Bool, U.val (fun _ => k) (fun _ => bit) • testFourierColumn hb k label := by
  classical
  simp only [testFourierColumn_eq_sum, mulVec_sum, mulVec_smul, control_place_mulVec_ket,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_smul, mul_comm]

/-- The Hadamard on the control wire, used before and after the translation. -/
noncomputable def testHadamard (b : ℕ) : Gate (trialTestQubits b) :=
  place (oneWire (testControl b)) Gate.hadamard

private noncomputable def hadamardScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem testHadamard_mulVec (hb : order ≤ 2 ^ b) (bit : Bool) (label : ZMod order) :
    (testHadamard b).val *ᵥ testFourierColumn hb bit label =
      hadamardScale • testFourierColumn hb false label +
        ((if bit then -1 else 1) * hadamardScale) • testFourierColumn hb true label := by
  rw [testHadamard, control_place_mulVec_testFourierColumn, Fintype.sum_bool]
  simp only [Gate.hadamard_apply, Bool.false_and, Bool.true_and, Bool.false_eq_true,
    ite_false, one_mul, hadamardScale]
  exact add_comm _ _

/-- The sine test applies six T gates, implementing the inverse of S. -/
noncomputable def testPhase (b : ℕ) (sine : Bool) : Gate (trialTestQubits b) :=
  (place (oneWire (testControl b)) Gate.phaseT) ^ (if sine then 6 else 0)

private noncomputable def tScalar (bit : Bool) : ℂ :=
  if bit then Complex.exp (Complex.I * (Real.pi / 4)) else 1

private theorem control_phaseT_mulVec (hb : order ≤ 2 ^ b) (bit : Bool) (label : ZMod order) :
    (place (oneWire (testControl b)) Gate.phaseT).val *ᵥ testFourierColumn hb bit label =
      tScalar bit • testFourierColumn hb bit label := by
  cases bit <;> simp [control_place_mulVec_testFourierColumn, tScalar]

private theorem control_phaseTPow_mulVec (hb : order ≤ 2 ^ b) (bit : Bool) (label : ZMod order)
    (k : ℕ) :
    ((place (oneWire (testControl b)) Gate.phaseT) ^ k).val *ᵥ testFourierColumn hb bit label =
      tScalar bit ^ k • testFourierColumn hb bit label := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Submonoid.coe_mul, ← mulVec_mulVec, ih, mulVec_smul,
      control_phaseT_mulVec, smul_smul, pow_succ]

private theorem tScalar_six : tScalar true ^ 6 = -Complex.I := by
  simp only [tScalar, ite_true, ← Complex.exp_natCast_mul, Nat.cast_ofNat]
  rw [show (6 : ℂ) * (Complex.I * (Real.pi / 4)) =
      Real.pi / 2 * Complex.I + Real.pi * Complex.I by ring,
    Complex.exp_add_pi_mul_I, Complex.exp_pi_div_two_mul_I]

private theorem testPhase_mulVec (hb : order ≤ 2 ^ b) (sine bit : Bool) (label : ZMod order) :
    (testPhase b sine).val *ᵥ testFourierColumn hb bit label =
      (if sine && bit then -Complex.I else 1) • testFourierColumn hb bit label := by
  rw [testPhase, control_phaseTPow_mulVec]
  cases sine <;> cases bit <;>
    simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, ite_false, ite_true,
      pow_zero, one_smul, show tScalar false = 1 from rfl, one_pow, tScalar_six]

/-- The unitary of the frozen test through its final Hadamard. -/
noncomputable def hadamardTestUnitary (b order constant : ℕ) (sine : Bool) :
    Gate (trialTestQubits b) :=
  testHadamard b * (testPhase b sine *
    (reversibleProgramUnitary (trialTestQubits b) (controlledTranslation b order constant).gates *
      testHadamard b))

/-- The premeasurement test amplitude, including the inverse-S rotation for the sine test. -/
theorem hadamardTestUnitary_mulVec (hb : order ≤ 2 ^ b) (constant : ℕ)
    (sine : Bool) (label : ZMod order) :
    (hadamardTestUnitary b order constant sine).val *ᵥ testFourierColumn hb false label =
      fun w => ∑ bit : Bool,
        labelTestAmplitude (groupTurns (label * (constant : ZMod order))) sine bit *
          testFourierColumn hb bit label w := by
  have hsq : hadamardScale * hadamardScale = 1 / 2 := by
    rw [hadamardScale, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [hadamardTestUnitary, Submonoid.coe_mul, ← mulVec_mulVec,
    testHadamard_mulVec, mulVec_add, mulVec_smul, controlledTranslation_testFourierColumn,
    testPhase_mulVec, Fintype.sum_bool, Bool.false_eq_true, Bool.and_false, Bool.and_true,
    ite_false, ite_true, one_mul]
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, labelTestAmplitude,
    Bool.false_eq_true, ite_false, ite_true, one_mul]
  linear_combination
    (testFourierColumn hb false label w + testFourierColumn hb true label w +
      ((if sine then -Complex.I else 1) * turnPhase (groupTurns (label * (constant : ZMod order)))) *
        (testFourierColumn hb false label w - testFourierColumn hb true label w)) * hsq

def applyTestHadamard (b width : ℕ) : P2.Program b width (trialTestQubits b) Unit :=
  P2.Program.applyGate (.h (testControl b)) (testControl b).isLt

def applyTestPhase (b width : ℕ) (sine : Bool) :
    P2.Program b width (trialTestQubits b) Unit :=
  if sine then
    (List.range 6).forM fun _ => P2.Program.applyGate (.t (testControl b)) (testControl b).isLt
  else pure ()

/-- The part of the test executed before its single measurement. -/
def hadamardTestPrefix (b order width constant : ℕ) (sine : Bool) :
    P2.Program b width (trialTestQubits b) Unit := do
  applyTestHadamard b width
  applyReversible (controlledTranslation b order constant).gates
  applyTestPhase b width sine
  applyTestHadamard b width

/-- Measure the test control, return it to zero, and retain the outcome. -/
def hadamardTestSuffix (b width : ℕ) : P2.Program b width (trialTestQubits b) Bool := do
  let bit ← P2.Program.measureBit (testControl b)
  if bit then P2.Program.flip (testControl b)
  pure bit

theorem hadamardTest_eq_prefix_suffix (b order width constant : ℕ) (sine : Bool) :
    G.hadamardTest b order width constant sine =
      (hadamardTestPrefix b order width constant sine >>= fun _ => hadamardTestSuffix b width) := by
  unfold G.hadamardTest hadamardTestPrefix
  simp only [bind_assoc (m := P2.Program b width (trialTestQubits b)) _ _ _]
  cases sine <;> rfl

theorem density_applyUnitary_mul {X : Type*} [Fintype X] [DecidableEq X]
    (ρ : Density X) (U V : unitaryGroup X ℂ) :
    (ρ.applyUnitary U).applyUnitary V = ρ.applyUnitary (V * U) := by
  apply Subtype.ext
  change V.val * (U.val * ρ.val * star U.val) * star V.val =
    (V.val * U.val) * ρ.val * star (V.val * U.val)
  simp only [star_mul, mul_assoc]

private theorem paperUnitary_replicate {n : ℕ} (g : Lib.GSetup.BoundedPaperGate n)
    (k : ℕ) (U : Gate n) :
    (List.replicate k g).foldl (fun acc gate => gate.val.matrix gate.property * acc) U =
      g.val.matrix g.property ^ k * U := by
  induction k generalizing U with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, ← mul_assoc, ← pow_succ]

private theorem runJointFrom_applyTestHadamard {b width : ℕ} (ideal : Gate (b + width + width))
    (s : G.FixedSchedule b width) (ρ : Density (QWord (trialTestQubits b)))
    (history record : List Bool) :
    G.Program.runJointFrom ideal s (applyTestHadamard b width) ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (testHadamard b)) := rfl

private theorem runJointFrom_applyTestPhase {b width : ℕ} (ideal : Gate (b + width + width))
    (s : G.FixedSchedule b width) (sine : Bool) (ρ : Density (QWord (trialTestQubits b)))
    (history record : List Bool) :
    G.Program.runJointFrom ideal s (applyTestPhase b width sine) ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (testPhase b sine)) := by
  let g : Lib.GSetup.BoundedPaperGate (trialTestQubits b) :=
    ⟨.t (testControl b), (testControl b).isLt⟩
  let k : ℕ := if sine then 6 else 0
  have heq : applyTestPhase b width sine =
      (List.replicate k g).forM (fun gate => P2.Program.applyGate gate.val gate.property) := by
    cases sine <;> rfl
  rw [heq, Lib.GTransition.runJointFrom_applyGateList]
  unfold Lib.GSetup.paperUnitary
  rw [paperUnitary_replicate, mul_one]
  rfl

/-- The prefix updates the whole density matrix by its unitary and adds no records. -/
theorem runJointFrom_hadamardTestPrefix {b width : ℕ} (ideal : Gate (b + width + width))
    (s : G.FixedSchedule b width) (order constant : ℕ) (sine : Bool)
    (ρ : Density (QWord (trialTestQubits b))) (history record : List Bool) :
    G.Program.runJointFrom ideal s (hadamardTestPrefix b order width constant sine) ρ
        history record =
      PMF.pure (history, record, (), ρ.applyUnitary (hadamardTestUnitary b order constant sine)) := by
  change G.Program.runJointFrom ideal s ((applyTestHadamard b width).bind fun _ =>
    (applyReversible (controlledTranslation b order constant).gates).bind fun _ =>
      (applyTestPhase b width sine).bind fun _ => applyTestHadamard b width) ρ history record = _
  simp only [Lib.GInfra.runJointFrom_bind, runJointFrom_applyTestHadamard,
    PMF.pure_bind, Lib.GTransition.runJointFrom_applyReversible, runJointFrom_applyTestPhase,
    density_applyUnitary_mul, hadamardTestUnitary, mul_assoc]

end LevelledHE.Lib.GSetupAlt

end
