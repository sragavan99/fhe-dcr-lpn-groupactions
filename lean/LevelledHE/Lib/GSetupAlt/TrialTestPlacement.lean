module

public import LevelledHE.Lib.GSetupAlt.HadamardInstrument
public import LevelledHE.Lib.GRead.LanePlacement

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open G G.TransitionArithmetic P2 Cslib.Quantum Matrix
open Lib.GInfra (runJointFrom_bind place_trans place_eq_reindex_onFirst)
open Lib.GRead (program_rewire_bind)
open Lib.GSetup (BoundedPaperGate paperUnitary expandedGate)
open Lib.GTransition (reversibleProgramUnitary)
open scoped Kronecker

private theorem paperUnitary_cons {n : ℕ} (g : BoundedPaperGate n) (gs : List (BoundedPaperGate n)) :
    paperUnitary (g :: gs) = paperUnitary gs * g.val.matrix g.property := by
  unfold paperUnitary
  simp only [List.foldl_cons, mul_one]
  simpa only [one_mul] using
    (List.foldl_hom (· * g.val.matrix g.property)
      (g₁ := fun U (gate : BoundedPaperGate n) => gate.val.matrix gate.property * U)
      (g₂ := fun U (gate : BoundedPaperGate n) => gate.val.matrix gate.property * U)
      (l := gs) (init := 1)
      (fun U gate => (mul_assoc (gate.val.matrix gate.property) U (g.val.matrix g.property)).symm))

private theorem runJointFrom_rewire_gate {b width n total : ℕ}
    (ideal : Gate (b + width + width)) (s : G.FixedSchedule b width)
    (outer : Fin n ↪ Fin total) (g : PaperGate) (h : g.WellFormed n)
    (ρ : Density (QWord total)) (history record : List Bool) :
    G.Program.runJointFrom ideal s
        ((P2.Program.applyGate g h : P2.Program b width n Unit).rewire outer) ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (place outer (g.matrix h))) := by
  cases g with
  | h i =>
    simp only [P2.Program.applyGate, P2.Program.rewire, G.Program.runJointFrom, PaperGate.matrix]
    rw [place_trans]
    rfl
  | t i =>
    simp only [P2.Program.applyGate, P2.Program.rewire, G.Program.runJointFrom, PaperGate.matrix]
    rw [place_trans]
    rfl
  | cnot i j =>
    obtain ⟨hi, hj, hne⟩ := h
    simp only [P2.Program.applyGate, P2.Program.rewire, G.Program.runJointFrom, PaperGate.matrix]
    rw [place_trans]
    apply congrArg (fun U => PMF.pure (history, record, (), ρ.applyUnitary U))
    apply congrArg (fun e => place e Gate.cnot)
    apply Function.Embedding.ext
    intro k
    fin_cases k <;> rfl

private theorem runJointFrom_rewire_gateList {b width n total : ℕ}
    (ideal : Gate (b + width + width)) (s : G.FixedSchedule b width)
    (outer : Fin n ↪ Fin total) (gates : List (BoundedPaperGate n))
    (ρ : Density (QWord total)) (history record : List Bool) :
    G.Program.runJointFrom ideal s
        (((gates.forM fun g => P2.Program.applyGate g.val g.property)
            : P2.Program b width n Unit).rewire outer) ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (place outer (paperUnitary gates))) := by
  induction gates generalizing ρ with
  | nil =>
    simp only [paperUnitary, List.foldl_nil, map_one, density_applyUnitary_one]
    rfl
  | cons g gs ih =>
    change G.Program.runJointFrom ideal s (((P2.Program.applyGate g.val g.property).bind
      (fun _ => gs.forM fun a => P2.Program.applyGate a.val a.property)).rewire outer)
        ρ history record = _
    rw [program_rewire_bind, runJointFrom_bind, runJointFrom_rewire_gate, PMF.pure_bind]
    dsimp only
    rw [ih, density_applyUnitary_mul, paperUnitary_cons, map_mul]

private theorem expandedGate_forM {b width n : ℕ} (g : ReversibleGate) (h : g.WellFormed n) :
    ((expandedGate g h).forM fun gate => P2.Program.applyGate gate.val gate.property
      : P2.Program b width n Unit) =
      g.expand.attach.forM (fun a => P2.Program.applyGate a.val (g.expand_wellFormed h a.property)) := by
  simp only [expandedGate]
  induction g.expand.attach with
  | nil => rfl
  | cons a as ih =>
    change (P2.Program.applyGate a.val (g.expand_wellFormed h a.property)).bind _ =
      (P2.Program.applyGate a.val (g.expand_wellFormed h a.property)).bind _
    rw [ih]

/-- Rewiring a reversible gate list implements the placed unitary on arbitrary states. -/
theorem runJointFrom_rewire_reversible {b width n total : ℕ}
    (ideal : Gate (b + width + width)) (s : G.FixedSchedule b width)
    (outer : Fin n ↪ Fin total) (gates : List ReversibleGate)
    (ρ : Density (QWord total)) (history record : List Bool) :
    G.Program.runJointFrom ideal s
        ((applyReversible gates : P2.Program b width n Unit).rewire outer) ρ history record =
      PMF.pure (history, record, (),
        ρ.applyUnitary (place outer (reversibleProgramUnitary n gates))) := by
  induction gates generalizing ρ with
  | nil => exact runJointFrom_rewire_gateList ideal s outer [] ρ history record
  | cons g gs ih =>
    change G.Program.runJointFrom ideal s
      (((if h : g.WellFormed n then g.expand.attach.forM (fun a =>
        P2.Program.applyGate a.val (g.expand_wellFormed h a.property)) else pure ()).bind
          fun _ => applyReversible gs).rewire outer) ρ history record = _
    rw [program_rewire_bind, runJointFrom_bind, reversibleProgramUnitary, List.foldr_cons]
    by_cases h : g.WellFormed n
    · rw [dite_eq_left h, dite_eq_left h, ← expandedGate_forM, runJointFrom_rewire_gateList,
        PMF.pure_bind]
      dsimp only
      rw [ih, density_applyUnitary_mul, map_mul]
      rfl
    · rw [dite_eq_right h, dite_eq_right h]
      change (PMF.pure (history, record, (), ρ)).bind (fun (h, r, _, post) =>
        G.Program.runJointFrom ideal s ((applyReversible gs).rewire outer) post h r) = _
      rw [PMF.pure_bind]
      exact ih ρ

private theorem testTGates_forM {b width : ℕ} (sine : Bool) :
    applyTestPhase b width sine =
      ((List.replicate (if sine then 6 else 0)
        (⟨.t (testControl b), (testControl b).isLt⟩ : BoundedPaperGate (trialTestQubits b))).forM
          fun g => P2.Program.applyGate g.val g.property) := by
  cases sine <;> rfl

private theorem testTGates_unitary (b : ℕ) (sine : Bool) :
    paperUnitary (List.replicate (if sine then 6 else 0)
      (⟨.t (testControl b), (testControl b).isLt⟩ : BoundedPaperGate (trialTestQubits b))) =
      testPhase b sine := by
  unfold testPhase
  generalize (if sine then 6 else 0) = k
  induction k with
  | zero => simp [paperUnitary]
  | succ k ih =>
    rw [List.replicate_succ, paperUnitary_cons, ih, pow_succ]
    rfl

private theorem runJointFrom_rewire_applyTestHadamard {b width total : ℕ}
    (ideal : Gate (b + width + width)) (s : G.FixedSchedule b width)
    (outer : Fin (trialTestQubits b) ↪ Fin total) (ρ : Density (QWord total))
    (history record : List Bool) :
    G.Program.runJointFrom ideal s ((applyTestHadamard b width).rewire outer) ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (place outer (testHadamard b))) :=
  runJointFrom_rewire_gate ideal s outer (.h (testControl b)) (testControl b).isLt ρ history record

/-- The placed prefix acts by the placed unitary even on a state entangled with outside wires. -/
theorem runJointFrom_hadamardTestPrefix_rewire {b width total : ℕ}
    (ideal : Gate (b + width + width)) (s : G.FixedSchedule b width)
    (outer : Fin (trialTestQubits b) ↪ Fin total) (order constant : ℕ) (sine : Bool)
    (ρ : Density (QWord total)) (history record : List Bool) :
    G.Program.runJointFrom ideal s ((hadamardTestPrefix b order width constant sine).rewire outer)
        ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (place outer (hadamardTestUnitary b order constant sine))) := by
  change G.Program.runJointFrom ideal s (((applyTestHadamard b width).bind fun _ =>
    (applyReversible (controlledTranslation b order constant).gates).bind fun _ =>
      (applyTestPhase b width sine).bind fun _ => applyTestHadamard b width).rewire outer)
        ρ history record = _
  simp only [program_rewire_bind, runJointFrom_bind, runJointFrom_rewire_applyTestHadamard,
    PMF.pure_bind, runJointFrom_rewire_reversible, testTGates_forM, runJointFrom_rewire_gateList,
    testTGates_unitary, density_applyUnitary_mul, hadamardTestUnitary, map_mul, mul_assoc]

/-- The placed test measures the placed control and resets that wire, retaining both records. -/
theorem runJointFrom_hadamardTest_rewire {b width total : ℕ}
    (ideal : Gate (b + width + width)) (s : G.FixedSchedule b width)
    (outer : Fin (trialTestQubits b) ↪ Fin total) (order constant : ℕ) (sine : Bool)
    (ρ : Density (QWord total)) (history record : List Bool) :
    G.Program.runJointFrom ideal s ((G.hadamardTest b order width constant sine).rewire outer)
        ρ history record =
      ((ρ.applyUnitary (place outer (hadamardTestUnitary b order constant sine))).measure
        fun w => w (outer (testControl b))).map fun (bit, post) =>
          (history ++ [bit], record ++ [bit], bit, post.applyUnitary (place outer (testResetUnitary b bit))) := by
  rw [hadamardTest_eq_prefix_suffix]
  change G.Program.runJointFrom ideal s (((hadamardTestPrefix b order width constant sine).bind
    fun _ => hadamardTestSuffix b width).rewire outer) ρ history record = _
  rw [program_rewire_bind, runJointFrom_bind, runJointFrom_hadamardTestPrefix_rewire, PMF.pure_bind]
  let post := ρ.applyUnitary (place outer (hadamardTestUnitary b order constant sine))
  change ((post.measure fun w => w (outer (testControl b))).bind fun (bit, after) =>
    G.Program.runJointFrom ideal s ((if bit then (P2.Program.flip (testControl b)).bind
      (fun _ => pure bit) else pure bit : P2.Program b width (trialTestQubits b) Bool).rewire outer)
        after (history ++ [bit]) (record ++ [bit])) = _
  unfold PMF.map
  congr 1
  funext p
  rcases p with ⟨bit, after⟩
  cases bit
  · simp only [Function.comp_apply, Bool.false_eq_true, ite_false, testResetUnitary, map_one,
      density_applyUnitary_one]
    rfl
  · simp only [ite_true, flip_testControl_eq, program_rewire_bind, runJointFrom_bind,
      runJointFrom_rewire_reversible, PMF.pure_bind, testResetUnitary]
    rfl

/-- The branch operator of the placed test on the full register. -/
noncomputable def placedHadamardTestKraus {b total : ℕ}
    (outer : Fin (trialTestQubits b) ↪ Fin total) (order constant : ℕ) (sine bit : Bool) :
    Matrix (QWord total) (QWord total) ℂ :=
  (place outer (testResetUnitary b bit)).val *
    (diagonal (fun w => if w (outer (testControl b)) = bit then (1 : ℂ) else 0) *
      (place outer (hadamardTestUnitary b order constant sine)).val)

private theorem placedProjector_kronecker {b total : ℕ}
    (outer : Fin (trialTestQubits b) ↪ Fin total) (bit : Bool) :
    diagonal (fun w => if w (outer (testControl b)) = bit then (1 : ℂ) else 0) =
      ((testOutcomeProjector b bit) ⊗ₖ (1 : Matrix (P2.OutsideWires outer) _ ℂ)).submatrix
        (splitEquiv outer) (splitEquiv outer) := by
  rw [← diagonal_one, testOutcomeProjector, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  simp only [mul_one]
  rfl

/-- The placed branch operator acts only on the test register in the split basis. -/
theorem placedHadamardTestKraus_kronecker {b total : ℕ}
    (outer : Fin (trialTestQubits b) ↪ Fin total) (order constant : ℕ) (sine bit : Bool) :
    placedHadamardTestKraus outer order constant sine bit =
      ((hadamardTestKraus b order constant sine bit) ⊗ₖ (1 : Matrix (P2.OutsideWires outer) _ ℂ)).submatrix
        (splitEquiv outer) (splitEquiv outer) := by
  simp only [placedHadamardTestKraus, placedProjector_kronecker, place_eq_reindex_onFirst,
    reindexUnitary_coe, Equiv.symm_symm, coe_onFirst, submatrix_mul_equiv, ← mul_kronecker_mul,
    mul_one, hadamardTestKraus]

/-- The subnormalized measured branch of the placed test is its Kraus conjugation on the
full register, with the outside register included in the density matrix. -/
theorem runJointFrom_hadamardTest_rewire_branches {b width total : ℕ}
    (ideal : Gate (b + width + width)) (s : G.FixedSchedule b width)
    (outer : Fin (trialTestQubits b) ↪ Fin total) (order constant : ℕ) (sine : Bool)
    (ρ : Density (QWord total)) (history record : List Bool) :
    ∃ (law : PMF Bool) (post : Bool → Density (QWord total)),
      G.Program.runJointFrom ideal s ((G.hadamardTest b order width constant sine).rewire outer)
          ρ history record =
        law.map (fun bit => (history ++ [bit], record ++ [bit], bit, post bit)) ∧
      ∀ bit,
        let K := placedHadamardTestKraus outer order constant sine bit
        K * ρ.val * star K = (law bit).toReal • (post bit).val := by
  let U := place outer (hadamardTestUnitary b order constant sine)
  let read := fun (w : QWord total) => w (outer (testControl b))
  obtain ⟨law, measured, hmeasure, hbranch⟩ := densityMeasure_branches (ρ.applyUnitary U) read
  refine ⟨law, fun bit => (measured bit).applyUnitary (place outer (testResetUnitary b bit)), ?_, ?_⟩
  · rw [runJointFrom_hadamardTest_rewire]
    change (((ρ.applyUnitary U).measure read).map _) = _
    rw [hmeasure, PMF.map_comp]
    rfl
  · intro bit
    let R := (place outer (testResetUnitary b bit)).val
    let P := diagonal fun w => if read w = bit then (1 : ℂ) else 0
    have hproj :
        P * (ρ.applyUnitary U).val * star P =
          classicalDensityBranch read bit (ρ.applyUnitary U).val := by
      classical
      ext x y
      simp only [classicalDensityBranch_apply, P, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul, mul_diagonal]
      by_cases hx : read x = bit <;> by_cases hy : read y = bit <;> simp [hx, hy]
    change (R * (P * U.val)) * ρ.val * star (R * (P * U.val)) =
      (law bit).toReal • (R * (measured bit).val * star R)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hbranch, ← hproj]
    simp only [Density.applyUnitary, star_mul, mul_assoc]

end LevelledHE.Lib.GSetupAlt

end
