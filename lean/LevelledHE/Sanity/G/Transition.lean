module

public import LevelledHE.Defs.G.TransitionLaws
public import LevelledHE.Defs.G.TransitionCost
public import LevelledHE.Sanity.G.Pairs

/-! The small checks use the same circuits and controller functions as Phase. The bounded
term checks supply estimates directly so no trial with millions of tests has to be run. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Transition

open LevelledHE.G LevelledHE.G.TransitionArithmetic Cslib.Quantum Cslib.Encoding
open LevelledHE.Sanity.G.Pairs (three)
open LevelledHE.P2 (QWord Density RawPointPair OutsideWires oneWire equatorialDensity bitNat PrimitiveCode)

theorem strict_actor_comparison :
    let c := actorComparison 2 3
    c.WellFormed 3 ∧ ∀ proposal : Fin 4,
      let initial : QWord (3 + c.workBits) := fun i => decide (i.val < 2) && proposal.val.testBit i.val
      List.ofFn (c.run initial) =
        writeBits 2 proposal.val ++ [decide (proposal.val < 3)] ++ [false, false, false] := by
  decide +kernel

theorem controlled_negative_translation :
    let c := controlledTranslation 2 3 1
    c.WellFormed 3 ∧ ∀ (control : Bool) (actor : Fin 4),
      let initial : QWord (3 + c.workBits) := fun i =>
        if i.val = 0 then control else decide (i.val ≤ 2) && actor.val.testBit (i.val - 1)
      let translated := if control && decide (actor.val < 3) then res ((actor.val : ℤ) - 1) 3 else actor.val
      List.ofFn (c.run initial) = control :: writeBits 2 translated ++ List.replicate c.workBits false := by
  decide +kernel

theorem three_bit_reversible_arithmetic_well_formed :
    (actorComparison 3 5).WellFormed 4 ∧
    ∀ constant : Fin 5, (controlledTranslation 3 5 constant.val).WellFormed 4 := by
  decide +kernel

theorem toffoli_program_size :
    (applyReversible (b := 2) (width := 2) (n := 3) [.toffoli 0 1 2]).maxOperations false = 33 := by
  decide +kernel

theorem estimate_axes_and_ties :
    trialAxis 1 1 = 0 ∧ trialAxis 0 (-1) = 3 / 4 ∧
    estimateTurns 1 ![(0, 1), (1, 0)] = 0 ∧
    rationalTurnDistance (15 / 16 : ℚ) = 1 / 16 := by decide +kernel

theorem estimate_three_residue :
    estimateTurns 2 ![(0, -1), (0, 1), (0, -1)] = 11 / 16 ∧
    estimateLabel 2 3 ![(0, -1), (0, 1), (0, -1)] = 2 := by decide +kernel

theorem scores_and_repetitions :
    hadamardScore false = 1 ∧ hadamardScore true = -1 ∧
    trialRepetitions 2 = 2359296 ∧ 2 * (2 + 1) * trialRepetitions 2 = 2 ^ 19 * (2 + 1) ^ 3 := by
  decide +kernel

def basisPair : RawPointPair 2 := (![false, false], ![true, false])

theorem point_trial_coherent_action :
    (trialPointProgram 2 2 basisPair).command (fun _ => []) 2 [] =
      some (true :: false :: false :: encList encNat [1, 2, 3, 4, 5, 6]) := by decide +kernel

def testHeader {order : ℕ} (h : Option (ZMod order)) : List Bool :=
  encOption encNat (h.map ZMod.val)

theorem actor_exhaustion_stops_raw_trial :
    let commands := (actorAttemptProgram 2 3 2).maxOperations false
    (G.rawTrialProgram 2 3 2 basisPair).command testHeader (4 * commands) [false, false, false, false] =
      some (false :: false :: false :: testHeader (none : Option (ZMod 3))) := by decide +kernel

/-- After rejecting the first actor and accepting the second, the CNOT triples move the
accepted actor into the action block and then into the test block. The second swap follows
the two target-bit outcomes. -/
theorem accepted_actor_routes_through_action_and_test :
    let accepted := 2 * (actorAttemptProgram 2 3 2).maxOperations false
    let command := (G.rawTrialProgram 2 3 2 basisPair).command testHeader
    let cnot := fun control target => some (false :: false :: true :: P2.encPaperGate (.cnot control target))
    let swapCommands := fun step history => (List.range 6).map fun i => command (step + i) history
    swapCommands accepted [false, true] =
      [cnot 13 1, cnot 1 13, cnot 13 1, cnot 14 2, cnot 2 14, cnot 14 2] ∧
    command (accepted + 8) [false, true] =
      some (true :: false :: false :: encList encNat [1, 2, 3, 4, 5, 6]) ∧
    swapCommands (accepted + 12) [false, true, false, false] =
      [cnot 1 32, cnot 32 1, cnot 1 32, cnot 2 33, cnot 33 2, cnot 2 33] := by
  decide +kernel

theorem sine_test_uses_six_extra_t_gates :
    (hadamardTest 0 1 0 0 true).maxOperations false =
      (hadamardTest 0 1 0 0 false).maxOperations false + 6 := by decide +kernel

theorem filter_closed_and_circular :
    phaseFilter 1 (8194 : ZMod 16384) (1 / 2) = true ∧
    phaseFilter 1 (8195 : ZMod 16384) (1 / 2) = false ∧
    phaseFilter 1 (16383 : ZMod 16384) (1 / 16384) = true ∧
    phaseFilter 1 (16382 : ZMod 16384) (1 / 16384) = false := by decide +kernel

def termFixture (estimates : List (Option (ZMod 17))) : P2.Program 2 2 2 (Option (ZMod 17)) :=
  runPhaseTerm 1 (5 / 17) 0
    (estimates.map (fun estimate => (pure estimate, ⟨1, by decide⟩))) 2 0

/-- A negative fusion moves the running sum to `−5`, so the label `10` can then complete it. -/
theorem phase_retargets_after_negative_fusion :
    (termFixture [some 5, some 10]).command testHeader 4 [true, false] =
      some (false :: false :: false :: testHeader (some (7 : ZMod 17))) := by decide +kernel

theorem phase_rejected_and_exhausted_trials :
    (termFixture [some 12, some 5]).command testHeader 2 [false] =
      some (false :: false :: false :: testHeader (some (7 : ZMod 17))) ∧
    (termFixture [none, some 5]).command testHeader 0 [] =
      some (false :: false :: false :: testHeader (none : Option (ZMod 17))) := by decide +kernel

theorem zero_term_keeps_zero_header :
    let proc := phaseProcedure three 1 2 [((0, 1), 0)]
    (phaseAccumulator 2 2 1 2 1).val = 0 ∧ (rawTrialWire 2 2).val = 0 ∧
    proc.program.maxOperations false = 1 ∧
    proc.program.command testHeader 0 [] = some (false :: false :: true :: P2.encPaperGate (.h 0)) ∧
    proc.program.command testHeader 1 [] = some (false :: false :: false :: testHeader (some (0 : ZMod 3))) := by
  decide +kernel

theorem caps_and_running_sum :
    phaseTermCap 2 2 = 20971520 ∧ phaseTrialCap 2 2 = 41943040 ∧
    phaseRunningSum ![(0 : Fin 2), 1, 0] ![(5 : ZMod 17), 8, 10] [true, false, false] 0 = 5 ∧
    phaseRunningSum ![(0 : Fin 2), 1, 0] ![(5 : ZMod 17), 8, 10] [true, false, false] 1 = 8 := by
  decide +kernel

theorem cost_controller_reads_the_same_command :
    let input := PhaseInput.ofRaw 2 3 2 1 2 [(basisPair, 0)]
    input.procedure.qubits = phaseQubits 2 2 1 2 1 ∧
    PhaseInput.command (input, 1, []) = some (false :: false :: false :: testHeader (some (0 : ZMod 3))) := by
  decide +kernel

theorem fixed_axis_test_scores :
    labelTestLaw 0 false = PMF.pure false ∧ labelTestLaw 0 true false = ENNReal.ofReal (1 / 2) := by
  constructor
  · ext bit
    cases bit <;> norm_num [labelTestLaw, PMF.ofFintype_apply, PMF.pure_apply]
  · norm_num [labelTestLaw, PMF.ofFintype_apply]

theorem label_turns_reduce_modulo_order : labelTurns (2 : ZMod 3) 1 = 1 / 3 := by
  change ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3
  norm_num

theorem polynomial_turns_and_error :
    phaseTarget (![1 / 2, 3 / 4] : Fin 2 → ℚ) ![true, false] = 1 / 2 ∧
    phaseFilterWidth 1 16384 = 1 / 8192 ∧ phaseTolerance 1 16384 = 1 / 8192 := by
  norm_num [phaseTarget, Fin.sum_univ_two, bitNat, phaseFilterWidth, phaseTolerance]

theorem phase_mixture_one_good_component :
    PhaseMixture (PMF.pure (some (1 : ZMod 3), equatorialDensity 0)) 0 0 0 0 := by
  refine ⟨0, PMF.pure ((1 : ZMod 3), 0), PMF.pure (none, equatorialDensity 0), by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro result hr
    rw [PMF.support_pure, Set.mem_singleton_iff] at hr
    subst result
    exact ⟨0, 0, by norm_num, by simp [P2.groupTurns]⟩
  · simp [PMF.pure_map]

open scoped ComplexOrder in
/-- A failure-only law places all its mass on the bad component. -/
theorem phase_mixture_rejects_certain_failure :
    ¬ PhaseMixture (PMF.pure ((none : Option (ZMod 3)), Density.basis (fun _ => false)))
      0 0 (1 / 8) (1 / 200) := by
  classical
  intro ⟨error, good, bad, errorNonneg, _, errorBound, _, law⟩
  let zero : QWord 1 := fun _ => false
  let slot : Option (ZMod 3) × QWord 1 := (none, zero)
  have goodZero : PrimitiveCode.recordedState
      (good.map fun (header, φ) => (some header, equatorialDensity φ)) slot slot = 0 := by
    simp [PrimitiveCode.recordedState, slot, PMF.map_apply]
  have pureOne : PrimitiveCode.recordedState (PMF.pure (none, Density.basis zero)) slot slot = 1 := by
    simp only [PrimitiveCode.recordedState, slot, Matrix.of_apply, ↓reduceIte]
    rw [tsum_eq_single (Density.basis zero)]
    · simp [Density.basis, pureState_apply, ket_apply]
    · intro state hstate
      simp [PMF.pure_apply, hstate]
  have diagNonneg (state : Density (QWord 1)) : 0 ≤ (state.val zero zero).re :=
    (Complex.nonneg_iff.mp state.property.posSemidef.diag_nonneg).1
  have diagLeOne (state : Density (QWord 1)) : (state.val zero zero).re ≤ 1 := by
    rw [← Complex.one_re, ← state.property.trace_eq_one, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply]
    exact Finset.single_le_sum (f := fun i => (state.val i i).re)
      (fun _ _ => (Complex.nonneg_iff.mp state.property.posSemidef.diag_nonneg).1) (Finset.mem_univ zero)
  have badLeOne : (PrimitiveCode.recordedState bad slot slot).re ≤ 1 := by
    simp only [PrimitiveCode.recordedState, slot, Matrix.of_apply, ↓reduceIte]
    have realEntry (state : Density (QWord 1)) :
        ((bad (none, state)).toReal : ℂ) * state.val zero zero =
          (((bad (none, state)).toReal * (state.val zero zero).re : ℝ) : ℂ) := by
      push_cast
      congr 1
      apply Complex.ext
      · simp
      · simpa using (Complex.nonneg_iff.mp state.property.posSemidef.diag_nonneg).2.symm
    simp_rw [realEntry, ← Complex.ofReal_tsum, Complex.ofReal_re]
    let weights := fun state : Density (QWord 1) => (bad (none, state)).toReal
    let entries := fun state : Density (QWord 1) => weights state * (state.val zero zero).re
    have summable := Cslib.Probability.PMF.summable_toReal bad
    have weightSummable : Summable weights :=
      summable.comp_injective (fun _ _ h => congrArg Prod.snd h)
    have entryLe (state : Density (QWord 1)) : entries state ≤ weights state :=
      mul_le_of_le_one_right ENNReal.toReal_nonneg (diagLeOne state)
    have entrySummable : Summable entries := Summable.of_nonneg_of_le
      (fun state => mul_nonneg ENNReal.toReal_nonneg (diagNonneg state)) entryLe weightSummable
    rw [← Cslib.Probability.PMF.tsum_toReal bad]
    exact entrySummable.tsum_le_tsum_of_inj (fun state => (none, state))
      (fun _ _ h => congrArg Prod.snd h) (fun _ _ => ENNReal.toReal_nonneg) entryLe summable
  have entry := congrArg (fun (ρ : Matrix (Option (ZMod 3) × QWord 1)
    (Option (ZMod 3) × QWord 1) ℂ) => (ρ slot slot).re) law
  change (PrimitiveCode.recordedState (PMF.pure (none, Density.basis zero)) slot slot).re = _ at entry
  simp [pureOne, Matrix.add_apply, Matrix.smul_apply, goodZero, Complex.mul_re] at entry
  have := mul_le_mul_of_nonneg_left badLeOne errorNonneg
  linarith

noncomputable def basisOne : Density (QWord 1) := Density.basis (fun _ => true)

noncomputable def testWorkspace : Density (QWord 2) := by
  classical
  let wires := oneWire (1 : Fin 2)
  let outside : Density (OutsideWires wires) := Density.basis (fun _ => false)
  exact (basisOne.tensor outside).reindex (splitEquiv wires)

theorem retain_qubit_on_its_placed_wire : retainQubit (1 : Fin 2) testWorkspace = basisOne := by
  classical
  let wires := oneWire (1 : Fin 2)
  let outside : Density (OutsideWires wires) := Density.basis (fun _ => false)
  let e := splitEquiv wires
  change (((basisOne.tensor outside).reindex e).reindex e.symm).discardSecond = basisOne
  have unplaced : ((basisOne.tensor outside).reindex e).reindex e.symm = basisOne.tensor outside := by
    apply Subtype.ext
    ext i j
    simp [Density.reindex]
  rw [unplaced]
  apply Subtype.ext
  simp [Density.discardSecond, Density.tensor, partialTraceRight_kronecker, outside.property.trace_eq_one]

theorem success_qubit_and_failure_slot :
    runQubitOutput three .exact (.done (some (1 : ZMod 3))) 1 testWorkspace =
      PMF.pure (some (1 : ZMod 3), basisOne) ∧
    runQubitOutput three .exact (.done (none : Option (ZMod 3))) 1 testWorkspace =
      PMF.pure (none, Density.basis (fun _ => false)) := by
  simp [runQubitOutput, G.Program.runJoint, G.Program.runJointFrom, PMF.pure_map,
    retain_qubit_on_its_placed_wire]

end LevelledHE.Sanity.G.Transition
