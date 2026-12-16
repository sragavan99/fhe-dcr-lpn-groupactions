module

public import LevelledHE.Statements.lem_g_phase
public import LevelledHE.Lib.GTransition.Operations
public import LevelledHE.Lib.GTransition.Error
public import LevelledHE.Lib.GTransition.Mixture
public import LevelledHE.Lib.GTransition.PhaseSupport
public import LevelledHE.Lib.GTransition.PhaseConcrete
public import LevelledHE.Proofs.lem_g_label
public import LevelledHE.Lib.GInfra.Placement
public import LevelledHE.Lib.GSetup.ScheduleHybrid
public import LevelledHE.Lib.GSetupAlt.PhaseCommandMachine

@[expose] public section

namespace LevelledHE

open G Cslib.Quantum Lib.GTransition Lib.GInfra
open P2 (PointPair Density OutsideWires QWord bitNat PrimitiveCode equatorialDensity)

/-- Couple the exact circuit output to the checked term sums in the trials-through-their-labels
step of `lem:g-phase`. On correct-estimate paths through every term, the retained qubit is
the product of the signed fusion phases. -/
private theorem phase_exact_joint (labelLaw : Statements.lem_g_label)
    {b : ℕ} (D : GroupAction b) (J v m : ℕ)
    (a : D.Group) (pairs : Fin m → PointPair D.Point) (bits : Fin m → Bool)
    (coefficients : Fin m → ℚ)
    (hidden : ∀ k, HasHiddenShift D (pairs k) (a + (bitNat (bits k) : D.Group))) :
    let exactLaw := phaseOutputLaw D .exact J v (List.ofFn fun k => (pairs k, coefficients k))
    let sums := checkedPhaseSums (order := D.order) b J v coefficients (fun k => actorFailureProbability D (pairs k))
    ∃ joint : PMF ((Fin m → Option D.Group) × (Option D.Group × Density (QWord 1))),
      joint.map Prod.fst = sums ∧
      PrimitiveCode.recordedState exactLaw = PrimitiveCode.recordedState (joint.map Prod.snd) ∧
      ∀ z ∈ joint.support, z.1 ∉ checkedPhaseBad →
        z.2 = (some (completedPhase a bits z.1).1, equatorialDensity (completedPhase a bits z.1).2) := by
  let terms := List.ofFn fun k => (pairs k, coefficients k)
  let raw := terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient)
  have hlen : raw.length = m := by simp [raw, terms]
  have hraw (i : Fin m) :
      raw.get (Fin.cast hlen.symm i) = (G.encodePointPair D (pairs i), coefficients i) := by
    simp [raw, terms, List.get_eq_getElem]
  exact phaseConcrete_completed_joint labelLaw D J v raw hlen a pairs bits coefficients hraw hidden

/-- Conditioning the joint law on successful completion gives the good ensemble in
`lem:g-phase`, with the complementary conditional law accounting for all bad histories. -/
private theorem phase_exact_recorded_mixture (labelLaw : Statements.lem_g_label)
    {b : ℕ} (D : GroupAction b) (J v m : ℕ)
    (a : D.Group) (pairs : Fin m → PointPair D.Point) (bits : Fin m → Bool)
    (coefficients : Fin m → ℚ)
    (hidden : ∀ k, HasHiddenShift D (pairs k) (a + (bitNat (bits k) : D.Group))) :
    let exactLaw := phaseOutputLaw D .exact J v (List.ofFn fun k => (pairs k, coefficients k))
    let sums := checkedPhaseSums (order := D.order) b J v coefficients (fun k => actorFailureProbability D (pairs k))
    let error := (sums.toOuterMeasure checkedPhaseBad).toReal
    let good := checkedPhaseGood sums a bits (phaseTarget coefficients bits)
    ∃ bad : PMF (Option D.Group × Density (QWord 1)),
      PrimitiveCode.recordedState exactLaw =
        ((1 - error : ℝ) : ℂ) • PrimitiveCode.recordedState
          (good.map fun (header, φ) => (some header, equatorialDensity φ)) +
        (error : ℂ) • PrimitiveCode.recordedState bad := by
  obtain ⟨joint, hsums, hactual, hcompleted⟩ :=
    phase_exact_joint labelLaw D J v m a pairs bits coefficients hidden
  exact phaseRecorded_of_joint _ a bits _ _ joint hsums hactual hcompleted

/-- The checked phase law gives the accumulator tolerance and the error for the three bad events. -/
private theorem phase_exact_mixture {b : ℕ} (D : GroupAction b) (J v m : ℕ)
    (hJ : 1 ≤ J) (hm : m ≤ J)
    (a : D.Group) (pairs : Fin m → PointPair D.Point) (bits : Fin m → Bool)
    (coefficients : Fin m → ℚ)
    (hidden : ∀ k, HasHiddenShift D (pairs k) (a + (bitNat (bits k) : D.Group))) :
    PhaseMixture (phaseOutputLaw D .exact J v (List.ofFn fun k => (pairs k, coefficients k)))
      a (phaseTarget coefficients bits) (phaseTolerance J D.order) (phaseExactError b J v) := by
  obtain ⟨bad, hrecorded⟩ := phase_exact_recorded_mixture lem_g_label D J v m a pairs bits coefficients hidden
  exact phaseMixture_of_checked_recorded b J v hJ hm D.orderPrime.two_le D.orderUpper coefficients
    (fun k => actorFailureProbability D (pairs k)) (fun k => rawTrial_actorExhaustion_bound D (pairs k))
    a bits _ bad hrecorded

/-- The fixed-schedule hybrid preserves the controller record and the retained optional
header and qubit, as required by the joint-controller reading in L61 of `lem:g-phase`. -/
private theorem phase_controller_hybrid {b : ℕ} (D : GroupAction b) (J v : ℕ)
    (terms : List (PointPair D.Point × ℚ))
    (honly : G.Program.OnlyAction (phaseProcedure D J v terms).program)
    (hops : (phaseProcedure D J v terms).program.maxOperations true ≤ phaseTrialCap J v)
    (hsupport : (phaseProcedure D J v terms).program.SupportedCalls D.toGroupAction
      (phaseProcedure D J v terms).initialState)
    (schedule : FixedSchedule b D.pointBits) (ε : ℝ) (hε : schedule.HasError (D := D) ε) :
    let proc := phaseProcedure D J v terms
    let accumulator : Fin proc.qubits := by
      simp only [proc, phaseProcedure, List.length_map]
      exact phaseAccumulator b D.pointBits J v terms.length
    let recorded := fun (s : FixedSchedule b D.pointBits) =>
      PrimitiveCode.recordedState <|
        (G.Program.runController D s proc.program proc.initialState).map fun (history, header, state) =>
          ((history, header),
            if header.isSome then retainQubit accumulator state else Density.basis (fun _ => false))
    let block := fun (s : FixedSchedule b D.pointBits) (record : List Bool × Option D.Group) =>
      (recorded s).submatrix (Prod.mk record) (Prod.mk record)
    (∑' record, traceDistance (block schedule record) (block .exact record)) ≤ (phaseTrialCap J v : ℝ) * ε := by
  dsimp only
  let proc := phaseProcedure D J v terms
  let accumulator : Fin proc.qubits := by
    simp only [proc, phaseProcedure, List.length_map]
    exact phaseAccumulator b D.pointBits J v terms.length
  simpa only [Lib.GSetup.recordedBlock] using
    Lib.GSetup.controller_block_error_of_hasError D schedule hε proc.program honly proc.initialState
      hsupport (fun x state =>
        if x.2.isSome then retainQubit accumulator state else Density.basis (fun _ => false))
      (fun x => Lib.GSetup.optionalQubit_hasPOVMSemantics accumulator x.2) (phaseTrialCap J v) hops

set_option backward.isDefEq.respectTransparency false in
theorem lem_g_phase : Statements.lem_g_phase := by
  intro F
  refine ⟨Lib.GSetupAlt.phase_workBound F, ?_⟩
  intro b D valid hcoh J v m hJ hv hJV hb hm a pairs bits coefficients hidden hcoeff
  dsimp only
  let terms := List.ofFn fun k => (pairs k, coefficients k)
  let raw := terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient)
  let proc := phaseProcedure D J v terms
  have hraw : raw.length = m := by simp [raw, terms]
  obtain ⟨honly, hcalls⟩ := phaseProgramRaw_action_calls b D.order D.pointBits J v raw
  have hM := mul_phaseTermCap_le J v m hm
  have hops : proc.program.maxOperations true ≤ m * phaseTermCap J v := by
    change (phaseProgramRaw b D.order D.pointBits J v raw).maxOperations true ≤ _
    exact hcalls.trans_eq (congrArg (fun l => l * phaseTermCap J v) hraw)
  have hsupport := phaseProcedure_supported D J v terms
  have hideal := phase_exact_mixture D J v m hJ hm a pairs bits coefficients hidden
  have htape := phaseMixture_of_tapes F D valid hcoh proc.program proc.initialState
    (phaseAccumulator b D.pointBits J v raw.length) (phaseTrialCap J v) honly
    (hops.trans hM) hsupport a (phaseTarget coefficients bits) (phaseTolerance J D.order)
    (phaseExactError b J v) hideal
  refine ⟨hM, hops, honly, hsupport, hideal, htape, phase_totalError_le b J v hv hJV hb, ?_, ?_⟩
  · intro schedule ε hε
    exact phase_controller_hybrid D J v terms honly (hops.trans hM) hsupport schedule ε hε
  · intro schedule n wires outside
    exact ⟨(supportedCalls_rewire D.toGroupAction proc.program wires proc.initialState outside).2 hsupport,
      runJoint_rewire D wires schedule proc.program proc.initialState outside⟩

end LevelledHE

end
