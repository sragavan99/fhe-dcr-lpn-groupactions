module

public import LevelledHE.Defs.G.Procedures
public import LevelledHE.Sanity.G.Action
public import CslibFrontier.Probability.PMF.Uniform

/-! Controls for the coherent-action-only interpreter and independent per-call tapes. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Procedures

open LevelledHE.G Cslib Cslib.Probability Cslib.Quantum
open LevelledHE.Sanity.G.Action (two tapeCircuit tape_formed quantum_tape_layout)

def zeroImpl : ActionImplementation 0 0 :=
  (ReversibleCircuit.mk 0 []).implementation (by simp [ReversibleCircuit.WellFormed])

def emptyWires : Fin 0 ↪ Fin 0 := Function.Embedding.refl _

def zeroProc : P2.Procedure 0 0 Unit := ⟨0,
  .primitive .action emptyWires fun _ =>
    .primitive .action emptyWires fun _ => .done ()⟩

/-- The Fourier code is rejected even if its wire count coincides with an action call. -/
theorem action_codes : Program.OnlyAction zeroProc.program ∧
    ¬ Program.OnlyAction (.primitive .fourier emptyWires (fun _ => .done ()) : P2.Program 0 0 0 Unit) :=
  ⟨trivial, id⟩

/-- Verified error zero is admitted; a negative tolerance is never admitted. -/
theorem exact_error : FixedSchedule.HasError (D := two) .exact 0 ∧
    ¬ FixedSchedule.HasError (D := two) .exact (-1) := by
  exact ⟨le_rfl, by norm_num [FixedSchedule.HasError]⟩

/-- The given Coh program is expanded for its selected tape and the schedule keeps its
advertised tape width. -/
theorem concrete_schedule (F : ActionFamily) (output : F.coh (two.pp, [true]) = tapeCircuit) :
    match FixedSchedule.ofCoh F 2 2 two.pp 1 with
    | .taped width build => width = 1 ∧ (build [true]).circuit.steps.length = 8
    | _ => False := by
  unfold FixedSchedule.ofCoh
  refine ⟨rfl, ?_⟩
  let select (circuit : ReversibleCircuit) : ActionImplementation 2 2 :=
    if h : circuit.WellFormed 6 then circuit.implementation h
    else (ReversibleCircuit.mk 0 []).implementation (by simp [ReversibleCircuit.WellFormed])
  change (select (F.coh (two.pp, [true]))).circuit.steps.length = 8
  have chosen : select tapeCircuit = tapeCircuit.implementation tape_formed :=
    dite_eq_left tape_formed
  rw [output, chosen]
  exact quantum_tape_layout.2.1

noncomputable def tapeSchedule : FixedSchedule 0 0 := .taped 1 fun _ => zeroImpl

theorem after_single (bit : Bool) (ρ : P2.Density (P2.QWord 0)) :
    ∃ post, ([bit], post) ∈
      ((P2.PrimitiveCode.action (κ := 0) (p := 0)).placeRun emptyWires
        (tapeSchedule.runLocal 1) ρ).support := by
  classical
  let localState := ρ.reindex (splitEquiv emptyWires).symm
  have ht : [bit] ∈ (ProbComp.eval (BitString.sampleList 1)).support := by
    rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
    rfl
  let localOutput := ((zeroImpl.runWithRecord localState).map fun ((record, _), state) =>
    ([bit] ++ record, state))
  have oneLocal : ∃ out ∈ localOutput.support, out.1 = [bit] := by
    have noSteps : List.finRange zeroImpl.circuit.steps.length = [] := rfl
    unfold localOutput P2.CircuitImplementation.runWithRecord P2.QuantumCircuit.run
    rw [noSteps]
    simp only [List.foldl_nil, _root_.PMF.pure_map, _root_.PMF.mem_support_pure_iff]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨⟨record, after⟩, localSupported, hrecord⟩ := oneLocal
  change record = [bit] at hrecord
  subst record
  unfold P2.PrimitiveCode.placeRun
  refine ⟨((P2.PrimitiveCode.action (κ := 0) (p := 0)).restore after).reindex
    (splitEquiv emptyWires), ?_⟩
  rw [PMF.mem_support_map_iff]
  refine ⟨([bit], after), ?_, rfl⟩
  change ([bit], after) ∈ (tapeSchedule.runLocal 1 localState).support
  rw [tapeSchedule, FixedSchedule.runLocal, PMF.mem_support_bind_iff]
  exact ⟨[bit], ht, localSupported⟩

/-- Different tapes at consecutive sites are possible. Their bits appear in the full record
and do not enter the controller history. -/
theorem fresh_tapes :
    ([], [false, true], ()) ∈ ((Program.runJointFrom (1 : Gate 0) tapeSchedule
      zeroProc.program zeroProc.initialState [] []).map fun (h, record, output, _) =>
        (h, record, output)).support := by
  obtain ⟨first, hf⟩ := after_single false zeroProc.initialState
  obtain ⟨second, hs⟩ := after_single true first
  rw [PMF.mem_support_map_iff]
  refine ⟨([], [false, true], (), second), ?_, rfl⟩
  unfold zeroProc
  rw [Program.runJointFrom.eq_def, PMF.mem_support_bind_iff]
  refine ⟨([false], first), hf, ?_⟩
  change ([], [false, true], (), second) ∈
    (Program.runJointFrom (1 : Gate 0) tapeSchedule
      (.primitive .action emptyWires fun _ => .done ()) first [] [false]).support
  rw [Program.runJointFrom.eq_def, PMF.mem_support_bind_iff]
  refine ⟨([true], second), hs, ?_⟩
  change ([], [false, true], (), second) ∈ (PMF.pure ([], [false, true], (), second)).support
  simp

def returnProc : P2.Procedure 2 2 Bool := ⟨0, .done true⟩

/-- Both projections retain the returned bit and give an empty history for a zero-step program. -/
theorem empty_projection :
    Procedure.runWithSchedule two .exact returnProc = PMF.pure ([], true) ∧
    Procedure.runWithScheduleRecorded two .exact returnProc = PMF.pure ([], true) := by
  let state : P2.Density (P2.QWord 0) := returnProc.initialState
  let leaf := PMF.pure (([], [], true, state) : List Bool × List Bool × Bool × _)
  change (leaf.map fun (history, _, output, _) => (history, output)) = _ ∧
    (leaf.map fun (_, record, output, _) => (record, output)) = _
  simp [leaf, _root_.PMF.pure_map]

/-- Starting prefixes are kept at a return leaf, with no implementation outcomes added to the
controller prefix. -/
theorem records_remain_distinct :
    Program.runJointFrom two.coherentGate .exact returnProc.program returnProc.initialState
      [false] [true, false] = PMF.pure ([false], [true, false], true, returnProc.initialState) := rfl

end LevelledHE.Sanity.G.Procedures
