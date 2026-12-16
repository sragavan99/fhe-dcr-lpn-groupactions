module

public import LevelledHE.Proofs.lem_g_closed_lane
public import LevelledHE.Lib.GClosed.Operands
public import LevelledHE.Lib.GClosed.Support

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled Cslib.Circuits Cslib.Probability
open P2 (PointPair Density)
open scoped NNReal

variable {F : ActionFamily} {p : Params} {D : GroupAction p.b} {C : P2.BooleanCircuit}

def closedSettingGate (s : ClosedEvalSetting F p D C)
    (prior : List (ClosedStage p.grid)) (u : Fin s.gates.length) :
    P2.Procedure p.b D.pointBits (Lane p.grid) :=
  ⟨_, closedGateLane p D.order D.pointBits (s.key.rawEvalKey D.pointBits)
    (closedSettingRawInput s) s.gates prior (s.gates.get u)⟩

theorem closedSetting_gate_supported (s : ClosedEvalSetting F p D C)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b)
    (prior : List (ClosedStage p.grid)) (u : Fin s.gates.length) :
    (closedSettingGate s prior u).program.SupportedCalls D.toGroupAction (closedSettingGate s prior u).initialState := by
  let a : D.Group := s.key.secret
  have ha : a.val = s.key.secret := by
    rw [show a.val = s.key.secret % D.order from ZMod.val_natCast _ _,
      Nat.mod_eq_of_lt s.keyGood.2.2.1]
  obtain ⟨pairs, hraw, hshifts⟩ := closedKey_rawPairs s.keyGood
  have hshift (j : Fin p.dictionaryList.length) : HasHiddenShift D (pairs j)
      (a + (P2.bitNat (monomialBit a.val (p.dictionaryList.get j)) : D.Group)) := by
    rw [ha]
    exact hshifts j
  let cap := closedSelectionCapacity p s.gates.length
  have hGate (input : EvalLaneInput p.grid) :
      (evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v cap
        (s.key.rawEvalKey D.pointBits).pairs input).SupportedCalls D.toGroupAction
        (Density.basis (fun _ => false)) := by
    rw [hraw]
    exact (gateLane_structural F p D hP hF s.keyGood.2.1 a a pairs hshift input cap).2
  rcases mem_closedGates.mp (List.get_mem s.gates u) with ⟨i, _, hf, hi⟩ | ⟨g, _, hi⟩ | hi
  · rcases closedInput_spec s i with ⟨pair, hinput, hpair⟩ | ⟨lanes, hinput, _, _⟩
    · have hl := initialLane_correct F p D hP hF s.keyGood.2.1 a (s.bits i) pair cap hpair
      simp only [closedSettingGate, P2.Procedure.initialState, hi, closedGateLane,
        closedSettingRawInput_at, hinput]
      exact hl.2.1
    · change (s.input i).isFresh = true at hf
      rw [hinput] at hf
      exact False.elim (Bool.noConfusion hf)
  · simp only [closedSettingGate, P2.Procedure.initialState, hi, closedGateLane]
    exact hGate _
  · simp only [closedSettingGate, P2.Procedure.initialState, hi, closedGateLane]
    exact hGate _

theorem closedSetting_supported (s : ClosedEvalSetting F p D C)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b) :
    s.procedure.program.SupportedCalls D.toGroupAction s.procedure.initialState := by
  apply closedStages_supported D C (s.key.rawEvalKey D.pointBits) (List.ofFn s.ciphertexts)
  let input := closedSettingRawInput s
  let supported (gates : List ClosedGate) :=
    ∀ prior (u : Fin gates.length),
      (closedGateLane p D.order D.pointBits (s.key.rawEvalKey D.pointBits) input gates prior (gates.get u)).SupportedCalls
        D.toGroupAction (Density.basis (fun _ => false))
  change supported (closedGates C (fun i => (input i.val).isFresh))
  rw [closedSetting_gates_raw]
  exact fun prior u => closedSetting_gate_supported s hP hF prior u

theorem closedSetting_gate_succeeds (s : ClosedEvalSetting F p D C)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b)
    (plan : Program P2.levelledVoteSignature C.1 s.gates.length)
    (hcode : ∀ u, (plan.lines u).code = closedGateCode s.gates C.1 (s.gates.get u))
    (stages : List (ClosedStage p.grid)) (hlen : stages.length = s.gates.length)
    (hwidth : ∀ v : Fin s.gates.length,
      (stages[v.val]?.getD default).lanes.length = closedLaneCount p v)
    (u : Fin s.gates.length)
    (hgood : ∀ i,
      let wire := (plan.lines u).wires i
      LaneVotes.IsGood (7 / 10) s.correct (plan.trace P2.levelledVoteInterpretation s.bits wire)
        ((closedTraceOfStages (closedLaneCount p) stages).bundle s.inputBundle wire)) :
    LaneSucceeds D (closedSettingGate s (stages.take u.val) u) s.key.secret
      (plan.trace P2.levelledVoteInterpretation s.bits (.gate u)) (73 / 100) := by
  let fresh := fun i => (s.input i).isFresh
  let trace : s.Trace := closedTraceOfStages (closedLaneCount p) stages
  let cap := closedSelectionCapacity p s.gates.length
  let value := plan.trace P2.levelledVoteInterpretation s.bits
  let prior := stages.take u.val
  let operand := closedOperandBundle (closedSettingRawInput s) s.gates prior
  obtain ⟨hinitial, hnand, hidentity⟩ := closedLane_of_ready F p hP hF D s.key s.keyGood
  change LaneSucceeds D (closedSettingGate s prior u) s.key.secret (value (.gate u)) _
  rcases mem_closedGates.mp (List.get_mem s.gates u) with ⟨i, _, hf, hi⟩ | ⟨g, hg, hi⟩ | hi
  · have hline : plan.lines u = closedUnaryLine (.input i) :=
      closedVoteLine_initial (hcode u) hi
    have hv : value (.gate u) = s.bits i := by
      unfold value
      rw [Program.trace_gate, hline]
      rfl
    rcases closedInput_spec s i with ⟨pair, hinput, hshift⟩ | ⟨lanes, hinput, _, _⟩
    · have h := hinitial (s.bits i) pair cap hshift
      rw [hv]
      have hp : closedSettingGate s prior u =
          ⟨_, evalInitialLaneProgramIn p.grid D.order D.pointBits p.J p.v cap
            (encodePointPair D pair)⟩ := by
        simp only [closedSettingGate, hi, closedGateLane, closedSettingRawInput_at, hinput, cap]
      rw [hp]
      exact ⟨h.1, h.2.1, fun sch hs =>
        (by norm_num : (73 / 100 : ℝ≥0) < 74 / 100).trans (h.2.2 sch hs)⟩
    · change (s.input i).isFresh = true at hf
      rw [hinput] at hf
      exact False.elim (Bool.noConfusion hf)
  · let original (i : Fin 2) := (C.2.program.lines g).wires i
    let wire (i : Fin 2) := closedLiveWire fresh (original i) (closedOutputCone_operand C hg i)
    let bundle (i : Fin 2) := operand (original i).toNat
    have hline : plan.lines u = closedBinaryLine (wire 0) (wire 1) :=
      closedVoteLine_nand (hcode u) hg hi
    have hv : value (.gate u) = (!(value (wire 0) && value (wire 1))) := by
      unfold value
      rw [Program.trace_gate, hline]
      rfl
    have hb (i : Fin 2) : trace.bundle s.inputBundle (wire i) = (bundle i).map Sum.inr ∧
        (bundle i).length ≤ closedLaneCapacity p s.gates.length ∧
        ∃ k : ℕ, (bundle i).length = 2 ^ k := by
      have hBefore : (original i).toNat < (s.gates.get u).wire := by
        rw [hi]
        exact closed_original_operand_lt C g i
      exact closedSetting_operand_bundle s stages hlen hwidth u (original i)
        (closedOutputCone_operand C hg i) hBefore
    have hgood' (i : Fin 2) : closedGoodBundle s.key.secret (value (wire i)) (bundle i) := by
      rw [hline] at hgood
      have h : LaneVotes.IsGood (7 / 10) s.correct (value (wire i)) (trace.bundle s.inputBundle (wire i)) := by
        fin_cases i
        · exact hgood (0 : Fin 2)
        · exact hgood (1 : Fin 2)
      rw [(hb i).1, closedSetting_good_tagged_bundle] at h
      exact h
    have h := hnand (bundle 0) (bundle 1) (value (wire 0)) (value (wire 1)) cap
      (hb 0).2.2 (hb 1).2.2 (hgood' 0) (hgood' 1)
      (closedNand_fits p _ _ _ (hb 0).2.1 (hb 1).2.1)
    rw [hv]
    simpa only [closedSettingGate, hi, closedGateLane] using h
  · let original := C.2.outputs 0
    let wire := closedLiveWire fresh original (closedOutputCone_output C)
    let bundle := operand original.toNat
    have hlast : u.val + 1 = s.gates.length := by
      have hpos : 0 < s.gates.length := closedGates_length_pos C fresh
      let out : Fin s.gates.length := ⟨s.gates.length - 1, by omega⟩
      have ho : out.val + 1 = s.gates.length := by dsimp only [out]; omega
      have he : closedGateIndex s.gates (s.gates.get u).wire = u.val := closedGateIndex_eq u
      have hout : s.gates.get out = ClosedGate.identity C.size original.toNat := closedGate_last ho
      rw [hi, ← hout] at he
      have he' : u = out := Fin.ext (he.symm.trans (closedGateIndex_eq out))
      exact he' ▸ ho
    have hline : plan.lines u = closedUnaryLine wire := closedVoteLine_last (hcode u) hlast
    have hv : value (.gate u) = value wire := by
      unfold value
      rw [Program.trace_gate, hline]
      rfl
    have hBefore : original.toNat < (s.gates.get u).wire := by
      rw [hi]
      exact original.toNat_lt
    obtain ⟨hb, hcap, hpow⟩ :=
      closedSetting_operand_bundle s stages hlen hwidth u original (closedOutputCone_output C) hBefore
    have hgood' : closedGoodBundle s.key.secret (value wire) bundle := by
      rw [hline] at hgood
      have h : LaneVotes.IsGood (7 / 10) s.correct (value wire) (trace.bundle s.inputBundle wire) := hgood (0 : Fin 1)
      rw [hb, closedSetting_good_tagged_bundle] at h
      exact h
    have h := hidentity bundle (value wire) cap hpow hgood' (closedIdentity_fits p _ bundle hcap)
    rw [hv]
    simpa only [closedSettingGate, hi, closedGateLane] using h

end LevelledHE.Lib.GClosed
end
