module

public import LevelledHE.Lib.GReadAlt.EvalLaneTrace
import LevelledHE.Lib.GLevelled.WordLength

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open G Cslib P2 Lib.GSetupAlt

private theorem finishLaneAtAngle_word_length
    (f : PlacedLaneFields) (draws : DrawRows) (angle : ℕ) (history : List Bool) :
    (finishLaneAtAngle f draws angle history).2.1.length = laneWidth ⟨f.1.1⟩ := by
  change (formedLaneWord f.1 (angle % 4)
    ((quarterTurnTrace f.2.2.1 (angle % 4) history).2.1) draws).length = _
  exact (congrArg List.length
      (formedLaneWord_eq ⟨f.1.1⟩ f.1.2.1 f.1.2.2 ⟨angle % 4, Nat.mod_lt _ (by decide)⟩ _ draws)).trans
    (Lib.GLevelled.lane_word_length _)

theorem placedLaneTrace_word_length (f : PlacedLaneFields) (history : List Bool) :
    (placedLaneTrace f history).2.1.length = laneWidth ⟨f.1.1⟩ := by
  let rows := laneTablesTrace (f.2.2.2, f.1.1, (Grid.mk f.1.1).primes) history
  change (rows.2.1.elim (CommandTrace.pure (zeroLane ⟨f.1.1⟩).word)
    (finishSuccessfulLane f) rows.2.2).2.1.length = _
  cases rows.2.1 with
  | none => exact Lib.GLevelled.lane_word_length _
  | some draws => exact finishLaneAtAngle_word_length f draws _ _

theorem phaseLaneTrace_word_length (x : PlacedPhaseInput) (history : List Bool) :
    (phaseLaneTrace x history).2.1.length = laneWidth ⟨x.1.b⟩ := by
  let ph := placedPhaseTrace x history
  change (ph.2.1.elim (CommandTrace.pure (zeroLane ⟨x.1.b⟩).word)
    (fun z => placedLaneTrace (phaseLaneFields x (phaseLabelValue z x.1.order))) ph.2.2).2.1.length = _
  cases ph.2.1 with
  | none => exact Lib.GLevelled.lane_word_length _
  | some z => exact placedLaneTrace_word_length _ _

/-- Every raw request yields a fixed-width lane, including exhausted histories and gate
requests whose selections exceed the supplied register capacity. -/
theorem evalLaneTrace_word_length (b order width J v capacity base : ℕ)
    (payload : EvalLaneTracePayload) (history : List Bool) :
    (evalLaneTrace b order width J v capacity base payload history).2.1.length = laneWidth ⟨b⟩ := by
  cases payload with
  | inl pair => exact phaseLaneTrace_word_length _ _
  | inr gate =>
    change (gateLaneTrace ((b, order, width, J, v, capacity, base), gate) history).2.1.length = _
    unfold gateLaneTrace
    split
    · exact phaseLaneTrace_word_length _ _
    · exact Lib.GLevelled.lane_word_length _

end LevelledHE.Lib.GReadAlt

end
