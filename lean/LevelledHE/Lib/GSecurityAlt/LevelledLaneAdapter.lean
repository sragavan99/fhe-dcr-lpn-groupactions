module

public import LevelledHE.Lib.GSecurityAlt.LevelledMachine
public import LevelledHE.Lib.GReadAlt.EvalLaneTrace

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open G Cslib Turing.MultiTapeTM ComputableInPolyTime Lib.GReadAlt Lib.GSetupAlt

/-- Render a levelled Eval lane using its private block of the evaluator's fresh register. -/
def levelledLaneRenderer (cfg : LevelledControlData) (base : ℕ)
    (request : LevelledLaneRequest) : CommandTrace (List Bool) :=
  evalLaneTrace cfg.b cfg.order cfg.width cfg.J cfg.v cfg.selection base request

private theorem rendererArgs_polyTime :
    ComputableInPolyTime (fun x : (LevelledControlData × ℕ) × LevelledLaneRequest =>
      (x.1.1.b, x.1.1.order, x.1.1.width, x.1.1.J, x.1.1.v, x.1.1.selection, x.1.2, x.2))
      encLaneRendererInput encEvalLaneTraceArgs := by
  let encPair := encProd encLevelledControlData encNat
  have hfields : ComputableInPolyTime LevelledControlData.fields encLevelledControlData encLevelledControlFields :=
    id'.of_enc_eq fun _ => rfl
  have hpar := fst encPair encLevelledLaneRequest
  have hp := hfields.comp hpar.fst'
  exact hp.fst'.prod (hp.snd'.snd'.snd'.snd'.fst'.prod (hp.snd'.fst'.prod
    (hp.snd'.snd'.fst'.prod (hp.snd'.snd'.snd'.fst'.prod
      (hp.snd'.snd'.snd'.snd'.snd'.snd'.fst'.prod (hpar.snd'.prod (snd encPair encLevelledLaneRequest)))))))

private theorem rendererTrace_polyTime :
    TracePolyTime (fun x => levelledLaneRenderer x.1.1 x.1.2 x.2)
      encLaneRendererInput encBits := by
  have h := TracePolyTime.comp evalLaneTrace_polyTime rendererArgs_polyTime
  exact h.of_eq fun _ => rfl

/-- The layout projection and lane replay are polynomial on every encoded request. -/
theorem levelledLaneRenderer_timed : LaneRendererTimed levelledLaneRenderer where
  polyTime := rendererTrace_polyTime
  remaining cfg base request :=
    evalLaneTrace_remaining cfg.b cfg.order cfg.width cfg.J cfg.v cfg.selection base request

/-- The concrete renderer follows the initial and gate lane programs of the frozen Eval. -/
theorem levelledLaneRenderer_correct : LaneRendererCorrect levelledLaneRenderer where
  initial cfg base pair := by
    rw [← ProgramTrace.branch_map]
    exact branch_evalInitialLaneProgramIn ⟨cfg.b⟩ cfg.order cfg.width cfg.J cfg.v cfg.selection base pair
  gate cfg base pairs input hb := by
    have h : requestOperands input = encodeEvalLaneOperands input := by
      cases input <;> rfl
    rw [h, ← ProgramTrace.branch_map]
    exact branch_evalGateLaneProgramIn ⟨cfg.b⟩ hb cfg.order cfg.width cfg.J cfg.v cfg.selection base pairs input

end LevelledHE.Lib.GSecurityAlt

end
