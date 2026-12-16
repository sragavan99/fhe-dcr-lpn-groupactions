module

public import LevelledHE.Defs.G.LevelledCorrectness
public import CslibFrontier.Probability.PMF.Filter

@[expose] public section

namespace LevelledHE.Lib.GInfra

open LevelledHE.G LevelledHE.LaneVotes Cslib.Probability

variable {p : Params} {C : P2.BooleanCircuit} {L width gates : ℕ}

theorem voteTrace_historyBefore_eq_iff
    (h : gates = (levelledNodes C L).length) (u : Fin gates)
    (run other : LevelledTrace p C L width) :
    (LevelledLaneSetting.voteTrace h other).historyBefore u =
        (LevelledLaneSetting.voteTrace h run).historyBefore u ↔
      other.historyBefore (Fin.cast h u) = run.historyBefore (Fin.cast h u) := by
  subst gates
  rfl

/-- The supported history used when the gate indices of a voting circuit reindex a trace. -/
def voteTraceSupport (h : gates = (levelledNodes C L).length)
    (law : PMF (LevelledTrace p C L width)) (run : law.support) :
    (law.map (LevelledLaneSetting.voteTrace h)).support :=
  ⟨LevelledLaneSetting.voteTrace h run.val,
    (PMF.mem_support_map_iff _ _ _).mpr ⟨run.val, run.property, rfl⟩⟩

/-- Conditioning on preceding records and bundles commutes with reindexing by the vote gates. -/
theorem voteTrace_conditionBefore
    (h : gates = (levelledNodes C L).length) (u : Fin gates)
    (law : PMF (LevelledTrace p C L width)) (run : law.support) :
    Trace.conditionBefore (law.map (LevelledLaneSetting.voteTrace h)) u
        (voteTraceSupport h law run) =
      (Trace.conditionBefore law (Fin.cast h u) run).map (LevelledLaneSetting.voteTrace h) := by
  classical
  unfold Trace.conditionBefore
  let f := LevelledLaneSetting.voteTrace (p := p) (width := width) h
  let event : Set (Trace (fun _ : Fin gates => p.nuIn (levelledNodes C L).length)
      (LevelledTaggedLane p.grid width) (List Bool)) := {other | Trace.historyBefore other u = (f run.val).historyBefore u}
  have hs : ∃ other ∈ event, other ∈ (law.map f).support :=
    ⟨f run.val, rfl, (voteTraceSupport h law run).property⟩
  have ht : ∃ other ∈ f ⁻¹' event, other ∈ law.support := ⟨run.val, rfl, run.property⟩
  change (law.map f).filter event hs = _
  rw [PMF.filter_map law f event hs ht]
  have hevent : f ⁻¹' event =
      {other | other.historyBefore (Fin.cast h u) = run.val.historyBefore (Fin.cast h u)} := by
    ext other
    exact voteTrace_historyBefore_eq_iff h u run.val other
  congr 1

end LevelledHE.Lib.GInfra
end
