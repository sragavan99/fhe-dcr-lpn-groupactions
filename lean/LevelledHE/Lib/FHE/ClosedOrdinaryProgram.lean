module

public import LevelledHE.Lib.FHE.ClosedGateStep
public import LevelledHE.Lib.FHEEvalFormatAlt.ClosedEvalPrepare

/-! The ordinary closed evaluation program runs the scheduled gates, then the delivered identity. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Lib.FHEEvalScheduleAlt Lib.FHEEvalFormatAlt

def finalBundleInput (s : ClosedGateState) : ClosedBundleInput :=
  (s.finalCount, s.lam, s.key, .ident, [s.bundles.getD s.outWire []])

noncomputable def closedOrdinaryProgram (S : LevelledSetup) (a : ClosedOrdinaryInput) :
    ProbComp (List Bool) := do
  let initial := closedPrepareState S a
  let s ← OracleComp.iterate initial.indices.length (closedGateStep S) initial
  let B ← closedBundleProgram S (finalBundleInput s)
  pure (B.flatMap (writeBits (4 * (S.prm s.lam).t)))

end LevelledHE.Lib.FHE

end
