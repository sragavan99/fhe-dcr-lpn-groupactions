module

public import LevelledHE.Lib.FHE.ClosedOrdinaryProgram

/-! The ordinary Eval machine implements the capped law of the frozen closed evaluator. -/

@[expose] public section

namespace LevelledHE.Lib.FHEEvalScheduleAlt

open Cslib Cslib.Circuits Cslib.Probability
open FHE FHEEvalFormatAlt

private theorem closedOrdinaryProgram_eval_code (S : LevelledSetup) (a : ClosedOrdinaryInput)
    (ha : ClosedOrdinarySupported S a) :
    ProbComp.eval (closedOrdinaryProgram S a) =
      ProbComp.eval (do
        let B ← closedEvalByCode S a.1 (a.2.1.toPublic (S.tp a.1)) (a.2.2.1.1 - 2)
          a.2.2.1.2.code (closedGateIndices a.2.2.1)
          (closedOperands (a.2.2.1.1 - 2) (S.prm a.1).t (S.prm a.1).nu a.2.1.N a.2.2.2)
        pure (B.flatMap (writeBits (4 * (S.prm a.1).t))) : DrawComp (List Bool)).run := by
  let s := closedPrepareState S a
  have hs : ClosedGateSupported S s := closedPrepareState_supported S ha
  unfold closedOrdinaryProgram
  change ProbComp.eval (OracleComp.iterate s.indices.length (closedGateStep S) s >>= _) = _
  rw [ProbComp.eval_bind, closedGateRun_eval S s hs, PMF.bind_map]
  simp only [closedEvalByCode, Efficiency.drawRun_bind, Efficiency.drawRun_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind]
  let storeLaw := ProbComp.eval ((s.indices.foldlM
    (closedCodeStep S s.lam (s.key.toPublic (S.tp s.lam)) s.arity s.laneCount s.gates)
    s.bundles).run)
  change storeLaw.bind _ = storeLaw.bind _
  apply congrArg storeLaw.bind
  funext B
  dsimp only [Function.comp_apply]
  let t : ClosedGateState := {s with indices := [], bundles := B}
  have ht : ClosedBundleSupported S (finalBundleInput t) := hs
  rw [show ProbComp.eval (closedBundleProgram S (finalBundleInput t)) =
    ProbComp.eval (S.closedGateBundle t.lam (t.key.toPublic (S.tp t.lam))
      .ident [t.bundles.getD t.outWire []] t.finalCount).run from
      closed_bundle_program_eval S (finalBundleInput t) ht]
  rfl

/-- On an accepted ordinary key, the executable gate loop and the frozen closed Eval have
identical output laws on every input word and NAND circuit. -/
theorem closedOrdinaryProgram_eval (S : LevelledSetup) (n : ℕ) (d : TransitionData)
    {m : ℕ} (C : NandCircuit m 1) (cs : List (List Bool))
    (hs : ClosedOrdinarySupported S (n, d, ⟨m + 2, C⟩, cs)) :
    ProbComp.eval (closedOrdinaryProgram S (n, d, ⟨m + 2, C⟩, cs)) =
      ProbComp.eval (S.closedEval n (.key d) ⟨m, C⟩ cs).run := by
  rw [closedOrdinaryProgram_eval_code S _ hs]
  let inputs := closedOperands m (S.prm n).t (S.prm n).nu d.N cs
  change ProbComp.eval (do
    let B ← closedEvalByCode S n (d.toPublic (S.tp n)) (m + 2 - 2) C.code
      (closedGateIndices ⟨m + 2, C⟩)
      (closedOperands (m + 2 - 2) (S.prm n).t (S.prm n).nu d.N cs)
    pure (B.flatMap (writeBits (4 * (S.prm n).t))) : DrawComp (List Bool)).run = _
  rw [Nat.add_sub_cancel, closedEvalByCode_eq S n (d.toPublic (S.tp n)) C _ inputs
    (closedGateIndices_eq C)]
  have hinput : (fun i : Fin m => inputs.getD i []) =
      (fun i : Fin m => closedInputBundle (S.prm n).t (S.prm n).nu d.N (cs.getD i [])) := by
    funext i
    exact closedOperands_getD m (S.prm n).t (S.prm n).nu d.N cs i
  rw [hinput]
  simp only [LevelledSetup.closedEval, ite_eq_left hs.1]

end LevelledHE.Lib.FHEEvalScheduleAlt

end
