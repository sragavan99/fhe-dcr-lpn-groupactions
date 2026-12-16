module

public import LevelledHE.Lib.MajorityAlt.ExactClosedGates
public import LevelledHE.Lib.FHE.ClosedOrdinaryProgram
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.FHEEvalFormatAlt.ClosedEvalFormat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open ClosedMachineAlt EfficiencyAlt FHEEvalScheduleAlt FHEEvalFormatAlt FHE

noncomputable def exactOrdinaryProgram (S : LevelledSetup) (a : ClosedOrdinaryInput) :
    ProbComp (List Bool) := do
  let initial := closedPrepareState S a
  let s ← OracleComp.iterate initial.indices.length (exactGateStep S) initial
  let B ← exactClosedBundle S (finalBundleInput s)
  pure (B.flatMap (writeBits (4 * (S.prm s.lam).t)))

private theorem exactOrdinaryProgram_eval_code (S : LevelledSetup) (a : ClosedOrdinaryInput) :
    ProbComp.eval (exactOrdinaryProgram S a) =
      ProbComp.eval (do
        let B ← closedEvalByCode S a.1 (a.2.1.toPublic (S.tp a.1)) (a.2.2.1.1 - 2)
          a.2.2.1.2.code (closedGateIndices a.2.2.1)
          (closedOperands (a.2.2.1.1 - 2) (S.prm a.1).t (S.prm a.1).nu a.2.1.N a.2.2.2)
        pure (B.flatMap (writeBits (4 * (S.prm a.1).t))) : DrawComp (List Bool)).run := by
  let s := closedPrepareState S a
  unfold exactOrdinaryProgram
  change ProbComp.eval (OracleComp.iterate s.indices.length (exactGateStep S) s >>= _) = _
  rw [ProbComp.eval_bind, exactGateRun_eval S s, PMF.bind_map]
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
  rw [show ProbComp.eval (exactClosedBundle S (finalBundleInput t)) =
    ProbComp.eval (S.closedGateBundle t.lam (t.key.toPublic (S.tp t.lam))
      .ident [t.bundles.getD t.outWire []] t.finalCount).run from
      congrArg ProbComp.eval (exactClosedBundle_eq S (finalBundleInput t))]
  rfl

/-- At passing setup parameters, the executable gate loop has exactly the frozen ordinary
Eval law for every typed key, input word list and NAND circuit. -/
theorem exactOrdinaryProgram_eval (S : LevelledSetup) (n : ℕ) (d : TransitionData)
    {m : ℕ} (C : NandCircuit m 1) (cs : List (List Bool))
    (ht : S.Tests n) :
    ProbComp.eval (exactOrdinaryProgram S (n, d, ⟨m + 2, C⟩, cs)) =
      ProbComp.eval (S.closedEval n (.key d) ⟨m, C⟩ cs).run := by
  rw [exactOrdinaryProgram_eval_code S _]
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
  simp only [LevelledSetup.closedEval, ite_eq_left ht]

private theorem finalBundleInput_polyTime :
    ComputableInPolyTime finalBundleInput encClosedGateState encClosedBundleInput := by
  have h := id' (encIn := encClosedGateState)
  have hb := encClosedGateState_bundles_polyTime h
  have hw := encClosedGateState_outWire_polyTime h
  have hB := listGetD_binary (encA := encList encNat) [] hb hw
  exact (encClosedGateState_finalCount_polyTime h).prod
    ((encClosedGateState_lam_polyTime h).prod
      ((encClosedGateState_key_polyTime h).prod
        ((const NodeType.ident (encOut := encClosedNodeType)).prod (cons' hB (const [])))))

private theorem finalBundle_tidy (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) {p : Polynomial ℕ}
    (hBundle : TidyTimedOn encClosedBundleInput (encList encNat) (exactClosedBundle S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => p.eval (encClosedBundleInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encClosedGateState encBits
      (fun s => (fun B => B.flatMap (writeBits (4 * (S.prm s.lam).t))) <$>
        exactClosedBundle S (finalBundleInput s))
      (fun _ : Unit => {s | ClosedGateSupported S s})
      (fun _ s => q.eval (encClosedGateState s).length) := by
  let U : Unit → Set ClosedGateState := fun _ => {s | ClosedGateSupported S s}
  obtain ⟨r, hpre⟩ := hBundle.preprocess_polytime (U := U) finalBundleInput_polyTime
    (fun _ _ h => h)
  have ht := (Lib.Efficiency.unary_t_at_lambda S htable).comp
    (encClosedGateState_lam_polyTime (id' (encIn := encClosedGateState)))
  obtain ⟨q, hpair⟩ := hpre.pair ht
  have hpair' : TidyTimedOn encClosedGateState (encProd encUnary (encList encNat))
      (fun s => (fun B => ((S.prm s.lam).t, B)) <$> exactClosedBundle S (finalBundleInput s))
      U (fun _ s => (q + r).eval (encClosedGateState s).length) := by
    simpa only [Polynomial.eval_add, Function.comp_apply] using hpair
  obtain ⟨v, hwrite⟩ := hpair'.map_polytime closedOutputWord_polyTime
  exact ⟨v, hwrite.congr fun _ => by simp only [Functor.map_map]⟩

/-- Prepare the wire store, execute the scheduled gates and encode the delivered bundle. -/
theorem exactOrdinaryProgram_tidy (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hLane : ExactClosedLaneMachine S) :
    ∃ q : Polynomial ℕ, TidyTimedOn encClosedOrdinaryInput encBits (exactOrdinaryProgram S)
      (fun _ : Unit => {a | ClosedOrdinarySupported S a})
      (fun _ a => q.eval (encClosedOrdinaryInput a).length) := by
  let U : Unit → Set ClosedOrdinaryInput := fun _ => {a | ClosedOrdinarySupported S a}
  obtain ⟨_, hBundle⟩ := exactClosedBundle_tidy S hLane
  obtain ⟨_, hRun⟩ := exactGateRun_tidy S hBundle
  obtain ⟨_, hFirst⟩ := hRun.preprocess_polytime (U := U) (closedPrepareState_polyTime S htable)
    (fun _ _ h => closedPrepareState_supported S h)
  obtain ⟨_, hFinal⟩ := finalBundle_tidy S htable hBundle
  obtain ⟨q, hTime⟩ := hFirst.bind_polynomial hFinal
    (fun _ _ ha _ hx => exactGateRun_support S (closedPrepareState_supported S ha) hx)
  refine ⟨q, hTime.congr fun a => ?_⟩
  simp only [exactOrdinaryProgram, bind_pure_comp]

end LevelledHE.Lib.MajorityAlt

end
