module

public import LevelledHE.Lib.FHE.ClosedEvalClock
public import LevelledHE.Lib.FHE.ClosedOuterInput
public import LevelledHE.Lib.FHEParserAlt.ClosedEvkParser
import LevelledHE.Lib.FHE.ClosedCircuitTime
import LevelledHE.Lib.FHEEvalFormatAlt.ClosedEvalFormat
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-! Deterministic tests and input preparation for the closed Eval branches. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

open Classical in
noncomputable def evalSetupPasses (S : LevelledSetup) (a : ClosedEvalInput) : Bool :=
  decide (S.Tests a.1)

theorem evalSetupPasses_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (evalSetupPasses S) encClosedEvalInput encBool :=
  encParamTable_testsPass_polyTime (htable.comp (id' (encIn := encClosedEvalInput)).fst')

/-- The branch tag of the parsed closed evaluation key. -/
def isOrdinaryKey : ClosedEvaluationKey → Bool
  | .key _ => true
  | _ => false

/-- A total projection of the ordinary transition. The other branches do not use it. -/
def ordinaryKeyData : ClosedEvaluationKey → TransitionData
  | .key d => d
  | _ => ⟨0, 0, [], [], []⟩

noncomputable def parsedEvaluationKey (S : LevelledSetup) (a : ClosedEvalInput) : ClosedEvaluationKey :=
  closedEvkOfWord S a.1 a.2.1

noncomputable def evalHasOrdinaryKey (S : LevelledSetup) (a : ClosedEvalInput) : Bool :=
  isOrdinaryKey (parsedEvaluationKey S a)

private theorem parsedEvaluationKey_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (ha : Statements.lem_admissible) :
    ComputableInPolyTime (parsedEvaluationKey S) encClosedEvalInput
      FHEParserAlt.encClosedEvaluationKey := by
  have hp := id' (encIn := encClosedEvalInput)
  exact (FHEParserAlt.closedEvkOfWord_polyTime S htable ha).comp (hp.fst'.prod hp.snd'.fst')

theorem evalHasOrdinaryKey_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (ha : Statements.lem_admissible) :
    ComputableInPolyTime (evalHasOrdinaryKey S) encClosedEvalInput encBool := by
  have hTag : ComputableInPolyTime (fun s : Unit ⊕ Unit ⊕ TransitionData =>
      s.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)))
      FHEParserAlt.encClosedEvaluationKeySum encBool :=
    sumElim (const false) (sumElim (const false) (const true))
  refine (hTag.comp (FHEParserAlt.closedEvaluationKeyToSum_polyTime.comp
    (parsedEvaluationKey_polyTime S htable ha))).of_enc_eq ?_
  intro a
  cases h : parsedEvaluationKey S a <;>
    simp only [evalHasOrdinaryKey, Function.comp_apply, h, isOrdinaryKey,
      FHEParserAlt.closedEvaluationKeyToSum, Sum.elim_inl, Sum.elim_inr]

noncomputable def prepareOrdinaryEval (S : LevelledSetup) (a : ClosedEvalInput) : ClosedOrdinaryInput :=
  let C := a.2.2.1
  (a.1, ordinaryKeyData (parsedEvaluationKey S a), ⟨C.1 + 2, closedCircuit C.2⟩, a.2.2.2)

theorem prepareOrdinaryEval_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (ha : Statements.lem_admissible) :
    ComputableInPolyTime (prepareOrdinaryEval S) encClosedEvalInput encClosedOrdinaryInput := by
  have hKey : ComputableInPolyTime (fun s : Unit ⊕ Unit ⊕ TransitionData =>
      s.elim (fun _ => ⟨0, 0, [], [], []⟩) (Sum.elim (fun _ => ⟨0, 0, [], [], []⟩) id))
      FHEParserAlt.encClosedEvaluationKeySum encTransitionData :=
    sumElim (const _) (sumElim (const _) (id' (encIn := encTransitionData)))
  have hp := id' (encIn := encClosedEvalInput)
  have hParsed := hKey.comp (FHEParserAlt.closedEvaluationKeyToSum_polyTime.comp
    (parsedEvaluationKey_polyTime S htable ha))
  refine (hp.fst'.prod (hParsed.prod
    ((closedCircuit_polyTime.comp hp.snd'.snd'.fst').prod hp.snd'.snd'.snd'))).of_enc_eq ?_
  intro a
  cases h : parsedEvaluationKey S a <;>
    simp only [prepareOrdinaryEval, Function.comp_apply, h, ordinaryKeyData,
      FHEParserAlt.closedEvaluationKeyToSum, Sum.elim_inl, Sum.elim_inr, id_eq]

noncomputable def clearEvalWord (a : ClosedEvalInput) : List Bool :=
  [a.2.2.1.2.eval Boolean.interpretation (fun i => (a.2.2.2.getD i []).headD false) 0]

theorem clearEvalWord_polyTime : ComputableInPolyTime clearEvalWord encClosedEvalInput encBits :=
  FHEEvalFormatAlt.closedClearWord_polyTime.comp (id' (encIn := encClosedEvalInput)).snd'.snd'

noncomputable def dummyEvalWord (S : LevelledSetup) (a : ClosedEvalInput) : List Bool :=
  List.replicate (4 * (S.prm a.1).t * (S.prm a.1).nu) false

theorem dummyEvalWord_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (dummyEvalWord S) encClosedEvalInput encBits := by
  have hn : ComputableInPolyTime (fun a : ClosedEvalInput => a.1) encClosedEvalInput encUnary :=
    (id' (encIn := encClosedEvalInput)).fst'
  have hParams : ComputableInPolyTime (fun n => ((S.prm n).t, (S.prm n).nu))
      encUnary (encProd encUnary encUnary) :=
    (Efficiency.unary_t_at_lambda S htable).prod (FHEEvalFormatAlt.closedFinalLaneCount_polyTime S)
  have hInput := hParams.comp hn
  have hWord := FHEEvalFormatAlt.closedDummyWord_polyTime.comp hInput
  exact hWord.of_enc_eq (fun _ => by simp only [dummyEvalWord, Function.comp_apply])

/-- The generated key's parsed tag and transition are the original structured evaluation key. -/
theorem generatedEvaluationKey_shape (ha : Statements.lem_admissible) (S : LevelledSetup)
    {a : ClosedEvalInput} (h : a ∈ generatedKeyInputs (closedScheme S)) :
    ∃ keys, ClosedKeyShape S a.1 keys ∧ parsedEvaluationKey S a = keys.evk := by
  obtain ⟨sk, hk⟩ := h
  change (a.2.1, sk) ∈ (ProbComp.eval (closedKeyWords S a.1 <$> (S.closedKeyGen a.1).run)).support at hk
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hk
  obtain ⟨keys, hkeys, hword⟩ := hk
  have hs := closedKeyShape_of_mem ha S a.1 hkeys
  have hp := congrArg Prod.fst hword
  exact ⟨keys, hs, by
    change closedEvkOfWord S a.1 a.2.1 = keys.evk
    rw [← hp]
    exact (closedKeyWords_roundtrip S a.1 keys hs).2.1⟩

theorem prepareOrdinaryEval_supported (ha : Statements.lem_admissible) (S : LevelledSetup)
    {a : ClosedEvalInput} (h : a ∈ generatedKeyInputs (closedScheme S))
    (ht : S.Tests a.1) (ho : evalHasOrdinaryKey S a = true) :
    ClosedOrdinarySupported S (prepareOrdinaryEval S a) := by
  obtain ⟨keys, hs, hp⟩ := generatedEvaluationKey_shape ha S h
  cases hs with
  | clear hf => exact (hf ht).elim
  | dummy _ => simp only [evalHasOrdinaryKey, hp, isOrdinaryKey, Bool.false_eq_true] at ho
  | @ordinary p q d _ _ _ _ hsrc hdst hd =>
    simpa only [ClosedOrdinarySupported, prepareOrdinaryEval, hp, ordinaryKeyData]
      using And.intro ht (And.intro hd (hdst.trans hsrc.symm))

end LevelledHE.Lib.FHE

end
