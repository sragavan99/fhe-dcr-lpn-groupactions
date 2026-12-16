module

public import LevelledHE.Lib.Costs.ClosedKeys
import LevelledHE.Lib.FHE.ClosedEvalBranchPrepare
import LevelledHE.Lib.FHE.ClosedOrdinaryTime
import LevelledHE.Lib.FHEEvalFormatAlt.ClosedEvalFormat
import LevelledHE.Lib.EvidenceAlt.TypedClear
import LevelledHE.Lib.KDMAlt.Lane
import LevelledHE.Lib.MajorityAlt.ExactClosedOrdinary
import LevelledHE.Lib.TransitionAlt.DerivedBitTime
import LevelledHE.Lib.Efficiency.CoinMachines
import LevelledHE.Lib.Efficiency.DrawnSlotTidy
import LevelledHE.Proofs.lem_slot_cost

@[expose] public section

namespace LevelledHE.Lib.Costs

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.FHE Lib.EfficiencyAlt
open Lib.EvidenceAlt (typedClearWord typedClearWord_polyTime)

abbrev TypedEvalInput := ℕ × ClosedEvaluationKey × (Σ ℓ, NandCircuit ℓ 1) × List (List Bool)

private abbrev ClosedKeyRep := Unit ⊕ Unit ⊕ TransitionData

private abbrev encClosedKeyRep : ClosedKeyRep ↪ List Bool :=
  Cslib.Encoding.encSum (Cslib.Encoding.encSubsingleton Unit)
    (Cslib.Encoding.encSum (Cslib.Encoding.encSubsingleton Unit) encTransitionData)

private abbrev EvalArgs := EvalCircuit × List (List Bool)

private abbrev encEvalArgs : EvalArgs ↪ List Bool := encProd encNandCircuit (encList encBits)

private abbrev EvalRep := ℕ × ClosedKeyRep × EvalArgs

private abbrev encEvalRep : EvalRep ↪ List Bool :=
  encProd encUnary (encProd encClosedKeyRep encEvalArgs)

private def typedEvalRep (a : TypedEvalInput) : EvalRep :=
  let key : ClosedKeyRep := match a.2.1 with
    | .empty => .inl ()
    | .zero => .inr (.inl ())
    | .key d => .inr (.inr d)
  (a.1, key, ⟨a.2.2.1.1 + 2, a.2.2.1.2⟩, a.2.2.2)

private theorem typedEvalRep_polyTime :
    ComputableInPolyTime typedEvalRep encTypedClosedEvalInput encEvalRep :=
  ComputableInPolyTime.of_eq fun a => by
    rcases a with ⟨lam, key, ⟨m, C⟩, cs⟩
    cases key <;> rfl

private def typedOrdinaryInput (a : TypedEvalInput) : ClosedOrdinaryInput :=
  (a.1, ordinaryKeyData a.2.1, ⟨a.2.2.1.1 + 2, a.2.2.1.2⟩, a.2.2.2)

private theorem typedOrdinaryInput_polyTime :
    ComputableInPolyTime typedOrdinaryInput encTypedClosedEvalInput encClosedOrdinaryInput := by
  have h := typedEvalRep_polyTime
  have hkey : ComputableInPolyTime
      (fun key : ClosedKeyRep => key.elim (fun _ => default) (Sum.elim (fun _ => default) id))
      encClosedKeyRep encTransitionData :=
    sumElim (const default) (sumElim (const default) id')
  refine (h.fst'.prod ((hkey.comp h.snd'.fst').prod h.snd'.snd')).of_enc_eq fun a => ?_
  rcases a with ⟨lam, key, ⟨m, C⟩, cs⟩
  cases key <;> rfl

private theorem typedHasOrdinaryKey_polyTime :
    ComputableInPolyTime (fun a : TypedEvalInput => isOrdinaryKey a.2.1)
      encTypedClosedEvalInput encBool := by
  have hkey : ComputableInPolyTime
      (fun key : ClosedKeyRep => key.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)))
      encClosedKeyRep encBool :=
    sumElim (const false) (sumElim (const false) (const true))
  refine (hkey.comp typedEvalRep_polyTime.snd'.fst').of_enc_eq fun a => ?_
  rcases a with ⟨lam, key, ⟨m, C⟩, cs⟩
  cases key <;> rfl

private noncomputable def typedTests (S : LevelledSetup) (a : TypedEvalInput) : Bool :=
  (S.paramTable a.1).testsPass

private theorem typedTests_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (typedTests S) encTypedClosedEvalInput encBool :=
  encParamTable_testsPass_polyTime (htable.comp typedEvalRep_polyTime.fst')

private theorem typedDummyWord_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : TypedEvalInput => List.replicate (4 * (S.prm a.1).t * (S.prm a.1).nu) false)
      encTypedClosedEvalInput encBits := by
  have hlam := typedEvalRep_polyTime.fst'
  exact (Lib.FHEEvalFormatAlt.closedDummyWord_polyTime.comp
    (((Lib.Efficiency.unary_t_at_lambda S htable).comp hlam).prod
      ((Lib.FHEEvalFormatAlt.closedFinalLaneCount_polyTime S).comp hlam))).of_enc_eq
      (fun a => by
        simp only [Function.comp_apply, typedEvalRep])

open Classical in
private theorem typedClosedEval_tidy (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (ordinary : ClosedOrdinaryInput → ProbComp (List Bool)) {p : Polynomial ℕ}
    (hOrd : TidyTimedOn encClosedOrdinaryInput encBits ordinary
      (fun _ : Unit => {a | ClosedOrdinarySupported S a})
      (fun _ a => p.eval (encClosedOrdinaryInput a).length))
    (hLaw : ∀ lam d m (C : NandCircuit m 1) cs, S.Tests lam →
      (ordinary (lam, d, ⟨m + 2, C⟩, cs)).eval = (S.closedEval lam (.key d) ⟨m, C⟩ cs).run.eval) :
    ∃ q : Polynomial ℕ, TidyTimedOn encTypedClosedEvalInput encBits
      (fun a : TypedEvalInput => (S.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
      (fun _ : Unit => {a | ClosedEvalKeySupported S a.1 a.2.1})
      (fun _ a => q.eval (encTypedClosedEvalInput a).length) := by
  let U : Unit → Set TypedEvalInput := fun _ => {a | ClosedEvalKeySupported S a.1 a.2.1}
  let V : Unit → Set TypedEvalInput := fun i => {a | a ∈ U i ∧ S.Tests a.1}
  let W : Unit → Set TypedEvalInput := fun i => {a | a ∈ V i ∧ isOrdinaryKey a.2.1 = true}
  obtain ⟨_, hkey⟩ := hOrd.preprocess_polytime (U := W) typedOrdinaryInput_polyTime
    (fun _ a ha => by
      rcases closedEvalKeySupported_cases S ha.1.1 with he | he | ⟨d, he, ht, hd, hs⟩
      · have ho := ha.2
        rw [he] at ho
        exact False.elim (Bool.false_ne_true ho)
      · have ho := ha.2
        rw [he] at ho
        exact False.elim (Bool.false_ne_true ho)
      · simp only [Set.mem_ofPred_eq, typedOrdinaryInput, he, ordinaryKeyData, ClosedOrdinarySupported]
        exact ⟨ht, hd, hs⟩)
  obtain ⟨_, hdummy⟩ := TidyTimedOn.of_polyTime (U := fun _ : Unit => Set.univ)
    (typedDummyWord_polyTime S htable)
  obtain ⟨_, hclear⟩ := TidyTimedOn.of_polyTime (U := fun _ : Unit => Set.univ) typedClearWord_polyTime
  obtain ⟨_, hpass⟩ := TidyTimedOn.cond_polynomial (U := V) typedHasOrdinaryKey_polyTime
    hkey hdummy (fun _ a ha => by cases ho : isOrdinaryKey a.2.1 <;> simp [W, ho, ha])
  obtain ⟨q, hfull⟩ := TidyTimedOn.cond_polynomial (U := U) (typedTests_polyTime S htable)
    hpass hclear (fun _ a ha => by by_cases ht : S.Tests a.1 <;> simp [typedTests, LevelledSetup.paramTable, V, ht, ha])
  refine ⟨q, hfull.congr fun a => ?_⟩
  rcases a with ⟨lam, key, ⟨m, C⟩, cs⟩
  by_cases ht : S.Tests lam
  · cases key with
    | key d =>
      simpa only [typedTests, LevelledSetup.paramTable, ht, decide_true, ite_true, isOrdinaryKey,
        typedOrdinaryInput, ordinaryKeyData] using hLaw lam d m C cs ht
    | empty =>
      simp [typedTests, LevelledSetup.paramTable, ht, isOrdinaryKey, LevelledSetup.closedEval,
        Lib.Efficiency.drawRun_pure]
    | zero =>
      simp [typedTests, LevelledSetup.paramTable, ht, isOrdinaryKey, LevelledSetup.closedEval,
        Lib.Efficiency.drawRun_pure]
  · simp [typedTests, LevelledSetup.paramTable, ht, typedClearWord, LevelledSetup.closedEval,
      Lib.Efficiency.drawRun_pure]

/-- The full typed evaluator has one realizing machine, with polynomial time on every supported
key. The ordinary branch computes the frozen law even on malformed transition data. -/
theorem typedClosedEval_clock (εD δ εL : ℝ) (S : LevelledSetup)
    (htemplate : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) :
    ∃ q : Polynomial ℕ, TimedOn encTypedClosedEvalInput encBits
      (fun a : TypedEvalInput => (S.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
      (fun _ : Unit => {a | ClosedEvalKeySupported S a.1 a.2.1})
      (fun _ a => q.eval (encTypedClosedEvalInput a).length) := by
  let hθ := zero_le_one.trans htemplate.one_le_theta
  obtain ⟨_, hCost⟩ := lem_slot_cost S.alpha S.theta S.delta' ⟨εD, δ, εL, htemplate⟩
  let hCostS := hCost S.nandGen S.identGen
  obtain ⟨_, hSlot⟩ := Lib.Efficiency.drawn_slot_tidy_of_coefficients S
    (Lib.Efficiency.isPPTOn_slotWithCoins S hθ htable) hCostS.2.2.1
  obtain ⟨p, t, hDerived, hClock⟩ := Lib.TransitionAlt.tidy_drawDerivedBits S hθ htable hCostS.1
  let enc := Lib.ClosedMachineAlt.encClosedDerivedInput
  have hBits : TidyTimedOn enc (encList encNat)
      (fun a : Lib.ClosedMachineAlt.ClosedDerivedInput => (drawDerivedBits (a.2.toPublic (S.tp a.1))).run)
      (fun _ : Unit => {a | Lib.ClosedMachineAlt.ClosedDerivedSupported S a})
      (fun _ a => p.eval (enc a).length) :=
    ⟨t, hDerived, fun _ a ha => hClock () a ⟨ha.1, ha.2.1⟩⟩
  obtain ⟨r, hLane⟩ := Lib.KDMAlt.exactClosedLane_tidy S hgen htable hBits hSlot
  obtain ⟨_, hOrdinary⟩ := Lib.MajorityAlt.exactOrdinaryProgram_tidy S htable
    ⟨r, hLane.congr (Lib.KDMAlt.exactClosedLane_eval S)⟩
  obtain ⟨q, h⟩ := typedClosedEval_tidy S htable (Lib.MajorityAlt.exactOrdinaryProgram S)
    hOrdinary (fun n d _ C cs ht => Lib.MajorityAlt.exactOrdinaryProgram_eval S n d C cs ht)
  exact ⟨q, h.toTimedOn⟩

end LevelledHE.Lib.Costs

end
