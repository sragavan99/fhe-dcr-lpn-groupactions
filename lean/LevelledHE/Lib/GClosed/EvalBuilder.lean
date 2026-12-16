module

public import LevelledHE.Lib.GClosed.DecWhole
public import LevelledHE.Lib.GCycleAlt.ClosedDescriptor
public import LevelledHE.Lib.GLevelled.OperationBudget
import LevelledHE.Lib.GSecurityAlt.KeyGenPreparation
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Cslib.Probability Lib.GCycleAlt Lib.GSetupAlt Lib.GInfraAlt
open Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)
open Lib.GLevelled (encoded_input_field_lengths)

abbrev ClosedEvalMachinePlan := ℕ × ℕ × ℕ × ClosedEvalPlan

abbrev encClosedEvalMachinePlan : ClosedEvalMachinePlan ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat encClosedEvalPlan))

private abbrev EvalOperands := ℕ × List (List Bool)
private abbrev encEvalOperands : EvalOperands ↪ List Bool :=
  encProd encUnary (encList encBits)

abbrev encClosedEvalPlanResult := encOption encClosedEvalMachinePlan
private abbrev encCircuitResult := encSilentOption BooleanCircuit.enc

private abbrev PlanFields := EvalOperands × ClosedDecFields × BooleanCircuit
private abbrev encPlanFields : PlanFields ↪ List Bool :=
  encProd encEvalOperands (encProd encClosedDecFields BooleanCircuit.enc)

private def planFieldsWith (count bundle : ℕ → ℕ) (x : PlanFields) : ClosedRawPlanInput :=
  (count x.1.1, x.2.1.2.1.baseWord.length, bundle x.1.1, x.2.1.2.2, x.2.2, x.1.2)

private abbrev planFieldsInput :=
  planFieldsWith (fun lam => (G.params lam).dictionaryList.length)
    (fun lam => levelledOutputWidth (G.params lam))

private def stampPlan (x : PlanFields) (plan : ClosedEvalPlan) : ClosedEvalMachinePlan :=
  (x.1.1, x.2.1.2.1.baseWord.length, x.2.1.2.1.order, plan)

private def planForFields (x : PlanFields) : Option ClosedEvalMachinePlan :=
  (closedRawEvalPlan (planFieldsInput x)).map (stampPlan x)

private theorem paramsDictionaryLength_unary :
    ComputableInPolyTime (fun lam => (G.params lam).dictionaryList.length) encUnary encUnary := by
  refine (length_list' Lib.GSecurityAlt.paramsMasks_polyTime).of_enc_eq fun lam => ?_
  simp only [Lib.GSecurityAlt.paramsMasks_eq, List.length_map]

private theorem planFieldsWith_polyTime {count bundle : ℕ → ℕ}
    (hCount : ComputableInPolyTime count encUnary encUnary)
    (hBundle : ComputableInPolyTime bundle encUnary encUnary) :
    ComputableInPolyTime (planFieldsWith count bundle) encPlanFields encClosedRawPlanInput := by
  have hIn := id' (encIn := encPlanFields)
  have hLam := hIn.fst'.fst'
  have hHeader := headerFields_polyTime.comp hIn.snd'.fst'.snd'.fst'
  have hWidth := length_bits.comp hHeader.snd'.snd'.fst'
  exact (hCount.comp hLam).prod
    (hWidth.prod ((hBundle.comp hLam).prod
      (hIn.snd'.fst'.snd'.snd'.prod (hIn.snd'.snd'.prod hIn.fst'.snd'))))

private theorem stampPlan_polyTime : ComputableInPolyTime
    (fun x : PlanFields × ClosedEvalPlan => stampPlan x.1 x.2)
    (encProd encPlanFields encClosedEvalPlan) encClosedEvalMachinePlan := by
  have hParams := fst encPlanFields encClosedEvalPlan
  have hHeader := headerFields_polyTime.comp hParams.snd'.fst'.snd'.fst'
  exact hParams.fst'.fst'.prod ((length_bits.comp hHeader.snd'.snd'.fst').prod
    (hHeader.fst'.prod (snd encPlanFields encClosedEvalPlan)))

private theorem planForFields_polyTime :
    ComputableInPolyTime planForFields encPlanFields encClosedEvalPlanResult :=
  optionMapWithInput (f := stampPlan) (closedRawEvalPlan_polyTime.comp
    (planFieldsWith_polyTime paramsDictionaryLength_unary levelledOutputWidth_unary))
    stampPlan_polyTime

private abbrev ParsedEvalInput := EvalOperands × OpenClosedKey × Option BooleanCircuit
private abbrev encParsedEvalInput : ParsedEvalInput ↪ List Bool :=
  encProd encEvalOperands (encProd encOpenClosedKey encCircuitResult)

private def parsedPlan (x : ParsedEvalInput) : Option ClosedEvalMachinePlan := do
  let key ← x.2.1
  let circuit ← x.2.2
  planForFields (x.1, key, circuit)

private theorem parsedPlan_polyTime :
    ComputableInPolyTime parsedPlan encParsedEvalInput encClosedEvalPlanResult := by
  let withKey := encProd encParsedEvalInput encClosedDecFields
  have hKey := (snd encEvalOperands (encProd encOpenClosedKey encCircuitResult)).fst'
  have hC := (fst encParsedEvalInput encClosedDecFields).snd'.snd'
  have hIn := fst withKey BooleanCircuit.enc
  have hPack := hIn.fst'.fst'.prod (hIn.snd'.prod (snd withKey BooleanCircuit.enc))
  have hWithKey := optionElimWithInput (body := fun x C => planForFields (x.1.1, x.2, C))
    hC (const none) (planForFields_polyTime.comp hPack)
  refine (optionElimWithInput (body := fun x fields =>
    x.2.2.elim none fun C => planForFields (x.1, fields, C)) hKey (const none) hWithKey).of_enc_eq ?_
  intro x
  unfold parsedPlan
  rcases x with ⟨ops, key, circuit⟩
  cases key <;> cases circuit <;> rfl

private abbrev EvalInputFields := ℕ × List Bool × List Bool × List (List Bool)
private abbrev encEvalInputFields : EvalInputFields ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encList encBits)))

private theorem evalInputFields_polyTime :
    ComputableInPolyTime (fun x : QuantumEvalInput => (x.lam, x.evalKey, x.circuit, x.ciphertexts))
      encQuantumEvalInput encEvalInputFields :=
  .of_eq fun _ => rfl

private def readEvalPlanKey (F : ActionFamily) (x : QuantumEvalInput) : OpenClosedKey :=
  readClosedKey F (G.params x.lam).b x.evalKey

@[no_expose] def prepareClosedEval (F : ActionFamily) (x : QuantumEvalInput) : Option ClosedEvalMachinePlan :=
  parsedPlan ((x.lam, x.ciphertexts), readEvalPlanKey F x, BooleanCircuit.decode x.circuit)

private theorem supportedEvalKey_frame (F : ActionFamily) {x : QuantumEvalInput}
    (hx : (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey) :
    ∀ frame, P2.readFrame x.evalKey = some frame → F.ValidWord (G.params x.lam).b frame.1 := by
  obtain ⟨keys, hk, hkey⟩ := hx
  intro frame hFrame
  rw [← hkey] at hFrame
  rcases closedKeyGen_support F (G.params x.lam) hk with rfl |
    ⟨D, tape, origin, secret, actors, hD, ht, rfl⟩
  · contradiction
  · simp only [closedKeyWords, closedEvalKeyWord, List.append_assoc, Lib.GCycle.readFrame_delimit_append,
      Lib.GCycle.closedKeyFromActors, Option.some.injEq] at hFrame
    rw [← congrArg Prod.fst hFrame]
    exact (F.descriptionSupport _ _).mpr ⟨D, hD⟩

theorem supportedEvalKey_parsed (F : ActionFamily) {x : QuantumEvalInput}
    (hx : (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey)
    {pp : List Bool} {desc : DescriptionHeader} {payload : List Bool}
    (hParse : readClosedKey F (G.params x.lam).b x.evalKey = some (pp, desc, payload)) :
    pp.length = F.descriptionBits (G.params x.lam).b ∧
      desc.pointBits = F.pointBits (G.params x.lam).b ∧ desc.baseWord.length = desc.pointBits := by
  obtain ⟨keys, hk, hkey⟩ := hx
  rw [← hkey] at hParse
  rcases closedKeyGen_support F (G.params x.lam) hk with rfl |
    ⟨D, tape, origin, secret, actors, hD, ht, rfl⟩
  · contradiction
  · simp only [closedKeyWords, closedEvalKeyWord, List.append_assoc, Lib.GCycle.closedKeyFromActors] at hParse
    rw [readClosedKey_delimit hD] at hParse
    simp only [Option.some.injEq, Prod.mk.injEq] at hParse
    obtain ⟨rfl, rfl, _⟩ := hParse
    exact ⟨F.descriptionWidth _ _ ((F.descriptionSupport _ _).mpr ⟨D, hD⟩),
      F.pointWidth _ _ _ hD, Lib.GClosed.pointWord_length ..⟩

/-- The plan retains the exact gate order and normalized inputs on the ordinary branch.
The absent plan corresponds to the raw evaluator's fallback, including a failed key generation. -/
theorem prepareClosedEval_agrees (F : ActionFamily) {x : QuantumEvalInput}
    (hx : (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey) :
    (prepareClosedEval F x, ((closedScheme F).evaluateOn x).procedure.qubits) =
      let p := G.params x.lam
      match readClosedKey F p.b x.evalKey, BooleanCircuit.decode x.circuit with
      | some (_, desc, payload), some C =>
        if C.1 = x.ciphertexts.length then
          (decodeClosedEvalFields p.dictionaryList.length desc.pointBits payload).elim (none, 0)
            fun key =>
              (some (x.lam, desc.pointBits, desc.order,
                assembleClosedEvalPlan (desc.pointBits, levelledOutputWidth p, closedEvalKeyWords key, C,
                  x.ciphertexts)), (closedStages p desc.order desc.pointBits C key x.ciphertexts).qubits)
        else (none, 0)
      | _, _ => (none, 0) := by
  change (prepareClosedEval F x, (closedEval F (G.params x.lam) x.evalKey
    (BooleanCircuit.decode x.circuit) x.ciphertexts).procedure.qubits) = _
  unfold prepareClosedEval parsedPlan
  unfold closedEval
  dsimp only
  rcases hKey : readEvalPlanKey F x with _ | ⟨pp, desc, payload⟩
  · have hRead : readClosedKey F (G.params x.lam).b x.evalKey = none := hKey
    rw [hRead]
    rfl
  · have hRead : readClosedKey F (G.params x.lam).b x.evalKey = some (pp, desc, payload) := hKey
    obtain ⟨hDesc, hWidth, hBase⟩ := supportedEvalKey_parsed F hx hRead
    rw [hRead]
    cases hc : BooleanCircuit.decode x.circuit with
    | none => rfl
    | some C =>
      dsimp only [bind, Option.bind, planForFields, planFieldsInput, planFieldsWith, levelledOutputWidth]
      rw [hBase, closedRawEvalPlan_agrees]
      by_cases hArity : C.1 = x.ciphertexts.length
      · have hFormat : pp.length = F.descriptionBits (G.params x.lam).b ∧
            desc.pointBits = F.pointBits (G.params x.lam).b ∧ C.1 = x.ciphertexts.length :=
          ⟨hDesc, hWidth, hArity⟩
        simp only [hArity, ite_true]
        erw [ite_eq_left hFormat]
        cases decodeClosedEvalFields (G.params x.lam).dictionaryList.length
          desc.pointBits payload <;> simp only [Option.map, Option.elim, stampPlan, hBase] <;> rfl
      · have hFormat : ¬(pp.length = F.descriptionBits (G.params x.lam).b ∧
            desc.pointBits = F.pointBits (G.params x.lam).b ∧ C.1 = x.ciphertexts.length) :=
          fun h => hArity h.2.2
        simp only [hArity, ite_false]
        erw [ite_eq_right hFormat]
        rfl

/-- The builder parses the whole input and uses Inspect only on the framed description.
On supported evaluation keys, the resulting plan machine has a polynomial whole-input clock. -/
theorem prepareClosedEval_clock (F : ActionFamily) :
    ∃ (T S : QuantumEvalInput → ℕ) (P : Polynomial ℕ),
      ComputableInO (prepareClosedEval F) encQuantumEvalInput encClosedEvalPlanResult T S ∧
      ∀ x, (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey →
        T x ≤ P.eval (encQuantumEvalInput x).length := by
  obtain ⟨pT, pS, hpt, _, hParse⟩ := ((params_b_unary.comp evalInputFields_polyTime.fst').prod
    evalInputFields_polyTime.snd'.fst').exists_computableInO
  obtain ⟨keyT, keyS, keyP, hKey, hKeyT⟩ := closedReadKey_clock F
  obtain ⟨otherT, otherS, hOtherT, _, hOther⟩ := (evalInputFields_polyTime.fst'.prod
    evalInputFields_polyTime.snd'.snd'.snd').exists_computableInO
  obtain ⟨cT, cS, hcT, _, hC⟩ :=
    (decodeNandCircuit_polyTime.comp evalInputFields_polyTime.snd'.snd'.fst').exists_computableInO
  obtain ⟨finishT, finishS, hFinishT, _, hFinish⟩ := parsedPlan_polyTime.exists_computableInO
  let readKeyIn (x : QuantumEvalInput) := ((G.params x.lam).b, x.evalKey)
  let state (x : QuantumEvalInput) : ParsedEvalInput :=
    ((x.lam, x.ciphertexts), readEvalPlanKey F x, BooleanCircuit.decode x.circuit)
  have hState : ComputableInO state encQuantumEvalInput encParsedEvalInput
      (fun x => otherT x + ((pT x + keyT (readKeyIn x)) + cT x))
      (fun x => otherS x + ((pS x + keyS (readKeyIn x)) + cS x)) :=
    hOther.prod ((hKey.comp hParse).prod hC)
  let X := {x : QuantumEvalInput // (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey}
  let size (a : X) := (encQuantumEvalInput a.1).length
  have hLam : PolyBounded size (fun a => a.1.lam) :=
    PolyBounded.self.mono fun a => (encoded_input_field_lengths a.1).1
  have hb := (PolyBounded.of_polynomiallyBounded id Lib.GSetup.params_b_polynomiallyBounded).comp hLam
  have hParseT := hpt.comp (g := fun a : X => a.1) PolyBounded.self
  have hParseL := inO_output_polyBounded hParse hParseT
  have hKeyTime : PolyBounded size (fun a => keyT (readKeyIn a.1)) :=
    ((PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval keyP)).comp
      (hParseL.add hb)).mono fun a => hKeyT _ _ (supportedEvalKey_frame F a.2)
  have hStateT := (hOtherT.comp PolyBounded.self).add
    ((hParseT.add hKeyTime).add (hcT.comp PolyBounded.self))
  have hStateL := inO_output_polyBounded hState hStateT
  obtain ⟨bound, hbound, hTime⟩ := hStateT.add (hFinishT.comp hStateL)
  obtain ⟨P, hP⟩ := hbound.exists_polynomial_le
  exact ⟨_, _, P, hFinish.comp hState, fun x hx => (hTime (⟨x, hx⟩ : X)).trans (hP _).2⟩

end LevelledHE.Lib.GClosed
end
