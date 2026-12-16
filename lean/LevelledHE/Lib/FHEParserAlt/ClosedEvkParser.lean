module

public import LevelledHE.Lib.FHE.ClosedWrapper
public import LevelledHE.Statements.lem_admissible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import LevelledHE.Lib.FHEParserAlt.ClosedParserFields
import LevelledHE.Lib.Efficiency.CoinPreparation
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-! A total polynomial-time parser for the closed wrapper's public evaluation key. -/

@[expose] public section

namespace LevelledHE.Lib.FHEParserAlt

open Turing.MultiTapeTM ComputableInPolyTime

/-- The two branch tags and the transition payload of a parsed evaluation key. -/
def closedEvaluationKeyToSum : ClosedEvaluationKey → Unit ⊕ Unit ⊕ TransitionData
  | .empty => .inl ()
  | .zero => .inr (.inl ())
  | .key d => .inr (.inr d)

abbrev encClosedEvaluationKeySum : Unit ⊕ Unit ⊕ TransitionData ↪ List Bool :=
  encSum encUnit (encSum encUnit encTransitionData)

/-- A tagged encoding for passing the parsed evaluation key to the Eval machine. -/
def encClosedEvaluationKey : ClosedEvaluationKey ↪ List Bool :=
  (⟨closedEvaluationKeyToSum, by
    intro a b h
    cases a <;> cases b <;> simp_all [closedEvaluationKeyToSum]⟩ :
      ClosedEvaluationKey ↪ Unit ⊕ Unit ⊕ TransitionData).trans encClosedEvaluationKeySum

/-- Branch on the parsed key with the standard sum eliminator. -/
theorem closedEvaluationKeyToSum_polyTime :
    ComputableInPolyTime closedEvaluationKeyToSum encClosedEvaluationKey encClosedEvaluationKeySum :=
  (id' (encIn := encClosedEvaluationKey)).of_enc_eq (fun _ => rfl)

private abbrev TransitionInput := ℕ × ℕ × List FieldSize × List Bool
private abbrev encTransitionInput : TransitionInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd (encList encFieldSize) encBits))

private def readTransition (a : TransitionInput) : TransitionData :=
  let w := a.1
  let word := a.2.2.2
  let N := natOfBits (word.take w)
  let fields := readIndexedFields (w, a.2.2.1, word.drop w)
  ⟨N, N, fields.1, fields.2.1, FHE.readFixedWords w a.2.1 fields.2.2⟩

private theorem readTransition_polyTime :
    ComputableInPolyTime readTransition encTransitionInput encTransitionData := by
  let tail := encProd encUnary (encProd (encList encFieldSize) encBits)
  have hwidth := fst encUnary tail
  have hrest := snd encUnary tail
  have hJ := hrest.fst'
  have hshapes := hrest.snd'.fst'
  have hword := hrest.snd'.snd'
  have hN := Main.natOfBits_polyTime.comp (bitsTakeWithInput hword hwidth)
  have hfields := readIndexedFields_polyTime.comp
    (hwidth.prod (hshapes.prod (bitsDropWithInput hword hwidth)))
  have hmons := readFixedWords_polyTime.comp (hwidth.prod (hJ.prod hfields.snd'.snd'))
  exact (hN.prod (hN.prod (hfields.fst'.prod (hfields.snd'.fst'.prod hmons)))).of_enc_eq
    (fun _ => rfl)

private noncomputable def fieldSizes (S : LevelledSetup) (n : ℕ) : List FieldSize :=
  ((S.paramTable n).Rlist).map fun r => (r, (S.prm n).d r)

set_option maxHeartbeats 600000 in
private theorem fieldSizes_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fieldSizes S) encUnary (encList encFieldSize) := by
  have hR := encParamTable_Rlist_polyTime htable
  have hnstar : ComputableInPolyTime (fun n => (S.prm n).nstar) encUnary encUnary :=
    Efficiency.unary_of_polyBounded (encParamTable_nstar_polyTime htable) id'
      ⟨_, Efficiency.polynomiallyBounded_nstar S, fun _ => le_rfl⟩
  let hn := fst encUnary encNat
  let hr := snd encUnary encNat
  have hi := idxOfWithInput (hR.comp hn) hr
  have hd := unary_add' (unary_mul' (const 4) (unary_add' (hnstar.comp hn) hi)) (const 1)
  have hpair : ComputableInPolyTime
      (fun p : ℕ × ℕ => (p.2, 4 * ((S.prm p.1).nstar + ((S.paramTable p.1).Rlist).idxOf p.2) + 1))
      (encProd encUnary encNat) encFieldSize := hr.prod hd
  refine (mapWithInput
    (f := fun n r => (r, 4 * ((S.prm n).nstar + ((S.paramTable n).Rlist).idxOf r) + 1))
    hR hpair).of_enc_eq ?_
  intro n
  simp only [fieldSizes, SchemeParams.d, SchemeParams.n, LevelledSetup.paramTable]

private noncomputable def monomialCount (S : LevelledSetup) (n : ℕ) : ℕ :=
  open Classical in if S.Tests n then (S.paramTable n).J else 0

open Classical in
private theorem monomialCount_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hadm : Statements.lem_admissible) :
    ComputableInPolyTime (monomialCount S) encUnary encUnary := by
  have htest : ComputableInPolyTime (fun n => decide (S.Tests n)) encUnary encBool :=
    encParamTable_testsPass_polyTime htable
  have hcount : ComputableInPolyTime (monomialCount S) encUnary encNat :=
    ite_decide (condition := S.Tests) htest (encParamTable_J_polyTime htable) (const 0)
  have hbound := unary_mul' (const 2) (unary_add' (id' (encIn := encUnary)) (const 2))
  apply binary_to_unary_bounded hcount hbound
  intro n
  by_cases h : S.Tests n
  · rw [monomialCount, ite_eq_left h]
    simp only [LevelledSetup.paramTable]
    have hm := (hadm S.alpha S.theta S.delta' n).2 h
    have hlimit := hm.2.2.1.trans hm.2.2.2.le
    exact hlimit
  · rw [monomialCount, ite_eq_right h]
    exact Nat.zero_le _

private abbrev ParserInput := ℕ × List Bool
private abbrev encParserInput : ParserInput ↪ List Bool := encProd encUnary encBits

private noncomputable def parseTransition (S : LevelledSetup) (a : ParserInput) : TransitionData :=
  readTransition (4 * (S.prm a.1).t, monomialCount S a.1, fieldSizes S a.1, a.2)

private theorem parseTransition_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hadm : Statements.lem_admissible) :
    ComputableInPolyTime (parseTransition S) encParserInput encTransitionData := by
  have hn := fst encUnary encBits
  have hw := unary_mul' (const 4) ((Efficiency.unary_t_at_lambda S htable).comp hn)
  have hJ := (monomialCount_polyTime S htable hadm).comp hn
  have hfields := (fieldSizes_polyTime S htable).comp hn
  have hinput := hw.prod (hJ.prod (hfields.prod (snd encUnary encBits)))
  exact (readTransition_polyTime.comp hinput).of_enc_eq
    (fun _ => by simp only [Function.comp_apply, parseTransition])

private theorem parseTransition_eq (S : LevelledSetup) (n : ℕ) (word : List Bool)
    (ht : S.Tests n) :
    parseTransition S (n, word) = FHE.readClosedTransition (S.tp n) word := by
  have hR : (S.paramTable n).Rlist = rList (S.tp n) := by
    simpa only [LevelledSetup.paramTable] using (Efficiency.rList_tp_eq S n).symm
  have hcols : (S.tp n).d = (S.prm n).d := by
    simp only [LevelledSetup.tp, SchemeParams.toTransitionParams]
  have hw : (S.tp n).t = (S.prm n).t := by
    simp only [LevelledSetup.tp, SchemeParams.toTransitionParams]
  have hJ : (S.paramTable n).J = numMonomials (S.tp n) := by
    simp only [LevelledSetup.paramTable]
  simp only [parseTransition, readTransition, FHE.readClosedTransition, monomialCount, ite_eq_left ht,
    fieldSizes, hR, hcols, hw, hJ, readIndexedFields_eq]

open Classical in
/-- Certify evaluation-key parsing on arbitrary public words with the wrapped branch behavior. -/
theorem closedEvkOfWord_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hadm : Statements.lem_admissible) :
    ComputableInPolyTime (fun a : ℕ × List Bool => FHE.closedEvkOfWord S a.1 a.2)
      (encProd encUnary encBits) encClosedEvaluationKey := by
  let hn := fst encUnary encBits
  let hw := unary_mul' (const 4) ((Efficiency.unary_t_at_lambda S htable).comp hn)
  let hword := snd encUnary encBits
  have htest : ComputableInPolyTime (fun a : ParserInput => decide (S.Tests a.1))
      encParserInput encBool :=
    (encParamTable_testsPass_polyTime htable).comp hn
  have hzero := (Main.natOfBits_polyTime.comp (bitsTakeWithInput hword hw)).decide_eq' (const 0)
  have hparse := (parseTransition_polyTime S htable hadm).comp (hn.prod (bitsDropWithInput hword hw))
  let tag := encSum encUnit encTransitionData
  have hkey := (sumInr encUnit tag).comp ((sumInr encUnit encTransitionData).comp hparse)
  have hdummy : ComputableInPolyTime (fun _ : ParserInput =>
      (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ TransitionData)) encParserInput encClosedEvaluationKeySum :=
    const _
  have hclear : ComputableInPolyTime (fun _ : ParserInput =>
      (Sum.inl () : Unit ⊕ Unit ⊕ TransitionData)) encParserInput encClosedEvaluationKeySum :=
    const _
  refine (ComputableInPolyTime.ite htest (ComputableInPolyTime.ite hzero hdummy hkey) hclear).of_enc_eq ?_
  rintro ⟨n, word⟩
  by_cases ht : S.Tests n
  · by_cases hz : natOfBits (word.take (4 * (S.prm n).t)) = 0
    · simp only [Function.comp_apply, decide_eq_true_eq, ite_eq_left ht, ite_eq_left hz, FHE.closedEvkOfWord]
      rfl
    · simp only [Function.comp_apply, decide_eq_true_eq, ite_eq_left ht, ite_eq_right hz, FHE.closedEvkOfWord]
      rw [parseTransition_eq S n _ ht]
      rfl
  · simp only [Function.comp_apply, decide_eq_true_eq, ite_eq_right ht, FHE.closedEvkOfWord]
    rfl

end LevelledHE.Lib.FHEParserAlt

end
