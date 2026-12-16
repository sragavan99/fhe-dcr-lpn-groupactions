module

public import LevelledHE.Lib.Main.FormatTime
public import LevelledHE.Lib.MainAlt.TranslateTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import Mathlib.Data.List.GetD

/-! A uniform machine for the complete wrapped evaluator, including its clear and constant paths. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev Words := List (List Bool)
private abbrev BooleanCircuit := Σ m, Circuit Boolean.signature m 1
private abbrev NandCircuit := Σ m, Circuit nandSignature m 1
private abbrev WrappedEvalInput := ℕ × List Bool × BooleanCircuit × Words
private abbrev RawEvalInput := ℕ × EvaluationKey × NandCircuit × Words

private abbrev encWrappedEvalInput : WrappedEvalInput ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))

/-- An evaluation request carries a finished word or the typed inputs of the raw evaluator. -/
private abbrev EvalPlan := List Bool ⊕ RawEvalInput
private abbrev encEvalPlan : EvalPlan ↪ List Bool := encSum encBits encEvalInput

private noncomputable def laneCount (S : LevelledSetup) (n : ℕ) : ℕ :=
  open Classical in if S.Tests n then (S.prm n).nu else 0

private theorem laneCount_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (laneCount S) encUnary encUnary := by
  classical
  have hT := parameter_table_polyTime S p hp
  have hcount : ComputableInPolyTime (laneCount S) encUnary encNat := by
    refine (ite' (encParamTable_testsPass_polyTime hT) (encParamTable_nu_polyTime hT)
      (const 0)).of_enc_eq fun n => ?_
    by_cases ht : S.Tests n <;> simp [laneCount, LevelledSetup.paramTable, ht]
  refine toUnary_of_poly _ hcount ((ciphertextWidth_polyBounded S hθ).mono_of_le fun n => ?_)
  by_cases ht : S.Tests n
  · simp only [laneCount, ciphertextWidth, ite_eq_left ht]
    have ht' : 64 ≤ (S.prm n).t := ht.t_ge
    exact Nat.le_mul_of_pos_left _ (by omega)
  · simp [laneCount, ht]

private noncomputable def constantWord (S : LevelledSetup) (n N : ℕ) (b : Bool) : List Bool :=
  (List.replicate (laneCount S n) (1 + N * (if b then N / 2 else 0))).flatMap
    (writeBits (freshWidth S n))

private theorem constantWord_eq (S : LevelledSetup) (n N : ℕ) (b : Bool) (ht : S.Tests n) :
    constantWord S n N b = constantBundle S n N b := by
  simp only [constantWord, constantBundle, laneCount, freshWidth, ite_eq_left ht]

private theorem constantWord_polyTime {α : Type} {encIn : α ↪ List Bool}
    (S : LevelledSetup) (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta)
    {n N : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encNat)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => constantWord S (n a) (N a) (b a)) encIn encBits := by
  have hmid := ite' hb (binary_div' hN (const 2)) (const 0)
  have hwrite := writeBits_polyTime ((freshWidth_polyTime S p hp hθ).comp hn)
    (binary_add' (const 1) (binary_mul' hN hmid))
  have hrepeated := replicate ((laneCount_polyTime S p hp hθ).comp hn) (bitsToList.comp hwrite)
  refine (listToBits.comp ((flatten encBool).comp hrepeated)).of_enc_eq fun a => ?_
  simp only [Function.comp_apply, constantWord, List.flatMap_replicate]

private theorem lastBoundary_polyTime :
    ComputableInPolyTime (fun ek : EvalKey => ek.boundary.getLastD 0) encEvalKey encNat := by
  have hboundary := encEvalKey_boundary_polyTime (id' (encIn := encEvalKey))
  have hrev := (listReverse encNat).comp hboundary
  refine (listHeadDWithInput hrev (const 0)).of_enc_eq fun ek => ?_
  simp only [Function.comp_apply, List.headD_eq_head?_getD, List.head?_reverse,
    List.getLastD_eq_getLast?]

private def clearWord (C : BooleanCircuit) (cs : Words) : List Bool :=
  [C.2.eval Boolean.interpretation (fun i => (cs.getD i []).headD false) 0]

private theorem clearWord_polyTime :
    ComputableInPolyTime (fun a : BooleanCircuit × Words => clearWord a.1 a.2)
      (encProd (Boolean.encCircuit 1) (encList encBits)) encBits := by
  let encC := Boolean.encCircuit 1
  let encCs := encList encBits
  have hheads := listToBits.comp ((map (bitsHeadDWithInput id' (const false))).comp (snd encC encCs))
  have heval := Boolean.computableInPolyTime_evalCircuit (fst encC encCs) hheads
  refine (bitsCons heval (const [])).of_enc_eq fun a => ?_
  have hin : BitString.ofList a.1.1 (a.2.map fun c => c.headD false) =
      (fun i : Fin a.1.1 => (a.2.getD i []).headD false) := by
    funext i
    exact List.getD_map (l := a.2) (d := []) (n := i.val) (fun c => c.headD false)
  change encBits (clearWord a.1 a.2) = encBits [a.1.2.eval Boolean.interpretation
    (BitString.ofList a.1.1 (a.2.map fun c => c.headD false)) 0]
  rw [hin, clearWord]

private def compiledCircuit (C : BooleanCircuit) : Bool ⊕ NandCircuit :=
  (translate C.2).map id (fun D => ⟨C.1, D⟩)

private abbrev KeyContext := ℕ × Words × EvalKey
private abbrev encKeyContext : KeyContext ↪ List Bool :=
  encProd encUnary (encProd (encList encBits) encEvalKey)

private noncomputable def prepareKeyPlan (S : LevelledSetup) (a : KeyContext)
    (C : BooleanCircuit) : EvalPlan :=
  (compiledCircuit C).elim
    (fun b => .inl (constantWord S a.1 (a.2.2.boundary.getLastD 0) b))
    (fun D => .inr (a.1, .key a.2.2, D, a.2.1.map (List.take (freshWidth S a.1))))

private theorem prepareKeyPlan_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (fun a : KeyContext × BooleanCircuit => prepareKeyPlan S a.1 a.2)
      (encProd encKeyContext (Boolean.encCircuit 1)) encEvalPlan := by
  have hconst : ComputableInPolyTime
      (fun a : KeyContext × Bool => Sum.inl (constantWord S a.1.1 (a.1.2.2.boundary.getLastD 0) a.2))
      (encProd encKeyContext encBool) encEvalPlan := by
    have ha := fst encKeyContext encBool
    have hn := (fst encUnary (encProd (encList encBits) encEvalKey)).comp ha
    have hek := (snd encUnary (encProd (encList encBits) encEvalKey)).snd'.comp ha
    exact (sumInl encBits encEvalInput).comp
      (constantWord_polyTime S p hp hθ hn (lastBoundary_polyTime.comp hek) (snd encKeyContext encBool))
  have hcall : ComputableInPolyTime
      (fun a : KeyContext × NandCircuit => Sum.inr
        (a.1.1, EvaluationKey.key a.1.2.2, a.2, a.1.2.1.map (List.take (freshWidth S a.1.1))))
      (encProd encKeyContext encNandCircuit) encEvalPlan := by
    have ha := fst encKeyContext encNandCircuit
    have hn := (fst encUnary (encProd (encList encBits) encEvalKey)).comp ha
    have hrest := (snd encUnary (encProd (encList encBits) encEvalKey)).comp ha
    have htake := bitsTakeWithInput (snd encUnary encBits) (fst encUnary encBits)
    have hcs := mapWith htake ((freshWidth_polyTime S p hp hθ).comp hn) hrest.fst'
    have hkey := encEvaluationKey_key_polyTime hrest.snd'
    exact (sumInr encBits encEvalInput).comp
      (hn.prod (hkey.prod ((snd encKeyContext encNandCircuit).prod hcs)))
  have hselected := LevelledHE.Lib.MainAlt.computableInPolyTime_translate.comp
    (snd encKeyContext (Boolean.encCircuit 1))
  exact sumElimWithInput hselected
    (hconst.comp ((fst (encProd encKeyContext (Boolean.encCircuit 1)) encBool).fst'.prod (snd _ _)))
    (hcall.comp ((fst (encProd encKeyContext (Boolean.encCircuit 1)) encNandCircuit).fst'.prod (snd _ _)))

private abbrev EvalContext := ℕ × Words × BooleanCircuit
private abbrev encEvalContext : EvalContext ↪ List Bool :=
  encProd encUnary (encProd (encList encBits) (Boolean.encCircuit 1))

private noncomputable def prepareActivePlan (S : LevelledSetup) (a : EvalContext)
    (evk : EvaluationKey) : EvalPlan :=
  match evk with
  | .empty | .zero => .inl (List.replicate (ciphertextWidth S a.1) false)
  | .key ek => prepareKeyPlan S (a.1, a.2.1, ek) a.2.2

private theorem prepareActivePlan_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (fun a : EvalContext × EvaluationKey => prepareActivePlan S a.1 a.2)
      (encProd encEvalContext encEvaluationKey) encEvalPlan := by
  have hzero : ComputableInPolyTime
      (fun a : EvalContext × Unit => Sum.inl (List.replicate (ciphertextWidth S a.1.1) false))
      (encProd encEvalContext encUnit) encEvalPlan :=
    (sumInl encBits encEvalInput).comp (zeros_polyTime
      ((ciphertextWidth_polyTime S p hp hθ).comp (fst encEvalContext encUnit).fst'))
  have hkey : ComputableInPolyTime
      (fun a : EvalContext × EvalKey => prepareKeyPlan S (a.1.1, a.1.2.1, a.2) a.1.2.2)
      (encProd encEvalContext encEvalKey) encEvalPlan := by
    have ha := fst encEvalContext encEvalKey
    exact (prepareKeyPlan_polyTime S p hp hθ).comp
      ((ha.fst'.prod (ha.snd'.fst'.prod (snd encEvalContext encEvalKey))).prod ha.snd'.snd')
  refine (encEvaluationKey_elim_polyTime hzero hzero hkey).of_enc_eq fun a => ?_
  cases a.2 <;> rfl

private noncomputable def prepareEval (S : LevelledSetup) (a : WrappedEvalInput) : EvalPlan :=
  open Classical in
  if S.Tests a.1 then prepareActivePlan S (a.1, a.2.2.2, a.2.2.1) (evkOfWord a.2.1)
  else .inl (clearWord a.2.2.1 a.2.2.2)

private theorem prepareEval_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (prepareEval S) encWrappedEvalInput encEvalPlan := by
  classical
  have hw := snd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))
  have hn := fst encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))
  have hparsed := LevelledHE.Lib.MainAlt.public_key_pair_polyTime.comp hw.fst'
  have hevk := (snd encPublicKey encEvaluationKey).comp hparsed
  have hactive := (prepareActivePlan_polyTime S p hp hθ).comp
    ((hn.prod (hw.snd'.snd'.prod hw.snd'.fst')).prod hevk)
  have hclear := (sumInl encBits encEvalInput).comp (clearWord_polyTime.comp hw.snd')
  refine (ite' ((tests_polyTime S p hp).comp hn) hactive hclear).of_enc_eq fun a => ?_
  by_cases ht : S.Tests a.1 <;> simp [prepareEval, ht]

private noncomputable def dispatchEval (clocks : RawClocks) (plan : EvalPlan) : ProbComp (List Bool) :=
  plan.elim pure (fun a => clocks.evaluate a.1 a.2.1 a.2.2.1 a.2.2.2)

private theorem dispatchEval_polyTime (clocks : RawClocks) (hc : clocks.Efficient) :
    IsPPTOn encEvalPlan encBits (dispatchEval clocks) := by
  have hpure := (snd encUnit encBits).isPPTOn
  have hclock := hc.evaluate.preprocess (snd encUnit encEvalInput)
  exact (IsPPTOn.sumElimSnd hpure hclock).preprocess
    ((const () : ComputableInPolyTime (fun _ : EvalPlan => ()) encEvalPlan encUnit).prod id')

private theorem dispatch_prepareEval (S : LevelledSetup) (clocks : RawClocks) (a : WrappedEvalInput) :
    dispatchEval clocks (prepareEval S a) = evalBeforeNormalize S clocks a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  classical
  by_cases ht : S.Tests a.1
  · simp only [prepareEval, evalBeforeNormalize, ite_eq_left ht]
    cases hevk : evkOfWord a.2.1 with
    | empty => rfl
    | zero => rfl
    | key ek =>
      simp only [prepareActivePlan, prepareKeyPlan, compiledCircuit]
      cases hC : translate a.2.2.1.2 with
      | inl b => exact congrArg pure (constantWord_eq S a.1 _ b ht)
      | inr D => rfl
  · simp only [prepareEval, evalBeforeNormalize, ite_eq_right ht]
    rfl

/-- Eval is strict PPT on the entire typed input encoding, including every key and every
ciphertext list. Its preprocessing charges the input arity and runs the constant branch without
calling the raw evaluator. The output is always normalized. -/
theorem wrapped_evaluate_ppt (S : LevelledSetup) (clocks : RawClocks) (hc : clocks.Efficient)
    (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
      encBits (fun a => (wrappedScheme S clocks).evaluate a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hpre := (dispatchEval_polyTime clocks hc).preprocess (prepareEval_polyTime S p hp hθ)
  have hin := fst encWrappedEvalInput encBits
  have hout : ComputableInPolyTime
      (fun a : WrappedEvalInput × List Bool => normalizeWord (ciphertextWidth S a.1.1) a.2)
      (encProd encWrappedEvalInput encBits) encBits :=
    normalize_word_polyTime ((ciphertextWidth_polyTime S p hp hθ).comp hin.fst')
      (snd encWrappedEvalInput encBits)
  have hpost := hpre.map_with
    (f := fun (a : WrappedEvalInput) c => normalizeWord (ciphertextWidth S a.1) c) hout
  refine hpost.congr fun a => ?_
  rw [dispatch_prepareEval]
  rfl

end LevelledHE.Lib.Main

end
