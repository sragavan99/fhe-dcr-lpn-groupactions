module

public import LevelledHE.Lib.SEClosed.DecTime
public import LevelledHE.Defs.SE.LevelledMachines
public import LevelledHE.Defs.SE.SlotMachines
import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Lib.SECircuit.KeyWordTime
import LevelledHE.Lib.SECircuitAlt.EvalWords
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Params.Growth
import LevelledHE.Lib.SEInfraAlt.RangeMachine
import LevelledHE.Lib.SEInfraAlt.ReadTiming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.SECircuit Lib.SEInfraAlt

abbrev PackedCircuit := Σ m, SE.SchemeCircuit m
abbrev CircuitCode := List (SE.SchemeGate × List ℕ) × List ℕ

theorem circuitCode_polyTime :
    ComputableInPolyTime (fun C : PackedCircuit => (C.1, C.2.code))
      SE.encSchemeCircuit (encProd encUnary (Circuit.encCode SE.encSchemeGate)) :=
  .of_eq fun _ => rfl

private def gateId : SE.SchemeGate → Bool × Bool
  | .nand => (false, false)
  | .ident => (false, true)
  | .const b => (true, b)

local instance : Finite SE.SchemeGate :=
  Finite.of_injective gateId (by
    intro a b h
    cases a <;> cases b <;> simp_all [gateId])

def clearEvalWord (a : SE.ClosedEvalInput) : List Bool :=
  [a.2.2.1.2.eval SE.schemeInterpretation (fun i => (a.2.2.2.getD i []).headD false) 0]

set_option maxRecDepth 2000 in
theorem clearEvalWord_polyTime :
    ComputableInPolyTime clearEvalWord SE.encClosedEvalInput encBits := by
  let e := SE.encClosedEvalInput
  have ha := id' (encIn := e)
  have hc := circuitCode_polyTime.comp ha.snd'.snd'.fst'
  have hi := id' (encIn := encProd e encUnary)
  have hw := (listGetD (encA := encBits) []).comp (hi.fst'.snd'.snd'.snd'.prod hi.snd')
  have hbit := (headD (encA := encBool) (encL := encBits) false).comp hw
  have hbits := mapWithInput (f := fun a : SE.ClosedEvalInput => fun i =>
    (a.2.2.2.getD i []).headD false) (range.comp hc.fst') hbit
  have hout := listGetD_binary (encA := encNat) 0 hc.snd'.snd' (const 0 (encOut := encNat))
  have hval := Circuits.computableInPolyTime_evalOutput (eOp := SE.encSchemeGate) (eU := encBool)
    SE.schemeInterpretation false
    hbits hc.snd'.fst' hout
  refine (bitsCons hval (const [])).of_enc_eq fun a => congrArg encBits ?_
  have hwords : (List.range a.2.2.1.1).map (fun i => (a.2.2.2.getD i []).headD false) =
      List.ofFn (fun i : Fin a.2.2.1.1 => (a.2.2.2.getD i []).headD false) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  have hout : a.2.2.1.2.code.2.getD 0 0 = (a.2.2.1.2.outputs 0).toNat := by
    change (List.ofFn (fun i => (a.2.2.1.2.outputs i).toNat)).getD 0 0 = _
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl
  simp only [clearEvalWord, Function.comp_apply]
  rw [hwords, hout, Circuit.eval_eq_getD]

private def dummyEvalLambda (lam : ℕ) : List Bool :=
  List.replicate (8 * (SE.params lam).t * (SE.params lam).nu) false

@[no_expose] def dummyEvalWord : SE.ClosedEvalInput → List Bool := dummyEvalLambda ∘ Prod.fst

theorem dummyEvalWord_eq (a : SE.ClosedEvalInput) :
    dummyEvalWord a = List.replicate (8 * (SE.params a.1).t * (SE.params a.1).nu) false := by
  simp only [dummyEvalWord, Function.comp_apply, dummyEvalLambda]

private theorem dummyEvalLambda_polyTime : ComputableInPolyTime dummyEvalLambda encUnary encBits := by
  exact SECircuitAlt.evalZeroWord_polyTime

theorem dummyEvalWord_polyTime :
    ComputableInPolyTime dummyEvalWord SE.encClosedEvalInput encBits := by
  have hlam : ComputableInPolyTime (fun a : SE.ClosedEvalInput => a.1)
      SE.encClosedEvalInput encUnary := fst encUnary _
  unfold dummyEvalWord
  exact dummyEvalLambda_polyTime.comp hlam

def evalKeyFields (lam : ℕ) (evk : List Bool) : Option SE.TransitionData :=
  if SE.paramsTestsPass lam then
    SE.readClosedEvaluationKey (SE.params lam).toTransitionParams (SE.params lam).J evk
  else none

private def clampedJ (lam : ℕ) : ℕ := min (SE.params lam).J (2 * (lam + 2))

private theorem clampedJ_eq {lam : ℕ} (ht : SE.SetupTests lam) : clampedJ lam = (SE.params lam).J :=
  min_eq_left (ht.dictionary_budget.trans (Lib.Params.pow_clog_le_two_mul (n := lam + 2) (by omega)))

private theorem clampedJ_polyTime : ComputableInPolyTime clampedJ encUnary encUnary := by
  have hc : ComputableInPolyTime (fun lam : ℕ => 2 * (lam + 2)) encUnary encUnary :=
    unary_mul' (const 2) (unary_add' id' (const 2))
  have hj := paramJ_binary.comp Efficiency.unary_logLam
  have hbin := binary_min' hj (unary_to_binary.comp hc)
  exact binary_to_unary_bounded hbin hc (fun _ => min_le_right _ _)

theorem evalKeyFields_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => evalKeyFields a.1 a.2)
      (encProd encUnary encBits) (encOption SE.encSETransitionData) := by
  let e := encProd encUnary encBits
  let out := encOption SE.encSETransitionData
  have hlam := fst encUnary encBits
  have hw := snd encUnary encBits
  have ht := readParamsT_unary.comp hlam
  have hJ := clampedJ_polyTime.comp hlam
  have hpub := unary_add' (const 1) (unary_mul' (const 12) ht)
  have hwhole := unary_add' hpub (unary_mul' (unary_mul' (const 8) ht) hJ)
  have hhead := ordinaryKeyHeader_polyTime hwhole hw
  have hpublic := readPublicVals_polyTime.comp (hlam.prod (bitsTakeWithInput hw hpub))
  have hN := (hpublic.optionGetDWithInput (const (0, 0, 0))).fst'
  have hrows := readPairArray_polyTime.comp (ht.prod (hJ.prod (bitsDropWithInput hw hpub)))
  have hsome := (optionSome SE.encSETransitionData).comp (SE.encSETransitionData_mk_polyTime hN hrows)
  have hnone : ComputableInPolyTime (fun _ : ℕ × List Bool => (none : Option SE.TransitionData)) e out :=
    const none
  have hord := (bool_and' hhead hpublic.optionIsSome).ite hsome hnone
  refine ((paramTests_at_lambda.comp hlam).ite hord hnone).of_enc_eq fun a => congrArg out ?_
  by_cases ht : SE.SetupTests a.1
  · have hp := testsPass_of_tests ht
    simp only [evalKeyFields, hp, ite_true, SE.readClosedEvaluationKey, Function.comp_apply,
      clampedJ_eq ht, readPublicVals, Bool.and_eq_true]
    by_cases hh : SE.ordinaryKeyHeader (1 + 12 * (SE.params a.1).t +
        8 * (SE.params a.1).t * (SE.params a.1).J) a.2 = true
    · rw [show (SE.params a.1).toTransitionParams.t = (SE.params a.1).t from rfl]
      cases hpub : SE.readPublicKey (SE.params a.1).toTransitionParams
        (a.2.take (1 + 12 * (SE.params a.1).t)) <;>
        simp [hh]
    · rw [show (SE.params a.1).toTransitionParams.t = (SE.params a.1).t from rfl]
      simp [hh]
  · simp only [evalKeyFields, SE.paramsTestsPass, decide_eq_false ht, Bool.false_eq_true, ite_false,
      Function.comp_apply]

end LevelledHE.Lib.SEClosed

end
