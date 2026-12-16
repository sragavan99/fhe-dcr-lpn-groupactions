module

public import LevelledHE.Lib.FHE.ClosedOuterInput
public import LevelledHE.Lib.FHE.ClosedPrune
import LevelledHE.Lib.FHEEvalFormatAlt.ClosedEvalFormat
import LevelledHE.Lib.FHEMachineAlt.ClosedLanes
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Preparation of the wire store and schedule for ordinary closed Eval. -/

@[expose] public section

namespace LevelledHE.Lib.FHEEvalFormatAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open EfficiencyAlt (EvalCircuit)
open FHE (ClosedOrdinaryInput encClosedOrdinaryInput ClosedGateState encClosedGateState
  ClosedOrdinarySupported ClosedGateSupported encClosedGateState_mk_polyTime)
open FHEEvalScheduleAlt (closedInitialBundles)

/-- Decode the operand words at the declared input positions. -/
def closedOperands (arity t ν N : ℕ) (cs : List (List Bool)) : List (List ℕ) :=
  (List.range arity).map fun i => closedInputBundle t ν N (cs.getD i [])

theorem closedOperands_length (arity t ν N : ℕ) (cs : List (List Bool)) :
    (closedOperands arity t ν N cs).length = arity := by
  simp only [closedOperands, List.length_map, List.length_range]

theorem closedOperands_getD (arity t ν N : ℕ) (cs : List (List Bool)) (i : Fin arity) :
    (closedOperands arity t ν N cs).getD i [] = closedInputBundle t ν N (cs.getD i []) := by
  have hi : i.val < (closedOperands arity t ν N cs).length := by
    rw [closedOperands_length]
    exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  simp only [closedOperands, List.getElem_map, List.getElem_range]

private abbrev InitialBundlesInput := ℕ × ℕ × ℕ × List (List ℕ)
private abbrev encBundles : List (List ℕ) ↪ List Bool := encList (encList encNat)
private abbrev encInitialBundlesInput : InitialBundlesInput ↪ List Bool :=
  encProd encNat (encProd encUnary (encProd encUnary encBundles))

private theorem closedInitialBundles_polyTime :
    ComputableInPolyTime
      (fun a : InitialBundlesInput => closedInitialBundles a.1 a.2.1 a.2.2.1 a.2.2.2)
      encInitialBundlesInput encBundles := by
  let tail := encProd encUnary (encProd encUnary encBundles)
  have hN := fst encNat tail
  have ha := snd encNat tail
  have hin := fst encInitialBundlesInput encUnary
  have hi := snd encInitialBundlesInput encUnary
  have hlist := mapWithInput (f := fun a i => a.2.2.2.getD i [])
    (range.comp ha.fst') (listGetDWithInput (ha.snd'.snd'.comp hin) hi [])
  have hconst (b : Bool) := cons' (FHEMachineAlt.closedConstantLane_polyTime.comp
    (hN.prod (const b))) (const [])
  have hconstants := cons' (hconst false) (cons' (hconst true) (const []))
  have hempty := replicate ha.snd'.fst' (const (encOut := encList encNat) [])
  exact (listAppend (encList encNat)).comp
    (((listAppend (encList encNat)).comp (hlist.prod hconstants)).prod hempty)

/-- Set up the wire store and pending gate indices for an ordinary evaluation. -/
noncomputable def closedPrepareState (S : LevelledSetup) (a : ClosedOrdinaryInput) :
    ClosedGateState :=
  let lam := a.1
  let key := a.2.1
  let circuit := a.2.2.1
  let words := a.2.2.2
  let arity := circuit.1 - 2
  let code := circuit.2.code
  let indices := FHE.closedGateIndices circuit
  let finalCount := (S.prm lam).nu
  let operands := closedOperands arity (S.prm lam).t finalCount key.N words
  ⟨lam, key, arity, code.1, indices, nuL lam (closedLaneIndex (indices.length + 1)),
    code.2.getD 0 0, finalCount, closedInitialBundles key.N arity code.1.length operands⟩

theorem closedPrepareState_supported (S : LevelledSetup) {a : ClosedOrdinaryInput}
    (ha : ClosedOrdinarySupported S a) : ClosedGateSupported S (closedPrepareState S a) := ha

theorem closedPrepareState_bundles_length (S : LevelledSetup) (a : ClosedOrdinaryInput) :
    (closedPrepareState S a).bundles.length =
      (closedPrepareState S a).arity + 2 + (closedPrepareState S a).gates.length := by
  simp only [closedPrepareState, closedInitialBundles, List.length_append, List.length_map,
    List.length_range, List.length_cons, List.length_nil, List.length_replicate]

private theorem readClosedCircuitCode_polyTime :
    ComputableInPolyTime (fun C : EvalCircuit => (C.1, C.2.code)) encNandCircuit
      (encProd encUnary (Circuit.encCode encNandOp)) :=
  of_eq fun _ => rfl

/-- Prepare the ordinary evaluation state in strict polynomial time. -/
theorem closedPrepareState_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (closedPrepareState S) encClosedOrdinaryInput encClosedGateState := by
  let ec := encProd encNandCircuit (encList encBits)
  let et := encProd encTransitionData ec
  have hlam := fst encUnary et
  have hdata := snd encUnary et
  have hkey := hdata.fst'
  have hN := encTransitionData_N_polyTime hkey
  have hC := hdata.snd'.fst'
  have hwords := hdata.snd'.snd'
  have hcode := readClosedCircuitCode_polyTime.comp hC
  have harity := unary_sub' hcode.fst' (const 2)
  have hgates := hcode.snd'.fst'
  have hindices := FHE.closedGateIndices_polyTime.comp hC
  have hcount := closedOuterLaneCount_polyTime.comp (hlam.prod (length_list' hindices))
  have hout := listGetDWithInput hcode.snd'.snd' (const 0) 0
  have hfinal := (closedFinalLaneCount_polyTime S).comp hlam
  have ht := (Efficiency.unary_t_at_lambda S htable).comp hlam
  have hoperands := closedOperands_polyTime.comp
    (harity.prod (ht.prod (hfinal.prod (hN.prod hwords))))
  have hbundles := closedInitialBundles_polyTime.comp
    (hN.prod (harity.prod ((length_list' hgates).prod hoperands)))
  exact (encClosedGateState_mk_polyTime hlam hkey harity hgates hindices hcount hout hfinal
    hbundles).of_enc_eq (fun _ => by simp only [closedPrepareState, closedOperands, Function.comp_apply])

end LevelledHE.Lib.FHEEvalFormatAlt

end
