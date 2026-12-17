module

public import LevelledHE.Lib.SECycleAlt.InitialStore
public import LevelledHE.Lib.SELevelledAlt.EvalInitial
public import LevelledHE.Lib.SEClosed.InputBundleTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite

@[expose] public section

namespace LevelledHE.Lib.SECycleAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime Lib.SEInfraAlt

abbrev ClosedInitialStoreInput := ℕ × ℕ × (Σ m, SE.SchemeCircuit m) × List (List Bool)

abbrev encClosedInitialStoreInput : ClosedInitialStoreInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd SE.encSchemeCircuit (encList encBits)))

private theorem closedInitialGateBundle_polyTime :
    ComputableInPolyTime (fun a : ℕ × SchemeGateCode => closedInitialGateBundle a.1 a.2.1)
      (encProd encNat encSchemeGateCode) (encList SE.encSEPair) := by
  let e := encProd encNat encSchemeGateCode
  let out := encList SE.encSEPair
  have h := id' (encIn := e)
  refine finite_cases (output := out) (tagEncoding := SE.encSchemeGate)
    (branch := fun op (a : ℕ × SchemeGateCode) => closedInitialGateBundle a.1 op) h.snd'.fst' ?_
  intro op
  cases op with
  | nand => exact const [(1, 1)]
  | ident => exact const [(1, 1)]
  | const b => exact cons' (Lib.SELevelledAlt.constantPair_polyTime.comp (h.fst'.prod (const b))) (const [])

private def closedInitialInputAt (a : ClosedInitialStoreInput) (i : ℕ) : List SE.Pair :=
  SE.closedInputBundle (SE.params a.1).t (SE.params a.1).nu a.2.1 (a.2.2.2.getD i [])

private theorem closedInitialInputAt_polyTime :
    ComputableInPolyTime (fun a : ClosedInitialStoreInput × ℕ => closedInitialInputAt a.1 a.2)
      (encProd encClosedInitialStoreInput encUnary) (encList SE.encSEPair) := by
  have hi := id' (encIn := encProd encClosedInitialStoreInput encUnary)
  have hw := listGetDWithInput hi.fst'.snd'.snd'.snd' hi.snd' []
  refine (Lib.SEClosed.closedInputBundle_polyTime.comp (hi.fst'.fst'.prod (hi.fst'.snd'.fst'.prod hw))).of_enc_eq
    fun a => congrArg (encList SE.encSEPair) ?_
  simp only [closedInitialInputAt, Function.comp_apply]

/-- Map input normalization over the unary input indices, and map constant
initialization over the encoded gate lines. -/
theorem closedInitialStore_polyTime :
    ComputableInPolyTime (fun a : ClosedInitialStoreInput => closedInitialStore a.1 a.2.1 a.2.2.1 a.2.2.2)
      encClosedInitialStoreInput SE.encPairLists := by
  let e := encClosedInitialStoreInput
  have ha := id' (encIn := e)
  have hc := schemeCode_polyTime.comp ha.snd'.snd'.fst'
  have hi : ComputableInPolyTime (fun a : ClosedInitialStoreInput => List.range a.2.2.1.1)
      e (encList encUnary) := range.comp hc.fst'
  have hin := mapWithInput (f := closedInitialInputAt) hi closedInitialInputAt_polyTime
  have hg := id' (encIn := encProd e encSchemeGateCode)
  have hrow := closedInitialGateBundle_polyTime.comp (hg.fst'.snd'.fst'.prod hg.snd')
  have hgates := mapWithInput (f := fun (a : ClosedInitialStoreInput) (line : SchemeGateCode) =>
    closedInitialGateBundle a.2.1 line.1) hc.snd'.fst' hrow
  exact (listAppend' hin hgates).of_enc_eq fun _ => rfl

end LevelledHE.Lib.SECycleAlt

end
