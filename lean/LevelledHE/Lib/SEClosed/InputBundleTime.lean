module

public import LevelledHE.Lib.SEClosed.DecTime
import LevelledHE.Lib.SEInfraAlt.ReadTiming
import LevelledHE.Lib.SECircuit.EncTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Lib.SECircuit Lib.SEInfraAlt

abbrev ClosedInputFields := ℕ × ℕ × List Bool
abbrev encClosedInputFields : ClosedInputFields ↪ List Bool := encProd encUnary (encProd encNat encBits)
abbrev encBundle : List SE.Pair ↪ List Bool := encList SE.encSEPair

private theorem checkedLane_polyTime :
    ComputableInPolyTime (fun a : ℕ × SE.Pair => if SE.PairUnit a.1 a.2 then a.2 else (1, 1))
      (encProd encNat SE.encSEPair) SE.encSEPair := by
  have hn := fst encNat SE.encSEPair
  have hc := snd encNat SE.encSEPair
  have hm := binary_mul' hn hn
  have hp := bool_and' (binary_lt' hc.fst' hm) ((binary_gcd' hc.fst' hm).decide_eq' (const 1))
  have hq := bool_and' (binary_lt' hc.snd' hm) ((binary_gcd' hc.snd' hm).decide_eq' (const 1))
  refine ((bool_and' hp hq).ite hc (const (1, 1))).of_enc_eq fun a => congrArg SE.encSEPair ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, SE.PairUnit, SE.PairInRange, Nat.Coprime, pow_two]
  congr 1
  exact propext (by tauto)

/-- Parse each fixed-width lane before applying its individual unit check. -/
theorem closedInputBundle_polyTime :
    ComputableInPolyTime (fun a : ClosedInputFields =>
      SE.closedInputBundle (SE.params a.1).t (SE.params a.1).nu a.2.1 a.2.2)
      encClosedInputFields encBundle := by
  have ha := id' (encIn := encClosedInputFields)
  have ht := readParamsT_unary.comp ha.fst'
  have hν := nu_at_lambda.comp ha.fst'
  have hp := readClosedLanes_polyTime.comp (ht.prod (hν.prod ha.snd'.snd'))
  let fallback : List SE.Pair := [(1, 1)]
  have hcheck := mapWith checkedLane_polyTime ha.snd'.fst' (hp.optionGetDWithInput (const []))
  refine (hp.optionIsSome.ite hcheck (const fallback)).of_enc_eq fun a => congrArg encBundle ?_
  simp only [SE.closedInputBundle, Function.comp_apply]
  cases SE.readClosedLanes (SE.params a.1).t (SE.params a.1).nu a.2.2 <;> rfl

end LevelledHE.Lib.SEClosed

end
