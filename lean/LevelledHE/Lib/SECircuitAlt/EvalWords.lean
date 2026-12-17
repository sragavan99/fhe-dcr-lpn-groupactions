module

public import LevelledHE.Lib.SECircuit.KeyWordTime
public import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace LevelledHE.Lib.SECircuitAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- Decode one leading pair and apply the exact canonicality and unit checks.
An invalid pair is replaced by the frozen default. -/
theorem readInputPair_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × List Bool => SE.readInputPair a.1 a.2.1 a.2.2)
      (encProd encUnary (encProd encNat encBits)) SE.encSEPair := by
  have ha := id' (encIn := encProd encUnary (encProd encNat encBits))
  have hN := ha.snd'.fst'
  have hm := binary_mul' hN hN
  have hc := SECircuit.pairOfWord_polyTime ha.fst' ha.snd'.snd'
  have hleft := bool_and' (binary_lt' hc.fst' hm) ((binary_gcd' hc.fst' hm).decide_eq' (const 1))
  have hright := bool_and' (binary_lt' hc.snd' hm) ((binary_gcd' hc.snd' hm).decide_eq' (const 1))
  refine ((bool_and' hleft hright).ite hc (const (1, 1))).of_enc_eq (fun a => ?_)
  simp only [SE.readInputPair, Bool.and_eq_true, decide_eq_true_eq,
    SE.PairUnit, SE.PairInRange, Nat.Coprime, pow_two]
  congr 1
  congr 1
  exact propext (by tauto)

/-- Serialize the bundle as contiguous fixed-width blocks. This is the pair version
of Part I's `FHEEvalFormatAlt.closedOutputWord_polyTime`. -/
theorem pairBundleWord_polyTime :
    ComputableInPolyTime (fun a : ℕ × List SE.Pair => a.2.flatMap (SE.pairWord a.1))
      (encProd encUnary (encList SE.encSEPair)) encBits := by
  let encIn := encProd encUnary (encList SE.encSEPair)
  have hi := id' (encIn := encProd encIn SE.encSEPair)
  exact flatMapToBitsWithInput (f := fun a c => SE.pairWord a.1 c)
    (snd encUnary (encList SE.encSEPair)) (SECircuit.pairWord_polyTime hi.fst'.fst' hi.snd')

/-- At depth zero, repeat the first pair (or the specified default) to fill the output. -/
theorem evalFinalBundle_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × List SE.Pair =>
      if a.1 = 0 then List.replicate a.2.1 (a.2.2.headD (1, 1)) else a.2.2)
      (encProd encUnary (encProd encUnary (encList SE.encSEPair))) (encList SE.encSEPair) := by
  have ha := id' (encIn := encProd encUnary (encProd encUnary (encList SE.encSEPair)))
  have hfirst := (headD (encA := SE.encSEPair) (encL := encList SE.encSEPair) (1, 1)).comp ha.snd'.snd'
  refine ((ha.fst'.decide_eq' (const 0)).ite (replicate ha.snd'.fst' hfirst)
    ha.snd'.snd').of_enc_eq (fun a => ?_)
  simp only [Function.comp_apply, decide_eq_true_eq]

/-- The passing branch writes a full-width zero word when its key or circuit is rejected. -/
theorem evalZeroWord_polyTime :
    ComputableInPolyTime (fun lam => List.replicate (8 * (SE.params lam).t * (SE.params lam).nu) false)
      encUnary encBits := by
  have ht := SECircuit.paramT_unary.comp Efficiency.unary_logLam
  refine ((bitsReplicate false).comp
    (unary_mul' (unary_mul' (const 8) ht) SECircuit.nu_at_lambda)).of_enc_eq (fun lam => ?_)
  simp only [Function.comp_apply, SE.params]

end LevelledHE.Lib.SECircuitAlt

end
