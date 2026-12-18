module

public import LevelledHE.Lib.SEInfraAlt.DecPolyTiming
public import LevelledHE.Lib.SECircuit.KeyWordTime
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime

enc_structure encSEEvalKey : SE.EvalKey where
  L : encUnary,
  N : encNat,
  g : encNat,
  powers : (encList encNat),
  transitions : (SE.encPairLists)

abbrev SEEvalKeyWord := ℕ × List Bool
abbrev encSEEvalKeyWord : SEEvalKeyWord ↪ List Bool := encProd encUnary encBits

def evalKeyDepth (word : List Bool) : ℕ :=
  ((word.drop 1).takeWhile id).length

def evalKeyFields (word : List Bool) : List Bool :=
  (word.drop (evalKeyDepth word + 1)).drop 1

theorem evalKeyDepth_polyTime :
    ComputableInPolyTime evalKeyDepth encBits encUnary := by
  have hdrop := bitsDropWithInput (id' (encIn := encBits)) (const 1)
  exact (length_list encBool).comp
    (takeWhileWithInput (pred := fun _ b => b) (bitsToList.comp hdrop) (snd encBits encBool))

private theorem evalKeyFields_polyTime :
    ComputableInPolyTime evalKeyFields encBits encBits := by
  exact bitsDropWithInput
    (bitsDropWithInput id' (unary_add' evalKeyDepth_polyTime (const 1))) (const 1)

private theorem evalKeyM_polyTime :
    ComputableInPolyTime (fun a : SEEvalKeyWord => (SE.params a.1).M (evalKeyDepth a.2))
      encSEEvalKeyWord encUnary :=
  unary_add' (const 1) (unary_mul' (evalKeyDepth_polyTime.comp (snd encUnary encBits))
    (unary_add' ((SECircuit.paramGamma_unary.comp Efficiency.unary_logLam).comp (fst encUnary encBits))
      (const 1)))

def evalKeyModulus (a : SEEvalKeyWord) : ℕ :=
  natOfBits ((evalKeyFields a.2).take (4 * (SE.params a.1).t))

private theorem evalKeyModulus_polyTime :
    ComputableInPolyTime evalKeyModulus encSEEvalKeyWord encNat :=
  Main.natOfBits_polyTime.comp (bitsTakeWithInput (evalKeyFields_polyTime.comp (snd encUnary encBits))
    (SECircuit.width4_at_lambda.comp (fst encUnary encBits)))

def cappedRows (lam : ℕ) : ℕ :=
  min (SE.params lam).J (2 * (lam + 2))

private theorem cappedRows_polyTime : ComputableInPolyTime cappedRows encUnary encUnary :=
  by
  refine (binary_min_unary' (unary_mul' (const 2) (unary_add' id' (const 2))) seParamsJ_binary).of_enc_eq ?_
  intro lam
  exact congrArg encUnary (Nat.min_comm _ _)

def evalKeyPower (a : SEEvalKeyWord) (i : ℕ) : ℕ :=
  let width := 4 * (SE.params a.1).t
  natOfBits (((evalKeyFields a.2).drop (width * i)).take width) % (evalKeyModulus a) ^ 2

private theorem evalKeyPower_polyTime :
    ComputableInPolyTime (fun a : SEEvalKeyWord × ℕ => evalKeyPower a.1 a.2)
      (encProd encSEEvalKeyWord encUnary) encNat := by
  have ha := fst encSEEvalKeyWord encUnary
  have hi := snd encSEEvalKeyWord encUnary
  have hw := SECircuit.width4_at_lambda.comp ha.fst'
  have hf := evalKeyFields_polyTime.comp ha.snd'
  have hn := evalKeyModulus_polyTime.comp ha
  refine (binary_mod' (Main.natOfBits_polyTime.comp
    (bitsTakeWithInput (bitsDropWithInput hf (unary_mul' hw hi)) hw))
    (binary_mul' hn hn)).of_enc_eq fun a => ?_
  simp only [evalKeyPower, Function.comp_apply, pow_two]

theorem canonicalPair_polyTime :
    ComputableInPolyTime (fun a : ℕ × SE.Pair => SE.canonicalPair a.1 a.2)
      (encProd encNat SE.encSEPair) SE.encSEPair := by
  have hn := fst encNat SE.encSEPair
  have hp := snd encNat SE.encSEPair
  have hmod := binary_mul' hn hn
  refine ((binary_mod' hp.fst' hmod).prod (binary_mod' hp.snd' hmod)).of_enc_eq fun a => ?_
  simp only [SE.canonicalPair, pow_two]

def evalKeyTable (a : SEEvalKeyWord) (i : ℕ) : List SE.Pair :=
  let p := SE.params a.1
  let fields := (evalKeyFields a.2).drop (4 * p.t * (p.M (evalKeyDepth a.2) + 2))
  let tableFields := fields.drop (i * (8 * p.t * cappedRows a.1))
  (SE.readPairArray p.t (cappedRows a.1) tableFields).map (SE.canonicalPair (evalKeyModulus a))

set_option maxHeartbeats 800000 in
private theorem evalKeyTable_polyTime :
    ComputableInPolyTime (fun a : SEEvalKeyWord × ℕ => evalKeyTable a.1 a.2)
      (encProd encSEEvalKeyWord encUnary) (encList SE.encSEPair) := by
  have ha := fst encSEEvalKeyWord encUnary
  have hi := snd encSEEvalKeyWord encUnary
  have ht := readParamsT_unary.comp ha.fst'
  have hj := cappedRows_polyTime.comp ha.fst'
  have hm := evalKeyM_polyTime.comp ha
  have hf := evalKeyFields_polyTime.comp ha.snd'
  have hData := bitsDropWithInput hf
    (unary_mul' (unary_mul' (const 4) ht) (unary_add' hm (const 2)))
  have hRow := bitsDropWithInput hData
    (unary_mul' hi (unary_mul' (unary_mul' (const 8) ht) hj))
  have hRead := SECircuit.readPairArray_polyTime.comp (ht.prod (hj.prod hRow))
  refine (mapWith canonicalPair_polyTime (evalKeyModulus_polyTime.comp ha) hRead).of_enc_eq ?_
  intro a
  simp only [evalKeyTable, Function.comp_apply]

/-- Decode every payload field with the same modular reductions as the evaluator.
The dictionary budget is capped during this phase and is exact when setup passes. -/
def decodeEvalKey (a : SEEvalKeyWord) : SE.EvalKey :=
  let L := evalKeyDepth a.2
  let M := (SE.params a.1).M L
  ⟨L, evalKeyModulus a, evalKeyPower a 1, (List.range M).map (fun i => evalKeyPower a (i + 2)),
    (List.range (M - 1)).map (evalKeyTable a)⟩

theorem decodeEvalKey_polyTime :
    ComputableInPolyTime decodeEvalKey encSEEvalKeyWord encSEEvalKey := by
  have hm := evalKeyM_polyTime
  have hp := evalKeyPower_polyTime.comp ((id' (encIn := encSEEvalKeyWord)).prod (const 1))
  have hpowers := mapWithInput (f := fun a i => evalKeyPower a (i + 2)) (range.comp hm)
    (evalKeyPower_polyTime.comp ((fst encSEEvalKeyWord encUnary).prod
      (unary_add' (snd encSEEvalKeyWord encUnary) (const 2))))
  have ht := mapWithInput (range.comp (unary_sub' hm (const 1))) evalKeyTable_polyTime
  exact encSEEvalKey_mk_polyTime (evalKeyDepth_polyTime.comp (snd encUnary encBits))
    evalKeyModulus_polyTime hp hpowers ht

/-- On a passing setup, every key returned by the frozen parser is the payload
computed by the bounded decoder. -/
theorem decodeEvalKey_eq {a : SEEvalKeyWord} {key : SE.EvalKey}
    (ha : SE.SetupTests a.1) (hk : SE.readEvalKey (SE.params a.1) a.2 = some key) :
    decodeEvalKey a = key := by
  unfold SE.readEvalKey at hk
  dsimp only at hk
  split at hk
  · contradiction
  split at hk
  · contradiction
  split at hk
  · contradiction
  change some _ = some key at hk
  rw [← Option.some.inj hk]
  unfold decodeEvalKey
  delta evalKeyTable
  simp only [evalKeyPower, evalKeyModulus, cappedRows, min_eq_left (seDictionaryBudget_le ha),
    evalKeyFields, evalKeyDepth, Nat.mul_one]

end LevelledHE.Lib.SEInfraAlt

end
