module

public import LevelledHE.Defs.SE.ClosedTiming
public import LevelledHE.Lib.SEClosed.TranslationTime
public import LevelledHE.Lib.SEClosed.Wrapper
import LevelledHE.Lib.SECircuit.ParamTable
import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

private theorem encodeKeys_polyTime :
    ComputableInPolyTime encodeKeys SE.encClosedKeys (encProd encBits encBits) := by
  let ein := encProd encBits (encProd encBits encBits)
  let hpk := fst encBits (encProd encBits encBits)
  let he := snd encBits (encProd encBits encBits)
  have hp := bitsAppend hpk he.fst'
  have hpack : ComputableInPolyTime (fun k : SE.ClosedKeys => (k.pk, k.evk, k.sk))
      SE.encClosedKeys ein := ComputableInPolyTime.of_eq fun _ => rfl
  exact (hp.prod he.snd').comp hpack

private theorem timedOn_to_strict {α β : Type} {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    {f : α → ProbComp β} {p : Polynomial ℕ}
    (hf : TimedOn ein eout f (fun _ : Unit => Set.univ) (fun _ a => p.eval (ein a).length)) :
    IsPPTOn ein eout f := by
  obtain ⟨T, hT, hbound⟩ := hf
  exact hT.isPPTOn ⟨p.eval, PolynomiallyBounded.polynomial_eval p, fun a => hbound () a trivial⟩

/-- Compile the raw timed KeyGen and concatenate its public words as in Part I's
`isPPTOn_closedKeyGen`. -/
theorem closedScheme_keyGen_of_timed (P : SE.PrimeSampler) (p : Polynomial ℕ)
    (hkey : TimedOn encUnary SE.encClosedKeys (SE.closedKeyGen P)
      (fun _ : Unit => Set.univ) (fun _ lam => p.eval lam)) :
    IsPPTOn encUnary (encProd encBits encBits) (SE.closedScheme P).keyGen := by
  have hraw := timedOn_to_strict (ein := encUnary) (eout := SE.encClosedKeys) (p := p)
    (f := SE.closedKeyGen P) (by
      simpa only [encUnary_apply, List.length_replicate] using hkey)
  exact hraw.map encodeKeys_polyTime

abbrev BooleanEvalInput := ℕ × List Bool × (Σ m, Circuit Boolean.signature m 1) × List (List Bool)

abbrev encBooleanEvalInput : BooleanEvalInput ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))

private theorem headerWidth_polyTime :
    ComputableInPolyTime (fun lam => 1 + 12 * (SE.params lam).t) encUnary encUnary := by
  have hv := Efficiency.unary_logLam
  have ht := unary_mul' (unary_mul' (unary_mul' hv hv) hv) hv
  exact (unary_add' (const 1) (unary_mul' (const 12) ht)).of_enc_eq fun n => by
    simp only [SE.params, SE.paramsAtV]
    congr 3
    ring

/-- Use the shared fresh-encryption program after extracting the public-key field. -/
theorem closedScheme_encrypt_ppt (P : SE.PrimeSampler) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun a => (SE.closedScheme P).encrypt a.1 a.2.1 a.2.2) := by
  let prepare (a : ℕ × List Bool × Bool) :=
    (a.1, a.2.1.take (1 + 12 * (SE.params a.1).t), a.2.2)
  let raw := fun a : ℕ × List Bool × Bool => (SE.freshEnc a.1 a.2.1 a.2.2).run
  change IsPPTOn (encKeyedInput encBool) encBits (raw ∘ prepare)
  have h := id' (encIn := encKeyedInput encBool)
  have hw := headerWidth_polyTime.comp h.fst'
  have hpk := bitsTakeWithInput h.snd'.fst' hw
  have hPrepare : ComputableInPolyTime prepare (encKeyedInput encBool) SE.encLevelledEncInput :=
    h.fst'.prod (hpk.prod h.snd'.snd')
  exact (SECircuit.freshEnc_isPPTOn : IsPPTOn SE.encLevelledEncInput encBits raw).preprocess hPrepare

private def prepareEval (a : BooleanEvalInput) : SE.ClosedEvalInput :=
  (a.1, a.2.1.drop (1 + 12 * (SE.params a.1).t),
    ⟨a.2.2.1.1, SE.schemeOfBoolean a.2.2.1.2⟩, a.2.2.2)

private theorem prepareEval_polyTime :
    ComputableInPolyTime prepareEval encBooleanEvalInput SE.encClosedEvalInput := by
  let h := id' (encIn := encBooleanEvalInput)
  have hw := headerWidth_polyTime.comp h.fst'
  have he := bitsDropWithInput h.snd'.fst' hw
  have hC := schemeOfBoolean_polyTime.comp h.snd'.snd'.fst'
  exact h.fst'.prod (he.prod (hC.prod h.snd'.snd'.snd'))

/-- The Boolean wrapper charges both its compilation and the whole-input raw evaluator.
It is the fixed-scheme counterpart of Part I's closed evaluator export. -/
theorem closedScheme_evaluate_of_timed (P : SE.PrimeSampler) (p : Polynomial ℕ)
    (hEval : TimedOn SE.encClosedEvalInput encBits
      (fun a => (SE.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
      (fun _ : Unit => Set.univ) (fun _ a => p.eval (SE.encClosedEvalInput a).length)) :
    IsPPTOn encBooleanEvalInput encBits
      (fun a => (SE.closedScheme P).evaluate a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  let raw := fun a : SE.ClosedEvalInput => (SE.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run
  change IsPPTOn encBooleanEvalInput encBits (raw ∘ prepareEval)
  exact (timedOn_to_strict (ein := SE.encClosedEvalInput) (p := p) (f := raw) hEval).preprocess
    prepareEval_polyTime

end LevelledHE.Lib.SEClosed

end
