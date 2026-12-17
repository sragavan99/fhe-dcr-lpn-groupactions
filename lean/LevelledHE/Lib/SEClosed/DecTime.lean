module

public import LevelledHE.Lib.SEClosed.Basics
public import LevelledHE.Lib.SEClosed.KeyWidth
public import LevelledHE.Defs.SE.LevelledMachines
import LevelledHE.Lib.SECircuit.KeyWordTime
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.EfficiencyAlt.DecMachinePrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Lib.SECircuit

private abbrev LanesInput := ℕ × ℕ × List Bool
private abbrev encLanesInput : LanesInput ↪ List Bool := encProd encUnary (encProd encUnary encBits)
private abbrev encLanes := encList SE.encSEPair
private abbrev encDecodedKey := encProd encNat encNat

theorem closedEvalPrefix_polyTime :
    ComputableInPolyTime SE.closedEvalPrefix encUnary encUnary := by
  have hw := unary_mul' (const 8) (paramT_unary.comp Efficiency.unary_logLam)
  exact paramTests_at_lambda.ite (unary_add' (unary_mul' hw nu_at_lambda) (const 1)) (const 1)

theorem readClosedLanes_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × List Bool => SE.readClosedLanes a.1 a.2.1 a.2.2)
      (encProd encUnary (encProd encUnary encBits)) (encOption (encList SE.encSEPair)) := by
  have ha := id' (encIn := encLanesInput)
  have ht := ha.fst'
  have hν := ha.snd'.fst'
  have hw := unary_mul' (const 8) ht
  have hfull := unary_mul' hw hν
  have hb := bitsTakeWithInput ha.snd'.snd' (unary_add' hfull (const 1))
  have hlen := length_bits_comp hb
  have hcheck := bool_or' (beq hw (const 0)) (bool_or' (beq hν (const 0))
    (bool_and' (bool_not.comp (beq hlen hw)) (bool_not.comp (beq hlen hfull))))
  have hread := readPairArray_polyTime.comp (ht.prod ((unary_div' hlen hw).prod hb))
  refine (hcheck.ite (const none) ((optionSome encLanes).comp hread)).of_enc_eq
    fun a => congrArg (encOption encLanes) ?_
  simp only [SE.readClosedLanes, Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]

private theorem vote_polyTime :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × List SE.Pair => majorityBit (a.2.map (SE.bitX a.1.1 a.1.2)))
      (encProd encDecodedKey encLanes) encBool := by
  have hkey := fst encDecodedKey encLanes
  have hlanes := snd encDecodedKey encLanes
  have hArg := id' (encIn := encProd encDecodedKey SE.encSEPair)
  have hbit := bitX_polyTime.comp (hArg.fst'.fst'.prod (hArg.fst'.snd'.prod hArg.snd'))
  have hbits := mapWith hbit hkey hlanes
  exact unary_lt' ((length_list encBool).comp hbits)
    (unary_mul' (const 2) (countWithInput hbits (const true)))

/-- Closed decryption uses the fixed-width parser and vote, with no validity assumption on either
word. This is the short-exponent counterpart of Part I's `closedDecryptWord_polyTime`. -/
theorem closedDec_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool × List Bool => SE.closedDec a.1 a.2.1 a.2.2)
      (encKeyedInput encBits) encBool := by
  let ei := encKeyedInput encBits
  have ha := id' (encIn := ei)
  have hs := readSecretKey_polyTime.comp (ha.fst'.prod ha.snd'.fst')
  have ht := (paramT_unary.comp Efficiency.unary_logLam).comp ha.fst'
  have hl := readClosedLanes_polyTime.comp
    (ht.prod ((nu_at_lambda.comp ha.fst').prod ha.snd'.snd'))
  have hs₀ := hs.optionGetDWithInput (const (0, 0))
  have hl₀ := hl.optionGetDWithInput (const [])
  have vote := vote_polyTime.comp (hs₀.prod hl₀)
  have hkeyValid := hs.optionIsSome
  have hord := hkeyValid.ite vote (const false)
  have hclear := (headD (encA := encBool) (encL := encBits) false).comp ha.snd'.snd'
  refine ((paramTests_at_lambda.comp ha.fst').ite hord hclear).of_enc_eq fun a => congrArg encBool ?_
  simp only [SE.closedDec, Function.comp_apply, SE.closedDecAt]
  split
  · have htl : (SE.params a.1).toTransitionParams.t = (SE.params a.1).t := rfl
    have htr : (SE.paramsAtV (logLam a.1)).t = (SE.params a.1).t := rfl
    rw [htl, htr]
    cases SE.readSecretKey (SE.params a.1).toTransitionParams a.2.1 with
    | none => rfl
    | some key =>
      rcases key with ⟨N, x⟩
      cases SE.readClosedLanes (SE.params a.1).t (SE.params a.1).nu a.2.2 <;> rfl
  · rfl

abbrev DecInput := ℕ × List Bool × List Bool

def DecSupported (P : SE.PrimeSampler) : Set DecInput :=
  {a | (∃ keys ∈ (ProbComp.eval (SE.closedKeyGen P a.1)).support, keys.sk = a.2.1) ∨
    (SE.SetupTests a.1 ∧ (SE.readSecretKey (SE.params a.1).toTransitionParams a.2.1).isSome)}

private theorem supported_sk_length {P : SE.PrimeSampler} {a : DecInput} (ha : a ∈ DecSupported P) :
    a.2.1.length ≤ 1 + 4 * (SE.params a.1).t + (SE.params a.1).ell := by
  rcases ha with ⟨keys, hk, hsk⟩ | ⟨ht, hk⟩
  · rw [← hsk]
    exact (closedKeyGen_words_length P _ hk).2
  · exact (parsed_secretKey_length hk).le

/-- The prefix transducer skips any suffix of the ciphertext and the vote reads only its output.
Bounds on the framed secret key and ciphertext prefix yield the security-parameter clock. -/
theorem closedDec_timed :
    ∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler,
      DetTimedOn (encKeyedInput encBits) encBool (fun a => SE.closedDec a.1 a.2.1 a.2.2)
        (fun _ : Unit => DecSupported P) (fun _ a => p.eval a.1) := by
  obtain ⟨Tc, Sc, hTc, _, hcut⟩ := closedEvalPrefix_polyTime.exists_computableInO
  obtain ⟨Td, Sd, hTd, _, hdec⟩ := closedDec_polyTime.exists_computableInO
  let trim (a : DecInput) : DecInput := (a.1, a.2.1, a.2.2.take (SE.closedEvalPrefix a.1))
  have hprefix : ComputableInO trim (encKeyedInput encBits) (encKeyedInput encBits)
      (fun a => (encUnary a.1).length + (encBits a.2.1).length + Tc a.1)
      (fun a => (encUnary a.1).length + (encBits a.2.1).length + Sc a.1) :=
    EfficiencyAlt.takeAfterTwoFrames encBits hcut
  have hmachine := (hdec.comp hprefix).of_enc_eq
    (encC := encBool) (g := fun a : DecInput => SE.closedDec a.1 a.2.1 a.2.2) (by
      intro a
      simpa only [Function.comp_apply, trim] using
        congrArg encBool (closedDec_take_prefix a.1 a.2.1 a.2.2).symm)
  obtain ⟨C, hm, _⟩ := hmachine
  let Supported := Σ P : SE.PrimeSampler, ↥(DecSupported P)
  let input (x : Supported) : DecInput := x.2.1
  let size (x : Supported) := (input x).1
  obtain ⟨q, hq⟩ := closedEvalPrefix_polyTime.exists_polynomial_eval_length_le Polynomial.X
  have hlimit : PolyBounded size (fun x => SE.closedEvalPrefix (size x)) := by
    apply (PolyBounded.of_polynomiallyBounded size (PolynomiallyBounded.polynomial_eval q)).mono
    intro x
    simpa only [Polynomial.eval_X, encUnary_apply, List.length_replicate] using hq (size x)
  have ht : PolyBounded size (fun x => (SE.params (size x)).t) :=
    (PolyBounded.of_polynomiallyBounded size Efficiency.polynomiallyBounded_logLam).pow 4
  obtain ⟨r, hr⟩ := (paramEll_unary.comp Efficiency.unary_logLam).exists_polynomial_eval_length_le Polynomial.X
  have he : PolyBounded size (fun x => (SE.params (size x)).ell) := by
    apply (PolyBounded.of_polynomiallyBounded size (PolynomiallyBounded.polynomial_eval r)).mono
    intro x
    simpa only [Polynomial.eval_X, encUnary_apply, List.length_replicate, Function.comp_apply, SE.params]
      using hr (size x)
  have hsk : PolyBounded size (fun x => (encBits (input x).2.1).length) :=
    (((PolyBounded.const 1).add ((PolyBounded.const 4).mul ht)).add he).mono
      (fun x => supported_sk_length x.2.2)
  have hlen : PolyBounded size (fun x => (encKeyedInput encBits (trim (input x))).length) := by
    refine (((((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 2).mul hsk)).add hlimit).add (PolyBounded.const 2)).mono ?_
    intro x
    simp only [encKeyedInput, trim, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate, size]
    have htake := List.length_take_le (SE.closedEvalPrefix (input x).1) (input x).2.2
    omega
  have htimeDec : PolyBounded size (fun x => Td (trim (input x))) := hTd.comp hlen
  have htimeCut : PolyBounded size (fun x => Tc (size x)) := by
    have hs : PolyBounded size (fun x => (encUnary (size x)).length) := by
      simpa only [encUnary_apply, List.length_replicate] using (PolyBounded.self (size := size))
    exact hTc.comp hs
  have htime := (PolyBounded.const C).mul
    ((((PolyBounded.self.add hsk).add htimeCut).add htimeDec).add (PolyBounded.const 1))
  obtain ⟨c, d, hb⟩ := htime.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun P => ⟨_, _, hm, fun _ a ha => ?_⟩⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, encUnary_apply, List.length_replicate] using
    hb (⟨P, ⟨a, ha⟩⟩ : Supported)

end LevelledHE.Lib.SEClosed

end
