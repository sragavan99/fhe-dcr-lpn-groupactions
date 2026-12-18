module

public import LevelledHE.Lib.SECircuit.KeyWordTime
public import LevelledHE.Lib.SECircuit.KeyWidths
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Arith.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import LevelledHE.Lib.EfficiencyAlt.DecMachinePrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (length_encProd)

private abbrev DecInput := ℕ × List Bool × List Bool

private def decCutoff (lam : ℕ) : ℕ := 8 * (SE.params lam).t * (SE.params lam).nu + 1

private theorem widthDec_unary :
    ComputableInPolyTime (fun lam => 8 * (SE.params lam).t * (SE.params lam).nu)
      encUnary encUnary :=
  unary_mul' (unary_mul' (const 8) (paramT_unary.comp Efficiency.unary_logLam)) nu_at_lambda

private theorem decCutoff_unary : ComputableInPolyTime decCutoff encUnary encUnary :=
  unary_add' widthDec_unary (const 1)

private theorem dec_take_cutoff (lam : ℕ) (sk word : List Bool) :
    SE.levelledDec lam sk (word.take (decCutoff lam)) = SE.levelledDec lam sk word := by
  by_cases ht : SE.paramsTestsPass lam = true
  · by_cases hlen : word.length ≤ decCutoff lam
    · rw [List.take_of_length_le hlen]
    · simp only [SE.levelledDec, ht, ite_true, SE.levelledDecAt]
      cases SE.readSecretKey (SE.params lam).toTransitionParams sk with
      | none => rfl
      | some k =>
        obtain ⟨N, x⟩ := k
        simp only [decCutoff, List.take_take, min_self, List.length_take]
        change ¬ word.length ≤ 8 * (SE.params lam).t * (SE.params lam).nu + 1 at hlen
        rw [Nat.min_eq_left (by omega)]
        simp
  · simp only [SE.levelledDec, ite_eq_right ht]
    cases word <;> simp [decCutoff]

private theorem levelledDecAt_eq (p : SE.SchemeParams) (sk word : List Bool) :
    SE.levelledDecAt p sk word =
      let k := SE.readSecretKey p.toTransitionParams sk
      let width := 8 * p.t * p.nu
      if (k.isSome && ((word.take (width + 1)).length == width)) = true then
        let (N, x) := k.getD (0, 0)
        majorityBit ((SE.readPairArray p.t p.nu word).map (SE.bitX N x))
      else false := by
  unfold SE.levelledDecAt
  cases SE.readSecretKey p.toTransitionParams sk with
  | none => rfl
  | some k => simp only [Option.isSome_some, Bool.true_and, Option.getD_some, beq_iff_eq]

private theorem majorityBit_polyTime : ComputableInPolyTime majorityBit (encList encBool) encBool := by
  have hl := id' (encIn := encList encBool)
  exact Arith.unary_lt' (length_list' hl) (unary_mul' (const 2) (countWithInput hl (const true)))

theorem levelledDec_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool × List Bool => SE.levelledDec a.1 a.2.1 a.2.2)
      SE.encLevelledDecInput encBool := by
  have ha := id' (encIn := SE.encLevelledDecInput)
  have hlam := ha.fst'
  have hs := ha.snd'.fst'
  have hw := ha.snd'.snd'
  have ht := paramT_unary.comp (Efficiency.unary_logLam.comp hlam)
  have hnu := nu_at_lambda.comp hlam
  have hwidth := widthDec_unary.comp hlam
  have hopen := length_bits_comp (bitsTakeWithInput hw (unary_add' hwidth (const 1)))
  have hlen := beq hopen hwidth
  have hsk := readSecretKey_polyTime.comp (hlam.prod hs)
  have hkeys := hsk.optionGetDWithInput (const (0, 0))
  have hvalid := hsk.optionIsSome
  have hlanes := readPairArray_polyTime.comp (ht.prod (hnu.prod hw))
  let e := encProd (encProd encNat encNat) SE.encSEPair
  have hd := id' (encIn := e)
  have hbit := bitX_polyTime.comp (hd.fst'.fst'.prod (hd.fst'.snd'.prod hd.snd'))
  have hbits := mapWith hbit hkeys hlanes
  have hvote := majorityBit_polyTime.comp hbits
  have hclear := (headD (encA := encBool) (encL := encBits) false).comp hw
  refine ((paramTests_at_lambda.comp hlam).ite
    ((bool_and' hvalid hlen).ite hvote (const false)) hclear).of_enc_eq fun a => congrArg encBool ?_
  rcases a with ⟨lam, sk, word⟩
  simp only [SE.levelledDec, levelledDecAt_eq, Function.comp_apply, SE.params]
  apply if_congr Iff.rfl ?_ rfl
  apply if_congr Iff.rfl rfl rfl

/-- Dec has a single deterministic machine. The prefix phase reuses Part I's
takeAfterTwoFrames so the clock on generated secret keys allows an arbitrary ciphertext suffix. -/
theorem levelledDec_timed :
    ∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler,
      DetTimedOn SE.encLevelledDecInput encBool
        (fun a => SE.levelledDec a.1 a.2.1 a.2.2)
        (SE.LevelledDecSupported P) (fun _ a => p.eval a.1) := by
  obtain ⟨Tc, Sc, hTc, _, hcut⟩ := decCutoff_unary.exists_computableInO
  obtain ⟨Td, Sd, hTd, _, hdec⟩ := levelledDec_polyTime.exists_computableInO
  have hTc' : PolyBounded (fun lam : ℕ => lam) Tc := by
    simpa only [encUnary_apply, List.length_replicate] using hTc
  let trim (a : DecInput) : DecInput := (a.1, a.2.1, a.2.2.take (decCutoff a.1))
  have hprefix : ComputableInO trim SE.encLevelledDecInput SE.encLevelledDecInput
      (fun a => (encUnary a.1).length + (encBits a.2.1).length + Tc a.1)
      (fun a => (encUnary a.1).length + (encBits a.2.1).length + Sc a.1) :=
    EfficiencyAlt.takeAfterTwoFrames encBits hcut
  have hmachine := (hdec.comp hprefix).of_enc_eq
    (encC := encBool) (g := fun a : ℕ × List Bool × List Bool => SE.levelledDec a.1 a.2.1 a.2.2) (by
      intro a
      simpa only [Function.comp_apply, trim] using
        congrArg encBool (dec_take_cutoff a.1 a.2.1 a.2.2).symm)
  obtain ⟨C, hmachine, _⟩ := hmachine
  let Supported := Σ i : SE.PrimeSampler × ℕ, ↥(SE.LevelledDecSupported i.1 i.2)
  let input (x : Supported) : DecInput := x.2.1
  let size (x : Supported) := (input x).1
  obtain ⟨q, hq⟩ := decCutoff_unary.exists_polynomial_eval_length_le Polynomial.X
  have hlimit : PolyBounded size (fun x => decCutoff (size x)) := by
    apply (PolyBounded.of_polynomiallyBounded size (PolynomiallyBounded.polynomial_eval q)).mono
    intro x
    simpa only [Polynomial.eval_X, encUnary_apply, List.length_replicate] using hq (size x)
  have hv : PolyBounded size (fun x => logLam (size x)) := by
    exact (show PolyBounded id logLam from ⟨_, Efficiency.polynomiallyBounded_logLam, fun _ => le_rfl⟩).comp
      PolyBounded.self
  have ht : PolyBounded size (fun x => (SE.params (size x)).t) := hv.pow 4
  have he : PolyBounded size (fun x => (SE.params (size x)).ell) :=
    (hv.pow 3 |>.add (PolyBounded.const 1)).mono (fun x => by
      change G.ceilSqrt (logLam (size x) ^ 3) ≤ _
      simp only [G.ceilSqrt]
      split_ifs <;> have := Nat.sqrt_le_self (logLam (size x) ^ 3) <;> omega)
  have hsk : PolyBounded size (fun x => (encBits (input x).2.1).length) := by
    apply ((PolyBounded.const 1).add ((PolyBounded.const 4).mul ht) |>.add he).mono
    intro x
    obtain ⟨keys, hk, hkeys⟩ := x.2.2
    rw [encBits_apply, ← hkeys]
    exact (levelledKey_words_length x.1.1 _ _ hk).2
  have hlen : PolyBounded size (fun x => (SE.encLevelledDecInput (trim (input x))).length) := by
    refine (((((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 2).mul hsk)).add hlimit).add (PolyBounded.const 2)).mono ?_
    intro x
    simp only [SE.encLevelledDecInput, encKeyedInput, trim, length_encProd,
      encBits_apply, encUnary_apply, List.length_replicate, size]
    have htake := List.length_take_le (decCutoff (input x).1) (input x).2.2
    omega
  have htimeDec : PolyBounded size (fun x => Td (trim (input x))) := hTd.comp hlen
  have htimeCut : PolyBounded size (fun x => Tc (size x)) := hTc'.comp PolyBounded.self
  have htime := (PolyBounded.const C).mul
    ((((PolyBounded.self.add hsk).add htimeCut).add htimeDec).add (PolyBounded.const 1))
  obtain ⟨c, d, hb⟩ := htime.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun P => ⟨_, _, hmachine, fun L a ha => ?_⟩⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, encUnary_apply, List.length_replicate] using
    hb (⟨(P, L), ⟨a, ha⟩⟩ : Supported)

end LevelledHE.Lib.SECircuit

end
