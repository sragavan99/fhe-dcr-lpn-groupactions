module

public import LevelledHE.Lib.SECircuit.KeyWordTime
public import LevelledHE.Lib.SECircuit.KeyWidths
public import LevelledHE.Lib.SEInfraAlt.RangeMachine
import LevelledHE.Lib.Efficiency.Timing
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (length_encProd)

abbrev PublicVals := ℕ × ℕ × ℕ
abbrev encPublicVals : PublicVals ↪ List Bool := encProd encNat (encProd encNat encNat)

def readPublicVals (lam : ℕ) (word : List Bool) : Option PublicVals :=
  (SE.readPublicKey (SE.params lam).toTransitionParams word).map (fun k => (k.N, k.g, k.h))

private theorem readPublicKey_eq (π : SE.TransitionParams) (word : List Bool) :
    (SE.readPublicKey π word).map (fun k => (k.N, k.g, k.h)) =
      let width := 4 * π.t
      if SE.ordinaryKeyHeader (1 + 3 * width) word then
        let fields := word.drop 1
        let N := natOfBits (fields.take width)
        if decide (SE.IsKeyModulus π N) = true then
          some (N, natOfBits ((fields.drop width).take width) % N ^ 2,
            natOfBits ((fields.drop (2 * width)).take width) % N ^ 2)
        else none
      else none := by
  unfold SE.readPublicKey
  by_cases hh : SE.ordinaryKeyHeader (1 + 3 * (4 * π.t)) word = true
  · by_cases hm : SE.IsKeyModulus π (natOfBits ((word.drop 1).take (4 * π.t)))
    · simp only [hh, ite_true, hm, decide_true, Option.map_some]
    · simp only [hh, ite_true, hm, decide_false, Bool.false_eq_true, ite_false, Option.map_none]
  · simp only [hh, Bool.false_eq_true, ite_false, Option.map_none]

theorem readPublicVals_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => readPublicVals a.1 a.2)
      (encProd encUnary encBits) (encOption encPublicVals) := by
  have hlam := fst encUnary encBits
  have hs := snd encUnary encBits
  have hw := width4_at_lambda.comp hlam
  have hheader := ordinaryKeyHeader_polyTime (unary_add' (const 1) (unary_mul' (const 3) hw)) hs
  have hfields := bitsDropWithInput hs (const 1)
  have hN := Main.natOfBits_polyTime.comp (bitsTakeWithInput hfields hw)
  have hN2 := binary_pow' hN (const 2)
  have hreadG := Main.natOfBits_polyTime.comp (bitsTakeWithInput (bitsDropWithInput hfields hw) hw)
  have hreadH := Main.natOfBits_polyTime.comp
    (bitsTakeWithInput (bitsDropWithInput hfields (unary_mul' (const 2) hw)) hw)
  have hg := binary_mod' hreadG hN2
  have hh := binary_mod' hreadH hN2
  have hvalid := keyModulus_polyTime.comp (hlam.prod hN)
  have hsome := (optionSome encPublicVals).comp (hN.prod (hg.prod hh))
  refine (hheader.ite (hvalid.ite hsome (const none)) (const none)).of_enc_eq
    (fun a => congrArg (encOption encPublicVals) ?_)
  simp only [Function.comp_apply, readPublicVals, readPublicKey_eq, SE.SchemeParams.toTransitionParams]
  rfl

theorem readPublicKey_modulus {π : SE.TransitionParams} {word : List Bool}
    {key : SE.PublicData} (h : SE.readPublicKey π word = some key) :
    SE.IsKeyModulus π key.N := by
  unfold SE.readPublicKey at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hN
      cases h
      exact hN
    · cases h
  · cases h

/-- Modular exponentiation implements the encryption with a nonnegative plaintext. -/
def encryptPairNat (N g h μ ρ : ℕ) : SE.Pair :=
  (powMod (N ^ 2) g ρ,
    powMod (N ^ 2) h ρ * powMod (N ^ 2) (1 + N) μ % (N ^ 2))

theorem encryptPairNat_eq {N : ℕ} (hN : N ≠ 0) (g h μ ρ : ℕ) :
    encryptPairNat N g h μ ρ = SE.encryptPair N g h μ ρ := by
  have hM : N ^ 2 ≠ 0 := pow_ne_zero _ hN
  unfold encryptPairNat SE.encryptPair
  apply Prod.ext
  · rw [powMod_of_ne_zero hM, ← Nat.cast_pow, ZMod.val_natCast]
  · change _ = (((h : ZMod (N ^ 2)) ^ ρ) * ((1 + N : ℕ) : ZMod (N ^ 2)) ^ μ).val
    rw [← ZMod.val_natCast, Nat.cast_mul, natCast_powMod hM, natCast_powMod hM]

theorem encryptPairNat_polyTime :
    ComputableInPolyTime
      (fun a : (ℕ × ℕ × ℕ) × ℕ × ℕ => encryptPairNat a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2)
      (encProd (encProd encNat (encProd encNat encNat)) (encProd encNat encNat)) SE.encSEPair := by
  have ha := id' (encIn := encProd encPublicVals (encProd encNat encNat))
  have hN := ha.fst'.fst'
  have hm := binary_pow' hN (const 2)
  have hρ := ha.snd'.snd'
  have hμ := ha.snd'.fst'
  have hg := computableInPolyTime_powMod hm ha.fst'.snd'.fst' hρ
  have hh := computableInPolyTime_powMod hm ha.fst'.snd'.snd' hρ
  have hb := computableInPolyTime_powMod hm (binary_add' (const 1) hN) hμ
  exact hg.prod (binary_mod' (binary_mul' hh hb) hm)

theorem pairWord_polyTime {α : Type} {enc : α ↪ List Bool} {t : α → ℕ} {c : α → SE.Pair}
    (ht : ComputableInPolyTime t enc encUnary) (hc : ComputableInPolyTime c enc SE.encSEPair) :
    ComputableInPolyTime (fun a => SE.pairWord (t a) (c a)) enc encBits := by
  have hw := unary_mul' (const 4) ht
  exact bitsAppend (Main.writeBits_polyTime hw hc.fst') (Main.writeBits_polyTime hw hc.snd')

private def encFinish (a : ℕ × List Bool × Bool) (ρ : ℕ) : List Bool :=
  let key := (readPublicVals a.1 a.2.1).getD (0, 0, 0)
  let μ := if a.2.2 then key.1 / 2 else 0
  SE.pairWord (SE.params a.1).t (encryptPairNat key.1 key.2.1 key.2.2 μ ρ)

/-- Fresh Enc runs the exact capped range sampler, then computes the pair by modular
powers. The clear and invalid-key branches use the frozen output widths. -/
theorem freshEnc_isPPTOn :
    IsPPTOn SE.encLevelledEncInput encBits (fun a : ℕ × List Bool × Bool =>
      (SE.freshEnc a.1 a.2.1 a.2.2).run) := by
  have ha := id' (encIn := SE.encLevelledEncInput)
  have hlam := ha.fst'
  have ht := paramT_unary.comp (Efficiency.unary_logLam.comp hlam)
  have hp := readPublicVals_polyTime.comp (hlam.prod ha.snd'.fst')
  have hk := hp.optionGetDWithInput (const (0, 0, 0))
  have hr := SEInfraAlt.isPPTOn_seDrawRange.preprocess
    (ht.prod (binary_pow' hk.fst' (const 2)))
  have hi := id' (encIn := encProd SE.encLevelledEncInput encNat)
  have hb := hi.fst'.snd'.snd'
  have hn := hk.fst'.comp hi.fst'
  have hμ := hb.ite (binary_div' hn (const 2)) (const 0)
  have hc := encryptPairNat_polyTime.comp ((hk.comp hi.fst').prod (hμ.prod hi.snd'))
  have hword : ComputableInPolyTime
      (fun a : (ℕ × List Bool × Bool) × ℕ => encFinish a.1 a.2)
      (encProd SE.encLevelledEncInput encNat) encBits := by
    refine (pairWord_polyTime (ht.comp hi.fst') hc).of_enc_eq ?_
    intro a
    simp only [Function.comp_apply, encFinish, SE.params]
  have hzero := (bitsReplicate false).comp (unary_mul' (const 8) ht)
  have hclear := bitsCons ha.snd'.snd' (const [])
  refine (IsPPTOn.cond (paramTests_at_lambda.comp hlam)
    (IsPPTOn.cond hp.optionIsSome (hr.map_with (f := encFinish) hword) hzero.isPPTOn)
    hclear.isPPTOn).congr ?_
  rintro ⟨lam, word, b⟩
  simp only [Function.comp_apply, SE.freshEnc]
  by_cases ht : SE.paramsTestsPass lam = true
  · simp only [ht, ite_true, readPublicVals, SE.freshEncAt]
    rcases Option.eq_none_or_eq_some (SE.readPublicKey (SE.params lam).toTransitionParams word)
      with h | ⟨key, h⟩
    · simp only [h, Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false, SEInfraAlt.seDrawRun_pure]
      rfl
    · have hmod := readPublicKey_modulus h
      have hN : key.N ≠ 0 := by
        intro hz
        have ho := hmod.1
        rw [hz] at ho
        exact (by decide : ¬ Odd (0 : ℕ)) ho
      simp only [h, Option.map_some, Option.isSome_some, ite_true, Option.getD_some, SE.drawPair,
        SEInfraAlt.seDrawRun_map, Functor.map_map]
      apply congrArg ProbComp.eval
      congr 1
      funext ρ
      have hk : readPublicVals lam word = some (key.N, key.g, key.h) := by
        simp only [readPublicVals, h, Option.map_some]
      cases b <;> simp only [encFinish, hk, Option.getD_some, Bool.toNat_false, Bool.toNat_true,
        mul_zero, mul_one, Bool.false_eq_true, ite_false, ite_true, encryptPairNat_eq hN,
        SE.SchemeParams.toTransitionParams]
  · simp only [ht]
    rfl

/-- The strict machine for fresh Enc has a clock in the security parameter when its
public key comes from ordinary, dummy or clear KeyGen. -/
theorem freshEnc_timed :
    ∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler, TimedOn SE.encLevelledEncInput encBits
      (fun a => (SE.freshEnc a.1 a.2.1 a.2.2).run)
      (SE.LevelledEncSupported P) (fun _ a => p.eval a.1) := by
  obtain ⟨q, hq⟩ := (paramT_unary.comp Efficiency.unary_logLam).exists_polynomial_eval_length_le Polynomial.X
  suffices h : ∃ p : Polynomial ℕ, TimedOn SE.encLevelledEncInput encBits
      (fun a => (SE.freshEnc a.1 a.2.1 a.2.2).run)
      (fun i : SE.PrimeSampler × ℕ => SE.LevelledEncSupported i.1 i.2) (fun _ a => p.eval a.1) by
    obtain ⟨p, T, hT, hb⟩ := h
    exact ⟨p, fun P => ⟨T, hT, fun L a ha => hb (P, L) a ha⟩⟩
  apply Efficiency.timedOn_of_isPPTOn freshEnc_isPPTOn
  refine ⟨2 * Polynomial.X + 24 * q + 5, ?_⟩
  intro i a ha
  obtain ⟨keys, hk, hkey⟩ := ha
  have hlen := (levelledKey_words_length i.1 _ _ hk).1
  rw [hkey] at hlen
  have ht := hq a.1
  simp only [Polynomial.eval_X, encUnary_apply, List.length_replicate, Function.comp_apply] at ht
  change (SE.params a.1).t ≤ q.eval a.1 at ht
  simp only [SE.encLevelledEncInput, encKeyedInput, length_encProd, encUnary_apply,
    List.length_replicate, encBits_apply, encBool_apply, List.length_singleton, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

end LevelledHE.Lib.SECircuit

end
