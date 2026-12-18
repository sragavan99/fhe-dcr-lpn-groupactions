module

public import LevelledHE.Lib.SEClosed.TransitionTime
public import LevelledHE.Defs.SE.ClosedTiming
import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Lib.SECircuit.KeyBaseTime
import LevelledHE.Lib.SECircuit.KeyPrimeTime
import LevelledHE.Lib.SESecurity.SetupSupport
import LevelledHE.Lib.Efficiency.Timing
import LevelledHE.Lib.SELevelled.Distribution
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.SEInfraAlt Lib.SECircuit

/-- The closed and levelled samplers use the same fresh short exponent from the canonical scale. -/
theorem keyExponent_ppt :
    IsPPTOn encUnary encNat (fun lam => (SE.drawBits (SE.params lam).ell).run) :=
  (Efficiency.isPPTOn_drawBits.preprocess readParamsEll_unary).congr
    (fun lam => (SELevelled.eval_draw_bits (SE.params lam).ell).symm)

def formatTable (a : TableInput × List SE.Pair) : SE.ClosedKeys :=
  let p := SE.params a.1.1
  let key : SE.PublicData := ⟨a.1.2.1.1, a.1.2.1.2.1, a.1.2.1.2.2⟩
  (⟨key, a.1.2.2, a.2⟩ : SE.ClosedKey p.toTransitionParams).words

private theorem formatTable_polyTime :
    ComputableInPolyTime formatTable (encProd encTableInput (encList SE.encSEPair)) SE.encClosedKeys := by
  have ha := id' (encIn := encProd encTableInput (encList SE.encSEPair))
  have hlam := ha.fst'.fst'
  have hN := ha.fst'.snd'.fst'.fst'
  have hg := ha.fst'.snd'.fst'.snd'.fst'
  have hh := ha.fst'.snd'.fst'.snd'.snd'
  have hx := ha.fst'.snd'.snd'
  have ht := readParamsT_unary.comp hlam
  have hw := width4_at_lambda.comp hlam
  have he := readParamsEll_unary.comp hlam
  have hNword := Main.writeBits_polyTime hw hN
  have hgword := Main.writeBits_polyTime hw hg
  have hhword := Main.writeBits_polyTime hw hh
  have hxword := Main.writeBits_polyTime he hx
  have hpk := bitsCons (const true) (bitsAppend hNword (bitsAppend hgword hhword))
  have hsk := bitsCons (const true) (bitsAppend hNword hxword)
  let ein := encProd encTableInput (encList SE.encSEPair)
  let word (a : TableInput × List SE.Pair) (c : SE.Pair) := SE.pairWord (SE.params a.1.1).t c
  have hf := id' (encIn := encProd ein SE.encSEPair)
  have hrow : ComputableInPolyTime (fun a => word a.1 a.2) (encProd ein SE.encSEPair) encBits :=
    (pairWord_polyTime (ht.comp hf.fst') hf.snd').of_enc_eq (fun _ => rfl)
  have hrows := flatMapToBitsWithInput (f := word) ha.snd' hrow
  have hevk := bitsAppend hpk hrows
  have hpack : ComputableInPolyTime
      (fun a : List Bool × List Bool × List Bool => (⟨a.1, a.2.1, a.2.2⟩ : SE.ClosedKeys))
      (encProd encBits (encProd encBits encBits)) SE.encClosedKeys := .of_eq fun _ => rfl
  refine (hpack.comp (hpk.prod (hevk.prod hsk))).of_enc_eq fun a => congrArg SE.encClosedKeys ?_
  simp only [formatTable, SE.ClosedKey.words, SE.publicKeyWord, SE.publicResiduesWord,
    SE.closedEvaluationWord, SE.secretKeyWord, SE.SchemeParams.toTransitionParams, Function.comp_apply,
    List.append_assoc]
  rfl

abbrev BaseInput := ℕ × ℕ × ℕ
abbrev encBaseInput : BaseInput ↪ List Bool := encProd encUnary (encProd encNat encNat)

def prepareTable (a : BaseInput × ℕ) : TableInput :=
  let (lam, N, g) := a.1
  (lam, (N, g, powMod (N ^ 2) g a.2), a.2)

private theorem prepareTable_polyTime :
    ComputableInPolyTime prepareTable (encProd encBaseInput encNat) encTableInput := by
  have h := id' (encIn := encProd encBaseInput encNat)
  have hN := h.fst'.snd'.fst'
  have hg := h.fst'.snd'.snd'
  have hh := computableInPolyTime_powMod (binary_pow' hN (const 2)) hg h.snd'
  exact h.fst'.fst'.prod ((hN.prod (hg.prod hh)).prod h.snd')

/-- Continue from a sampled base, choosing the short exponent and publishing the closed words. -/
noncomputable def closedAfterBase (a : BaseInput) : ProbComp SE.ClosedKeys := do
  let x ← (SE.drawBits (SE.params a.1).ell).run
  let data := prepareTable (a, x)
  (fun rows => formatTable (data, rows)) <$> tableProgram data

theorem closedAfterBase_ppt : IsPPTOn encBaseInput SE.encClosedKeys closedAfterBase := by
  have hdraw := keyExponent_ppt.preprocess (fst encUnary (encProd encNat encNat))
  have hformat := tableProgram_ppt.map_with (f := fun a rows => formatTable (a, rows)) formatTable_polyTime
  have htable := hformat.preprocess prepareTable_polyTime
  unfold closedAfterBase
  exact hdraw.bind_with (second := fun a x =>
    (fun rows => formatTable (prepareTable (a, x), rows)) <$> tableProgram (prepareTable (a, x))) htable

private theorem publicPower_eq_powMod {N : ℕ} (hN : N ≠ 0) (g x : ℕ) :
    powMod (N ^ 2) g x = SE.publicPower N g x := by
  rw [SE.publicPower, powMod_of_ne_zero (pow_ne_zero _ hN), ← Nat.cast_pow, ZMod.val_natCast]

/-- The fixed continuation preserves the order of the short exponent and capped transition
draws and emits the corresponding semantic key words. -/
theorem closedAfterBase_eq {lam N g : ℕ} (ht : SE.SetupTests lam) (hN : N ≠ 0) :
    closedAfterBase (lam, N, g) = (do
      let x ← (SE.drawBits (SE.params lam).ell).run
      let pub : SE.PublicData := ⟨N, g, SE.publicPower N g x⟩
      let transition ← (SE.drawTransition (SE.params lam).toTransitionParams N g pub.h x).run
      pure (⟨pub, x, transition.monomials⟩ : SE.ClosedKey (SE.params lam).toTransitionParams).words) := by
  unfold closedAfterBase
  apply congrArg (fun f => (SE.drawBits (SE.params lam).ell).run >>= f)
  funext x
  have hp : prepareTable ((lam, N, g), x) = (lam, (N, g, SE.publicPower N g x), x) := by
    simp only [prepareTable, publicPower_eq_powMod hN]
  rw [hp]
  dsimp only
  rw [tableProgram_eq ht hN, Functor.map_map]
  rw [← bind_pure_comp]
  rfl

private noncomputable def finishAfterSetup (lam : ℕ) (pair : Option (ℕ × ℕ)) : ProbComp SE.ClosedKeys :=
  pair.elim (pure ⟨[false], [false], [false]⟩) fun (N, g) => closedAfterBase (lam, N, g)

private noncomputable def finishClosedKey (a : KeyPrimeTape) : ProbComp SE.ClosedKeys := do
  let lam := a.1.1.1
  if SE.paramsTestsPass lam then
    let base ← modulusAndBaseFromFactors (SE.params lam).t (SE.distinctPrimePair a.1.2 a.2)
    finishAfterSetup lam base
  else
    pure ⟨[], [], []⟩

private theorem finishClosedKey_ppt : IsPPTOn encKeyPrimeTape SE.encClosedKeys finishClosedKey := by
  have h := id' (encIn := encKeyPrimeTape)
  have hlam := h.fst'.fst'.fst'
  have ht := readParamsT_unary.comp hlam
  let pairEnc := encProd encNat encNat
  let optEnc := encOption pairEnc
  have hpair := distinctPrimePair_polyTime.comp (h.fst'.snd'.prod h.snd')
  have hbase : IsPPTOn encKeyPrimeTape optEnc (fun a =>
      modulusAndBaseFromFactors (SE.params a.1.1.1).t (SE.distinctPrimePair a.1.2 a.2)) :=
    modulusAndBaseFromFactors_isPPTOn.preprocess (ht.prod hpair)
  let afterEnc := encProd encKeyPrimeTape optEnc
  have ha := id' (encIn := afterEnc)
  have ho := ha.snd'
  have hget := ho.optionGetDWithInput (const (0, 0))
  have hyes := closedAfterBase_ppt.preprocess (ha.fst'.fst'.fst'.fst'.prod hget)
  have hno := (const (encIn := afterEnc) (encOut := SE.encClosedKeys) ⟨[false], [false], [false]⟩).isPPTOn
  have hpost : IsPPTOn afterEnc SE.encClosedKeys (fun a => finishAfterSetup a.1.1.1.1 a.2) := by
    apply (IsPPTOn.cond ho.optionIsSome hyes hno).congr
    rintro ⟨a, _ | ⟨N, g⟩⟩ <;> rfl
  exact IsPPTOn.cond (paramTests_at_lambda.comp hlam) (hbase.bind_with hpost)
    (const (encOut := SE.encClosedKeys) ⟨[], [], []⟩).isPPTOn

private theorem finishClosedKey_law (P : SE.PrimeSampler) (lam : ℕ) :
    (keyPrimeTape P (lam, 0) >>= finishClosedKey).eval = (SE.closedKeyGen P lam).eval := by
  by_cases ht : SE.SetupTests lam
  · have hp := testsPass_of_tests ht
    have hlen : keyPrimeLength (lam, 0) = (SE.params lam).t := keyPrimeLength_of_tests ht
    have hlaw : (keyPrimeTape P (lam, 0) >>= finishClosedKey) =
        SE.drawModulusAndBase P (SE.params lam).t >>= finishAfterSetup lam := by
      simp only [keyPrimeTape, hlen, bind_assoc, pure_bind, finishClosedKey, hp, ite_true,
        drawModulusAndBase_eq, SE.drawModulus, SE.drawPrimePair]
    rw [hlaw]
    simp only [SE.closedKeyGen, hp, ite_true, SE.closedKeyGenAt, SE.drawClosedSecret,
      ProbComp.eval_bind, PMF.bind_bind]
    apply PMF.bind_congr_on_support
    intro o ho
    rcases o with _ | ⟨N, g⟩
    · simp only [finishAfterSetup, Option.elim_none, SE.closedSecretFrom, seDrawRun_pure,
        ProbComp.eval_pure, PMF.pure_bind]
    · have hn := (SESecurity.pos_of_isModulus
        (SESecurity.isModulus_of_capped_setup P ((by decide : 3 ≤ 64).trans ht.t_ge) ho)).ne'
      simp only [finishAfterSetup, Option.elim_some, closedAfterBase_eq ht hn, SE.closedSecretFrom,
        seDrawRun_bind, seDrawRun_pure, ProbComp.eval_bind, PMF.bind_bind,
        ProbComp.eval_pure, PMF.pure_bind]
  · have hn : SE.paramsTestsPass lam = false := decide_eq_false ht
    simp only [keyPrimeTape, bind_assoc, pure_bind, finishClosedKey, hn, Bool.false_eq_true, ite_false,
      SE.closedKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- The two sampler calls use the shared uniform clock. All stages after the prime tape
have fixed polynomial certificates independent of the sampler. -/
theorem closedKeyGen_uniform_clock (samplerClock : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler, P.clock = samplerClock →
      TimedOn encUnary SE.encClosedKeys (SE.closedKeyGen P)
        (fun _ : Unit => Set.univ) (fun _ lam => p.eval lam) := by
  obtain ⟨p, hp⟩ := keyPrimeTape_bind_zero_timed samplerClock finishClosedKey_ppt
  exact ⟨p, fun P hP => Efficiency.timedOn_congr (hp P hP) (finishClosedKey_law P)⟩

end LevelledHE.Lib.SEClosed

end
