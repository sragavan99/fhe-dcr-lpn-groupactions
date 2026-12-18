module

public import LevelledHE.Lib.SECircuit.KeyBaseTime
public import LevelledHE.Lib.SECircuit.KeyFormatTime
public import LevelledHE.Lib.SECircuit.KeyPrimeTime
public import LevelledHE.Lib.SEClosed.TransitionTime
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Efficiency.Timing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open SEInfraAlt (seDrawRun_bind seDrawRun_map seDrawRun_mapM seDrawRun_pure)

private abbrev KeyPowerInput := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev encKeyPowerInput : KeyPowerInput ↪ List Bool :=
  encProd encKeyGenInput (encProd encNat encNat)

private abbrev KeyRowsInput := KeyPowerInput × List ℕ
private abbrev encKeyRowsInput : KeyRowsInput ↪ List Bool := encProd encKeyPowerInput (encList encNat)

private noncomputable def keyExponents (a : KeyPowerInput) : ProbComp (List ℕ) :=
  ((List.range ((SE.params a.1.1).M a.1.2)).mapM
    fun _ => SE.drawBits (SE.params a.1.1).ell).run

private theorem keyExponents_ppt : IsPPTOn encKeyPowerInput (encList encNat) keyExponents := by
  have ha := fst encKeyPowerInput encUnary
  have hlam := ha.fst'.fst'
  have hlen := paramEll_unary.comp (Efficiency.unary_logLam.comp hlam)
  have hindices := range.comp (paramM_at_lambda.comp (fst encKeyGenInput (encProd encNat encNat)))
  refine (IsPPTOn.mapMWith
    (program := fun (a : KeyPowerInput) (_ : ℕ) => (SE.drawBits (SE.params a.1.1).ell).run)
    (isPPTOn_seDrawBits.preprocess hlen) hindices).congr (fun a => ?_)
  simp only [keyExponents, seDrawRun_mapM, Function.comp_apply]

private def keyPowers (a : KeyRowsInput) : List ℕ :=
  a.2.map (powMod (a.1.2.1 ^ 2) a.1.2.2)

private theorem keyPowers_eq (a : KeyRowsInput) (hN : a.1.2.1 ≠ 0) :
    keyPowers a = a.2.map (SE.publicPower a.1.2.1 a.1.2.2) := by
  apply List.map_congr_left
  intro x _
  rw [SE.publicPower, powMod_of_ne_zero (pow_ne_zero _ hN), ← Nat.cast_pow, ZMod.val_natCast]

private theorem keyPowers_polyTime :
    ComputableInPolyTime keyPowers encKeyRowsInput (encList encNat) := by
  let encBase := encProd encNat encNat
  have ha := id' (encIn := encKeyRowsInput)
  have hi := id' (encIn := encProd encBase encNat)
  have hm := binary_pow' hi.fst'.fst' (const 2)
  exact mapWith (f := fun a : (ℕ × ℕ) × ℕ => powMod (a.1.1 ^ 2) a.1.2 a.2)
    (computableInPolyTime_powMod hm hi.fst'.snd' hi.snd') ha.fst'.snd' ha.snd'

private def keyTableInput (a : KeyRowsInput) (k : ℕ) : SEClosed.TableInput :=
  (a.1.1.1, (a.1.2.1, a.1.2.2, (keyPowers a).getD (k + 1) 0), a.2.getD k 0)

private theorem keyTableInput_polyTime :
    ComputableInPolyTime (fun a : KeyRowsInput × ℕ => keyTableInput a.1 a.2)
      (encProd encKeyRowsInput encUnary) SEClosed.encTableInput := by
  have ha := id' (encIn := encProd encKeyRowsInput encUnary)
  have hp := keyPowers_polyTime.comp ha.fst'
  have hx := (listGetD (encA := encNat) 0).comp (ha.fst'.snd'.prod ha.snd')
  have hpow := (listGetD (encA := encNat) 0).comp (hp.prod (unary_add' ha.snd' (const 1)))
  have hdata := ha.fst'.fst'.snd'
  exact ha.fst'.fst'.fst'.fst'.prod (hdata.fst'.prod (hdata.snd'.prod hpow) |>.prod hx)

private noncomputable def keyRows (a : KeyRowsInput) : ProbComp (List (List SE.Pair)) :=
  (List.range ((SE.params a.1.1.1).M a.1.1.2 - 1)).mapM
    (fun k => SEClosed.tableProgram (keyTableInput a k))

private theorem keyRows_ppt : IsPPTOn encKeyRowsInput SE.encPairLists keyRows := by
  have hm := paramM_at_lambda.comp (id' (encIn := encKeyRowsInput)).fst'.fst'
  exact IsPPTOn.mapMWith
    (program := fun a k => SEClosed.tableProgram (keyTableInput a k))
    (SEClosed.tableProgram_ppt.preprocess keyTableInput_polyTime)
    (range.comp (unary_sub' hm (const 1)))

private def combineKeyData (a : KeyRowsInput) (rows : List (List SE.Pair)) : SE.LevelledKeyData :=
  ⟨⟨a.1.1.2, a.1.2.1, a.1.2.2, keyPowers a, rows⟩, a.2⟩

private theorem combineKeyData_polyTime :
    ComputableInPolyTime (fun a : KeyRowsInput × List (List SE.Pair) => combineKeyData a.1 a.2)
      (encProd encKeyRowsInput SE.encPairLists) encSELevelledKeyData := by
  have ha := id' (encIn := encProd encKeyRowsInput SE.encPairLists)
  have hin := ha.fst'.fst'
  have hd := encSEEvalKey_mk_polyTime hin.fst'.snd' hin.snd'.fst' hin.snd'.snd'
    (keyPowers_polyTime.comp ha.fst') ha.snd'
  exact encSELevelledKeyData_mk_polyTime hd ha.fst'.snd'

private noncomputable def keyDataProgram (a : KeyPowerInput) : ProbComp SE.LevelledKeyData := do
  let exponents ← keyExponents a
  combineKeyData (a, exponents) <$> keyRows (a, exponents)

private theorem keyDataProgram_ppt : IsPPTOn encKeyPowerInput encSELevelledKeyData keyDataProgram :=
  keyExponents_ppt.bind_with (second := fun a x => combineKeyData (a, x) <$> keyRows (a, x))
    (keyRows_ppt.map_with (f := combineKeyData) combineKeyData_polyTime)

private theorem keyRows_eq (a : KeyRowsInput) (ht : SE.SetupTests a.1.1.1) (hN : a.1.2.1 ≠ 0) :
    keyRows a =
      (List.range ((SE.params a.1.1.1).M a.1.1.2 - 1)).mapM (fun k =>
        (fun d => d.monomials) <$> (SE.drawTransition (SE.params a.1.1.1).toTransitionParams
          a.1.2.1 a.1.2.2 ((a.2.map (SE.publicPower a.1.2.1 a.1.2.2)).getD (k + 1) 0)
          (a.2.getD k 0)).run) := by
  unfold keyRows
  apply congrArg (fun f => (List.range ((SE.params a.1.1.1).M a.1.1.2 - 1)).mapM f)
  funext k
  simp only [keyTableInput, keyPowers_eq a hN, SEClosed.tableProgram_eq ht hN]

private theorem keyDataProgram_eq (a : KeyPowerInput) (ht : SE.SetupTests a.1.1) (hN : a.2.1 ≠ 0) :
    keyDataProgram a = (SE.drawLevelledKeyData (SE.params a.1.1) a.1.2 a.2.1 a.2.2).run := by
  simp only [keyDataProgram, SE.drawLevelledKeyData, seDrawRun_bind, keyExponents]
  congr 1
  funext xs
  simp only [seDrawRun_mapM, seDrawRun_map, seDrawRun_pure, keyRows_eq (a, xs) ht hN]
  rw [map_eq_bind_pure_comp]
  congr 1
  funext rows
  simp only [Function.comp_apply, combineKeyData, keyPowers_eq (a, xs) hN]

private noncomputable def finishOrdinary (a : KeyPowerInput) : ProbComp SE.LevelledKeys :=
  SE.LevelledKeyData.words (SE.params a.1.1) <$> keyDataProgram a

private theorem finishOrdinary_ppt : IsPPTOn encKeyPowerInput SE.encLevelledKeys finishOrdinary := by
  have ha := fst encKeyPowerInput encSELevelledKeyData
  let f (a : KeyPowerInput) := SE.LevelledKeyData.words (SE.params a.1.1)
  have hf : ComputableInPolyTime (fun p : KeyPowerInput × SE.LevelledKeyData => f p.1 p.2)
      (encProd encKeyPowerInput encSELevelledKeyData) SE.encLevelledKeys := by
    refine (levelledKeyData_words_polyTime.comp
      (ha.fst'.fst'.prod (snd encKeyPowerInput encSELevelledKeyData))).of_enc_eq (fun p => ?_)
    rfl
  exact keyDataProgram_ppt.map_with (f := f) hf

private noncomputable def finishWithBase (a : ℕ × ℕ) (b : Option (ℕ × ℕ)) : ProbComp SE.LevelledKeys :=
  match b with
  | none => pure .dummy
  | some base => finishOrdinary (a, base)

private theorem finishWithBase_ppt :
    IsPPTOn (encProd encKeyGenInput (encOption (encProd encNat encNat))) SE.encLevelledKeys
      (fun a => finishWithBase a.1 a.2) := by
  let eo := encOption (encProd encNat encNat)
  let ei := encProd encKeyGenInput eo
  have ha := id' (encIn := encProd ei (encProd encNat encNat))
  refine (IsPPTOn.optionElim (snd encKeyGenInput eo)
    (onNone := fun _ => pure .dummy) (onSome := fun a base => finishOrdinary (a.1, base))
    (const (encIn := ei) (encOut := SE.encLevelledKeys) SE.LevelledKeys.dummy).isPPTOn
    (finishOrdinary_ppt.preprocess (ha.fst'.fst'.prod ha.snd'))).congr (fun a => ?_)
  cases a.2 <;> rfl

private def keyFactors (a : KeyPrimeTape) : Option (ℕ × ℕ) :=
  SE.distinctPrimePair a.1.2 a.2

private noncomputable def tapeBase (a : KeyPrimeTape) : ProbComp (Option (ℕ × ℕ)) :=
  modulusAndBaseFromFactors (SE.params a.1.1.1).t (keyFactors a)

private noncomputable def finishKeyGenPassing (a : KeyPrimeTape) : ProbComp SE.LevelledKeys :=
  tapeBase a >>= finishWithBase a.1.1

private noncomputable def finishKeyGen (a : KeyPrimeTape) : ProbComp SE.LevelledKeys :=
  if SE.paramsTestsPass a.1.1.1 then finishKeyGenPassing a else pure .clear

private theorem tapeBase_ppt : IsPPTOn encKeyPrimeTape (encOption (encProd encNat encNat)) tapeBase := by
  have ha := id' (encIn := encKeyPrimeTape)
  have hlam := ha.fst'.fst'.fst'
  have ht := paramT_unary.comp (Efficiency.unary_logLam.comp hlam)
  have hf := distinctPrimePair_polyTime.comp (ha.fst'.snd'.prod ha.snd')
  refine (modulusAndBaseFromFactors_isPPTOn.preprocess (ht.prod hf)).congr (fun a => ?_)
  simp only [Function.comp_apply, tapeBase, SE.params, keyFactors]

private abbrev encBaseOutcome : Option (ℕ × ℕ) ↪ List Bool :=
  encOption (encProd encNat encNat)

private abbrev prepareBase (b : KeyPrimeTape × Option (ℕ × ℕ)) : (ℕ × ℕ) × Option (ℕ × ℕ) :=
  (b.1.1.1, b.2)

private theorem prepareBase_ppt : ComputableInPolyTime prepareBase
    (encProd encKeyPrimeTape encBaseOutcome) (encProd encKeyGenInput encBaseOutcome) := by
  let hb := id' (encIn := encProd encKeyPrimeTape encBaseOutcome)
  exact (hb.fst'.fst'.fst'.prod hb.snd').of_enc_eq (fun _ => rfl)

private theorem finishWithBaseTape_ppt :
    IsPPTOn (encProd encKeyPrimeTape encBaseOutcome) SE.encLevelledKeys
      (fun b => finishWithBase b.1.1.1 b.2) := by
  with_reducible
    exact IsPPTOn.preprocess (prepare := prepareBase) finishWithBase_ppt prepareBase_ppt

private theorem finishKeyGenPassing_ppt : IsPPTOn encKeyPrimeTape SE.encLevelledKeys finishKeyGenPassing := by
  unfold finishKeyGenPassing
  with_reducible
    exact tapeBase_ppt.bind_with (right := SE.encLevelledKeys)
      (second := fun a b => finishWithBase a.1.1 b) finishWithBaseTape_ppt

private theorem finishKeyGen_ppt : IsPPTOn encKeyPrimeTape SE.encLevelledKeys finishKeyGen := by
  have htest : ComputableInPolyTime (fun a : KeyPrimeTape => SE.paramsTestsPass a.1.1.1)
      encKeyPrimeTape encBool :=
    paramTests_at_lambda.comp (id' (encIn := encKeyPrimeTape)).fst'.fst'.fst'
  exact IsPPTOn.cond htest finishKeyGenPassing_ppt
    (const (encIn := encKeyPrimeTape) (encOut := SE.encLevelledKeys) SE.LevelledKeys.clear).isPPTOn

private noncomputable def ordinaryKeysFromBase (a : ℕ × ℕ) (b : Option (ℕ × ℕ)) :
    ProbComp SE.LevelledKeys :=
  match b with
  | none => pure .dummy
  | some (N, g) => SE.LevelledKeyData.words (SE.params a.1) <$>
      (SE.drawLevelledKeyData (SE.params a.1) a.2 N g).run

private theorem keyGen_passing_eq (P : SE.PrimeSampler) (a : ℕ × ℕ) (hp : SE.SetupTests a.1) :
    SE.keyGen P a.1 a.2 =
      SE.drawModulus P (SE.params a.1).t >>= fun pq =>
        modulusAndBaseFromFactors (SE.params a.1).t pq >>= ordinaryKeysFromBase a := by
  simp only [SE.keyGen, SE.paramsTestsPass, decide_eq_true hp, ite_true, SE.keyGenAt,
    drawModulusAndBase_eq, bind_assoc, map_bind]
  congr 1
  funext pq
  congr 1
  funext b
  cases b with
  | none => rfl
  | some pair =>
    rcases pair with ⟨N, g⟩
    simp only [Functor.map_map, ordinaryKeysFromBase, Option.map_some, Option.getD_some]

private theorem distinctPrimePair_some {p q : Option ℕ} {P Q : ℕ}
    (h : SE.distinctPrimePair p q = some (P, Q)) : p = some P ∧ q = some Q := by
  rcases p with _ | p <;> rcases q with _ | q
  · cases h
  · cases h
  · cases h
  · change (if p = q then none else some (p, q)) = some (P, Q) at h
    split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩

private theorem finishKeyGen_passing (P : SE.PrimeSampler) {a : ℕ × ℕ}
    (ht : SE.SetupTests a.1) {p q : Option ℕ}
    (hp : p ∈ (P.run (SE.params a.1).t).eval.support)
    (hq : q ∈ (P.run (SE.params a.1).t).eval.support) :
    (finishKeyGen ((a, p), q)).eval =
      (modulusAndBaseFromFactors (SE.params a.1).t (SE.distinctPrimePair p q) >>=
        ordinaryKeysFromBase a).eval := by
  simp only [finishKeyGen, finishKeyGenPassing, tapeBase, SE.paramsTestsPass, decide_eq_true ht, ite_true, keyFactors,
    ProbComp.eval_bind]
  apply PMF.bind_congr_on_support _ _ _
  intro b hb
  cases b with
  | none => rfl
  | some pair =>
    obtain ⟨N, g⟩ := pair
    have hN : N ≠ 0 := by
      rcases Option.eq_none_or_eq_some (SE.distinctPrimePair p q) with h | ⟨pq, h⟩
      · simp only [h, modulusAndBaseFromFactors, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
        cases hb
      · obtain ⟨P₀, Q₀⟩ := pq
        obtain ⟨hp₀, hq₀⟩ := distinctPrimePair_some h
        have ht₃ := (by decide : 3 ≤ 64).trans ht.t_ge
        have hP₀ := P.validOutputs _ ht₃ P₀ (hp₀ ▸ hp)
        have hQ₀ := P.validOutputs _ ht₃ Q₀ (hq₀ ▸ hq)
        exact modulusAndBaseFromFactors_pos hP₀.1.ne_zero hQ₀.1.ne_zero (h ▸ hb)
    simp only [finishWithBase, ordinaryKeysFromBase, finishOrdinary, keyDataProgram_eq (a, (N, g)) ht hN]

private theorem keyGenTape_eq (P : SE.PrimeSampler) (a : ℕ × ℕ) :
    (keyPrimeTape P a >>= finishKeyGen).eval = (SE.keyGen P a.1 a.2).eval := by
  by_cases ht : SE.SetupTests a.1
  · rw [keyGen_passing_eq P a ht]
    simp only [keyPrimeTape, keyPrimeLength_of_tests ht, SE.drawModulus, SE.drawPrimePair,
      bind_assoc, pure_bind, ProbComp.eval_bind]
    apply PMF.bind_congr_on_support _ _ _
    intro p hp
    apply PMF.bind_congr_on_support _ _ _
    intro q hq
    simpa only [ProbComp.eval_bind] using finishKeyGen_passing P ht hp hq
  · simp only [SE.keyGen, keyPrimeTape, finishKeyGen, SE.paramsTestsPass, decide_eq_false ht,
      Bool.false_eq_true, ite_false, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const]

/-- Raw KeyGen uses the uniform two-prime clock followed by a fixed strict continuation.
That continuation runs the exact base draw, draws the exponents in order, and writes each
transition and key field with the frozen encoders. -/
theorem levelledKeyGen_timed (samplerClock : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler, P.clock = samplerClock →
      TimedOn encKeyGenInput SE.encLevelledKeys (fun a => SE.keyGen P a.1 a.2)
        (fun _ : Unit => Set.univ) (fun _ a => p.eval ((a.2 + 1) * (a.1 + 1))) := by
  obtain ⟨p, hp⟩ := keyPrimeTape_bind_timed samplerClock finishKeyGen_ppt
  exact ⟨p, fun P hP => Efficiency.timedOn_congr (hp P hP) (keyGenTape_eq P)⟩

end LevelledHE.Lib.SECircuit

end
