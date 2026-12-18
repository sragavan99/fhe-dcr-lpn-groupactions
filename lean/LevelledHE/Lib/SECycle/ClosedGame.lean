module

public import LevelledHE.Lib.SECycle.Security
public import LevelledHE.Lib.SEClosed.Wrapper
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Lib.Params.Growth
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Tactic.RealizePPT

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter Encryption
open SE Lib.SESecurity Lib.SEClosed Lib.Secure ComputableInPolyTime
open Cslib.Encoding (undelimit dropDelimited)

/-- Fourth-power coverage makes the exact game domain eventual. Reuse Part I's
parameterized postprocessing for both directions of the closed view wiring. -/
theorem closedINDCPALaw_secure_iff (hs : Statements.lem_se_samplers) (ha : Statements.lem_se_admissible)
    (P : PrimeSampler) (hc : ∃ t₁, P.CoversFourthPowersFrom t₁) (hP : P.NegligibleErrors) :
    NonuniformlyIndistinguishable (fun lam => SE.closedINDCPALaw P lam false)
      (fun lam => SE.closedINDCPALaw P lam true) ↔ SE.KeyCycleCpaSecurity P := by
  let X (b : Bool) := fun lam => SE.keyCycleCpaGame P lam b
  let Y (b : Bool) := fun lam => (X b lam).map (SE.keyCycleReformat (SE.params lam).t)
  let C (b : Bool) := fun lam => SE.closedINDCPALaw P lam b
  have hd := keyCycleDefined_eventually P hc
  have hcap (b : Bool) : NonuniformlyIndistinguishable (C b) (Y b) := by
    apply nonuniformlyIndistinguishable_of_eventually_closeTo (keyCycleSamplingError_negligible P hP hd)
    filter_upwards [hd] with lam hp
    exact ⟨keyCycleSamplingError_nonneg P hp.2, closedINDCPALaw_closeTo_exact hs ha P lam hp b⟩
  have hinv (b : Bool) : ∀ᶠ lam in atTop,
      (Y b lam).map (SE.keyCycleUnformat (SE.params lam).t) = X b lam := by
    filter_upwards [hd] with lam hp
    let p := SE.params lam
    change ((X b lam).map (SE.keyCycleReformat p.t)).map (SE.keyCycleUnformat p.t) = X b lam
    rw [PMF.map_comp]
    conv_rhs => rw [← PMF.map_id (X b lam)]
    apply PMF.map_congr_on_support
    intro w hw
    have hl := length_of_mem_keyCycleGameWith hp.1 hp.2 hw
    change w.length = SE.keyCycleViewWidth p.t p.J at hl
    apply keyCycleUnformat_reformat
    rw [hl, SE.keyCycleViewWidth]
    omega
  constructor
  · intro h
    have hy : NonuniformlyIndistinguishable (Y false) (Y true) :=
      (hcap false).symm.trans (h.trans (hcap true))
    have hm := Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter hy
      polynomiallyBounded_params_t keyCycleUnformat_polyTime
    exact (nonuniformlyIndistinguishable_of_eventually_eq (hinv false)).symm.trans
      (hm.trans (nonuniformlyIndistinguishable_of_eventually_eq (hinv true)))
  · intro h
    have hy : NonuniformlyIndistinguishable (Y false) (Y true) :=
      Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter h polynomiallyBounded_params_t
        keyCycleReformat_polyTime
    exact (hcap false).trans (hy.trans (hcap true).symm)

/-- Decode the word into the framed pair expected by Part I's adaptive-bit reduction. -/
private def closedViewToFixedPair (t : ℕ) (w : List Bool) : List Bool :=
  let k := if w.headD false then w.length - 8 * t else 2
  encProd encBits encBits (w.take k, (w.drop k).take (8 * t))

private theorem closedViewToFixedPair_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => closedViewToFixedPair a.1 a.2)
      (encProd encUnary encBits) encBits := by
  have ht := fst encUnary encBits
  have hw := snd encUnary encBits
  have hct := unary_mul' (const 8) ht
  have hk := (bitsHeadDWithInput hw (const false)).ite
    (unary_sub' (length_bits.comp hw) hct) (const 2)
  exact encoding_comp ((bitsTakeWithInput hw hk).prod (bitsTakeWithInput (bitsDropWithInput hw hk) hct))

private def closedFixedPairToView (width : ℕ) (w : List Bool) : List Bool :=
  Lib.Main.padWord width (undelimit w ++ dropDelimited w)

private theorem closedFixedPairToView_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => closedFixedPairToView a.1 a.2)
      (encProd encUnary encBits) encBits := by
  have hW := fst encUnary encBits
  have hw := snd encUnary encBits
  have hcat := (ComputableInPolyTime.undelimit.comp hw).bitsAppend
    (ComputableInPolyTime.dropDelimited.comp hw)
  have hzeros := (bitsReplicate false).comp (unary_sub' hW (length_bits.comp hcat))
  exact (bitsTakeWithInput hcat hW).bitsAppend hzeros

private theorem closedViewToFixedPair_enc (P : PrimeSampler) {lam : ℕ} (ht : SE.SetupTests lam)
    {keys : SE.ClosedKeys} (hk : keys ∈ (SE.closedKeyGen P lam).eval.support)
    {ct : List Bool} (hct : ct.length = 8 * (SE.params lam).t) :
    closedViewToFixedPair (SE.params lam).t (SE.closedViewWord (SE.params lam).t (SE.params lam).J keys ct) =
      encProd encBits encBits ((encodeKeys keys).1, ct) := by
  let p := SE.params lam
  change ct.length = 8 * p.t at hct
  rcases closedKeyGen_supported P ht hk with rfl | ⟨key, hkey, rfl⟩
  · have hle : (false :: false :: ct).length ≤ SE.closedViewWidth p.t p.J := by
      simp only [List.length_cons, hct, SE.closedViewWidth, p]
      omega
    change closedViewToFixedPair p.t (Lib.Main.padWord (SE.closedViewWidth p.t p.J) (false :: false :: ct)) = _
    simp only [Lib.Main.padWord, List.take_of_length_le hle, closedViewToFixedPair, List.cons_append,
      List.headD_cons, Bool.false_eq_true, ite_false, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.take_left' hct]
    rfl
  · let pk := key.words.pk ++ key.words.evk
    have hpk : pk.length = 2 + 24 * p.t + 8 * p.t * p.J := by
      change ((SE.publicKeyWord p.t key.publicData) ++
        SE.closedEvaluationWord p.t key.publicData key.table).length = _
      simp only [List.length_append, SE.closedEvaluationWord, length_publicKeyWord,
        length_flatMap_pairWord, hkey.2.2.2.2.1]
      change 1 + 12 * p.t + (1 + 12 * p.t + 8 * p.t * p.J) = _
      omega
    have hhead : (pk ++ ct).headD false = true := rfl
    have hfull : (pk ++ ct).length = SE.closedViewWidth p.t p.J := by
      simp only [List.length_append, hpk, hct, SE.closedViewWidth]
      omega
    have hs : (pk ++ ct).length - 8 * p.t = pk.length := by
      rw [List.length_append, hct, Nat.add_sub_cancel]
    change closedViewToFixedPair p.t (Lib.Main.padWord (SE.closedViewWidth p.t p.J) (pk ++ ct)) =
      encProd encBits encBits (pk, ct)
    rw [Lib.Main.padWord, List.take_of_length_le hfull.le, ← hfull, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    simp only [closedViewToFixedPair, hhead, ite_true, hs, List.take_left, List.drop_left,
      List.take_of_length_le hct.le]

private theorem closedFixedBitView_eq_map (P : PrimeSampler) (lam : ℕ) (ht : SE.SetupTests lam) (b : Bool) :
    fixedBitView (SE.closedScheme P).keyGen (SE.closedScheme P).encrypt b lam =
      (SE.closedINDCPALaw P lam b).map (closedViewToFixedPair (SE.params lam).t) := by
  have hp : SE.paramsTestsPass lam = true := decide_eq_true ht
  have hgen : ((SE.closedScheme P).keyGen lam).eval = (SE.closedKeyGen P lam).eval.map encodeKeys :=
    ProbComp.eval_map _ _
  simp only [fixedBitView, hgen, PMF.map_comp, PMF.bind_map, Function.comp_def, SE.closedINDCPALaw,
    hp, ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  apply PMF.bind_congr_on_support
  intro keys hk
  rw [closedScheme_encrypt_on_key P hk, PMF.map]
  apply PMF.bind_congr_on_support
  intro ct hct
  exact congrArg PMF.pure (closedViewToFixedPair_enc P ht hk (length_of_mem_freshEnc ht hct)).symm

private def closedFormatWidth (lam : ℕ) : ℕ :=
  if SE.paramsTestsPass lam then SE.closedViewWidth (SE.params lam).t (SE.params lam).J else 0

private theorem polynomiallyBounded_closedFormatWidth : PolynomiallyBounded closedFormatWidth := by
  have hJ := (PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (PolynomiallyBounded.const 2))
  have ht := polynomiallyBounded_params_t
  have hb := ((PolynomiallyBounded.const 2).add ((PolynomiallyBounded.const 32).mul ht)).add
    (((PolynomiallyBounded.const 8).mul ht).mul hJ)
  apply hb.mono_of_le
  intro lam
  by_cases hg : SE.SetupTests lam
  · have hs : SE.paramsTestsPass lam = true := decide_eq_true hg
    simp only [closedFormatWidth, hs, ite_true, SE.closedViewWidth]
    have hj := hg.dictionary_budget.trans (Lib.Params.pow_clog_le_two_mul (n := lam + 2) (by omega))
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _
  · simp only [closedFormatWidth, show SE.paramsTestsPass lam = false from decide_eq_false hg,
      Bool.false_eq_true, ite_false, Nat.zero_le]

private theorem closedINDCPALaw_eq_map (P : PrimeSampler) (lam : ℕ) (ht : SE.SetupTests lam) (b : Bool) :
    SE.closedINDCPALaw P lam b = (fixedBitView (SE.closedScheme P).keyGen (SE.closedScheme P).encrypt b lam).map
      (closedFixedPairToView (closedFormatWidth lam)) := by
  have hp : SE.paramsTestsPass lam = true := decide_eq_true ht
  have hgen : ((SE.closedScheme P).keyGen lam).eval = (SE.closedKeyGen P lam).eval.map encodeKeys :=
    ProbComp.eval_map _ _
  simp only [fixedBitView, hgen, PMF.map_comp, PMF.bind_map, Function.comp_def, SE.closedINDCPALaw,
    hp, ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, closedFormatWidth]
  apply PMF.bind_congr_on_support
  intro keys hk
  rw [closedScheme_encrypt_on_key P hk, PMF.map]
  simp only [closedFixedPairToView, undelimit_encProd, dropDelimited_encProd, encBits_apply,
    SE.closedViewWord, encodeKeys, Function.comp_def]

/-- The converse of Part I's adaptive-bit reduction. A fixed chooser saves the
advice and public key and runs the given test on the framed key and ciphertext. -/
private theorem fixed_bits_of_nonuniform_indcpa
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (h : NonuniformINDCPAOn (fun _ _ _ _ => true) encBool keyGen encrypt) :
    NonuniformlyIndistinguishable (fixedBitView keyGen encrypt false) (fixedBitView keyGen encrypt true) := by
  intro advice ha A hA
  let B : AdvisedAdversaryOf Bool := {
    choose := fun a => pure ((false, true), encProd encBits encBits (a.1.2, a.2))
    guess := fun n s ct => A ((n, undelimit s), encProd encBits encBits (dropDelimited s, ct)) }
  have hB : B.IsPPT encBool := by
    constructor
    · dsimp only [B]
      unfold encAdvisedInput encAdvisedInputWith encChoiceOut
      realize_ppt
    · dsimp only [B]
      apply hA.preprocess
      unfold encGuessInput encAdvisedInput encAdvisedInputWith
      have hi := fst encUnary (encProd encBits encBits)
      have hs := (snd encUnary (encProd encBits encBits)).fst'
      have hc := (snd encUnary (encProd encBits encBits)).snd'
      exact (hi.prod (ComputableInPolyTime.undelimit.comp hs)).prod
        (encoding_comp ((ComputableInPolyTime.dropDelimited.comp hs).prod hc))
  have hg (b : Bool) (n : ℕ) :
      (game keyGen encrypt (B.withAdvice advice) b n).eval =
        distinguishingGame (fixedBitView keyGen encrypt b n) (fun w => A ((n, advice n), w)) := by
    rw [eval_game, distinguishingGame_eq_bind]
    simp only [fixedBitView, PMF.bind_bind, PMF.bind_map, Function.comp_def, AdvisedAdversaryOf.withAdvice,
      B, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk,
      ChoiceOut.state_mk, undelimit_encProd, dropDelimited_encProd, encBits_apply]
    cases b <;> rfl
  exact (h advice ha B hB).congr fun n => by
    change Game.advantage (game keyGen encrypt (B.withAdvice advice) false n).eval
      (game keyGen encrypt (B.withAdvice advice) true n).eval = _
    rw [hg false n, hg true n]

/-- The public view and wrapper's key-ciphertext pair can both be obtained by polynomial-time
reformatting with bounded unary advice. These maps also preserve the dummy view. -/
theorem closedScheme_indcpa_iff_closedINDCPALaw (P : PrimeSampler)
    (hd : ∀ᶠ lam in atTop, SE.SetupTests lam) :
    NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (SE.closedScheme P).keyGen (SE.closedScheme P).encrypt ↔
      NonuniformlyIndistinguishable (fun lam => SE.closedINDCPALaw P lam false)
        (fun lam => SE.closedINDCPALaw P lam true) := by
  let C (b : Bool) := fun lam => SE.closedINDCPALaw P lam b
  let F (b : Bool) := fixedBitView (SE.closedScheme P).keyGen (SE.closedScheme P).encrypt b
  constructor
  · intro h
    have hm := Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter
      (fixed_bits_of_nonuniform_indcpa h) polynomiallyBounded_closedFormatWidth closedFixedPairToView_polyTime
    have he (b : Bool) : ∀ᶠ lam in atTop, C b lam = (F b lam).map (closedFixedPairToView (closedFormatWidth lam)) :=
      hd.mono fun lam ht => closedINDCPALaw_eq_map P lam ht b
    exact (nonuniformlyIndistinguishable_of_eventually_eq (he false)).trans
      (hm.trans (nonuniformlyIndistinguishable_of_eventually_eq (he true)).symm)
  · intro h
    apply nonuniform_indcpa_of_fixed_bits
    have hm := Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter h
      polynomiallyBounded_params_t closedViewToFixedPair_polyTime
    have he (b : Bool) : ∀ᶠ lam in atTop, F b lam = (C b lam).map (closedViewToFixedPair (SE.params lam).t) :=
      hd.mono fun lam ht => closedFixedBitView_eq_map P lam ht b
    exact (nonuniformlyIndistinguishable_of_eventually_eq (he false)).trans
      (hm.trans (nonuniformlyIndistinguishable_of_eventually_eq (he true)).symm)

end LevelledHE.Lib.SECycle

end
