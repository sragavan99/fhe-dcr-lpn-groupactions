module

public import LevelledHE.Lib.Evidence.AcyclicWidths
public import LevelledHE.Lib.Evidence.AcyclicSecurity
public import LevelledHE.Statements.lem_paillier_hybrid
public import LevelledHE.Proofs.lem_hardwire
import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Lib.Lanes.KeyEncryption
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Security.PaillierStepPrimes
import LevelledHE.Lib.SecureAlt.ExactSamplers
import LevelledHE.Sanity.Amend.Acyclic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.Evidence

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime Security
open scoped NNReal

/-- For product laws with the same finite auxiliary marginal, select one supported auxiliary
word whose fixed test gap bounds the original advantage. -/
theorem exists_hardwired_advantage {Z W W' : Type} [Fintype Z] (p : PMF Z) (q : PMF W)
    (q' : PMF W') (A : List Bool → ProbComp Bool) (g : Z → W → List Bool)
    (g' : Z → W' → List Bool) :
    ∃ z ∈ p.support,
      Game.advantage (distinguishingGame (p.bind fun z => q.map (g z)) A)
        (distinguishingGame (p.bind fun z => q'.map (g' z)) A) ≤
      Game.advantage (distinguishingGame (q.map (g z)) A)
        (distinguishingGame (q'.map (g' z)) A) := by
  obtain ⟨hmean, z, hz, _, hle⟩ := lem_hardwire Z W W' p q q' A g g'
  refine ⟨z, hz, NNReal.coe_le_coe.mp ?_⟩
  rw [Game.coe_advantage, Game.coe_advantage, hmean]
  exact hle

private noncomputable def paillierAuxLaw (S : LevelledSetup) (lam : ℕ) :
    PMF (BoundedWord (acyclicFieldsWidthBound S lam)) :=
  let rs := rList (S.tp lam)
  (drawAcyclicRows (S.prm lam) (fun _ => false) rs rs.length).exactEval.map
    (fun rows => toBoundedWord (acyclicFieldsWidthBound S lam) (acyclicFieldsWord rs rows))

private noncomputable def challengeLaw (t : ℕ) (b kept : Bool) : PMF (ℕ × ℕ) :=
  (dcrModulusLaw t).bind fun m =>
    (if kept then drawCleanBit t m.modulus b else drawUnit t m.modulus).exactEval.map
      (fun c => (m.modulus, c))

private def replayChallenge (t : ℕ) (aux : List Bool) (w : ℕ × ℕ) : List Bool :=
  writeBits (4 * t) w.1 ++ aux ++ writeBits (4 * t) w.2

/-- With all masked vectors replaced, the word of field pairs is independent of the modulus
and the clean or uniform challenge. -/
private theorem acyclicGame_eq_paillier_product (hs : Statements.lem_samplers)
    (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam) (b kept : Bool) :
    S.acyclicGame lam ((rList (S.tp lam)).length + (!kept).toNat) b =
      (paillierAuxLaw S lam).bind (fun aux => (challengeLaw (S.prm lam).t b kept).map
        (replayChallenge (S.prm lam).t aux.val)) := by
  let P := S.prm lam
  let rs := rList (S.tp lam)
  let rowsLaw := (drawAcyclicRows P (fun _ => false) rs rs.length).exactEval
  have hlen : rs.length ≤ rs.length + (!kept).toNat := Nat.le_add_right _ _
  have hcut N : (if rs.length < rs.length + (!kept).toNat then
      drawUnit P.t N else drawCleanBit P.t N b) =
      (if kept then drawCleanBit P.t N b else drawUnit P.t N) := by
    cases kept <;> simp
  rw [Sanity.Amend.Acyclic.passing_exact_game _ _ _ _ ht]
  have hrowLaw N : (drawAcyclicHybrid P N b (rs.length + (!kept).toNat)).exactEval =
      rowsLaw.bind (fun rows =>
        (if kept then drawCleanBit P.t N b else drawUnit P.t N).exactEval.map
          (fun c => replayChallenge P.t (acyclicFieldsWord rs rows) (N, c))) := by
    rw [exactEval_drawAcyclicHybrid_eq_rows]
    change (drawAcyclicRows P _ rs (rs.length + (!kept).toNat)).exactEval.bind
      (fun rows =>
        (if rs.length < rs.length + (!kept).toNat then drawUnit P.t N
          else drawCleanBit P.t N b).exactEval.map _) = _
    rw [drawAcyclicRows_eq_of_length_le P _ (fun _ => false) rs hlen, hcut]
    rfl
  change (dcrModulusLaw P.t).bind (fun m => (drawAcyclicHybrid P m.modulus b
      (rs.length + (!kept).toNat)).exactEval) = _
  simp only [hrowLaw, challengeLaw, paillierAuxLaw, PMF.bind_map, PMF.map_bind,
    PMF.map_comp, Function.comp_def]
  rw [PMF.bind_comm]
  apply PMF.bind_congr_on_support
  intro rows hrows
  have hw : (acyclicFieldsWord (rList (S.tp lam)) rows).length ≤ acyclicFieldsWidthBound S lam :=
    acyclicFieldsWord_length_le_of_mem hs S lam ht (fun _ => false) rs rs.length
      (fun _ hr => hr) hrows
  rw [toBoundedWord_val_of_le hw]

/-- The simulator keeps the selected field word in advice and computes the clean plaintext
from the supplied modulus. -/
private def acyclicPaillierSim (b : Bool) (a : (ℕ × List Bool) × List Bool) :
    ProbComp (List Bool × ℕ) :=
  pure (a.1.2, if b then Decoder.nat.decode a.2 / 2 else 0)

private theorem acyclicPaillierSim_ppt (b : Bool) :
    IsPPTOn encAdvisedInput (encProd encBits encNat) (acyclicPaillierSim b) := by
  let header := encProd encUnary encBits
  have haux := (fst header encBits).snd'
  have hdiv := binary_div' (Decoder.nat.computableInPolyTime.comp (snd header encBits)) (const 2)
  cases b
  · exact (haux.prod (const 0)).isPPTOn
  · exact (haux.prod hdiv).isPPTOn

private theorem paillierLaw_replay (hs : Statements.lem_samplers) (S : LevelledSetup)
    (n : ℕ) (ht : S.Tests n) (b kept : Bool) (aux : List Bool) (A B : List Bool → ProbComp Bool)
    (hB : ∀ N c, B (encPaillierInput (N, aux, c)) =
      A (replayChallenge (S.prm n).t aux (N, c))) :
    distinguishingGame ((challengeLaw (S.prm n).t b kept).map (replayChallenge (S.prm n).t aux)) A =
      distinguishingGame (if kept then paillierRealWord (S.prm n).t
        (fun N => (acyclicPaillierSim b ((n, aux), encNat N)).eval)
        else paillierRandomWord (S.prm n).t
          (fun N => (acyclicPaillierSim b ((n, aux), encNat N)).eval)) B := by
  simp only [challengeLaw, PMF.map_bind, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hmod m (hm : m ∈ (dcrModulusLaw (S.prm n).t).support) :
      IsModulus (S.prm n).t m.modulus :=
    isModulus_of_mem_dcrModulusLaw hs ht.t_ge hm
  cases kept <;>
    simp only [Bool.false_eq_true, ↓reduceIte, paillierRandomWord, paillierRealWord,
      acyclicPaillierSim, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Decoder.decode_enc,
      PMF.bind_map, Function.comp_def, hB] <;>
    apply PMF.bind_congr_on_support <;>
    intro m hm <;>
    let _ : NeZero (m.modulus ^ 2) := ⟨pow_ne_zero _ (Lib.Lanes.modulus_pos (hmod m hm)).ne'⟩
  · rw [SecureAlt.exactEval_drawUnit_eq_uniform hs _ _ (hmod m hm), PMF.bind_map]
    rfl
  · rw [drawCleanBit, SecureAlt.exactEval_drawEncrypt_eq_uniform hs _ _ (hmod m hm), PMF.bind_map]
    cases b <;> rfl

private theorem exists_paillier_replay_test (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    {D : (ℕ × List Bool) × List Bool → ProbComp Bool} (hD : IsPPTOn encAdvisedInput encBool D) :
    ∃ B : (ℕ × List Bool) × List Bool → ProbComp Bool,
      IsPPTOn encAdvisedInput encBool B ∧ ∀ n adv N aux c,
        B ((n, adv), encPaillierInput (N, aux, c)) =
          D ((n, adv), replayChallenge (S.prm n).t aux (N, c)) := by
  let header := encProd encUnary encBits
  let challenge := encPaillierInput
  have hheader := fst header challenge
  have hchallenge := snd header challenge
  have hn := hheader.fst'
  have hw := unary_mul' (const 4) ((Efficiency.unary_t_at_lambda S htable).comp hn)
  have hmod := Main.writeBits_polyTime hw hchallenge.fst'
  have hct := Main.writeBits_polyTime hw hchallenge.snd'.snd'
  let replay (a : (ℕ × List Bool) × (ℕ × List Bool × ℕ)) : ProbComp Bool :=
    D (a.1, replayChallenge (S.prm a.1.1).t a.2.2.1 (a.2.1, a.2.2.2))
  have hp : IsPPTOn (encProd header challenge) encBool replay :=
    hD.preprocess (hheader.prod (bitsAppend (bitsAppend hmod hchallenge.snd'.fst') hct))
  obtain ⟨B, hB, heq⟩ := hp.exists_bool_factor (words := encAdvisedInput)
    (toWords := fun a => (a.1, encPaillierInput a.2)) (fun _ => rfl)
  exact ⟨B, hB, fun n adv N aux c => (heq ((n, adv), N, aux, c)).symm⟩

private theorem acyclic_paillier_step_bit (hs : Statements.lem_samplers)
    (hPai : Statements.lem_paillier_hybrid)
    {εD δ εL : ℝ} (S : LevelledSetup) (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (hεD : 0 < εD) (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (D : (ℕ × List Bool) × List Bool → ProbComp Bool) (hD : IsPPTOn encAdvisedInput encBool D)
    (advice : ℕ → List Bool) (hadv : PolynomiallyBounded (fun lam => (advice lam).length))
    (hDCR : DCRAssumption εD) (b : Bool) :
    ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, S.Tests lam →
      (acyclicStepGap S D advice lam (rList (S.tp lam)).length b : ℝ) ≤
        (2 : ℝ) ^ (-dcrExponent εD (S.prm lam).t) := by
  let test n w := D ((n, advice n), w)
  have hselect n : ∃ z : BoundedWord (acyclicFieldsWidthBound S n),
      Game.advantage
        (distinguishingGame ((paillierAuxLaw S n).bind fun aux =>
          (challengeLaw (S.prm n).t b true).map (replayChallenge (S.prm n).t aux.val)) (test n))
        (distinguishingGame ((paillierAuxLaw S n).bind fun aux =>
          (challengeLaw (S.prm n).t b false).map (replayChallenge (S.prm n).t aux.val)) (test n)) ≤
      Game.advantage
        (distinguishingGame ((challengeLaw (S.prm n).t b true).map
          (replayChallenge (S.prm n).t z.val)) (test n))
        (distinguishingGame ((challengeLaw (S.prm n).t b false).map
          (replayChallenge (S.prm n).t z.val)) (test n)) := by
    obtain ⟨z, _, hz⟩ := exists_hardwired_advantage (paillierAuxLaw S n)
      (challengeLaw (S.prm n).t b true) (challengeLaw (S.prm n).t b false) (test n)
      (fun aux => replayChallenge (S.prm n).t aux.val) (fun aux => replayChallenge (S.prm n).t aux.val)
    exact ⟨z, hz⟩
  choose selected hselected using hselect
  let simAdvice n := (selected n).val
  have hsimAdvice : PolynomiallyBounded (fun n => (simAdvice n).length) :=
    (acyclicFieldsWidthBound_poly S).mono_of_le (fun n => (selected n).property)
  obtain ⟨A, hA, hReplay⟩ := exists_paillier_replay_test S htable hD
  obtain ⟨n₀, hbound⟩ := hPai εD S.alpha S.theta S.delta' hεD hDCR ht.one_lt_theta_mul_eps
    (acyclicPaillierSim b) (acyclicPaillierSim_ppt b) simAdvice hsimAdvice A hA advice hadv
  refine ⟨n₀, fun n hn ht' => ?_⟩
  have hReal := acyclicGame_eq_paillier_product hs S n ht' b true
  have hRand := acyclicGame_eq_paillier_product hs S n ht' b false
  simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero] at hReal
  simp only [Bool.not_false, Bool.toNat_true] at hRand
  unfold acyclicStepGap
  rw [hReal, hRand]
  apply (NNReal.coe_le_coe.mpr (hselected n)).trans
  have hgame kept := paillierLaw_replay hs S n ht' b kept (simAdvice n)
    (test n) (fun w => A ((n, advice n), w)) (fun N c => hReplay n (advice n) N (simAdvice n) c)
  rw [hgame true, hgame false]
  simpa only [↓reduceIte, Bool.false_eq_true, LevelledSetup.prm] using hbound n hn

/-- The final Paillier replacement has the stated DCR bound at both challenge bits. -/
theorem acyclic_paillier_step (hs : Statements.lem_samplers) (hPai : Statements.lem_paillier_hybrid)
    {εD δ εL : ℝ} (S : LevelledSetup) (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (hεD : 0 < εD) (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (D : (ℕ × List Bool) × List Bool → ProbComp Bool) (hD : IsPPTOn encAdvisedInput encBool D)
    (advice : ℕ → List Bool) (hadv : PolynomiallyBounded (fun lam => (advice lam).length))
    (hDCR : DCRAssumption εD) :
    ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, S.Tests lam → ∀ b,
      (acyclicStepGap S D advice lam (rList (S.tp lam)).length b : ℝ) ≤
        (2 : ℝ) ^ (-dcrExponent εD (S.prm lam).t) := by
  obtain ⟨n₀, h₀⟩ := acyclic_paillier_step_bit hs hPai S ht hεD htable D hD advice hadv hDCR false
  obtain ⟨n₁, h₁⟩ := acyclic_paillier_step_bit hs hPai S ht hεD htable D hD advice hadv hDCR true
  refine ⟨max n₀ n₁, fun n hn h b => ?_⟩
  cases b
  · exact h₀ n ((le_max_left _ _).trans hn) h
  · exact h₁ n ((le_max_right _ _).trans hn) h

end LevelledHE.Lib.Evidence

end
