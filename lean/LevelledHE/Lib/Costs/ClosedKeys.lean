module

public import LevelledHE.Defs.Amend.ClosedTiming
public import LevelledHE.Lib.Efficiency.Timing
import LevelledHE.Lib.Efficiency.KeyGenLength
import LevelledHE.Lib.FHEKeyGenAlt.ClosedKeyGen
import LevelledHE.Lib.FHEKeyGenAlt.ClosedKeyGenFormat
import LevelledHE.Lib.FHEMachineAlt.ClosedEnc
import LevelledHE.Lib.FHEParserAlt.ClosedEvkParser
import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Proofs.lem_admissible
import LevelledHE.Proofs.lem_efficiency
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen

@[expose] public section

namespace LevelledHE.Lib.Costs

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.Efficiency Lib.EfficiencyAlt Lib.FHE

/-- Evaluation keys covered by the two closed Eval clocks. -/
def ClosedEvalKeySupported (S : LevelledSetup) (lam : ℕ) (evk : ClosedEvaluationKey) : Prop :=
  (∃ keys ∈ (ProbComp.eval (S.closedKeyGen lam).run).support, keys.evk = evk) ∨
  ∃ d, evk = .key d ∧ S.Tests lam ∧ d.WellFormed (S.tp lam) ∧ d.N' = d.N

theorem closedEvalKeySupported_cases (S : LevelledSetup) {lam : ℕ} {evk : ClosedEvaluationKey}
    (h : ClosedEvalKeySupported S lam evk) :
    evk = .empty ∨ evk = .zero ∨
      ∃ d, evk = .key d ∧ S.Tests lam ∧ d.WellFormed (S.tp lam) ∧ d.N' = d.N := by
  rcases h with ⟨keys, hk, rfl⟩ | h
  · cases closedKeyShape_of_mem lem_admissible S lam hk with
    | clear _ => exact Or.inl rfl
    | dummy _ => exact Or.inr (Or.inl rfl)
    | ordinary ht _ _ _ hsrc hdst hd => exact Or.inr (Or.inr ⟨_, rfl, ht, hd, hdst.trans hsrc.symm⟩)
  · exact Or.inr (Or.inr h)

theorem exists_polynomial_encClosedEvalKey_length_le (S : LevelledSetup) :
    ∃ p : Polynomial ℕ, ∀ lam evk, ClosedEvalKeySupported S lam evk →
      (encClosedEvalKey evk).length ≤ p.eval lam := by
  obtain ⟨p, hp⟩ := exists_polynomial_encTransitionData_wellFormed_length_le lem_admissible S
  refine ⟨p + Polynomial.C 2, fun lam evk he => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  rcases closedEvalKeySupported_cases S he with rfl | rfl | ⟨d, rfl, ht, hd, _⟩
  · change 1 ≤ _
    omega
  · change 2 ≤ _
    omega
  · change (encTransitionData d).length + 2 ≤ _
    exact Nat.add_le_add_right (hp lam d ht hd) 2

/-- Format valid public data in the fixed-width paper encoding, whose length is polynomial
because the tagged binary transition input has polynomial length. -/
theorem exists_polynomial_closedEvaluationKey_length_le (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ∃ p : Polynomial ℕ, ∀ lam evk, ClosedEvalKeySupported S lam evk →
      (encClosedEvaluationKey (S.tp lam) evk).length ≤ p.eval lam := by
  obtain ⟨q, hq⟩ := (Lib.FHEKeyGenAlt.closedTransitionWord_polyTime S htable).polyBounded_length.exists_polynomial
  obtain ⟨r, hr⟩ := exists_polynomial_encTransitionData_wellFormed_length_le lem_admissible S
  let p := q.comp (Polynomial.C 2 * Polynomial.X + 1 + r) + 1
  refine ⟨p, fun lam evk he => ?_⟩
  simp only [p, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  rcases closedEvalKeySupported_cases S he with rfl | rfl | ⟨d, rfl, ht, hd, _⟩
  · simp only [encClosedEvaluationKey, List.length_nil, Nat.zero_le]
  · change 1 ≤ _
    omega
  · have hlen : (encProd encUnary encTransitionData (lam, d)).length ≤ 2 * lam + 1 + r.eval lam := by
      simp only [Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
      exact Nat.add_le_add_left (hr lam d ht hd) _
    exact ((hq (lam, d)).trans (Polynomial.eval_mono q hlen)).trans (Nat.le_succ _)

private abbrev EncInput := ℕ × PublicKey × Bool

set_option maxRecDepth 2048 in
/-- The frozen closed encryption law is ordinary typed encryption at a generated modulus. -/
theorem closedEnc_timedOn (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ∃ p : Polynomial ℕ, TimedOn encEncInput encBits
      (fun a : ℕ × PublicKey × Bool => (S.closedEnc a.1 a.2.1 a.2.2).run)
      (fun _ : Unit => {a | ∃ keys ∈ (ProbComp.eval (S.closedKeyGen a.1).run).support,
        keys.pk = a.2.1}) (fun _ a => p.eval a.1) := by
  apply timedOn_of_isPPTOn (isPPTOn_enc S htable)
  let b (lam : ℕ) := 16 * (lam + 4 * (S.prm lam).t + 1)
  let c := PolynomiallyBounded.const
  have hb : PolynomiallyBounded b :=
    (c 16).mul ((PolynomiallyBounded.id.add ((c 4).mul (polynomiallyBounded_t S))).add (c 1))
  obtain ⟨p, hp⟩ := (PolyBounded.of_polynomiallyBounded id hb).exists_polynomial
  refine ⟨p, fun _ a ha => ?_⟩
  suffices h : (encEncInput a).length ≤ b a.1 from h.trans (hp a.1)
  obtain ⟨lam, pk, bit⟩ := a
  obtain ⟨keys, hk, rfl⟩ := ha
  change (encEncInput (lam, keys.pk, bit)).length ≤ b lam
  have hunit : (encUnit ()).length = 0 := rfl
  cases closedKeyShape_of_mem lem_admissible S lam hk with
  | clear _ => enc_len [encEncInput, encPublicKey_apply, encPublicKey_toSum, b]
  | dummy _ =>
    have hzero : (encNat 0).length = 0 := rfl
    enc_len [encEncInput, encPublicKey_apply, encPublicKey_toSum, b]
  | @ordinary p q d _ _ _ hN _ _ _ =>
    have hlen : (encNat (p * q)).length ≤ 4 * (S.prm lam).t :=
      (length_encNat_eq_size _).trans_le (Nat.size_le.mpr (modulus_lt_four_width hN))
    enc_len [encEncInput, encPublicKey_apply, encPublicKey_toSum, b]

private abbrev WordPair := List Bool × List Bool
private abbrev encWordPair : WordPair ↪ List Bool := encProd encBits encBits

private noncomputable def decodeClosedKeys (S : LevelledSetup) (lam : ℕ) (words : WordPair) :
    ClosedKeys :=
  ⟨closedPublicOfWord S lam words.1, closedEvkOfWord S lam words.1,
    Main.secretOfWord S lam words.2⟩

private theorem decodeClosedKeys_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) (hθ : 1 ≤ S.theta)
    {p : Polynomial ℕ} (hp : S.EfficiencyBounds p) :
    ComputableInPolyTime (fun a : ℕ × WordPair => decodeClosedKeys S a.1 a.2)
      (encProd encUnary encWordPair) encClosedKeys := by
  have hl := fst encUnary encWordPair
  have hw := snd encUnary encWordPair
  have hpub := hl.prod hw.fst'
  have hpk := (Lib.FHEMachineAlt.closedPublicOfWord_polyTime S htable).comp hpub
  have hparsed := (Lib.FHEParserAlt.closedEvkOfWord_polyTime S htable lem_admissible).comp hpub
  have heq (evk : ClosedEvaluationKey) :
      Lib.FHEParserAlt.encClosedEvaluationKey evk = encClosedEvalKey evk := by
    cases evk <;> rfl
  have hev := hparsed.of_enc_eq (fun a => (heq (closedEvkOfWord S a.1 a.2.1)).symm)
  have hsk := (Lib.Main.secret_of_word_polyTime S p hp hθ).comp (hl.prod hw.snd')
  exact (hpk.prod (hev.prod hsk)).of_enc_eq (fun _ => rfl)

/-- FHE wrapper KeyGen and its key parser together realize the structured capped key law. -/
theorem closedKeyGen_timedOn (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hθ : 1 ≤ S.theta) {p : Polynomial ℕ} (hp : S.EfficiencyBounds p) :
    ∃ q : Polynomial ℕ, TimedOn encUnary encClosedKeys (fun lam => (S.closedKeyGen lam).run)
      (fun _ : Unit => Set.univ) (fun _ lam => q.eval lam) := by
  obtain ⟨transition, htransition, hlaw⟩ := efficiency_keyGen_transition S
    (zero_le_one.trans hθ) htable
  have hword := Lib.FHEKeyGenAlt.isPPTOn_closedKeyGen S htable htransition hlaw
  have hdecoded := hword.map_with (f := decodeClosedKeys S) (decodeClosedKeys_polyTime S htable hθ hp)
  refine timedOn_of_isPPTOn (hdecoded.congr ?_)
    ⟨Polynomial.X, fun _ v _ => by simp [encUnary_apply]⟩
  intro lam
  simp only [closedScheme, Functor.map_map, ProbComp.eval_map]
  let law := (S.closedKeyGen lam).run.eval
  change law.map (decodeClosedKeys S lam ∘ closedKeyWords S lam) = law
  refine (PMF.map_congr_on_support law _ id ?_).trans (PMF.map_id law)
  intro keys hk
  have he := closedKeyWords_roundtrip S lam keys (closedKeyShape_of_mem lem_admissible S lam hk)
  change decodeClosedKeys S lam (closedKeyWords S lam keys) = keys
  obtain ⟨hpk, hev, hsk⟩ := he
  cases keys
  simp only [decodeClosedKeys, ClosedKeys.mk.injEq]
  exact ⟨hpk, hev, hsk⟩

end LevelledHE.Lib.Costs

end
