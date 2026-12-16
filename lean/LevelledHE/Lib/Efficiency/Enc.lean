module

public import LevelledHE.Lib.Efficiency.EncryptionMachine
public import LevelledHE.Lib.Efficiency.Timing
import LevelledHE.Lib.Efficiency.KeyGenLengthSupport
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PolyTime

/-! The scheme's encryption machine on all typed public keys.
Adapted from the first version's `Lib/Efficiency/Enc.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

theorem polyTime_writeBits {α : Type} {ei : α ↪ List Bool} {width value : α → ℕ}
    (hw : ComputableInPolyTime width ei encUnary) (hv : ComputableInPolyTime value ei encNat) :
    ComputableInPolyTime (fun a => writeBits (width a) (value a)) ei encBits := by
  simpa only [writeBits, ← BitString.lowBits_eq_ofFn] using ComputableInPolyTime.bitsLow hw hv

private def pkModulus : PublicKey → ℕ
  | .empty => 0
  | .modulus M => M

private theorem polyTime_pkModulus : ComputableInPolyTime pkModulus encPublicKey encNat := by
  let eu := encUnit
  have h := encPublicKey_elim_polyTime (encP := eu) (encE := encNat)
    (ComputableInPolyTime.const (encIn := encProd eu encUnit) 0)
    (ComputableInPolyTime.snd eu encNat)
  exact (h.comp ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id')).of_enc_eq
    (fun p => by cases p <;> rfl)

private noncomputable def encOrdinary (a : ℕ × ℕ × Bool) : ProbComp (List Bool) :=
  if a.2.1 = 0 then pure (List.replicate (4 * a.1) false)
  else writeBits (4 * a.1) <$> (drawCleanBit a.1 a.2.1 a.2.2).run

private theorem isPPTOn_encOrdinary :
    IsPPTOn (encProd encUnary (encProd encNat encBool)) encBits encOrdinary := by
  let ei := encProd encUnary (encProd encNat encBool)
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ × Bool => 4 * p.1) ei encUnary :=
    ComputableInPolyTime.unary_mul' (.const 4) (.fst encUnary _)
  have hpost : ComputableInPolyTime (fun p : (ℕ × ℕ × Bool) × ℕ => writeBits (4 * p.1.1) p.2)
      (encProd ei encNat) encBits :=
    polyTime_writeBits (ht.comp (.fst ei encNat)) (.snd ei encNat)
  have hreal := isPPTOn_drawCleanBit.map_with
    (f := fun (a : ℕ × ℕ × Bool) => writeBits (4 * a.1)) hpost
  have hzero : ComputableInPolyTime (fun a : ℕ × ℕ × Bool => decide (a.2.1 = 0)) ei encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encNat encBool).comp (.snd encUnary _)) (.const 0)
  have hdummy := (ComputableInPolyTime.bitsReplicate false).comp ht
  exact IsPPTOn.ite (condition := fun a : ℕ × ℕ × Bool => a.2.1 = 0) hzero hdummy.isPPTOn hreal

private noncomputable def prepareEnc (S : LevelledSetup) (a : ℕ × PublicKey × Bool) : ℕ × ℕ × Bool :=
  ((S.prm a.1).t, pkModulus a.2.1, a.2.2)

private theorem prep_enc_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (prepareEnc S) encEncInput (encProd encUnary (encProd encNat encBool)) :=
  let tail := encProd encPublicKey encBool
  let ht := (unary_t_at_lambda S htable).comp (ComputableInPolyTime.fst encUnary tail)
  let hlast := ComputableInPolyTime.snd encUnary tail
  let hM := polyTime_pkModulus.comp ((ComputableInPolyTime.fst encPublicKey encBool).comp hlast)
  let hb := (ComputableInPolyTime.snd encPublicKey encBool).comp hlast
  ht.prod (hM.prod hb)

/-- The verdict controls the clear branch. On the ordinary branch a missing or zero public
modulus yields the prescribed zero word. -/
theorem isPPTOn_enc (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn encEncInput encBits (fun a : ℕ × PublicKey × Bool => (S.enc a.1 a.2.1 a.2.2).run) := by
  classical
  let tail := encProd encPublicKey encBool
  let hlam := ComputableInPolyTime.fst encUnary tail
  let hb := (ComputableInPolyTime.snd encPublicKey encBool).comp (ComputableInPolyTime.snd encUnary tail)
  have hbranch := encParamTable_testsPass_polyTime (htable.comp hlam)
  have hclear : ComputableInPolyTime (fun p : ℕ × PublicKey × Bool => [p.2.2])
      encEncInput encBits := ComputableInPolyTime.bitsCons hb (.const [])
  have h := IsPPTOn.cond (condition := fun a : ℕ × PublicKey × Bool => (S.paramTable a.1).testsPass)
    hbranch (isPPTOn_encOrdinary.preprocess (prepare := prepareEnc S) (prep_enc_polyTime S htable))
    hclear.isPPTOn
  refine h.congr fun ⟨lam, pk, b⟩ => ?_
  change ProbComp.eval (if (S.paramTable lam).testsPass then encOrdinary (prepareEnc S (lam, pk, b))
    else pure [b]) = ProbComp.eval (S.enc lam pk b).run
  by_cases hT : S.Tests lam
  · have ht : (S.paramTable lam).testsPass = true := by
      change decide (S.Tests lam) = true
      exact decide_eq_true hT
    cases pk with
    | empty =>
      simp only [ht, ite_true, LevelledSetup.enc, hT, encOrdinary, prepareEnc, pkModulus, drawRun_pure]
    | modulus M =>
      by_cases hM : M = 0
      · subst M
        simp only [ht, ite_true, LevelledSetup.enc, hT, encOrdinary, prepareEnc, pkModulus, drawRun_pure]
      · simp only [ht, ite_true, LevelledSetup.enc, hT, encOrdinary, prepareEnc, pkModulus, hM,
          ite_false, drawRun_map]
  · have ht : (S.paramTable lam).testsPass = false := by
      change decide (S.Tests lam) = false
      exact decide_eq_false hT
    simp only [ht, Bool.false_eq_true, ite_false, LevelledSetup.enc, hT, drawRun_pure]

private theorem length_encEncInput_bound (S : LevelledSetup) (L : ℕ)
    (a : ℕ × PublicKey × Bool) (ha : a ∈ S.EncSupported L) :
    (encEncInput a).length ≤ 16 * (a.1 + 2 * (S.prm a.1).t + 1) := by
  obtain ⟨lam, pk, b⟩ := a
  obtain ⟨keys, hk, rfl⟩ := ha
  rcases (public_secret_key_bounds_of_mem_keyGen hk).1 with he | ⟨M, he, hM⟩
  · rw [he]
    have hunit : (encUnit ()).length = 0 := rfl
    enc_len [encEncInput, encPublicKey_apply, encPublicKey_toSum]
  · rw [he]
    have hlen : (encNat M).length ≤ 2 * (S.prm lam).t :=
      (length_encNat_eq_size M).trans_le (Nat.size_le.mpr hM)
    enc_len [encEncInput, encPublicKey_apply, encPublicKey_toSum]

/-- The exact encryption machine meets one polynomial schedule on all outputs of KeyGen. -/
theorem exists_timedOn_enc (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ∃ p : Polynomial ℕ,
      TimedOn encEncInput encBits (fun a : ℕ × PublicKey × Bool => (S.enc a.1 a.2.1 a.2.2).run)
        S.EncSupported (fun _ a => p.eval a.1) := by
  apply timedOn_of_isPPTOn (isPPTOn_enc S htable)
  let bound (lam : ℕ) := 16 * (lam + 2 * (S.prm lam).t + 1)
  let c := PolynomiallyBounded.const
  have hb : PolynomiallyBounded bound :=
    (c 16).mul ((PolynomiallyBounded.id.add ((c 2).mul (polynomiallyBounded_t S))).add (c 1))
  obtain ⟨p, hp⟩ := (PolyBounded.of_polynomiallyBounded id hb).exists_polynomial
  exact ⟨p, fun L a ha => (length_encEncInput_bound S L a ha).trans (hp a.1)⟩

end LevelledHE.Lib.Efficiency

end
