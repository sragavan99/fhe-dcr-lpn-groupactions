module

public import LevelledHE.Lib.Evidence.AcyclicCorrectness
public import LevelledHE.Defs.Amend.ClosedTiming
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.FHEKeyGenAlt.ClosedKeyGenFormat
import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Lib.FHEParserAlt.ClosedEvkParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

namespace LevelledHE.Lib.Evidence

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

noncomputable def acyclicEncryptWord (S : LevelledSetup) (lam : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  (S.closedEnc lam (.modulus (natOfBits (pk.take (4 * (S.prm lam).t)))) b).run

/-- Read the fixed-width modulus and call the strict typed encryption machine. -/
theorem acyclicEncryptWord_ppt (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn (encKeyedInput encBool) encBits (fun a =>
      acyclicEncryptWord S a.1 a.2.1 a.2.2) := by
  let tail := encProd encBits encBool
  have hn := fst encUnary tail
  have htail := snd encUnary tail
  have ht := (Efficiency.unary_t_at_lambda S htable).comp hn
  have hN := Main.natOfBits_polyTime.comp (bitsTakeWithInput htail.fst' (unary_mul' (const 4) ht))
  exact (Efficiency.isPPTOn_enc S htable).preprocess
    (hn.prod ((encPublicKey_modulus_polyTime hN).prod htail.snd'))

noncomputable def acyclicKeyWords (S : LevelledSetup) (lam : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keys ← (S.acyclicKeyGen lam).run
  pure (keys.1.2, encSecretKey keys.2)

/-- Format the public word without the monomial encryptions. -/
private theorem encAcyclicPublicKey_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ℕ × TransitionData => encAcyclicPublicKey (S.tp a.1) a.2)
      (encProd encUnary encTransitionData) encBits := by
  have hn := fst encUnary encTransitionData
  have hd := snd encUnary encTransitionData
  have hdrop := encTransitionData_mk_polyTime (encTransitionData_N_polyTime hd)
    (encTransitionData_N'_polyTime hd) (encTransitionData_A_polyTime hd)
    (encTransitionData_y_polyTime hd) (const [])
  exact (FHEKeyGenAlt.closedTransitionWord_polyTime S htable).comp (hn.prod hdrop)

private abbrev transitionOrDummy := encSum encUnit encTransitionData
private abbrev taggedTransition := FHEParserAlt.encClosedEvaluationKeySum
private abbrev encodedKeyFields :=
  encProd encPublicKey (encProd taggedTransition encSecretKey)

private def keyFields (key : ClosedKeys) : PublicKey × (Unit ⊕ Unit ⊕ TransitionData) × SecretKey :=
  (key.pk, FHEParserAlt.closedEvaluationKeyToSum key.evk, key.sk)

private theorem keyFields_polyTime : ComputableInPolyTime keyFields encClosedKeys encodedKeyFields :=
  (ComputableInDegree.of_eq (fun ⟨_, evk, _⟩ => by cases evk <;> rfl) :
    ComputableInDegree keyFields encClosedKeys encodedKeyFields 1 1).computableInPolyTime

set_option maxHeartbeats 600000 in
private theorem closedKeyProjection_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ℕ × ClosedKeys =>
      (acyclicPublicPart (S.tp a.1) a.2.pk a.2.evk, encSecretKey a.2.sk))
      (encProd encUnary encClosedKeys) (encProd encBits encBits) := by
  let input := encProd encUnary encClosedKeys
  have hn := fst encUnary encClosedKeys
  have hk := keyFields_polyTime.comp (snd encUnary encClosedKeys)
  have hpk := hk.fst'
  have hsk := encoding_comp hk.snd'.snd'
  have htag := hk.snd'.fst'
  have hnone : ComputableInPolyTime (fun a : ℕ × ClosedKeys =>
      match a.2.pk with
      | .empty => []
      | .modulus N => writeBits (4 * (S.prm a.1).t) N) input encBits := by
    let he := fst encUnary encNat
    let ht := (Efficiency.unary_t_at_lambda S htable).comp he
    let hword := Main.writeBits_polyTime (unary_mul' (const 4) ht) (snd encUnary encNat)
    refine ((encPublicKey_elim_polyTime (encP := encUnary) (encE := encBits)
      (const []) hword).comp (hn.prod hpk)).of_enc_eq ?_
    rintro ⟨lam, pk, evk, sk⟩
    cases pk <;> rfl
  have hPrep : ComputableInPolyTime
      (fun a : (ℕ × ClosedKeys) × TransitionData => (a.1.1, a.2))
      (encProd input encTransitionData) (encProd encUnary encTransitionData) :=
    (hn.comp (fst input encTransitionData)).prod (snd input encTransitionData)
  have hOrdin := (encAcyclicPublicKey_polyTime S htable).comp hPrep
  have hnoneClear := hnone.comp (fst input encUnit)
  have hright := sumElimSnd (eg := input) (ed := encBits)
    (ea := encUnit) (eb := encTransitionData)
    (left := fun a _ => match a.2.pk with
      | .empty => []
      | .modulus N => writeBits (4 * (S.prm a.1).t) N)
    (right := fun a d => encAcyclicPublicKey (S.tp a.1) d)
    hnoneClear hOrdin
  have htagged := (sumElimSnd (eg := input) (ed := encBits)
    (ea := encUnit) (eb := transitionOrDummy)
    (left := fun a _ => match a.2.pk with
      | .empty => []
      | .modulus N => writeBits (4 * (S.prm a.1).t) N)
    (right := fun a key => key.elim
      (fun _ => match a.2.pk with
        | .empty => []
        | .modulus N => writeBits (4 * (S.prm a.1).t) N)
      (fun d => encAcyclicPublicKey (S.tp a.1) d))
    hnoneClear hright).comp (id'.prod htag)
  refine (htagged.prod hsk).of_enc_eq ?_
  rintro ⟨lam, ⟨pk, evk, sk⟩⟩
  cases pk <;> cases evk <;> rfl

/-- A strict machine for the capped acyclic word KeyGen. Its output law projects the closed
draws, which allows the closed machine to supply the same joint distribution. -/
theorem acyclicKeyWords_ppt (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hgen : IsPPTOn encUnary encClosedKeys (fun lam => (S.closedKeyGen lam).run)) :
    IsPPTOn encUnary (encProd encBits encBits) (acyclicKeyWords S) := by
  refine (hgen.map_with (f := fun lam key =>
    (acyclicPublicPart (S.tp lam) key.pk key.evk, encSecretKey key.sk))
    (closedKeyProjection_polyTime S htable)).congr fun lam => ?_
  simp only [acyclicKeyWords, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    acyclicKeyGen_eq_project, PMF.bind_map, Function.comp_def]
  rfl

end LevelledHE.Lib.Evidence

end
