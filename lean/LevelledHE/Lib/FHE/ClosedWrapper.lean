module

public import LevelledHE.Lib.FHE.ClosedCircuit
public import LevelledHE.Lib.FHE.ClosedKeyFormat
public import LevelledHE.Lib.FHE.ClosedKeyShape
import LevelledHE.Sanity.Levelled
import LevelledHE.Lib.Lanes.KeyEncryption

/-! The bit-word FHE wrapper of the structured closed scheme. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Crypto Cslib.Probability

/-- The evaluation key travels in the public word. The secret word carries the two factors. -/
noncomputable def closedKeyWords (S : LevelledSetup) (n : ℕ) (keys : ClosedKeys) :
    List Bool × List Bool :=
  (encClosedPublicPart (S.tp n) (keys.pk, keys.evk), Main.secretWord S n keys.sk)

/-- On the ordinary branch the public modulus is the first block of the public word. -/
noncomputable def closedPublicOfWord (S : LevelledSetup) (n : ℕ) (word : List Bool) : PublicKey :=
  open Classical in
  if S.Tests n then .modulus (natOfBits (word.take (4 * (S.prm n).t))) else .empty

/-- The zero modulus identifies the dummy key. The clear branch has no evaluation key. -/
noncomputable def closedEvkOfWord (S : LevelledSetup) (n : ℕ) (word : List Bool) :
    ClosedEvaluationKey :=
  open Classical in
  if S.Tests n then
    let width := 4 * (S.prm n).t
    if natOfBits (word.take width) = 0 then .zero
    else .key (readClosedTransition (S.tp n) (word.drop width))
  else .empty

theorem closedKeyWords_roundtrip (S : LevelledSetup) (n : ℕ) (keys : ClosedKeys)
    (h : ClosedKeyShape S n keys) :
    let words := closedKeyWords S n keys
    closedPublicOfWord S n words.1 = keys.pk ∧
    closedEvkOfWord S n words.1 = keys.evk ∧ Main.secretOfWord S n words.2 = keys.sk := by
  classical
  cases h with
  | clear ht =>
    simp [closedPublicOfWord, closedEvkOfWord, Main.secretOfWord, ht]
  | dummy ht =>
    have hwidth : 1 ≤ (S.prm n).t := Nat.le_trans (by decide : 1 ≤ 64) ht.t_ge
    have hzero : 0 < 2 ^ (S.prm n).t := by positivity
    have hp : natOfBits ((writeBits (4 * (S.prm n).t) 0 ++ [false]).take (4 * (S.prm n).t)) = 0 := by
      rw [List.take_left' (Sanity.Levelled.length_writeBits _ _)]
      exact Sanity.Levelled.natOfBits_writeBits (by positivity)
    simp only [closedPublicOfWord, closedEvkOfWord, closedKeyWords, ite_eq_left ht]
    change PublicKey.modulus (natOfBits ((writeBits (4 * (S.prm n).t) 0 ++ [false]).take _)) =
      PublicKey.modulus 0 ∧
      (if natOfBits ((writeBits (4 * (S.prm n).t) 0 ++ [false]).take _) = 0 then _ else _) = _ ∧ _
    rw [hp, ite_eq_left rfl]
    exact ⟨rfl, rfl, Main.secretOfWord_factors S n 0 0 ht hzero hzero⟩
  | ordinary ht hp hq hN hsrc hdst hd =>
    rename_i p q d
    let width := 4 * (S.prm n).t
    let word := writeBits width (p * q) ++ encClosedTransitionData (S.tp n) d
    have ht₁ : 1 ≤ (S.prm n).t := Nat.le_trans (by decide : 1 ≤ 64) ht.t_ge
    have hNpos := Lib.Lanes.modulus_pos hN
    have hNlt := modulus_lt_four_width hN
    have htake : natOfBits (word.take width) = p * q := by
      rw [List.take_left' (Sanity.Levelled.length_writeBits _ _)]
      exact Sanity.Levelled.natOfBits_writeBits hNlt
    have hdrop : word.drop width = encClosedTransitionData (S.tp n) d :=
      List.drop_left' (Sanity.Levelled.length_writeBits _ _)
    have hparse := readClosedTransition_enc ht₁ hd (hdst.trans hsrc.symm)
    change closedPublicOfWord S n word = .modulus (p * q) ∧
      closedEvkOfWord S n word = .key d ∧ _
    rw [closedPublicOfWord, closedEvkOfWord, ite_eq_left ht, ite_eq_left ht]
    change PublicKey.modulus (natOfBits (word.take width)) = .modulus (p * q) ∧
      (if natOfBits (word.take width) = 0 then ClosedEvaluationKey.zero
        else ClosedEvaluationKey.key (readClosedTransition (S.tp n) (word.drop width))) =
        ClosedEvaluationKey.key d ∧ _
    rw [htake, ite_eq_right hNpos.ne', hdrop, hparse]
    exact ⟨rfl, rfl, Main.secretOfWord_factors S n p q ht hp hq⟩

/-- KeyGen contains the full evaluation key and has no circuit input. -/
noncomputable def closedScheme (S : LevelledSetup) : Homomorphic.Scheme where
  keyGen n := closedKeyWords S n <$> (S.closedKeyGen n).run
  encrypt n pk b := (S.closedEnc n (closedPublicOfWord S n pk) b).run
  evaluate n pk C cs := (S.closedEval n (closedEvkOfWord S n pk) ⟨C.1, closedCircuit C.2⟩ cs).run
  decrypt n sk c := S.closedDec n (Main.secretOfWord S n sk) c
  permitted _ _ := True

theorem closedScheme_encrypt_on_key (S : LevelledSetup) (n : ℕ) {keys : ClosedKeys}
    (h : ClosedKeyShape S n keys) (b : Bool) :
    (closedScheme S).encrypt n (closedKeyWords S n keys).1 b = (S.closedEnc n keys.pk b).run := by
  change (S.closedEnc n (closedPublicOfWord S n (closedKeyWords S n keys).1) b).run = _
  rw [(closedKeyWords_roundtrip S n keys h).1]

theorem closedScheme_evaluate_on_key (S : LevelledSetup) (n : ℕ) {keys : ClosedKeys}
    (h : ClosedKeyShape S n keys) (C : Σ m, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature m 1)
    (cs : List (List Bool)) :
    (closedScheme S).evaluate n (closedKeyWords S n keys).1 C cs =
      (S.closedEval n keys.evk ⟨C.1, closedCircuit C.2⟩ cs).run := by
  change (S.closedEval n (closedEvkOfWord S n (closedKeyWords S n keys).1) _ cs).run = _
  rw [(closedKeyWords_roundtrip S n keys h).2.1]

theorem closedScheme_decrypt_on_key (S : LevelledSetup) (n : ℕ) {keys : ClosedKeys}
    (h : ClosedKeyShape S n keys) (c : List Bool) :
    (closedScheme S).decrypt n (closedKeyWords S n keys).2 c = S.closedDec n keys.sk c := by
  change S.closedDec n (Main.secretOfWord S n (closedKeyWords S n keys).2) c = _
  rw [(closedKeyWords_roundtrip S n keys h).2.2]

end LevelledHE.Lib.FHE

end
