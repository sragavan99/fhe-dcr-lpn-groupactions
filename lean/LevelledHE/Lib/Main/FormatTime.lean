module

public import LevelledHE.Lib.Main.Clock
public import LevelledHE.Lib.MainAlt.PublicKeyParser
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-! Polynomial-time parameter and bit-word operations shared by the D6 algorithms. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

/-- The parameter-table certificate, composed with the base-two ceiling logarithm. -/
theorem parameter_table_polyTime (S : LevelledSetup) (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) :
    ComputableInPolyTime S.paramTable encUnary encParamTable := by
  obtain ⟨f, hf, T, space, hcomp, hT⟩ := hp.1
  let bound x := (p.sum fun _ c => c) * (x + 1) ^ p.natDegree
  have hb : PolynomiallyBounded bound := by dsimp only [bound]; fun_prop
  have hcomp' := hcomp.mono (t' := fun n => bound (encUnary n).length) (s' := space)
    (fun n => by
      rw [encUnary_apply, List.length_replicate]
      exact (hT () n (Set.mem_univ n)).trans (eval_le_poly_envelope p le_rfl)) (fun _ => le_rfl)
  have hg := hcomp'.computableInPolyTime hb
  have hlog : ComputableInPolyTime logLam encUnary encUnary :=
    (unary_clog_const 2).comp (unary_add' id' (const 2))
  exact (hg.comp hlog).of_enc_eq (fun n => congrArg encParamTable (hf n).symm)

/-- Decide the setup branch on the wrapper's security parameter. -/
theorem tests_polyTime (S : LevelledSetup) (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) :
    open Classical in ComputableInPolyTime (fun n => decide (S.Tests n)) encUnary encBool :=
  encParamTable_testsPass_polyTime (parameter_table_polyTime S p hp)

/-- The two factors of a secret key can be written within the live ciphertext width. -/
theorem secretWidth_le_ciphertextWidth (S : LevelledSetup) (n : ℕ) :
    secretWidth S n ≤ ciphertextWidth S n := by
  classical
  have h := freshWidth_le_ciphertextWidth S n
  by_cases ht : S.Tests n
  · simp only [freshWidth, secretWidth, ite_eq_left ht] at h ⊢
    omega
  · simp [secretWidth, ciphertextWidth, ht]

/-- A polynomial bound on a binary output's value permits writing it in unary. -/
theorem toUnary_of_poly (f : ℕ → ℕ) (hf : ComputableInPolyTime f encUnary encNat)
    (hb : PolynomiallyBounded f) : ComputableInPolyTime f encUnary encUnary := by
  obtain ⟨c, d, h⟩ := polynomiallyBounded_iff_le.mp hb
  exact binary_to_unary_bounded hf
    (unary_mul' (const c) ((unary_pow d).comp (unary_add' id' (const 1)))) h

/-- The live ciphertext width is computable in polynomial time, with unary output. -/
theorem ciphertextWidth_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (ciphertextWidth S) encUnary encUnary := by
  classical
  have hT := parameter_table_polyTime S p hp
  have ht := encParamTable_t_polyTime hT
  have hν := encParamTable_nu_polyTime hT
  have hb := ite' (encParamTable_testsPass_polyTime hT)
    (binary_mul.comp ((binary_mul.comp ((const 4).prod ht)).prod hν)) (const 1)
  refine toUnary_of_poly _ (hb.of_enc_eq fun n => ?_) (ciphertextWidth_polyBounded S hθ)
  by_cases ht : S.Tests n <;> simp [ciphertextWidth, LevelledSetup.paramTable, ht]

/-- The live secret width is computable in polynomial time, with unary output. -/
theorem secretWidth_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (secretWidth S) encUnary encUnary := by
  classical
  have hT := parameter_table_polyTime S p hp
  have hb := ite' (encParamTable_testsPass_polyTime hT)
    (binary_mul.comp ((const 2).prod (encParamTable_t_polyTime hT))) (const 1)
  refine toUnary_of_poly _ (hb.of_enc_eq fun n => ?_)
    ((ciphertextWidth_polyBounded S hθ).mono_of_le (secretWidth_le_ciphertextWidth S))
  by_cases ht : S.Tests n <;> simp [secretWidth, LevelledSetup.paramTable, ht]

/-- The one-hop evaluator's input width can be computed in polynomial time. -/
theorem freshWidth_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (freshWidth S) encUnary encUnary := by
  classical
  have hT := parameter_table_polyTime S p hp
  have hb := ite' (encParamTable_testsPass_polyTime hT)
    (binary_mul.comp ((const 4).prod (encParamTable_t_polyTime hT))) (const 1)
  refine toUnary_of_poly _ (hb.of_enc_eq fun n => ?_)
    ((ciphertextWidth_polyBounded S hθ).mono_of_le (freshWidth_le_ciphertextWidth S))
  by_cases ht : S.Tests n <;> simp [freshWidth, LevelledSetup.paramTable, ht]

/-- Write a computed number of zero bits. -/
theorem zeros_polyTime {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (h : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => List.replicate (f a) false) input encBits :=
  (bitsReplicate false).comp h

/-- Clip or append zero bits to a word at a specified unary width. -/
theorem pad_word_polyTime {α : Type} {input : α ↪ List Bool} {w : α → ℕ} {c : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary) (hc : ComputableInPolyTime c input encBits) :
    ComputableInPolyTime (fun a => padWord (w a) (c a)) input encBits :=
  bitsAppend (bitsTakeWithInput hc hw) (zeros_polyTime (unary_sub' hw (length_bits.comp hc)))

/-- Check the claimed word length, returning a canonical zero word on a mismatch. -/
theorem normalize_word_polyTime {α : Type} {input : α ↪ List Bool} {w : α → ℕ} {c : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary) (hc : ComputableInPolyTime c input encBits) :
    ComputableInPolyTime (fun a => normalizeWord (w a) (c a)) input encBits := by
  refine (ite' (unary_beq (length_bits.comp hc) hw) hc (zeros_polyTime hw)).of_enc_eq (fun a => ?_)
  unfold normalizeWord
  by_cases h : (c a).length = w a <;> simp [h]

/-- Use `t` positions per secret factor; on the clear branch the factor width is zero. -/
noncomputable def factorWidth (S : LevelledSetup) (n : ℕ) : ℕ :=
  open Classical in if S.Tests n then (S.prm n).t else 0

/-- The factor width is computable in polynomial time on the unary security parameter. -/
theorem factorWidth_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (factorWidth S) encUnary encUnary := by
  classical
  have hT := parameter_table_polyTime S p hp
  have hb := ite' (encParamTable_testsPass_polyTime hT) (encParamTable_t_polyTime hT) (const 0)
  refine toUnary_of_poly _ (hb.of_enc_eq fun n => ?_)
    ((ciphertextWidth_polyBounded S hθ).mono_of_le fun n => ?_)
  · by_cases ht : S.Tests n <;> simp [factorWidth, LevelledSetup.paramTable, ht]
  · have h := secretWidth_le_ciphertextWidth S n
    by_cases ht : S.Tests n
    · simp only [secretWidth, factorWidth, ite_eq_left ht] at h ⊢
      omega
    · simp [factorWidth, ht]

/-- The wrapper's preprocessor reads the public key from the framed public word. -/
theorem prepare_encrypt_polyTime : ComputableInPolyTime
    (fun a : ℕ × List Bool × Bool => (a.1, pkOfWord a.2.1, a.2.2))
    (encKeyedInput encBool) encEncInput := by
  have hpk := (fst encPublicKey encEvaluationKey).comp
    LevelledHE.Lib.MainAlt.public_key_pair_polyTime
  have hi := snd encUnary (encProd encBits encBool)
  exact (fst encUnary (encProd encBits encBool)).prod ((hpk.comp hi.fst').prod hi.snd')

/-- Preprocess the public word, run Enc under its clock, and append high zeros to the width. -/
theorem wrapped_encrypt_ppt (S : LevelledSetup) (clocks : RawClocks) (hc : clocks.Efficient)
    (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun a => (wrappedScheme S clocks).encrypt a.1 a.2.1 a.2.2) := by
  have hpre := hc.encrypt.preprocess prepare_encrypt_polyTime
  have hfst := fst (encKeyedInput encBool) encBits
  exact hpre.map_with (pad_word_polyTime
    ((ciphertextWidth_polyTime S p hp hθ).comp hfst.fst') (snd (encKeyedInput encBool) encBits))

/-- `writeBits` emits the same little-endian representation as the library's low-bit writer. -/
theorem writeBits_polyTime {α : Type} {input : α ↪ List Bool} {width value : α → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hvalue : ComputableInPolyTime value input encNat) :
    ComputableInPolyTime (fun a => writeBits (width a) (value a)) input encBits := by
  apply (bitsLow hwidth hvalue).of_enc_eq
  intro a
  congr 1
  apply List.ext_getElem (by simp [writeBits, BitString.lowBits])
  intro i hi hi'
  simp [writeBits, BitString.lowBits]

/-- Reading a little-endian scheme word is polynomial time in the word's length. -/
theorem natOfBits_polyTime : ComputableInPolyTime natOfBits encBits encNat := by
  apply bitsToNat.of_enc_eq
  intro w
  congr 1
  have h := ofBits_ofFn (fun i : Fin w.length => w[i.val])
  rw [List.ofFn_getElem, BitString.val_equivFin_eq_ofBits] at h
  exact h.symm

/-- Encode a generated key as the public and fixed-width secret words. -/
theorem key_words_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (fun a : ℕ × Keys => keyWords S a.1 a.2)
      (encProd encUnary encKeys) (encProd encBits encBits) := by
  classical
  have hwidth := factorWidth_polyTime S p hp hθ
  have hzero : ComputableInPolyTime
      (fun a : ℕ × Unit => List.replicate (2 * factorWidth S a.1) false)
      (encProd encUnary encUnit) encBits :=
    zeros_polyTime (unary_mul' (const 2) (hwidth.comp (fst encUnary encUnit)))
  have ht := hwidth.comp (fst encUnary (encProd encNat encNat))
  have hpair := snd encUnary (encProd encNat encNat)
  have hsec0 := encSecretKey_elim_polyTime hzero
    (bitsAppend (writeBits_polyTime ht hpair.fst') (writeBits_polyTime ht hpair.snd'))
  have hsec : ComputableInPolyTime (fun a : ℕ × SecretKey => secretWord S a.1 a.2)
      (encProd encUnary encSecretKey) encBits := by
    refine (ite' ((tests_polyTime S p hp).comp (fst encUnary encSecretKey))
      hsec0 (const [false])).of_enc_eq (fun a => ?_)
    by_cases h : S.Tests a.1
    · cases a.2 <;> simp [secretWord, h, encSecretKey_elim, encSecretKey_toSum, factorWidth]
    · simp [secretWord, h]
  have hk := snd encUnary encKeys
  have hpk := encoding_comp ((encKeys_pk_polyTime hk).prod (encKeys_evk_polyTime hk))
  exact hpk.prod (hsec.comp ((fst encUnary encKeys).prod (encKeys_sk_polyTime hk)))

/-- Key generation is strict PPT after doubling the depth bound and formatting the secret. -/
theorem wrapped_keyGen_ppt (S : LevelledSetup) (clocks : RawClocks)
    (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    IsPPTOn (encProd encUnary encUnary) (encProd encBits encBits)
      (fun a => (wrappedScheme S clocks).keyGen a.1 a.2) := by
  obtain ⟨T, hT, hb⟩ := hp.2.1
  have hlen (a : ℕ × ℕ) : (a.2 + 1) * (a.1 + 1) ≤ (encKeyGenInput a).length ^ 2 := by
    have hl : (encKeyGenInput a).length = 2 * a.1 + 1 + a.2 := by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hb' : PolyBounded (fun a : ℕ × ℕ => (encKeyGenInput a).length) T := by
    refine ⟨fun n => (p.sum fun _ c => c) * (n ^ 2 + 1) ^ p.natDegree, by fun_prop, ?_⟩
    intro a
    exact (hb () a (Set.mem_univ a)).trans (eval_le_poly_envelope p (hlen a))
  have hgen := (hT.isPPTOn hb').preprocess
    ((fst encUnary encUnary).prod (unary_mul' (const 2) (snd encUnary encUnary)))
  have kn := fst encKeyGenInput encKeys
  have kk := snd encKeyGenInput encKeys
  exact hgen.map_with ((key_words_polyTime S p hp hθ).comp (kn.fst'.prod kk))

/-- The wrapper parses each of the two `t`-bit fields, or supplies the clear key. -/
theorem secret_of_word_polyTime (S : LevelledSetup) (p : Polynomial ℕ)
    (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (fun a : ℕ × List Bool => secretOfWord S a.1 a.2)
      (encProd encUnary encBits) encSecretKey := by
  classical
  have hn := fst encUnary encBits
  have hw := snd encUnary encBits
  have ht := (factorWidth_polyTime S p hp hθ).comp hn
  have hp₀ := natOfBits_polyTime.comp (bitsTakeWithInput hw ht)
  have hp₁ := natOfBits_polyTime.comp (bitsTakeWithInput (bitsDropWithInput hw ht) ht)
  refine (ite' ((tests_polyTime S p hp).comp hn) (encSecretKey_factors_polyTime hp₀ hp₁)
    encSecretKey_empty_polyTime).of_enc_eq (fun a => ?_)
  by_cases h : S.Tests a.1 <;> simp [secretOfWord, factorWidth, h]

/-- Decryption parses the fixed key word, then runs the deterministic clocked machine. -/
theorem wrapped_decrypt_polyTime (S : LevelledSetup) (clocks : RawClocks) (hc : clocks.Efficient)
    (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta) :
    ComputableInPolyTime (fun a : ℕ × List Bool × List Bool =>
      (wrappedScheme S clocks).decrypt a.1 a.2.1 a.2.2) (encKeyedInput encBits) encBool := by
  have hn := fst encUnary (encProd encBits encBits)
  have hw := snd encUnary (encProd encBits encBits)
  have hsk := (secret_of_word_polyTime S p hp hθ).comp (hn.prod hw.fst')
  exact hc.decrypt.comp (hn.prod (hsk.prod hw.snd'))

end LevelledHE.Lib.Main

end
