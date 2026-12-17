module

public import LevelledHE.Lib.SELevelled.WrapperCorrect
import LevelledHE.Lib.Main.FormatTime
public import LevelledHE.Defs.SE.LevelledMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

theorem wrapper_eval_width (P : SE.PrimeSampler) (lam : ℕ) (pk : List Bool)
    (C : Σ m, Circuit Boolean.signature m 1) (cs : List (List Bool)) {c : List Bool}
    (h : c ∈ ((SE.levelledScheme P).evaluate lam pk C cs).eval.support) :
    c.length = SE.levelledCiphertextWidth lam :=
  eval_width lam (Encoding.dropDelimited pk) ⟨C.1, SE.schemeOfBoolean C.2⟩
    (cs.map (List.take (SE.levelledPrefixWidth lam))) h

/-- The D6 outputs have the advertised fixed widths at every physical depth. -/
theorem wrapper_fixedWidth (P : SE.PrimeSampler) (L : ℕ → ℕ) :
    ((SE.levelledScheme P).atDepth L).FixedWidth SE.levelledSecretWidth SE.levelledCiphertextWidth where
  secret_length := by
    intro lam keys hk
    change keys ∈ (SE.levelledKeyGenWord P lam (L lam)).eval.support at hk
    rw [SE.levelledKeyGenWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hk
    obtain ⟨words, _, rfl⟩ := hk
    exact Main.length_padWord _ _
  encrypt_length := by
    intro lam keys _ b c hc
    change c ∈ (SE.levelledEncWord lam keys.1 b).eval.support at hc
    rw [SE.levelledEncWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
    obtain ⟨word, _, rfl⟩ := hc
    exact Main.length_padWord _ _
  evaluate_length := by
    intro lam keys _ C _ bits cs _ _ c hc
    exact wrapper_eval_width P lam keys.1 C cs hc

theorem wrapper_width_polyBounded : PolynomiallyBounded SE.levelledCiphertextWidth := by
  apply PolynomiallyBounded.mono_of_le (g := fun lam => 2 ^ 17 * (lam + 2) ^ 6)
    (by fun_prop)
  intro lam
  have hv : (SE.params lam).v ≤ lam + 2 :=
    Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self (n := lam + 2)))
  unfold SE.levelledCiphertextWidth
  split
  · exact (raw_width_lt lam).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _))
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private theorem secret_width_le (lam : ℕ) :
    SE.levelledSecretWidth lam ≤ SE.levelledCiphertextWidth lam := by
  by_cases ht : SE.SetupTests lam
  · have hp := (pass_iff lam).mpr ht
    simp only [SE.levelledSecretWidth, SE.levelledCiphertextWidth, hp, ite_true]
    exact (show 1 + 4 * (SE.params lam).t + (SE.params lam).ell ≤ 8 * (SE.params lam).t by
      have := ht.arity_le
      omega).trans (Nat.le_mul_of_pos_right _ (nu_pos lam))
  · have hp : ¬ SE.paramsTestsPass lam = true := fun h => ht ((pass_iff lam).mp h)
    simp only [SE.levelledSecretWidth, SE.levelledCiphertextWidth, ite_eq_right hp, le_rfl]

/-- The width postprocessors use only three natural fields of the certified table and its
test bit. This specializes Part I's Lib.Main.parameter_table_polyTime. -/
theorem wrapper_table_polyTime {p : Polynomial ℕ} (hp : SE.ParamTableTimed p) :
    ComputableInPolyTime (fun lam => SE.paramTableAtV (logLam lam)) encUnary SE.encSEParamTable := by
  obtain ⟨T, space, hcomp, hT⟩ := hp
  let bound x := (p.sum fun _ c => c) * (x + 1) ^ p.natDegree
  have hb : PolynomiallyBounded bound := by dsimp only [bound]; fun_prop
  have hcomp' := hcomp.mono (t' := fun n => bound (encUnary n).length) (s' := space)
    (fun n => by
      rw [encUnary_apply, List.length_replicate]
      exact (hT () n (Set.mem_univ n)).trans (Main.eval_le_poly_envelope p le_rfl)) (fun _ => le_rfl)
  have hlog : ComputableInPolyTime logLam encUnary encUnary :=
    (unary_clog_const 2).comp (unary_add' id' (const 2))
  exact (hcomp'.computableInPolyTime hb).comp hlog

theorem wrapper_ciphertextWidth_polyTime {p : Polynomial ℕ} (hp : SE.ParamTableTimed p) :
    ComputableInPolyTime SE.levelledCiphertextWidth encUnary encUnary := by
  have hT := wrapper_table_polyTime hp
  have hb := ite' (SE.encSEParamTable_testsPass_polyTime hT)
    (binary_mul' (binary_mul' (const 8) (SE.encSEParamTable_t_polyTime hT))
      (SE.encSEParamTable_nu_polyTime hT)) (const 1)
  refine Main.toUnary_of_poly _ (hb.of_enc_eq fun n => ?_) wrapper_width_polyBounded
  rfl

theorem wrapper_secretWidth_polyTime {p : Polynomial ℕ} (hp : SE.ParamTableTimed p) :
    ComputableInPolyTime SE.levelledSecretWidth encUnary encUnary := by
  have hT := wrapper_table_polyTime hp
  have hb := ite' (SE.encSEParamTable_testsPass_polyTime hT)
    (binary_add' (binary_add' (const 1) (binary_mul' (const 4) (SE.encSEParamTable_t_polyTime hT)))
      (SE.encSEParamTable_ell_polyTime hT)) (const 1)
  refine Main.toUnary_of_poly _ (hb.of_enc_eq fun n => ?_)
    (wrapper_width_polyBounded.mono_of_le secret_width_le)
  rfl

theorem wrapper_keyGen_ppt {P : SE.PrimeSampler} {p : Polynomial ℕ}
    (hp : SE.LevelledEfficiencyBounds P p) :
    IsPPTOn (encProd encUnary encUnary) (encProd encBits encBits)
      (fun a => (SE.levelledScheme P).keyGen a.1 a.2) := by
  obtain ⟨T, hT, hb⟩ := hp.2.1
  have hlen (a : ℕ × ℕ) : (a.2 + 1) * (a.1 + 1) ≤ (encKeyGenInput a).length ^ 2 := by
    have hl : (encKeyGenInput a).length = 2 * a.1 + 1 + a.2 := by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hb' : PolyBounded (fun a : ℕ × ℕ => (encKeyGenInput a).length) T := by
    refine ⟨fun n => (p.sum fun _ c => c) * (n ^ 2 + 1) ^ p.natDegree, by fun_prop, ?_⟩
    intro a
    exact (hb () a (Set.mem_univ a)).trans (Main.eval_le_poly_envelope p (hlen a))
  have hgen := (hT.isPPTOn hb').preprocess
    ((fst encUnary encUnary).prod (unary_mul' (const 2) (snd encUnary encUnary)))
  have hl := (fst encKeyGenInput SE.encLevelledKeys).fst'
  have hk := snd encKeyGenInput SE.encLevelledKeys
  have hwords := encoding_comp ((SE.encLevelledKeys_pk_polyTime hk).prod (SE.encLevelledKeys_evk_polyTime hk))
  have hsecret := Main.pad_word_polyTime ((wrapper_secretWidth_polyTime hp.1).comp hl)
    (SE.encLevelledKeys_sk_polyTime hk)
  let post (a : ℕ × ℕ) (keys : SE.LevelledKeys) :=
    (SE.levelledPublicWord (keys.pk, keys.evk), Main.padWord (SE.levelledSecretWidth a.1) keys.sk)
  have hpost : ComputableInPolyTime (fun a => post a.1 a.2)
      (encProd (encProd encUnary encUnary) SE.encLevelledKeys) (encProd encBits encBits) :=
    (hwords.prod hsecret).of_enc_eq fun _ => rfl
  refine (hgen.map_with (f := post) hpost).congr ?_
  intro a
  change (ProbComp.eval ((fun keys : SE.LevelledKeys =>
    (SE.levelledPublicWord (keys.pk, keys.evk), Main.padWord (SE.levelledSecretWidth a.1) keys.sk)) <$>
      SE.keyGen P a.1 (2 * a.2))) = (SE.levelledKeyGenWord P a.1 a.2).eval
  simp only [SE.levelledKeyGenWord, SE.levelledRawKeyGenWord, ProbComp.eval_map, PMF.map_comp]
  rfl

theorem wrapper_encrypt_ppt {P : SE.PrimeSampler} {p : Polynomial ℕ} (hp : SE.ParamTableTimed p)
    (hEnc : IsPPTOn SE.encLevelledEncInput encBits
      (fun a => (SE.freshEnc a.1 a.2.1 a.2.2).run)) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun a => (SE.levelledScheme P).encrypt a.1 a.2.1 a.2.2) := by
  have ha := id' (encIn := encKeyedInput encBool)
  have hparse := ha.fst'.prod ((undelimit.comp ha.snd'.fst').prod ha.snd'.snd')
  have hmain := hEnc.preprocess hparse
  let post (a : ℕ × List Bool × Bool) (c : List Bool) :=
    Main.padWord (SE.levelledCiphertextWidth a.1) c
  have hn := (fst (encKeyedInput encBool) encBits).fst'
  have hout : ComputableInPolyTime (fun a => post a.1 a.2)
      (encProd (encKeyedInput encBool) encBits) encBits :=
    Main.pad_word_polyTime ((wrapper_ciphertextWidth_polyTime hp).comp hn)
      (snd (encKeyedInput encBool) encBits)
  exact hmain.map_with (f := post) hout

end LevelledHE.Lib.SELevelled

end
