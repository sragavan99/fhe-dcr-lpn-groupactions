module

public import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Main.FormatTime

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- The generated key data use unary depth and binary residue words in machine memory. -/
enc_structure encSEEvalKey : SE.EvalKey where
  L : encUnary,
  N : encNat,
  g : encNat,
  powers : (encList encNat),
  transitions : SE.encPairLists

/-- A key generator retains its temporary exponents until it writes the secret word. -/
enc_structure encSELevelledKeyData : SE.LevelledKeyData where
  ek : encSEEvalKey,
  exponents : (encList encNat)

theorem paramM_at_lambda :
    ComputableInPolyTime (fun a : ℕ × ℕ => (SE.params a.1).M a.2)
      (encProd encUnary encUnary) encUnary := by
  have h := paramGamma_unary.comp (Efficiency.unary_logLam.comp (fst encUnary encUnary))
  refine (unary_add' (const 1) (unary_mul' (snd encUnary encUnary)
    (unary_add' h (const 1)))).of_enc_eq (fun a => ?_)
  simp only [SE.SchemeParams.M, SE.params, Function.comp_apply]

private def keyWordsFor (t ell : ℕ) (data : SE.LevelledKeyData) : SE.LevelledKeys :=
  { pk := SE.publicKeyWord t ⟨data.ek.N, data.ek.g, data.ek.powers.headD 0⟩
    evk := SE.evalKeyWord t data.ek
    sk := SE.secretKeyWord t ell data.ek.N (data.exponents.getLastD 0) }

private theorem keyWordsFor_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × SE.LevelledKeyData => keyWordsFor a.1 a.2.1 a.2.2)
      (encProd encUnary (encProd encUnary encSELevelledKeyData)) SE.encLevelledKeys := by
  let e := encProd encUnary (encProd encUnary encSELevelledKeyData)
  have ha := id' (encIn := e)
  have ht := ha.fst'
  have hw := unary_mul' (const 4) ht
  have he := ha.snd'.fst'
  have hk := encSELevelledKeyData_ek_polyTime ha.snd'.snd'
  have hx := encSELevelledKeyData_exponents_polyTime ha.snd'.snd'
  have hL := encSEEvalKey_L_polyTime hk
  have hNp := encSEEvalKey_N_polyTime hk
  have hg := encSEEvalKey_g_polyTime hk
  have hpw := encSEEvalKey_powers_polyTime hk
  have hrows := encSEEvalKey_transitions_polyTime hk
  have hN := Main.writeBits_polyTime hw hNp
  have hbase := Main.writeBits_polyTime hw hg
  have hfirst := Main.writeBits_polyTime hw ((headD (encA := encNat) (encL := encList encNat) 0).comp hpw)
  have hpk := bitsCons (const true) (bitsAppend (bitsAppend hN hbase) hfirst)
  have hlast := (listGetD (encA := encNat) 0).comp (hx.prod (unary_sub' (length_list' hx) (const 1)))
  have hsk := bitsCons (const true) (bitsAppend hN (Main.writeBits_polyTime he hlast))
  have hheader := bitsCons (const true) (bitsAppend ((bitsReplicate true).comp hL) (const [false]))
  have hpositions := Main.writeBits_polyTime (hw.comp (fst e encNat)) (snd e encNat)
  have hpwords := flatMapToBitsWithInput
    (f := fun a x => writeBits (4 * a.1) x) hpw hpositions
  have ht' := ht.comp (fst e SE.encSEPair)
  have hpair := pairWord_polyTime ht' (snd e SE.encSEPair)
  have hrowsWords := flatMapToBitsWithInput
    (f := fun a c => SE.pairWord a.1 c) ((flatten SE.encSEPair).comp hrows) hpair
  have hevk := bitsAppend (bitsAppend (bitsAppend (bitsAppend hheader hN) hbase) hpwords) hrowsWords
  refine (SE.encLevelledKeys_mk_polyTime hpk hevk hsk).of_enc_eq
    (fun a => congrArg SE.encLevelledKeys ?_)
  simp only [keyWordsFor, SE.publicKeyWord, SE.publicResiduesWord,
    SE.secretKeyWord, SE.evalKeyWord, Function.comp_apply, List.append_assoc, List.cons_append, List.nil_append,
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

/-- Write the raw flag, three residue fields, and the trailing exponent for the generated
key words. This uses the same fixed-width codecs as Part I's KeyGen formatter. -/
theorem levelledKeyData_words_polyTime :
    ComputableInPolyTime (fun a : ℕ × SE.LevelledKeyData => a.2.words (SE.params a.1))
      (encProd encUnary encSELevelledKeyData) SE.encLevelledKeys := by
  have hv := Efficiency.unary_logLam.comp (fst encUnary encSELevelledKeyData)
  refine (keyWordsFor_polyTime.comp ((paramT_unary.comp hv).prod
    ((paramEll_unary.comp hv).prod (snd encUnary encSELevelledKeyData)))).of_enc_eq (fun a => ?_)
  simp only [Function.comp_apply, SE.LevelledKeyData.words, keyWordsFor, SE.params]

end LevelledHE.Lib.SECircuit

end
