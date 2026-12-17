module

public import LevelledHE.Lib.SESecurity.Advised
public import LevelledHE.Lib.Secure.Adaptive
public import LevelledHE.Lib.FHE.CycleSecurity
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Crypto Cslib.Probability SE Turing.MultiTapeTM
open ComputableInPolyTime

def levelledFormatWidth (lam : ℕ) : ℕ :=
  if paramsTestsPass lam then (SE.params lam).t else 0

private def encodeLevelledFixedView (view : LevelledView) : List Bool :=
  encProd encBits encBits (levelledPublicWord (view.1, view.2.1), view.2.2)

/-- Recover the two public words and the ciphertext from a padded game view.
As in Part I's `closedViewToFixedPair`, unary advice supplies the field width. -/
@[no_expose] def levelledViewToFixedPair (t : ℕ) (word : List Bool) : List Bool :=
  if t = 0 then encodeLevelledFixedView ([], [], word.take 1)
  else if word.headD false then
    let k := 1 + 12 * t
    let e := word.length - 8 * t
    encodeLevelledFixedView (word.take k, (word.take e).drop k, word.drop e)
  else encodeLevelledFixedView ([false], [false], (word.drop 2).take (8 * t))

theorem levelledViewToFixedPair_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => levelledViewToFixedPair a.1 a.2)
      (encProd encUnary encBits) encBits := by
  have ht := fst encUnary encBits
  have hw := snd encUnary encBits
  have hct := unary_mul' (const 8) ht
  have hk := unary_add' (const 1) (unary_mul' (const 12) ht)
  have he := unary_sub' (length_bits.comp hw) hct
  have hencode {f g h : ℕ × List Bool → List Bool}
      (hf : ComputableInPolyTime f (encProd encUnary encBits) encBits)
      (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits)
      (hh : ComputableInPolyTime h (encProd encUnary encBits) encBits) :
      ComputableInPolyTime (fun a => encodeLevelledFixedView (f a, g a, h a))
        (encProd encUnary encBits) encBits :=
    encoding_comp ((encoding_comp (hf.prod hg)).prod hh)
  have hclear := hencode (const []) (const []) (bitsTakeWithInput hw (const 1))
  have hdummy := hencode (const [false]) (const [false])
    (bitsTakeWithInput (bitsDropWithInput hw (const 2)) hct)
  have hordinary := hencode (bitsTakeWithInput hw hk)
    (bitsDropWithInput (bitsTakeWithInput hw he) hk) (bitsDropWithInput hw he)
  exact (ite' (unary_beq ht (const 0)) hclear
    ((bitsHeadDWithInput hw (const false)).ite hordinary hdummy)).of_enc_eq fun a => by
      simp only [levelledViewToFixedPair, Function.comp_apply, beq_iff_eq]

private theorem levelledViewToFixedPair_enc {lam L : ℕ} {b : Bool} {view : LevelledView}
    (h : LevelledViewShape lam L b view) :
    levelledViewToFixedPair (levelledFormatWidth lam)
      (encLevelledView (if paramsTestsPass lam then levelledViewWidth (SE.params lam) L else 1) view) =
        encodeLevelledFixedView view := by
  cases h with
  | clear ht =>
    have htest : paramsTestsPass lam = false := decide_eq_false ht
    simp [levelledFormatWidth, htest, levelledViewToFixedPair, encLevelledView]
  | dummy ht =>
    have hpos : (SE.params lam).t ≠ 0 := by
      have h := ht.t_ge
      omega
    have htest : paramsTestsPass lam = true := decide_eq_true ht
    simp only [levelledFormatWidth, htest, ite_true, levelledViewToFixedPair,
      ite_eq_right hpos, encLevelledView, List.cons_append, List.nil_append, List.headD_cons,
      Bool.false_eq_true, ite_false, List.drop_succ_cons, List.drop_zero]
    rw [List.take_left' (List.length_replicate (n := 8 * (SE.params lam).t) (a := false))]
  | ordinary ht pk evk ct hflag hpk he hc =>
    have hpos : (SE.params lam).t ≠ 0 := by
      have h := ht.t_ge
      omega
    have hHead : (pk ++ evk ++ ct).headD false = true := by
      cases pk with
      | nil => simp at hflag
      | cons a pk => exact hflag
    have hLen : (pk ++ evk ++ ct).length = levelledViewWidth (SE.params lam) L := by
      simp only [List.length_append, hpk, he, hc, levelledViewWidth]
    have hPublicLen : levelledViewWidth (SE.params lam) L - 8 * (SE.params lam).t =
        (pk ++ evk).length := by
      rw [← hLen, List.length_append, hc, Nat.add_sub_cancel]
    have htest : paramsTestsPass lam = true := decide_eq_true ht
    simp only [levelledFormatWidth, htest, ite_true, levelledViewToFixedPair,
      ite_eq_right hpos, encLevelledView, hLen, Nat.sub_self, List.replicate_zero, List.append_nil,
      hHead, hPublicLen, List.take_left, List.drop_left, ← hpk]
    rw [List.append_assoc, List.take_left]

private theorem fixedBitView_eq_levelledLaw_map (hChain : Statements.lem_se_chain)
    (P : PrimeSampler) (L : ℕ → ℕ) (lam : ℕ) (b : Bool) :
    Lib.Secure.fixedBitView (fun n => levelledRawKeyGenWord P n (L n)) levelledRawEncWord b lam =
      (levelledViewLaw P lam (L lam) b).map (levelledViewToFixedPair (levelledFormatWidth lam)) := by
  have hDecode (pk evk : List Bool) : undelimit (levelledPublicWord (pk, evk)) = pk := by
    rw [encProd_apply, undelimit_delimit_append]
    rfl
  have hMap : (ProbComp.eval (levelledView P lam (L lam) b)).map encodeLevelledFixedView =
      Lib.Secure.fixedBitView (fun n => levelledRawKeyGenWord P n (L n)) levelledRawEncWord b lam := by
    rw [Lib.Secure.fixedBitView, levelledRawKeyGenWord, ProbComp.eval_map, PMF.map_comp, PMF.bind_map,
      levelledView, ProbComp.eval_bind, PMF.map_bind]
    apply PMF.bind_congr_on_support
    intro keys _
    simp only [Function.comp_apply, levelledRawEncWord, hDecode, levelledViewFromKeys,
      SE.DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_map, PMF.map_comp]
    rfl
  rw [← hMap, levelledViewLaw, PMF.map_comp]
  exact PMF.map_congr_on_support _ _ _ fun view hv =>
    (levelledViewToFixedPair_enc (shape_of_mem_levelledView hChain P lam (L lam) b hv)).symm

/-- Apply Part I's parameterized reformatting and adaptive fixed-bit transfer
to the actual levelled key generator and fresh-encryption routine. -/
theorem levelledRaw_indcpa_of_fixed_bits (hChain : Statements.lem_se_chain)
    (P : PrimeSampler) (L : ℕ → ℕ)
    (h : NonuniformlyIndistinguishable (fun lam => levelledViewLaw P lam (L lam) false)
      (fun lam => levelledViewLaw P lam (L lam) true)) :
    Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool
      (fun lam => levelledRawKeyGenWord P lam (L lam)) levelledRawEncWord := by
  have hWidth : PolynomiallyBounded levelledFormatWidth := by
    apply polynomiallyBounded_t.mono_of_le
    intro lam
    unfold levelledFormatWidth
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have hLaw (b : Bool) : Lib.Secure.fixedBitView
      (fun lam => levelledRawKeyGenWord P lam (L lam)) levelledRawEncWord b =
        fun lam => (levelledViewLaw P lam (L lam) b).map (levelledViewToFixedPair (levelledFormatWidth lam)) :=
    funext fun lam => fixedBitView_eq_levelledLaw_map hChain P L lam b
  have hMap := Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter h hWidth
    levelledViewToFixedPair_polyTime
  exact Lib.Secure.nonuniform_indcpa_of_fixed_bits (hLaw false ▸ hLaw true ▸ hMap)

end LevelledHE.Lib.SESecurity

end
