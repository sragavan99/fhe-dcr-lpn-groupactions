module

public import LevelledHE.Lib.FHE.ClosedWrapper
public import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.Main.FormatTime

/-! The closed wrapper's public-word parser and strict encryption machine. -/

@[expose] public section

namespace LevelledHE.Lib.FHEMachineAlt

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The public word can carry an arbitrary suffix after the modulus field. -/
theorem closedPublicOfWord_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ℕ × List Bool => FHE.closedPublicOfWord S a.1 a.2)
      (encProd encUnary encBits) encPublicKey := by
  classical
  have hlam := fst encUnary encBits
  have hword := snd encUnary encBits
  have ht := (Efficiency.unary_t_at_lambda S htable).comp hlam
  have hmod := Main.natOfBits_polyTime.comp (bitsTakeWithInput hword (unary_mul' (const 4) ht))
  have htests := (encParamTable_testsPass_polyTime htable).comp hlam
  refine (ComputableInPolyTime.ite htests (encPublicKey_modulus_polyTime hmod)
    (const PublicKey.empty)).of_enc_eq ?_
  intro a
  by_cases h : S.Tests a.1 <;> simp [FHE.closedPublicOfWord, LevelledSetup.paramTable, h]

/-- On all public words the wrapper reads the modulus and runs the typed encryption machine. -/
theorem closedEncryptWord_ppt (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn (encKeyedInput encBool) encBits (fun a =>
      (FHE.closedScheme S).encrypt a.1 a.2.1 a.2.2) := by
  have hlam := fst encUnary (encProd encBits encBool)
  have htail := snd encUnary (encProd encBits encBool)
  have hpk := (closedPublicOfWord_polyTime S htable).comp (hlam.prod htail.fst')
  exact (Efficiency.isPPTOn_enc S htable).preprocess (hlam.prod (hpk.prod htail.snd'))

end LevelledHE.Lib.FHEMachineAlt

end
