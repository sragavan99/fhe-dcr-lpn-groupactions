module

public import LevelledHE.Defs.SE.Levelled
public import LevelledHE.Lib.Main.Width

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Circuits Cslib.Encoding Cslib.Probability

/-- Width of a wrapped secret key, including the flag and possible dummy padding. -/
def levelledSecretWidth (lam : ℕ) : ℕ :=
  if paramsTestsPass lam then 1 + 4 * (params lam).t + (params lam).ell else 1

/-- The common width of the wrapped fresh and evaluated ciphertexts. -/
def levelledCiphertextWidth (lam : ℕ) : ℕ :=
  if paramsTestsPass lam then 8 * (params lam).t * (params lam).nu else 1

/-- The Eval input prefix. On the clear branch only the first bit is read. -/
def levelledPrefixWidth (lam : ℕ) : ℕ :=
  if paramsTestsPass lam then 8 * (params lam).t else 1

/-- D6 KeyGen doubles the advertised depth to accommodate the Boolean-to-NAND compilation
and pads the secret word to the common width for the security parameter. -/
noncomputable def levelledKeyGenWord (P : PrimeSampler) (lam L : ℕ) :
    ProbComp (List Bool × List Bool) :=
  (fun keys => (keys.1, LevelledHE.Lib.Main.padWord (levelledSecretWidth lam) keys.2)) <$>
    levelledRawKeyGenWord P lam (2 * L)

/-- D6 Enc pads one fresh pair, while D6 Eval reads only its leading pair. -/
noncomputable def levelledEncWord (lam : ℕ) (pk : List Bool) (b : Bool) : ProbComp (List Bool) :=
  LevelledHE.Lib.Main.padWord (levelledCiphertextWidth lam) <$> levelledRawEncWord lam pk b

/-- The concrete D6 wrapper for `thm:se-levelled`, short-exponent write-up s0_overview.tex at
a7d4e8d8. Constants are supplied by the raw evaluator and consume zero physical depth. -/
noncomputable def levelledScheme (P : PrimeSampler) : LevelledHE.LevelledScheme where
  keyGen := levelledKeyGenWord P
  encrypt := levelledEncWord
  evaluate lam pk C cs :=
    DrawComp.run (levelledEval lam (dropDelimited pk)
      ⟨C.1, schemeOfBoolean C.2⟩ (cs.map (List.take (levelledPrefixWidth lam))))
  decrypt := levelledDec

end LevelledHE.SE

end
