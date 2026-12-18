module

public import LevelledHE.Lib.SELevelled.WrapperFormat
public import LevelledHE.Proofs.thm_se_levelled_secure
import LevelledHE.Lib.Main.Security

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

/-- The security reduction pads the raw challenge before passing it to the original guess. -/
private noncomputable def paddedGuess (A : AdvisedAdversaryOf Bool) : AdvisedAdversaryOf Bool where
  choose := A.choose
  guess lam st c := A.guess lam st (Main.padWord (SE.levelledCiphertextWidth lam) c)

private theorem paddedGuess_ppt {p : Polynomial ℕ} (hp : SE.ParamTableTimed p)
    (A : AdvisedAdversaryOf Bool) (hA : A.IsPPT encBool) :
    (paddedGuess A).IsPPT encBool := by
  refine ⟨hA.choose, ?_⟩
  have hn := fst encUnary (encProd encBits encBits)
  have hbits := snd encUnary (encProd encBits encBits)
  exact hA.guess.preprocess (hn.prod (hbits.fst'.prod
    (Main.pad_word_polyTime ((wrapper_ciphertextWidth_polyTime hp).comp hn) hbits.snd')))

private theorem wrapped_game_eq (P : SE.PrimeSampler) (L : ℕ → ℕ)
    (A : AdvisedAdversaryOf Bool) (advice : ℕ → List Bool) (b : Bool) (lam : ℕ) :
    (gameOn (fun _ _ _ _ => true) ((SE.levelledScheme P).atDepth L).keyGen
      (SE.levelledScheme P).encrypt (A.withAdvice advice) b lam).eval =
    (gameOn (fun _ _ _ _ => true) (fun n => SE.levelledRawKeyGenWord P n (2 * L n))
      SE.levelledRawEncWord ((paddedGuess A).withAdvice advice) b lam).eval := by
  have hkey : (SE.levelledScheme P).keyGen lam (L lam) = SE.levelledKeyGenWord P lam (L lam) := rfl
  have henc : (SE.levelledScheme P).encrypt = SE.levelledEncWord := rfl
  simp only [gameOn, LevelledScheme.atDepth, hkey, henc, SE.levelledKeyGenWord, SE.levelledEncWord,
    paddedGuess, AdvisedAdversaryOf.withAdvice, ite_true, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]

/-- The strict D6 wrapper inherits the raw nonuniform IND-CPA game at twice its advertised
depth, by Part I's Lib.Main.wrapped_secure padding argument. -/
theorem wrapper_secure {P : SE.PrimeSampler} {ε : ℝ} {p : Polynomial ℕ}
    (hp : SE.ParamTableTimed p) (hε : 2 / 3 < ε) (hε' : ε < 1)
    (hA : SE.SEDDHAssumption P SE.seT ε) (hnegl : P.NegligibleErrors ∨ P.IsUniform)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) :
    NonuniformINDCPAOn (fun _ _ _ _ => true) encBool
      ((SE.levelledScheme P).atDepth L).keyGen (SE.levelledScheme P).encrypt := by
  intro advice ha A hAdv
  obtain ⟨hraw, huniform⟩ := (thm_se_levelled_secure P ε hε hε' hA).2
    (fun n => 2 * L n) (Main.doubled_depth_polyBounded hL)
  have hgame := hnegl.elim hraw huniform
  refine (hgame advice ha (paddedGuess A) (paddedGuess_ppt hp A hAdv)).congr fun lam => ?_
  exact congrArg₂ Game.advantage (wrapped_game_eq P L A advice false lam).symm
    (wrapped_game_eq P L A advice true lam).symm

end LevelledHE.Lib.SELevelled

end
