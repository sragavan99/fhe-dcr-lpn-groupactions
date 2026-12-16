module

public import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Sanity.Levelled
import CslibFrontier.Probability.PMF.Bind

/-! Transfer adaptive IND-CPA through the D6 padding and secret-key re-encoding. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

/-- Use the same message choice and saved state, padding the raw ciphertext before guessing. -/
noncomputable def paddedGuess (S : LevelledSetup) (A : AdvisedAdversaryOf Bool) :
    AdvisedAdversaryOf Bool where
  choose := A.choose
  guess n st c := A.guess n st (padWord (ciphertextWidth S n) c)

/-- Computing the padded challenge adds polynomial time to the adversary's second stage. -/
theorem paddedGuess_ppt (S : LevelledSetup) (p : Polynomial ℕ) (hp : S.EfficiencyBounds p)
    (hθ : 1 ≤ S.theta) (A : AdvisedAdversaryOf Bool) (hA : A.IsPPT encBool) :
    (paddedGuess S A).IsPPT encBool := by
  refine ⟨hA.choose, ?_⟩
  have hn := fst encUnary (encProd encBits encBits)
  have hbits := snd encUnary (encProd encBits encBits)
  exact hA.guess.preprocess (hn.prod (hbits.fst'.prod
    (pad_word_polyTime ((ciphertextWidth_polyTime S p hp hθ).comp hn) hbits.snd')))

/-- Each challenge experiment has the same law with the wrapper and with the padded raw guess. -/
theorem wrapped_game_eq (S : LevelledSetup) (clocks : RawClocks) (hclocks : clocks.Preserves S)
    (L : ℕ → ℕ) (A : AdvisedAdversaryOf Bool) (advice : ℕ → List Bool) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (fun _ _ _ _ => true) ((wrappedScheme S clocks).atDepth L).keyGen
      (wrappedScheme S clocks).encrypt (A.withAdvice advice) bit n) =
    ProbComp.eval (gameOn (fun _ _ _ _ => true) (S.keyGenWord (fun n => 2 * L n)) S.encWord
      ((paddedGuess S A).withAdvice advice) bit n) := by
  classical
  simp only [gameOn, LevelledScheme.atDepth, wrappedScheme, LevelledSetup.keyGenWord,
    LevelledSetup.encWord, AdvisedAdversaryOf.withAdvice, paddedGuess, ite_true,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def, keyWords]
  apply PMF.bind_congr_on_support
  intro keys hk
  apply PMF.bind_congr_on_support
  intro choice _
  have hp := Sanity.Levelled.pkOfWord_encPublicPart keys.pk keys.evk
  rw [hp, hclocks.encrypt (2 * L n) n keys.pk _ ⟨keys, hk, rfl⟩]

/-- At every polynomially bounded depth, the D6 scheme inherits nonuniform adaptive IND-CPA. -/
theorem wrapped_secure (S : LevelledSetup) (clocks : RawClocks) (hc : clocks.Preserves S)
    (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) (hθ : 1 ≤ S.theta)
    (hraw : ∀ L : ℕ → ℕ, PolynomiallyBounded L →
      NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (S.keyGenWord L) S.encWord)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) :
    NonuniformINDCPAOn (fun _ _ _ _ => true) encBool
      ((wrappedScheme S clocks).atDepth L).keyGen (wrappedScheme S clocks).encrypt := by
  intro advice ha A hA
  have h := hraw (fun n => 2 * L n) (doubled_depth_polyBounded hL) advice ha (paddedGuess S A)
    (paddedGuess_ppt S p hp hθ A hA)
  refine h.congr fun n => ?_
  exact congrArg₂ Game.advantage (wrapped_game_eq S clocks hc L A advice false n).symm
    (wrapped_game_eq S clocks hc L A advice true n).symm

end LevelledHE.Lib.Main

end
