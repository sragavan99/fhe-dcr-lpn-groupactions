module

public import LevelledHE.Defs.LevelledMachines
import LevelledHE.Sanity.Levelled
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Probability.PMF.Bool

/-!
# Adaptive bit selection from fixed-bit indistinguishability

The distinguisher runs the chooser on the public data and adjusts the guess according to
the chosen pair. The equality of signed differences is preserved under averaging.
-/

@[expose] public section

namespace LevelledHE.Lib.Secure

open Cslib Cslib.Crypto Cslib.Probability Encryption Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Joint law of the public word and the challenge when the encrypted bit is fixed. -/
noncomputable def fixedBitView
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (b : Bool) (n : ℕ) : PMF (List Bool) :=
  ((ProbComp.eval (keyGen n)).map Prod.fst).bind fun pk =>
    (ProbComp.eval (encrypt n pk b)).map fun ct => encProd encBits encBits (pk, ct)

/-- A test on the typed public word and ciphertext induced by an adaptive bit adversary. -/
def fixedBitTest (A : AdvisedAdversaryOf Bool)
    (x : (ℕ × List Bool) × (List Bool × List Bool)) : ProbComp Bool := do
  let c ← A.choose (x.1, x.2.1)
  let g ← A.guess x.1.1 c.2 x.2.2
  pure ((c.1.1 != c.1.2) && (g ^^ c.1.1))

theorem fixed_bit_test_ppt {A : AdvisedAdversaryOf Bool} (hA : A.IsPPT encBool) :
    IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encBits))
      encBool (fixedBitTest A) := by
  unfold fixedBitTest
  apply IsPPTOn.bind_with
  · apply hA.choose.preprocess
    unfold encAdvisedInput encAdvisedInputWith
    realize_ppt
  · have hguess := hA.guess
    let F := ((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Bool
    let encF : F ↪ List Bool :=
      encProd (encProd (encProd encUnary encBits) (encProd encBits encBits)) (encChoiceOut encBool)
    have hp : IsPPTOn encF encBool (fun (x : F) => A.guess x.1.1.1 x.2.2 x.1.2.2) := by
      apply hguess.preprocess (prepare := fun (x : F) => (x.1.1.1, x.2.2, x.1.2.2))
      unfold encF encGuessInput encChoiceOut
      realize_ppt
    have hf : ComputableInPolyTime
        (fun (x : F × Bool) => (x.1.2.1.1 != x.1.2.1.2) && (x.2 ^^ x.1.2.1.1))
        (encProd encF encBool) encBool := by
      unfold encF encChoiceOut
      realize_ppt
    simpa only [bind_pure_comp] using hp.map_with hf

private theorem advantage_bind_eq_of_add_eq {α : Type} (p : PMF α)
    (X₀ X₁ Y₀ Y₁ : α → PMF Bool)
    (h : ∀ a, X₀ a true + Y₁ a true = Y₀ a true + X₁ a true) :
    Game.advantage (p.bind X₀) (p.bind X₁) = Game.advantage (p.bind Y₀) (p.bind Y₁) := by
  have hm : (p.bind X₀) true + (p.bind Y₁) true = (p.bind Y₀) true + (p.bind X₁) true := by
    simp only [PMF.bind_apply, ← tsum_add, ← mul_add, h]
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hr
  apply NNReal.eq
  rw [Game.coe_advantage, Game.coe_advantage]
  simp only [Game.coe_succProbability]
  congr 1
  linarith only [hr]

private theorem adjusted_acceptance_add_eq
    (E : Bool → PMF Bool) (m₀ m₁ : Bool) :
    (E m₀) true + ((E true).map fun g => (m₀ != m₁) && (g ^^ m₀)) true =
      ((E false).map fun g => (m₀ != m₁) && (g ^^ m₀)) true + (E m₁) true := by
  cases m₀ <;> cases m₁
  · simp
  · simp
  · rw [show (fun g => (true != false) && (g ^^ true)) = Bool.not by
          funext g; cases g <;> rfl]
    have hnot (p : PMF Bool) : (p.map Bool.not) true = p false := by simp [PMF.map_apply]
    simp only [hnot]
    rw [Cslib.Probability.PMF.apply_true_add_apply_false,
      add_comm ((E false) false), Cslib.Probability.PMF.apply_true_add_apply_false]
  · simp

theorem advantage_fixed_bit_test
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (advice : ℕ → List Bool) (A : AdvisedAdversaryOf Bool)
    (W : (ℕ × List Bool) × List Bool → ProbComp Bool)
    (hW : ∀ x : (ℕ × List Bool) × (List Bool × List Bool),
      ProbComp.eval (fixedBitTest A x) =
        ProbComp.eval (W (x.1, encProd encBits encBits x.2))) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (game keyGen encrypt (A.withAdvice advice) false n))
      (ProbComp.eval (game keyGen encrypt (A.withAdvice advice) true n)) =
    Game.advantage
      (distinguishingGame (fixedBitView keyGen encrypt false n) (fun word => W ((n, advice n), word)))
      (distinguishingGame (fixedBitView keyGen encrypt true n) (fun word => W ((n, advice n), word))) := by
  let p := (ProbComp.eval (keyGen n)).map Prod.fst
  let choose := fun pk => ProbComp.eval (A.choose ((n, advice n), pk))
  let q := p.bind fun pk => (choose pk).map fun c => (pk, c)
  let guess : List Bool → ChoiceOut Bool → Bool → PMF Bool := fun pk c b =>
    (ProbComp.eval (encrypt n pk b)).bind fun ct => ProbComp.eval (A.guess n c.2 ct)
  have hgame (b : Bool) : ProbComp.eval (game keyGen encrypt (A.withAdvice advice) b n) =
      q.bind fun x => guess x.1 x.2 (if b then x.2.1.2 else x.2.1.1) := by
    rw [eval_game]
    simp [q, p, choose, guess, AdvisedAdversaryOf.withAdvice, PMF.bind_bind, PMF.bind_map,
      ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs, ChoiceOut.state, Function.comp_def]
  have htest (b : Bool) :
      distinguishingGame (fixedBitView keyGen encrypt b n) (fun word => W ((n, advice n), word)) =
        q.bind fun x =>
          (guess x.1 x.2 b).map fun g => (x.2.1.1 != x.2.1.2) && (g ^^ x.2.1.1) := by
    change (p.bind fun pk =>
        (ProbComp.eval (encrypt n pk b)).map fun ct => encProd encBits encBits (pk, ct)).bind
        (fun word => (W ((n, advice n), word)).eval) = _
    have heq (pk ct : List Bool) :
        (W ((n, advice n), encProd encBits encBits (pk, ct))).eval =
          (fixedBitTest A ((n, advice n), (pk, ct))).eval :=
      (hW ((n, advice n), (pk, ct))).symm
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, heq, fixedBitTest,
      Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure, q, choose, guess, PMF.map_bind]
    congr 1
    funext pk
    exact PMF.bind_comm _ _ _
  rw [hgame, hgame, htest, htest]
  apply advantage_bind_eq_of_add_eq
  rintro ⟨pk, ⟨⟨m₀, m₁⟩, st⟩⟩
  exact adjusted_acceptance_add_eq (guess pk ((m₀, m₁), st)) m₀ m₁

/-- Fixed-bit indistinguishability implies adaptive IND-CPA for unrestricted bit pairs. -/
theorem nonuniform_indcpa_of_fixed_bits
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (h : NonuniformlyIndistinguishable
      (fixedBitView keyGen encrypt false) (fixedBitView keyGen encrypt true)) :
    NonuniformINDCPAOn (fun _ _ _ _ => true) encBool keyGen encrypt := by
  intro advice hAdvice A hA
  obtain ⟨W, hPPT, hW⟩ := (fixed_bit_test_ppt hA).exists_bool_factor (words := encAdvisedInput)
    (toWords := fun x => (x.1, encProd encBits encBits x.2)) (fun _ => rfl)
  exact (h advice hAdvice W hPPT).congr fun n =>
    (advantage_fixed_bit_test keyGen encrypt advice A W (fun x => congrArg ProbComp.eval (hW x)) n).symm

/-- Encode the public data and challenge of the scheme's typed view. -/
def encodeView (v : View) : List Bool :=
  encProd encBits encBits (encPublicPart (v.pk, v.evk), v.challenge)

theorem fixed_bit_view_eq_map (S : LevelledSetup) (L : ℕ → ℕ) (b : Bool) (n : ℕ) :
    fixedBitView (S.keyGenWord L) S.encWord b n =
      (ProbComp.eval (DrawComp.run (S.view n (L n) b))).map encodeView := by
  have hrun {α : Type} (P : DrawComp α) : (DrawComp.run P).eval =
      OracleComp.evalWith (fun q => (SamplerRequest.sampler q).run.eval) P := by
    simp only [DrawComp.run, cappedRun, ProbComp.eval_interpret, ← OracleComp.evalWith_eq_interpret]
  simp only [fixedBitView, LevelledSetup.keyGenWord, LevelledSetup.encWord, LevelledSetup.view,
    ProbComp.eval_map, PMF.map_comp, PMF.bind_map, Function.comp_def,
    Sanity.Levelled.pkOfWord_encPublicPart, hrun, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
    PMF.map_bind, PMF.pure_map, encodeView]
  simp only [PMF.map, Function.comp_def]

end LevelledHE.Lib.Secure

end
