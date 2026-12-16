module

public import LevelledHE.Lib.FHE.CycleSampling
public import LevelledHE.Lib.FHE.CycleDecay
import LevelledHE.Lib.Main.FormatTime

/-! Security transfer between the exact game and the public closed view. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal ENNReal

private theorem nonuniformlyIndistinguishable_of_closeTo {X Y : ℕ → PMF (List Bool)}
    {ε : ℕ → ℝ≥0} (hnegl : Negligible ε)
    (hclose : ∀ᶠ n in atTop, CloseTo (X n) (Y n) (ε n : ℝ≥0∞)) :
    NonuniformlyIndistinguishable X Y := by
  intro advice _ A _
  apply negligible_of_eventually_le hnegl
  filter_upwards [hclose] with n hn
  exact distinguishing_advantage_le_close hn (fun w => A ((n, advice n), w))

theorem nonuniformlyIndistinguishable_map_with_parameter {X Y : ℕ → PMF (List Bool)}
    (hXY : NonuniformlyIndistinguishable X Y) {t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    {f : ℕ → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun a : ℕ × List Bool => f a.1 a.2) (encProd encUnary encBits) encBits) :
    NonuniformlyIndistinguishable (fun n => (X n).map (f (t n)))
      (fun n => (Y n).map (f (t n))) := by
  intro advice hadv A hA
  let advEnc := encProd encUnary encBits
  let adv : ℕ → ℕ × List Bool := fun n => (t n, advice n)
  have hAdv : PolynomiallyBounded fun n => (advEnc (adv n)).length := by
    have hs := ((PolynomiallyBounded.const 2).mul ht).add (PolynomiallyBounded.const 1)
      |>.add hadv
    simpa only [advEnc, adv, length_encProd, encUnary_apply, encBits_apply,
      List.length_replicate] using hs
  let input := encAdvisedInputWith advEnc
  have hf' : ComputableInPolyTime
      (fun a : (ℕ × (ℕ × List Bool)) × List Bool => f a.1.2.1 a.2) input encBits := by
    have hproj : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × List Bool =>
        (a.1.2.1, a.2)) input (encProd encUnary encBits) := by
      dsimp only [input, advEnc, encAdvisedInputWith]
      polytime
    exact hf.comp hproj
  have hg : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × List Bool =>
      ((a.1.1, a.1.2.2), f a.1.2.1 a.2)) input encAdvisedInput := by
    exact (show ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × List Bool =>
      (a.1.1, a.1.2.2)) input (encProd encUnary encBits) by
        dsimp only [input, advEnc, encAdvisedInputWith]; polytime).prod hf'
  have htest := (hXY (fun n => advEnc (adv n)) hAdv).negligible_encoded
    (test := fun a : (ℕ × (ℕ × List Bool)) × List Bool =>
      A ((a.1.1, a.1.2.2), f a.1.2.1 a.2)) (hA.preprocess hg)
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    Function.comp_def, adv] using htest

private theorem factorWidth_le_ciphertextWidth (S : LevelledSetup) (n : ℕ) :
    Lib.Main.factorWidth S n ≤ Lib.Main.ciphertextWidth S n := by
  have h := Lib.Main.freshWidth_le_ciphertextWidth S n
  by_cases ht : S.Tests n
  · simp only [Lib.Main.factorWidth, Lib.Main.freshWidth, ite_eq_left ht] at h ⊢
    omega
  · simp [Lib.Main.factorWidth, ht]

private theorem formattedCycle_secure_iff (S : LevelledSetup) (hθ : 1 ≤ S.theta) :
    NonuniformlyIndistinguishable (fun n => formattedCycleLaw S n false)
      (fun n => formattedCycleLaw S n true) ↔
      KeyCycleAssumption S.alpha S.theta S.delta' := by
  classical
  let X (b : Bool) := fun n => keyCycleGame S.alpha S.theta S.delta' n b
  let Φ := fun n => keyCycleReformat (Lib.Main.factorWidth S n)
  let Ψ := fun n => keyCycleUnformat (Lib.Main.factorWidth S n)
  have h_t := (Lib.Main.ciphertextWidth_polyBounded S hθ).mono_of_le
    (factorWidth_le_ciphertextWidth S)
  have h_format (b : Bool) (n : ℕ) :
      formattedCycleLaw S n b = (X b n).map (Φ n) := by
    by_cases ht : S.Tests n
    · simp only [formattedCycleLaw, Φ, Lib.Main.factorWidth, ite_eq_left ht, LevelledSetup.tp,
        SchemeParams.toTransitionParams, X]
    · have ht' : ¬ SetupTests S.alpha S.theta S.delta' n := ht
      simp [formattedCycleLaw, Φ, X, keyCycleGame, ht', keyCycleReformat]
  have h_unformat (b : Bool) (n : ℕ) :
      (formattedCycleLaw S n b).map (Ψ n) = X b n := by
    rw [h_format, PMF.map_comp]
    by_cases h : S.Tests n
    · have hh : SetupTests S.alpha S.theta S.delta' n := h
      change (X b n).map (Ψ n ∘ Φ n) = X b n
      calc
        _ = (X b n).map id := by
          apply PMF.map_congr_on_support
          intro w hw
          simp only [Function.comp_apply, Ψ, Φ, Lib.Main.factorWidth, ite_eq_left h, id_eq]
          exact cycleUnformat_reformat (cycle_game_word_length hh hw)
        _ = _ := PMF.map_id _
    · have hh : ¬ SetupTests S.alpha S.theta S.delta' n := h
      simp [X, keyCycleGame, hh, Φ, Ψ, keyCycleReformat, keyCycleUnformat]
  constructor
  · intro h
    have h' := nonuniformlyIndistinguishable_map_with_parameter h h_t cycleUnformat_polyTime
    change NonuniformlyIndistinguishable (X false) (X true)
    change NonuniformlyIndistinguishable
      (fun n => (formattedCycleLaw S n false).map (Ψ n))
      (fun n => (formattedCycleLaw S n true).map (Ψ n)) at h'
    simpa only [h_unformat] using h'
  · intro h
    have h' := nonuniformlyIndistinguishable_map_with_parameter h h_t cycleReformat_polyTime
    change NonuniformlyIndistinguishable (fun n => (X false n).map (Φ n))
      (fun n => (X true n).map (Φ n)) at h'
    simpa only [← h_format] using h'

theorem closedGameLaw_secure_iff (hs : Statements.lem_samplers) (S : LevelledSetup)
    (hθ : 1 ≤ S.theta) (htests : ∀ᶠ n in atTop, S.Tests n)
    (hdecay : ∀ᶠ n in atTop, keyCycleSamplingError (S.prm n) n ≤
      (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) ^ 2) / 2)) :
    NonuniformlyIndistinguishable (fun n => closedGameLaw S n false)
      (fun n => closedGameLaw S n true) ↔ KeyCycleAssumption S.alpha S.theta S.delta' := by
  let ε n := Real.toNNReal (keyCycleSamplingError (S.prm n) n)
  have heps : Negligible ε :=
    negligible_of_eventually_le negligible_two_rpow_cycle_logSquare
      (hdecay.mono fun _ hn => Real.toNNReal_mono hn)
  have hnear (b : Bool) : NonuniformlyIndistinguishable (fun n => closedGameLaw S n b)
      (fun n => formattedCycleLaw S n b) := by
    refine nonuniformlyIndistinguishable_of_closeTo heps ?_
    filter_upwards [htests] with n hn
    exact closedGameLaw_closeTo hs S n hn b
  rw [← formattedCycle_secure_iff S hθ]
  exact ⟨fun h => (hnear false).symm.trans (h.trans (hnear true)),
    fun h => (hnear false).trans (h.trans (hnear true).symm)⟩

end LevelledHE.Lib.FHE

end
