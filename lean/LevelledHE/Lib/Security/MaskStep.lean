module

public import LevelledHE.Lib.Security.MaskChain
public import LevelledHE.Lib.Security.MaskReplay
public import LevelledHE.Statements.lem_mask_hybrid
import LevelledHE.Lib.Security.Capped
import LevelledHE.Sanity.Hybrids
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! Reduction for one nonuniformly selected mask slot in the exact chain. -/

/-! Adapted from the first version’s `Lib/SecureAlt/MaskStep.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto Cslib.Probability Filter Turing.MultiTapeTM
open LevelledHE.Lib.Secure
open scoped NNReal Matrix

-- The support selection argument also used in Frontier’s `Nonuniform.RandomToRandom`.
private theorem exists_supported_advantage {α : Type} (μ : PMF α) (G H : α → Game)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ a ∈ μ.support, Game.advantage (μ.bind G) (μ.bind H) ≤ Game.advantage (G a) (H a) + ε := by
  by_contra! h
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have hpos := hε.trans_le (le_add_self.trans (h a ha).le)
  exact (tsub_lt_self hpos hε).not_ge (Game.advantage_bind_le_of_support μ G H
    fun a ha => (lt_tsub_iff_right.mpr (h a ha)).le)

private theorem maskSlot_prime (S : LevelledSetup) (n : ℕ) (s : MaskSlot) :
    (s.prime (S.prm n)).Prime := by
  change Nat.Prime ((rList (S.tp n)).getD s.primeIndex 3)
  by_cases hs : s.primeIndex < (rList (S.tp n)).length
  · rw [List.getD_eq_getElem _ _ hs]
    exact prime_of_mem_transition_rList S n _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hs)]
    decide

private noncomputable def maskAuxGame (P : SchemeParams) (s : MaskSlot) [NeZero (s.prime P)]
    (kept : Bool) (aux : View × List ℕ) (D : List Bool → ProbComp Bool) : Game :=
  distinguishingGame ((maskChallengeLaw P s kept aux.2).map fun z =>
    encodeView (patchMaskView aux.1 s z.1 z.2)) D

private theorem maskStepGame_bind (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) (s : MaskSlot)
    (hs : s.Valid (S.prm n) L) [NeZero (s.prime (S.prm n))] (b kept : Bool)
    (D : List Bool → ProbComp Bool) :
    distinguishingGame (chainHybridWord S n L b (s.stepCut (S.prm n) kept)) D =
      (DrawComp.exactEval (drawMaskAux S n L b s)).bind (fun aux => maskAuxGame (S.prm n) s kept aux D) := by
  rw [chainHybridWord, chainHybrid_eq_maskChallenge hSamplers S n L hTests s hs,
    distinguishingGame_eq_bind]
  simp only [pmf_norm, maskAuxGame, distinguishingGame_eq_bind]

private def maskAuxPack (s : MaskSlot) (aux : View × List ℕ) : List Bool × List ℕ :=
  (encMaskWordContext (MaskWordContext.ofView aux.1 s), aux.2)

private theorem maskAuxGame_eq (P : SchemeParams) (s : MaskSlot) [NeZero (s.prime P)]
    (r : ℕ) [NeZero r] (hr : r = s.prime P) (kept : Bool) (aux : View × List ℕ)
    (D W : List Bool → ProbComp Bool)
    (hW : ∀ (A : Matrix (Fin (4 * P.t)) (Fin (P.d r)) (ZMod r))
        (y : Fin (4 * P.t) → ZMod r),
      W (encMaskInput r (4 * P.t) (P.d r) ((maskAuxPack s aux).1, A, y)) =
        D (encodeView (patchMaskView aux.1 s
          (maskOutputOfField r (4 * P.t) (P.d r) (A, y)).1
          (maskOutputOfField r (4 * P.t) (P.d r) (A, y)).2))) :
    maskAuxGame P s kept aux D = distinguishingGame
      (if kept then maskRealWord r (4 * P.t) (P.d r) (P.tau r) (P.w r) (PMF.pure (maskAuxPack s aux))
       else maskRandomWord r (4 * P.t) (P.d r) (PMF.pure (maskAuxPack s aux))) W := by
  subst r
  cases kept <;>
    simp only [maskAuxGame, maskChallengeLaw, maskOutputLaw, maskRealWord, maskRandomWord,
      Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.map_bind, PMF.map_comp,
      distinguishingGame_eq_bind, pmf_norm, Function.comp_def, hW]
  rfl

/-- The exact chain changes negligibly at any advised choice of a mask slot. The auxiliary
length and replay premises certify the stored view for support points of the exact sampler. -/
theorem secure_mask_selected_step (hMask : Statements.lem_mask_hybrid)
    (hSamplers : Statements.lem_samplers)
    (εD δ εL : ℝ) (S : LevelledSetup)
    (hTemplate : IsTemplate εD δ εL S.alpha S.theta S.delta') (hLPN : LPNAssumption εL δ)
    (L : ℕ → ℕ) (_hL : PolynomiallyBounded L) (b : Bool)
    (loc : ℕ → MaskSlot) (active : ℕ → Bool)
    (hLoc : ∀ n, active n = true → (loc n).Valid (S.prm n) (L n))
    (advice : ℕ → List Bool) (hAdvice : PolynomiallyBounded (fun n => (advice n).length))
    (D : (ℕ × List Bool) × List Bool → ProbComp Bool) (hD : IsPPTOn encAdvisedInput encBool D)
    (hTestsEventual : ∀ᶠ n in atTop, S.Tests n)
    (hBound : ∃ K : ℕ → ℕ, PolynomiallyBounded K ∧ ∀ n, S.Tests n → active n = true →
      ∀ aux ∈ (DrawComp.exactEval (drawMaskAux S n (L n) b (loc n))).support,
        (encProd encBits (encList encNat)
          (encMaskWordContext (MaskWordContext.ofView aux.1 (loc n)), aux.2)).length ≤ K n)
    (hReplay : ∀ n, S.Tests n → active n = true →
      ∀ aux ∈ (DrawComp.exactEval (drawMaskAux S n (L n) b (loc n))).support,
        ∀ A y, replayMaskWord (MaskWordContext.ofView aux.1 (loc n)) A y =
          encodeView (patchMaskView aux.1 (loc n) A y)) :
    Negligible (fun n => if active n then
      Game.advantage
        (distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n))) fun word =>
          D ((n, advice n), word))
        (distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n) + 1)) fun word =>
          D ((n, advice n), word))
      else 0) := by
  classical
  let primeNZ (n : ℕ) : NeZero ((loc n).prime (S.prm n)) := ⟨(maskSlot_prime S n (loc n)).ne_zero⟩
  let r n := if active n then (loc n).prime (S.prm n) else 3
  have hr n : active n = true → r n = (loc n).prime (S.prm n) := by
    intro ha
    simp only [r, ha, ↓reduceIte]
  let _ : ∀ n, NeZero (r n) := fun n => ⟨by
    by_cases ha : active n = true
    · rw [hr n ha]
      exact (maskSlot_prime S n (loc n)).ne_zero
    · simpa only [r, ite_eq_right ha] using (show (3 : ℕ) ≠ 0 by decide)⟩
  have hrList n : r n ∈ (S.prm n).Rlist := by
    by_cases ha : active n = true
    · rw [hr n ha]
      exact (mem_parameter_Rlist_iff S n _).mp (MaskSlot.prime_mem_rList (hLoc n ha))
    · simpa only [r, ite_eq_right ha, LevelledSetup.prm] using
        Sanity.Hybrids.three_mem_Rlist S.alpha S.theta S.delta' n
  let auxLaw n := DrawComp.exactEval (drawMaskAux S n (L n) b (loc n))
  let test n word := D ((n, advice n), word)
  let games n kept aux := maskAuxGame (S.prm n) (loc n) kept aux (test n)
  have hselect n : ∃ aux ∈ (auxLaw n).support,
      Game.advantage ((auxLaw n).bind (games n true)) ((auxLaw n).bind (games n false)) ≤
        Game.advantage (games n true aux) (games n false aux) + chainRequestError n := by
    exact exists_supported_advantage _ _ _ (by unfold chainRequestError; positivity)
  choose selected hselected hgap using hselect
  let simAdvice n := if S.Tests n ∧ active n = true then
    encProd encBits (encList encNat) (maskAuxPack (loc n) (selected n)) else []
  obtain ⟨K, hK, hKle⟩ := hBound
  have hsimAdvice : PolynomiallyBounded (fun n => (simAdvice n).length) :=
    hK.mono_of_le fun n => by
      by_cases hn : S.Tests n ∧ active n = true
      · simpa only [simAdvice, ite_eq_left hn, maskAuxPack] using hKle n hn.1 hn.2 _ (hselected n)
      · simp only [simAdvice, ite_eq_right hn, List.length_nil, Nat.zero_le]
  let encAux := encProd encBits (encList encNat)
  let decoder := Decoder.pair Decoder.bits Decoder.nat.list
  let sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × List ℕ) :=
    fun p => pure (decoder.decode p.1.2)
  have hsim : IsPPTOn encAdvisedInput encAux sim :=
    (decoder.computableInPolyTime.comp
      ((ComputableInPolyTime.fst (encProd encUnary encBits) encBits).snd')).isPPTOn
  have hsimLaw n (hn : S.Tests n) (ha : active n = true) :
      (sim ((n, simAdvice n), [])).eval = PMF.pure (maskAuxPack (loc n) (selected n)) := by
    simp only [sim, simAdvice, ite_eq_left (And.intro hn ha), decoder.decode_enc, ProbComp.eval_pure]
  let X n := if S.Tests n then
    maskRealWord (r n) (4 * (S.prm n).t) ((S.prm n).d (r n)) ((S.prm n).tau (r n)) ((S.prm n).w (r n))
      (sim ((n, simAdvice n), [])).eval
    else maskRandomWord (r n) (4 * (S.prm n).t) ((S.prm n).d (r n))
      (sim ((n, simAdvice n), [])).eval
  let Y n := maskRandomWord (r n) (4 * (S.prm n).t) ((S.prm n).d (r n))
    (sim ((n, simAdvice n), [])).eval
  have hind : NonuniformlyIndistinguishable X Y :=
    (hMask εD δ εL S.alpha S.theta S.delta' hTemplate hLPN r (fun n _ => hrList n)).1
      sim hsim simAdvice hsimAdvice
  obtain ⟨W, hW, hWagree⟩ := exists_maskReplay_test hD
  let wrapped n word := W ((n, advice n), word)
  have hAdv : Negligible (fun n => Game.advantage (distinguishingGame (X n) (wrapped n))
      (distinguishingGame (Y n) (wrapped n))) := hind advice hAdvice W hW
  apply negligible_of_eventually_le (hAdv.add negligible_chainRequestError)
  filter_upwards [hTestsEventual] with n hn
  by_cases ha : active n = true
  · have hgames (kept : Bool) : games n kept (selected n) =
        distinguishingGame (if kept then X n else Y n) (wrapped n) := by
      rw [show (if kept then X n else Y n) =
          (if kept then maskRealWord (r n) (4 * (S.prm n).t) ((S.prm n).d (r n))
            ((S.prm n).tau (r n)) ((S.prm n).w (r n)) (PMF.pure (maskAuxPack (loc n) (selected n)))
          else maskRandomWord (r n) (4 * (S.prm n).t) ((S.prm n).d (r n))
            (PMF.pure (maskAuxPack (loc n) (selected n)))) by
        simp only [X, Y, hn, ↓reduceIte, hsimLaw n hn ha]]
      apply maskAuxGame_eq _ _ _ (hr n ha)
      intro A y
      rw [show (maskAuxPack (loc n) (selected n)).1 =
        encMaskWordContext (MaskWordContext.ofView (selected n).1 (loc n)) from rfl]
      dsimp only [wrapped, test, maskOutputOfField]
      rw [hWagree, hReplay n hn ha _ (hselected n)]
    have hchain (kept : Bool) := maskStepGame_bind hSamplers S n (L n) hn (loc n) (hLoc n ha) b kept (test n)
    have hprev : distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n))) (test n) =
        (auxLaw n).bind (games n false) := by
      simpa only [MaskSlot.stepCut, Bool.toNat_false, Nat.add_zero] using hchain false
    have hnext : distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n) + 1)) (test n) =
        (auxLaw n).bind (games n true) := by
      simpa only [MaskSlot.stepCut, Bool.toNat_true] using hchain true
    simp only [ha, ↓reduceIte, Pi.add_apply]
    change Game.advantage (distinguishingGame _ (test n)) (distinguishingGame _ (test n)) ≤ _
    rw [hprev, hnext, Game.advantage_comm]
    simpa only [hgames true, hgames false, Bool.false_eq_true, ↓reduceIte] using hgap n
  · simp only [ite_eq_right ha, zero_le]

end LevelledHE.Lib.Security

end
