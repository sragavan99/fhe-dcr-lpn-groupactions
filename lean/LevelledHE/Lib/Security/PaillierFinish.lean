module

public import LevelledHE.Lib.Security.PaillierStepExact
public import LevelledHE.Lib.Security.Counting
public import LevelledHE.Statements.lem_paillier_hybrid
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm

/-! Transfer of the advised Paillier hybrid bound to adjacent exact chain views. -/

/-! Adapted from the first version’s `Lib/Secure/PaillierFinish.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter Secure SecureAlt
open scoped ENNReal NNReal

private noncomputable def paillierTemplateWord (t : ℕ) (b : Bool) (s : PaillierSlot)
    (real : Bool) (sim : ℕ → PMF View) : PMF (List Bool) :=
  (paillierTemplateLaw t b s real sim).map fun input =>
    encodeView (insertPaillierCiphertext s t input.2.2 input.2.1)

private theorem paillierTemplateWord_close {t : ℕ} {b : Bool} {s : PaillierSlot} {real : Bool}
    {sim sim' : ℕ → PMF View} {ε : ℝ≥0∞}
    (h : ∀ D ∈ (dcrModulusLaw t).support, CloseTo (sim D.modulus) (sim' D.modulus) ε) :
    CloseTo (paillierTemplateWord t b s real sim) (paillierTemplateWord t b s real sim') ε := by
  unfold paillierTemplateWord paillierTemplateLaw
  apply CloseTo.map
  apply CloseTo.bind_right (dcrModulusLaw t)
  intro D hD
  exact (h D hD).bind_left _

private noncomputable def paillierChallengeWord (t : ℕ) (real : Bool)
    (sim : ℕ → PMF (List Bool × ℕ)) : PMF (List Bool) :=
  if real then paillierRealWord t sim else paillierRandomWord t sim

private theorem paillierTemplateWord_game
    (t : ℕ) (b : Bool) (s : PaillierSlot) (real : Bool) (encAux : View ↪ List Bool)
    (sim : ℕ → PMF View) (sim' : ℕ → PMF (List Bool × ℕ))
    (D W : List Bool → ProbComp Bool)
    (hSim : ∀ m ∈ (dcrModulusLaw t).support,
      sim' m.modulus = (sim m.modulus).map fun v =>
        (encAux v, readPaillierPlaintext s m.modulus b v))
    (hW : ∀ N v c, W (encPaillierInput (N, encAux v, c)) =
      D (encodeView (insertPaillierCiphertext s t c v))) :
    distinguishingGame (paillierTemplateWord t b s real sim) D =
      distinguishingGame (paillierChallengeWord t real sim') W := by
  cases real <;>
    simp only [paillierTemplateWord, paillierTemplateLaw, paillierChallengeWord,
      Bool.false_eq_true, ↓reduceIte, paillierRandomWord, paillierRealWord,
      distinguishingGame_eq_bind, pmf_norm, paillierResponse, Function.comp_def]
  all_goals
    apply PMF.bind_congr_on_support
    intro m hm
    rw [hSim m hm]
    simp only [pmf_norm, Function.comp_def, hW]

private theorem chainHybridWord_eq_paillierTemplateWord (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n L : ℕ) (b : Bool) (s : PaillierSlot) (hTests : S.Tests n)
    (hs : s.Valid (S.prm n) L) (real : Bool)
    (hD : ∀ D ∈ (dcrModulusLaw (S.prm n).t).support, IsModulus (S.prm n).t D.modulus) :
    let P := S.prm n
    chainHybridWord S n L b (s.index P + if real then 1 else 0) =
      paillierTemplateWord P.t b s real
        (fun N => DrawComp.exactEval (drawPaillierTemplate P (logLam n) L b s N)) := by
  have hModulus : ∀ t v : ℕ, 64 ≤ t →
      DrawComp.exactEval (drawModulus t v) = (dcrModulusLaw t).map fun d => some d.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _, _⟩ := hSamplers
    exact h
  dsimp only
  rw [chainHybridWord,
    chainHybrid_exact_paillierTemplate hSamplers S n L b s hTests hs real hD
      (hModulus _ _ hTests.t_ge)]
  simp only [paillierTemplateWord, PMF.map_comp]
  rfl

/-- Every coordinate stored by a valid Paillier slot is bounded by the chain draw count. -/
theorem paillierSlot_coordinates_le_chainDrawBudget {P : SchemeParams} {L : ℕ} {s : PaillierSlot}
    (hs : s.Valid P L) :
    match s with
    | .challenge => True
    | .keyBit i j => i ≤ chainDrawBudget P L ∧ j ≤ chainDrawBudget P L
    | .monomial i h j => i ≤ chainDrawBudget P L ∧ h ≤ chainDrawBudget P L ∧ j ≤ chainDrawBudget P L := by
  have hidx := (PaillierSlot.index_lt hs).le.trans (chainSlots_le_chainDrawBudget P L)
  cases s with
  | challenge => trivial
  | keyBit i j =>
    have hbit : j < 4 * P.t := hs.2
    have hl : 0 < layerSlots P := by
      unfold layerSlots
      omega
    have hi := Nat.le_mul_of_pos_right i hl
    simp only [PaillierSlot.index, keyBitSlot] at hidx
    exact ⟨by omega, by omega⟩
  | monomial i h j =>
    have hh : h < P.Gamma := hs.2.1
    have hj : j < (monomialSets P.toTransitionParams).length := hs.2.2
    have ht : 0 < transitionSlots P := by
      unfold transitionSlots
      omega
    have hl : 0 < layerSlots P := by
      have hpos := Nat.mul_pos (by omega : 0 < P.Gamma) ht
      unfold layerSlots
      omega
    have hi := Nat.le_mul_of_pos_right i hl
    have htransition := Nat.le_mul_of_pos_right h ht
    simp only [PaillierSlot.index, monomialSlot, transitionStart] at hidx
    exact ⟨by omega, by omega, by omega⟩

/-- Apply the Paillier hybrid theorem to the capped template simulator and to the test
which reinserts the challenge ciphertext. The two capped-to-exact errors add. -/
theorem secure_paillier_selected_step_of_machines
    (hSamplers : Statements.lem_samplers) (hPaillier : Statements.lem_paillier_hybrid)
    (hAsymptotics : Statements.lem_param_asymptotics)
    (εD δ εL : ℝ) (hεD : 0 < εD) (S : LevelledSetup)
    (hTemplate : IsTemplate εD δ εL S.alpha S.theta S.delta') (hDCR : DCRAssumption εD)
    (L : ℕ → ℕ) (b : Bool) (loc : ℕ → PaillierSlot) (active : ℕ → Bool)
    (hLoc : ∀ n, active n = true → (loc n).Valid (S.prm n) (L n))
    (advice : ℕ → List Bool) (D : (ℕ × List Bool) × List Bool → ProbComp Bool)
    (encAux : View ↪ List Bool)
    (Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × ℕ))
    (hSim : IsPPTOn encAdvisedInput (encProd encBits encNat) Sim)
    (simAdvice : ℕ → List Bool) (hSimAdvice : PolynomiallyBounded (fun n => (simAdvice n).length))
    (W : (ℕ × List Bool) × List Bool → ProbComp Bool) (hW : IsPPTOn encAdvisedInput encBool W)
    (wordAdvice : ℕ → List Bool) (hWordAdvice : PolynomiallyBounded (fun n => (wordAdvice n).length))
    (hModulus : ∀ n, S.Tests n → ∀ m ∈ (dcrModulusLaw (S.prm n).t).support,
      IsModulus (S.prm n).t m.modulus)
    (hSimLaw : ∀ n, S.Tests n → active n = true → ∀ N, IsModulus (S.prm n).t N →
      (Sim ((n, simAdvice n), encNat N)).eval =
        (drawPaillierTemplate (S.prm n) (logLam n) (L n) b (loc n) N).run.eval.map
          (fun v => (encAux v, readPaillierPlaintext (loc n) N b v)))
    (hReplay : ∀ n, S.Tests n → active n = true → ∀ N v c,
      W ((n, wordAdvice n), encPaillierInput (N, encAux v, c)) =
        D ((n, advice n), encodeView (insertPaillierCiphertext (loc n) (S.prm n).t c v)))
    (loss : ℕ → ℝ≥0) (hLoss : Negligible loss)
    (hCloser : ∀ n, S.Tests n → active n = true → ∀ N, IsModulus (S.prm n).t N →
      CloseTo (drawPaillierTemplate (S.prm n) (logLam n) (L n) b (loc n) N).run.eval
        (DrawComp.exactEval (drawPaillierTemplate (S.prm n) (logLam n) (L n) b (loc n) N))
        (loss n : ℝ≥0∞)) :
    Negligible (fun n => if active n then
      Game.advantage
        (distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n))) fun word =>
          D ((n, advice n), word))
        (distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n) + 1)) fun word =>
          D ((n, advice n), word))
      else 0) := by
  let error n := Real.toNNReal ((2 : ℝ) ^ (-dcrExponent εD (S.prm n).t))
  have he : Negligible error := negligible_paillier_step hAsymptotics S hTemplate
  have hTests : ∀ᶠ n in atTop, S.Tests n :=
    tests_eventually hAsymptotics S hTemplate
  obtain ⟨n₀, hBound⟩ := hPaillier εD S.alpha S.theta S.delta' hεD hDCR
    hTemplate.one_lt_theta_mul_eps Sim hSim simAdvice hSimAdvice W hW wordAdvice hWordAdvice
  apply negligible_of_eventually_le ((hLoss.add he).add hLoss)
  filter_upwards [hTests, eventually_ge_atTop n₀] with n hn hlarge
  by_cases ha : active n = true
  · let P := S.prm n
    let s := loc n
    let exactSim N := DrawComp.exactEval (drawPaillierTemplate P (logLam n) (L n) b s N)
    let cappedSim N := (drawPaillierTemplate P (logLam n) (L n) b s N).run.eval
    let sim N := (Sim ((n, simAdvice n), encNat N)).eval
    let d word := D ((n, advice n), word)
    let w word := W ((n, wordAdvice n), word)
    let G real := distinguishingGame (paillierTemplateWord P.t b s real exactSim) d
    let C real := distinguishingGame (paillierTemplateWord P.t b s real cappedSim) d
    let B real := distinguishingGame (paillierChallengeWord P.t real sim) w
    have hEq (real : Bool) : C real = B real :=
      paillierTemplateWord_game P.t b s real encAux cappedSim sim d w
        (fun m hm => hSimLaw n hn ha m.modulus (hModulus n hn m hm)) (hReplay n hn ha)
    have hCl (real : Bool) : Game.advantage (C real) (G real) ≤ loss n := by
      have hc : CloseTo (paillierTemplateWord P.t b s real cappedSim)
          (paillierTemplateWord P.t b s real exactSim) (loss n : ℝ≥0∞) :=
        paillierTemplateWord_close (fun m hm =>
          hCloser n hn ha m.modulus (hModulus n hn m hm))
      apply ENNReal.coe_le_coe.mp
      simp only [C, G, distinguishingGame_eq_bind]
      exact Game.coe_advantage_bind_le_of_closeTo hc (fun x => (d x).eval)
    have hPrev : distinguishingGame (chainHybridWord S n (L n) b (s.index P)) d = G false := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, G] using
        congrArg (fun law => distinguishingGame law d)
          (chainHybridWord_eq_paillierTemplateWord hSamplers S n (L n) b s hn (hLoc n ha) false (hModulus n hn))
    have hNext : distinguishingGame (chainHybridWord S n (L n) b (s.index P + 1)) d = G true := by
      simpa only [↓reduceIte, G] using
        congrArg (fun law => distinguishingGame law d)
          (chainHybridWord_eq_paillierTemplateWord hSamplers S n (L n) b s hn (hLoc n ha) true (hModulus n hn))
    have hMid : Game.advantage (C false) (C true) ≤ error n := by
      rw [hEq false, hEq true, Game.advantage_comm]
      apply NNReal.coe_le_coe.mp
      rw [show (error n : ℝ) = (2 : ℝ) ^ (-dcrExponent εD P.t) from
        Real.coe_toNNReal _ (Real.rpow_nonneg (by norm_num) _)]
      simpa only [B, paillierChallengeWord, ↓reduceIte, Bool.false_eq_true, P, sim, w, LevelledSetup.prm]
        using hBound n hlarge
    simp only [ha, ↓reduceIte, Pi.add_apply]
    change Game.advantage (distinguishingGame (chainHybridWord S n (L n) b (s.index P)) d)
      (distinguishingGame (chainHybridWord S n (L n) b (s.index P + 1)) d) ≤ _
    rw [hPrev, hNext]
    have hGC : Game.advantage (G false) (C false) ≤ loss n := by
      rw [Game.advantage_comm]
      exact hCl false
    calc
      _ ≤ Game.advantage (G false) (C false) + Game.advantage (C false) (G true) :=
        Game.advantage_triangle _ _ _
      _ ≤ loss n + (Game.advantage (C false) (C true) + Game.advantage (C true) (G true)) :=
        add_le_add hGC (Game.advantage_triangle _ _ _)
      _ ≤ loss n + (error n + loss n) := add_le_add le_rfl (add_le_add hMid (hCl true))
      _ = _ := (add_assoc _ _ _).symm
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, zero_le]

end LevelledHE.Lib.Security

end
