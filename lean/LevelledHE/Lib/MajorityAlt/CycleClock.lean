module

public import LevelledHE.Defs.Amend.KDM
public import LevelledHE.Defs.Template
import LevelledHE.Lib.FHE.CycleDecay
import LevelledHE.Lib.Reductions.Paillier
import LevelledHE.Lib.KDM.Decay
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind

/-! Strict PPT clocking on cycle-game inputs and the security consequence of the squared bound. -/

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Crypto Cslib.Probability Filter Turing.MultiTapeTM
open scoped NNReal

private theorem encAdvisedInput_length (u : (ℕ × List Bool) × List Bool) :
    (encAdvisedInput u).length = 4 * u.1.1 + 2 * u.1.2.length + 3 + u.2.length := by
  simp only [encAdvisedInput, encAdvisedInputWith, length_encProd, encUnary_apply,
    List.length_replicate, encBits_apply]
  omega

/-- A test with a polynomial clock on a class of inputs admits a strict PPT realization that
agrees in law on that class. The class can be arbitrary and need never be decided by the test. -/
theorem exists_ppt_of_polynomial_clock_on (D : AdvisedTest) {budget : ℕ → ℕ}
    (hBudget : PolynomiallyBounded budget) :
    ∃ test : (ℕ × List Bool) × List Bool → ProbComp Bool,
      IsPPTOn encAdvisedInput encBool test ∧
      ∀ u, D.time u ≤ budget u.1.1 → (test u).eval = (D.run u).eval := by
  let input := {u : (ℕ × List Bool) × List Bool // D.time u ≤ budget u.1.1}
  let enc : input ↪ List Bool := ⟨fun a => encAdvisedInput a.1,
    fun _ _ h => Subtype.ext (encAdvisedInput.injective h)⟩
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hBudget
  obtain ⟨k, State, hfin, M, hM⟩ := D.realized
  have hrun : ComputesInTimeOn enc encBool (fun a : input => D.time a.1)
      (fun a : input => D.run a.1) := ⟨k, State, hfin, M, fun a => hM a.1⟩
  have htime : PolyBounded (fun a : input => (enc a).length) (fun a => D.time a.1) := by
    refine PolyBounded.of_forall_le c d fun u => u.2.trans ((hcd _).trans ?_)
    apply Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _)
    change u.1.1.1 ≤ (encAdvisedInput u.1).length
    rw [encAdvisedInput_length]
    omega
  obtain ⟨test, htest, heval⟩ := (hrun.isPPTOn htime).exists_bool_factor
    (words := encAdvisedInput) (toWords := Subtype.val) (fun _ => rfl)
  exact ⟨test, htest, fun u hu => congrArg ProbComp.eval (heval ⟨u, hu⟩).symm⟩

private theorem distinguishingGame_eq_on_support (law : PMF (List Bool))
    {test test' : List Bool → ProbComp Bool}
    (h : ∀ w ∈ law.support, (test w).eval = (test' w).eval) :
    distinguishingGame law test = distinguishingGame law test' := by
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
  exact Probability.PMF.bind_congr_on_support _ _ _ h

private theorem exb_multiplier_ge_half {α θ δ' : ℚ} {lam : ℕ}
    (htest : SetupTests α θ δ' lam) :
    (1 / 2 : ℝ) ≤ 1 - 8 * ((params α θ δ' lam).t : ℝ) / (params α θ δ' lam).Xi := by
  let p := params α θ δ' lam
  have ht : 0 < p.t := lt_of_lt_of_le (by decide) htest.t_ge
  have hXi : 16 * p.t ≤ p.Xi := KDM.Xi_ge_sixteen_mul_t htest
  have hXiR : (16 : ℝ) * p.t ≤ p.Xi := by exact_mod_cast hXi
  have hp : 0 < (p.Xi : ℝ) := by
    have h : (0 : ℝ) < p.t := by exact_mod_cast ht
    linarith only [h, hXiR]
  have hdiv : (8 : ℝ) * p.t / p.Xi ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith only [hXiR])
  linarith only [hdiv]

/-- The quadratic estimate implies bit-game security. The CYC test is extended to strict PPT
using its support clock, so no time bound on malformed CYC inputs is needed. -/
theorem exb_secure_of_squared_reduction {α θ δ' : ℚ} (hθ : 0 < (θ : ℝ))
    (hTests : ∀ᶠ lam in atTop, SetupTests α θ δ' lam)
    (hDecay : ∀ᶠ lam in atTop, exbSamplingError (params α θ δ' lam) 1 ≤
      (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2) / 2))
    (adviceCost : ℕ) (π : Polynomial ℕ)
    (hReduction : ∀ A : AdvisedTest, ∃ B : AdvisedTest,
      ∀ lam, SetupTests α θ δ' lam → ∀ (a : List Bool) (S : ℝ),
        let t := (params α θ δ' lam).t
        A.SizeAtMostOn lam a {w | w.length = 4 * t * (4 * t + 2)} S →
        B.SizeAtMostOn lam a ((keyCycleGame α θ δ' lam false).support ∪
          (keyCycleGame α θ δ' lam true).support)
          (2 * S + (((π.eval lam : ℕ) : ℝ) + (adviceCost * a.length : ℕ))) ∧
        (1 - 8 * (t : ℝ) / (params α θ δ' lam).Xi) *
          (A.advantage lam a (exbGame α θ δ' lam false) (exbGame α θ δ' lam true) : ℝ) ^ 2 ≤
            (keyCycleAdvantage α θ δ' lam (B.atSize lam a) : ℝ) +
              2 * exbSamplingError (params α θ δ' lam) 1)
    (hCycle : KeyCycleAssumption α θ δ') :
    NonuniformlyIndistinguishable (fun lam => exbGame α θ δ' lam false)
      (fun lam => exbGame α θ δ' lam true) := by
  intro a ha test htest
  obtain ⟨time, htimeB, htime⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp htest
  obtain ⟨c, d, hcd⟩ := htimeB.exists_le
  let A : AdvisedTest := ⟨test, time, htime⟩
  obtain ⟨B, hB⟩ := hReduction A
  let t := fun lam => (params α θ δ' lam).t
  let L := fun lam => 4 * lam + 2 * (a lam).length + 3 + 4 * t lam * (4 * t lam + 2)
  let S := fun lam => (a lam).length + c * (L lam + 1) ^ d
  let R := fun lam => 2 * S lam + π.eval lam + adviceCost * (a lam).length
  have ht : PolynomiallyBounded t := Lib.Reductions.polynomiallyBounded_paillier_t α θ δ' hθ
  have hL : PolynomiallyBounded L := by
    dsimp only [L]
    fun_prop
  have hS : PolynomiallyBounded S := by
    dsimp only [S]
    fun_prop
  have hπ := PolynomiallyBounded.polynomial_eval π
  have hR : PolynomiallyBounded R := by
    dsimp only [R]
    fun_prop
  have hA (lam : ℕ) : A.SizeAtMostOn lam (a lam)
      {w | w.length = 4 * t lam * (4 * t lam + 2)} (S lam : ℝ) := by
    constructor
    · exact_mod_cast (show (a lam).length ≤ S lam from Nat.le_add_right _ _)
    · intro w hw
      change w.length = 4 * t lam * (4 * t lam + 2) at hw
      have hlen : (encAdvisedInput ((lam, a lam), w)).length = L lam := by
        rw [encAdvisedInput_length, hw]
      have h := hcd ((lam, a lam), w)
      rw [hlen] at h
      exact_mod_cast (h.trans (Nat.le_add_left _ _))
  obtain ⟨testB, htestB, hevalB⟩ := exists_ppt_of_polynomial_clock_on B hR
  let cycAdv := fun lam => keyCycleAdvantage α θ δ' lam (fun w => testB ((lam, a lam), w))
  have hcycN : Negligible cycAdv := hCycle a ha testB htestB
  let ε := fun lam : ℕ => Real.toNNReal ((2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2) / 2))
  have hε : Negligible ε := Lib.FHE.negligible_two_rpow_cycle_logSquare
  have hnegl : Negligible (fun lam => NNReal.sqrt (2 * (cycAdv lam + 2 * ε lam))) := by
    apply Negligible.sqrt
    exact (hcycN.add (hε.const_mul 2)).const_mul 2
  apply negligible_of_eventually_le hnegl
  filter_upwards [hTests, hDecay] with lam hTest hDecay
  have hred := hB lam hTest (a lam) (S lam : ℝ) (hA lam)
  have hclock (w : List Bool) (hw : w ∈ (keyCycleGame α θ δ' lam false).support ∪
      (keyCycleGame α θ δ' lam true).support) : (B.time ((lam, a lam), w)) ≤ R lam := by
    have h := hred.1.2 w hw
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [R, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using h
  have heq (bit : Bool) :
      distinguishingGame (keyCycleGame α θ δ' lam bit) (B.atSize lam (a lam)) =
      distinguishingGame (keyCycleGame α θ δ' lam bit) (fun w => testB ((lam, a lam), w)) := by
    apply distinguishingGame_eq_on_support
    intro w hw
    have hmem : w ∈ (keyCycleGame α θ δ' lam false).support ∪
        (keyCycleGame α θ δ' lam true).support := by
      cases bit
      · exact Or.inl hw
      · exact Or.inr hw
    exact (hevalB _ (hclock w hmem)).symm
  have hcongr : keyCycleAdvantage α θ δ' lam (B.atSize lam (a lam)) = cycAdv lam :=
    congrArg₂ Game.advantage (heq false) (heq true)
  have hsquare := hred.2
  rw [hcongr] at hsquare
  let adv := A.advantage lam (a lam) (exbGame α θ δ' lam false) (exbGame α θ δ' lam true)
  change adv ≤ _
  have hhalf := mul_le_mul_of_nonneg_right (exb_multiplier_ge_half hTest)
    (sq_nonneg (adv : ℝ))
  have hεcast : (ε lam : ℝ) = (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2) / 2) :=
    Real.coe_toNNReal _ (by positivity)
  rw [← hεcast] at hDecay
  have hle : adv ^ 2 ≤ 2 * (cycAdv lam + 2 * ε lam) := by
    apply NNReal.coe_le_coe.mp
    push_cast
    change (1 - 8 * (t lam : ℝ) / (params α θ δ' lam).Xi) * (adv : ℝ) ^ 2 ≤
      (cycAdv lam : ℝ) + 2 * exbSamplingError (params α θ δ' lam) 1 at hsquare
    linarith only [hhalf, hsquare, hDecay]
  simpa only [NNReal.sqrt_sq] using NNReal.sqrt_le_sqrt.mpr hle

end LevelledHE.Lib.MajorityAlt

end
