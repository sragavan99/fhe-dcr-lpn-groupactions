module

public import LevelledHE.Lib.SESecurity.Advised
public import LevelledHE.Lib.SESecurity.Quantitative
public import LevelledHE.Lib.SESecurity.Threshold
import CslibFrontier.Crypto.Negligible.Dyadic

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Crypto Cslib.Probability Filter SE
open scoped NNReal

set_option exponentiation.threshold 512 in
/-- Section 10's levelled bounds for one advised machine, obtained by clocking it
on the support and applying the quantitative reduction to the resulting circuit family. -/
theorem levelled_security_bounds (hChain : Statements.lem_se_chain)
    (hIdeal : Statements.lem_se_ideal) (hHybrid : Statements.lem_se_hybrid_step)
    (hInstance : Statements.lem_se_instance) (hTests : Statements.lem_se_tests)
    (hUniform : Statements.lem_se_uniform_sampler)
    (P : PrimeSampler) (ε : ℝ) (hε : 2 / 3 < ε) (hε' : ε < 1)
    (hDDH : SEDDHAssumption P seT ε) : LevelledSecurityBounds P ε := by
  intro L hL A advice hA
  dsimp only
  obtain ⟨D, hD, hAdv⟩ :=
    exists_levelledCircuitFamily_of_advisedTest hTests hChain P L hL A advice hA
  obtain ⟨I, _, hReduce⟩ := exists_quantitative_reduction hIdeal hHybrid hInstance hTests hUniform
  obtain ⟨ell₀, hFrom⟩ := hDDH.2.2.2 I
  obtain ⟨hRbound, hQuant⟩ := hReduce P ε hε hε' hDDH ell₀ hFrom L D
  let R (lam : ℕ) := 2 ^ 12 + lam + L lam + booleanCircuitSize (D lam)
  have hR : PolynomiallyBounded R := by dsimp only [R]; fun_prop
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hR
  let K : ℝ := (c : ℝ) + 1
  have hK : 1 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) c]
  have hC (lam : ℕ) : (R lam : ℝ) ≤ K * ((lam : ℝ) + 2) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    have h := (hcd lam).trans
      (Nat.mul_le_mul (Nat.le_succ c) (Nat.pow_le_pow_left (by omega : lam + 1 ≤ lam + 2) d))
    dsimp only [K]
    exact_mod_cast h
  let cD := (max 1 (⌈(d : ℝ)⌉ + ⌈Real.logb 2 K⌉) : ℤ).toNat
  have hcD : 1 ≤ cD := by
    dsimp only [cD]
    have h : (1 : ℤ) ≤ max 1 (⌈(d : ℝ)⌉ + ⌈Real.logb 2 K⌉) := le_max_left _ _
    omega
  have hQuant := hQuant cD hcD (hRbound K d hK hC)
  let Vsec := max (2 ^ 512) (max ⌈(ell₀ : ℝ) ^ (2 / 3 : ℝ)⌉₊
      ⌈(128 * cD : ℝ) ^ (2 / (3 * ε - 2))⌉₊)
  let cutoff := 2 ^ (Vsec - 1) - 1
  let adv lam := levelledAdvantage P A lam (L lam) (advice lam)
  let primeLoss lam := 4 * P.delta (SE.params lam).t + 2 * P.epsilon (SE.params lam).t
  let exponential lam := (2 : ℝ) ^ (-seddhExponent ε (SE.params lam).ell / 3)
  have hTail (lam : ℕ) (hlam : cutoff ≤ lam) :
      (SE.params lam).t ∈ P.lengths ∧
      (adv lam : ℝ) ≤ primeLoss lam + exponential lam ∧
      (P.IsUniform → (adv lam : ℝ) ≤ exponential lam) := by
    have hv : Vsec ≤ logLam lam := (hQuant lam).1.mpr hlam
    obtain ⟨ht, _, _, hDom, _, _, _, _, hAdvLoss, hPrime, hUnif, _⟩ := (hQuant lam).2 hv
    have h := (hAdv lam ht).trans hAdvLoss
    exact ⟨hDom, h.trans hPrime, fun hU => h.trans (hUnif hU)⟩
  have hExp := negligible_exponential_residual hInstance hε hε'
  have hExp0 (lam : ℕ) : 0 ≤ exponential lam := by dsimp only [exponential]; positivity
  let err lam : ℝ≥0 := if cutoff ≤ lam then Real.toNNReal (exponential lam) else 1
  refine ⟨⟨err, negligible_of_eventually_le hExp ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop cutoff] with lam hlam
    exact le_of_eq (ite_eq_left hlam)
  · intro lam hDom
    by_cases hlam : cutoff ≤ lam
    · simpa only [err, ite_eq_left hlam, Real.coe_toNNReal _ (hExp0 lam)] using (hTail lam hlam).2.1
    · have hOne : (adv lam : ℝ) ≤ 1 := by exact_mod_cast Game.advantage_le_one _ _
      have hd := ENNReal.toReal_nonneg.trans (P.failure_le _ hDom)
      have he := ENNReal.toReal_nonneg.trans (P.atom_le _ hDom 2 Nat.prime_two)
      simp only [err, ite_eq_right hlam, NNReal.coe_one]
      linarith only [hOne, hd, he]
  · filter_upwards [eventually_ge_atTop cutoff] with lam hlam
    exact (hTail lam hlam).2.1
  · intro hU
    have h : ∀ᶠ lam in atTop, (adv lam : ℝ) ≤ exponential lam := by
      filter_upwards [eventually_ge_atTop cutoff] with lam hlam
      exact (hTail lam hlam).2.2 hU
    refine ⟨negligible_of_eventually_le hExp ?_, h⟩
    filter_upwards [h] with lam hlam
    exact NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal _ (hExp0 lam)])

end LevelledHE.Lib.SESecurity

end
