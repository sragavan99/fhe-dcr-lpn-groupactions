module

public import LevelledHE.Statements.lem_g_params
public import LevelledHE.Defs.G.LevelledCorrectness
public import LevelledHE.Defs.G.LevelledHybrids
public import CslibFrontier.Crypto.Negligible.InversePolynomial
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import LevelledHE.Lib.FHE.CycleDecay
import LevelledHE.Lib.Params.Growth

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Crypto Filter LevelledHE.G
open scoped NNReal

theorem dictionarySize_positive (g : Grid) : 1 ≤ g.J := by
  unfold Grid.J
  have hm : 0 ∈ Finset.range (min g.b g.g + 1) := Finset.mem_range.2 (by omega)
  simpa using (Finset.single_le_sum (f := fun i => g.b.choose i) (fun i _ => Nat.zero_le _)
    hm : g.b.choose 0 ≤ _)

theorem eventualEvalParametersReady (hp : Statements.lem_g_params) :
    ∀ᶠ lam : ℕ in atTop, EvalParametersReady (G.params lam) := by
  obtain ⟨hfinite, _, _, _, _, hready, _⟩ := hp
  filter_upwards [hready, eventually_ge_atTop (1 : ℕ)] with lam hready hlam
  obtain ⟨hsize, _, _, hv, hdictionary⟩ := hfinite lam
  exact ⟨hv hlam, hsize, hdictionary, dictionarySize_positive _, hready⟩

theorem dictionarySize_polynomiallyBounded (hp : Statements.lem_g_params) :
    PolynomiallyBounded (fun lam => (G.params lam).J) := by
  apply (PolynomiallyBounded.of_forall_le 4 1
    (f := fun lam => 2 * (lam + 2)) (by intro lam; simp; omega)).mono
  filter_upwards [hp.2.2.2.2.2.1] with lam h
  exact h.1.trans (Lib.Params.pow_clog_le_two_mul (by omega))

theorem samplingCalls_polynomiallyBounded (hp : Statements.lem_g_params) {depths arities : ℕ → ℕ}
    (hd : PolynomiallyBounded depths) (ha : PolynomiallyBounded arities) :
    PolynomiallyBounded (fun lam => levelledSamplingCalls (G.params lam) (depths lam) (arities lam)) := by
  unfold levelledSamplingCalls
  have hJ := dictionarySize_polynomiallyBounded hp
  fun_prop

theorem ddhBudget_eventually_ge (hp : Statements.lem_g_params) {ε : ℝ} (hε : 0 < ε)
    {size : ℕ → ℕ} (hs : PolynomiallyBounded size) :
    ∀ᶠ lam in atTop, (size lam : ℝ) ≤ 2 ^ ddhExponent (G.params lam).b ε := by
  obtain ⟨degree, hdegree⟩ := hs
  let p : Polynomial ℝ := Polynomial.X ^ degree + 1
  have hpos (n : ℕ) : 0 < p.eval (n : ℝ) := by simp [p]; positivity
  filter_upwards [hdegree, hp.2.2.2.2.1 ε hε p hpos] with lam hlam hbound
  exact (show (size lam : ℝ) ≤ p.eval (lam : ℝ) from by
    have hle : (size lam : ℝ) ≤ (lam : ℝ) ^ degree := by exact_mod_cast hlam
    simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    linarith).trans hbound.1

theorem parameterErrors_negligible (hp : Statements.lem_g_params) {ε : ℝ} (hε : 0 < ε) :
    Negligible (fun lam => Real.toNNReal (2 ^ (-ddhExponent (G.params lam).b ε))) ∧
    Negligible (fun lam => Real.toNNReal (setupError (G.params lam).b)) ∧
    Negligible (fun lam => Real.toNNReal (actionError (G.params lam).b)) := by
  have hbound (k : ℕ) :
      ∀ᶠ lam : ℕ in atTop,
        2 ^ (-ddhExponent (G.params lam).b ε) ≤ 1 / (lam : ℝ) ^ k ∧
        setupError (G.params lam).b ≤ 1 / (lam : ℝ) ^ k ∧
        actionError (G.params lam).b ≤ 1 / (lam : ℝ) ^ k := by
    let p : Polynomial ℝ := Polynomial.X ^ k + 1
    have hpos (n : ℕ) : 0 < p.eval (n : ℝ) := by simp [p]; positivity
    filter_upwards [hp.2.2.2.2.1 ε hε p hpos, eventually_ge_atTop (1 : ℕ)] with lam hb hl
    have hnat : (1 : ℝ) ≤ lam := by exact_mod_cast hl
    have hp₁ : 1 ≤ p.eval (lam : ℝ) := by simp [p]
    have hle : 1 / p.eval (lam : ℝ) ≤ 1 / (lam : ℝ) ^ k := by
      apply one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hnat) _)
      simp [p]
    refine ⟨hb.2.1.trans hle, hb.2.2.1.trans hle, ?_⟩
    have hact : 0 ≤ actionError (G.params lam).b := by unfold actionError; positivity
    have hact' := mul_le_mul_of_nonneg_right hp₁ hact
    rw [one_mul] at hact'
    exact (hact'.trans hb.2.2.2).trans hle
  refine ⟨negligible_iff_eventually_le_inv_pow.mpr fun k => ?_,
    negligible_iff_eventually_le_inv_pow.mpr fun k => ?_,
    negligible_iff_eventually_le_inv_pow.mpr fun k => ?_⟩ <;>
    filter_upwards [hbound k] with lam h <;>
    apply NNReal.coe_le_coe.mp <;>
    push_cast
  · rw [Real.coe_toNNReal _ (by positivity : 0 ≤ (2 : ℝ) ^ (-ddhExponent (G.params lam).b ε))]
    exact h.1
  · rw [Real.coe_toNNReal _ (by unfold setupError; positivity : 0 ≤ setupError (G.params lam).b)]
    exact h.2.1
  · rw [Real.coe_toNNReal _ (by unfold actionError; positivity : 0 ≤ actionError (G.params lam).b)]
    exact h.2.2

theorem laneError_negligible :
    Negligible (fun lam => Real.toNNReal (levelledLaneError (G.params lam))) := by
  apply negligible_of_eventually_le Lib.FHE.negligible_two_rpow_cycle_logSquare
  have hlog₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  filter_upwards [Lib.Params.logLam_bounds, Lib.Params.tendsto_logSize.eventually_ge_atTop 0] with
    lam hv hz
  apply Real.toNNReal_mono
  have hsquare := pow_le_pow_left₀ hz hv.1 2
  change (Real.logb 2 (lam : ℝ)) ^ 2 ≤ ((G.params lam).v : ℝ) ^ 2 at hsquare
  rw [Real.rpow_def_of_pos (by norm_num),
    show levelledLaneError (G.params lam) =
      Real.exp (Real.log 2 + -100 * (((G.params lam).v : ℝ) ^ 2 + 1)) by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
      rfl,
    Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_right hlog₂ (sq_nonneg (Real.logb 2 (lam : ℝ)))
  nlinarith only [hsquare, hlog₂, h₁, sq_nonneg ((G.params lam).v : ℝ)]

theorem correctnessError_negligible (hp : Statements.lem_g_params) {depths arities : ℕ → ℕ}
    (hd : PolynomiallyBounded depths) (ha : PolynomiallyBounded arities) :
    Negligible (fun lam => Real.toNNReal
      (levelledCorrectnessError (G.params lam) (depths lam) (arities lam))) := by
  obtain ⟨_, hs, he⟩ := parameterErrors_negligible hp (ε := 1) (by norm_num)
  have hcalls := samplingCalls_polynomiallyBounded hp hd ha
  refine (hs.add (he.polynomiallyBounded_mul hcalls) |>.add laneError_negligible).congr' <|
    Eventually.of_forall fun lam => ?_
  have hsetup : 0 ≤ setupError (G.params lam).b := by unfold setupError; positivity
  have haction : 0 ≤ actionError (G.params lam).b := by unfold actionError; positivity
  have hlane : 0 ≤ levelledLaneError (G.params lam) := by unfold levelledLaneError; positivity
  apply NNReal.coe_injective
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ hsetup, Real.coe_toNNReal _ haction, Real.coe_toNNReal _ hlane]
  rw [Real.coe_toNNReal _ (by unfold levelledCorrectnessError; positivity)]
  rfl

theorem securityError_negligible (hp : Statements.lem_g_params) {ε : ℝ} (hε : 0 < ε)
    {depths : ℕ → ℕ} (hd : PolynomiallyBounded depths) :
    Negligible (fun lam => Real.toNNReal
      (2 * levelledSamplingError (G.params lam) (depths lam) +
        2 * (depths lam * (G.params lam).J + 1) *
          (2 ^ (-ddhExponent (G.params lam).b ε) +
            2 * levelledSamplingError (G.params lam) (depths lam)))) := by
  obtain ⟨hddh, _, he⟩ := parameterErrors_negligible hp hε
  have hcalls := samplingCalls_polynomiallyBounded hp hd (PolynomiallyBounded.const 1)
  have hJ := dictionarySize_polynomiallyBounded hp
  have hsteps : PolynomiallyBounded (fun lam => 2 * (depths lam * (G.params lam).J + 1)) := by
    fun_prop
  have hdelta := (he.polynomiallyBounded_mul hcalls).polynomiallyBounded_mul
    (PolynomiallyBounded.const 2)
  refine (hdelta.add ((hddh.add hdelta).polynomiallyBounded_mul hsteps)).congr' <|
    Eventually.of_forall fun lam => ?_
  have haction : 0 ≤ actionError (G.params lam).b := by unfold actionError; positivity
  have hddh₀ : 0 ≤ (2 : ℝ) ^ (-ddhExponent (G.params lam).b ε) := by positivity
  apply NNReal.coe_injective
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ haction, Real.coe_toNNReal _ hddh₀, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  rw [Real.coe_toNNReal _ (by unfold levelledSamplingError; positivity)]
  rfl

end LevelledHE.Lib.GSecurity

end
