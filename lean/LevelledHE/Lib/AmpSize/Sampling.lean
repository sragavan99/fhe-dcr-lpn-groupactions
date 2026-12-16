module

public import LevelledHE.Sanity.Amplifier
public import LevelledHE.Sanity.Assumptions
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Probabilistic.BoundedUniform
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.PMF.Pointwise
public import CslibFrontier.Probability.StatisticalDistance.ClosedForm
public import CslibFrontier.Probability.StatisticalDistance.Product
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-! Fair-bit scalar draws and the hardwired top-up coin for the amplifier. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- A coin sampled by comparing a binary value of the prescribed width to a hardwired cutoff. -/
noncomputable def cutoffCoin (width cutoff : ℕ) : ProbComp Bool :=
  (fun value => decide (value < cutoff)) <$> ProbComp.sampleBinaryNat width

theorem isPPTOn_cutoffCoin :
    IsPPTOn (encProd encUnary encNat) encBool (fun p : ℕ × ℕ => cutoffCoin p.1 p.2) := by
  let input := encProd encUnary encNat
  have hdraw := (ComputableInPolyTime.fst encUnary encNat).sampleBinaryNat
  have htest : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.2 < p.1.2))
      (encProd input encNat) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd input encNat)
      ((ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.fst input encNat))
  exact IsPPTOn.map_with hdraw htest

theorem eval_cutoffCoin_true_toReal {width cutoff : ℕ} (hcutoff : cutoff ≤ 2 ^ width) :
    ((cutoffCoin width cutoff).eval true).toReal = (cutoff : ℝ) / 2 ^ width := by
  rw [cutoffCoin, ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp]
  change (((PMF.uniformOfFintype (Fin (2 ^ width))).map
    (fun i => decide (i.val < cutoff))) true).toReal = _
  rw [uniformFin_decide_lt, Nat.min_eq_right hcutoff, ENNReal.toReal_div]
  simp

theorem closeTo_cutoffCoin_topUpCoin (n : ℕ) {τη τ : ℝ} (hτητ : τη ≤ τ) (hτ : τ < 1) :
    CloseTo (cutoffCoin n (ampTopUpCutoff n τη τ)).eval
      (PMF.coin (rate (topUpRate τη τ))) (ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹) := by
  obtain ⟨hcutoff, hlo, hhi⟩ := Sanity.Amplifier.ampTopUpCutoff_spec n hτητ hτ
  obtain ⟨hρ₀, hρ₁⟩ := Sanity.Amplifier.topUpRate_mem hτητ hτ
  apply closeTo_of_dist_le_ofReal
  rw [PMF.dist_bool, eval_cutoffCoin_true_toReal hcutoff.le, PMF.coin_apply_toReal]
  simp only [ite_true, Sanity.Assumptions.rate_of_mem hρ₀ hρ₁.le]
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith only [hhi]

/-- A capped draw of an integer in the half-open interval starting at zero. On exhaustion it
returns zero. -/
noncomputable def cappedIndex (bound attempts : ℕ) : ProbComp ℕ :=
  (fun result => result.getD 0) <$> ProbComp.sampleUniformIntervalRetry bound attempts

theorem closeTo_cappedIndex_uniform (bound attempts : ℕ) [NeZero bound] :
    CloseTo (cappedIndex bound attempts).eval ((PMF.uniformOfFintype (Fin bound)).map Fin.val)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts)) := by
  apply CloseTo.of_le_apply (by positivity)
  intro x
  by_cases hx : x < bound
  · let i : Fin bound := ⟨x, hx⟩
    have hi : ((PMF.uniformOfFintype (Fin bound)).map Fin.val) x = (bound : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply_eq_of_unique _ (a₀ := i) rfl (fun _ _ h => Fin.ext h)]
      simp
    have hb : (0 : ℝ) < (bound : ℝ) := by exact_mod_cast NeZero.pos bound
    rw [hi, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hb,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))]
    change ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ attempts) * (bound : ℝ)⁻¹) ≤ _
    rw [← div_eq_mul_inv, cappedIndex, ProbComp.eval_map, ProbComp.eval_sampleUniformIntervalRetry]
    exact (ProbComp.le_eval_sampleUniformInterval_some (NeZero.pos bound) attempts hx).trans
      (PMF.le_map_apply _ _ (some x))
  · have hz : ((PMF.uniformOfFintype (Fin bound)).map Fin.val) x = 0 :=
      PMF.map_apply_eq_zero_of_forall_ne _ (fun i _ h => hx (h ▸ i.isLt))
    rw [hz, mul_zero]
    exact zero_le

theorem mem_support_cappedIndex_lt {bound attempts x : ℕ} (hb : 0 < bound)
    (hx : x ∈ (cappedIndex bound attempts).eval.support) : x < bound := by
  rw [cappedIndex, ProbComp.eval_map, ProbComp.eval_sampleUniformIntervalRetry,
    PMF.mem_support_map_iff] at hx
  obtain ⟨_ | y, hy, rfl⟩ := hx
  · exact hb
  · exact ProbComp.lt_of_mem_support_sampleUniformInterval hy

/-- A capped field draw, obtained by reading a capped index as a residue. -/
noncomputable def cappedField (r attempts : ℕ) : ProbComp (ZMod r) :=
  (Nat.cast : ℕ → ZMod r) <$> cappedIndex r attempts

theorem closeTo_cappedField_uniform (r attempts : ℕ) [NeZero r] :
    CloseTo (cappedField r attempts).eval (PMF.uniformOfFintype (ZMod r))
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts)) := by
  have h := (closeTo_cappedIndex_uniform r attempts).map (Nat.cast : ℕ → ZMod r)
  rw [PMF.map_comp] at h
  have heq : ((Nat.cast : ℕ → ZMod r) ∘ (Fin.val : Fin r → ℕ)) = (ZMod.finEquiv r).toEquiv := by
    funext i
    rcases r with _ | r
    · exact Fin.elim0 i
    · change (i.val : ZMod (r + 1)) = i
      exact ZMod.natCast_zmod_val (n := r + 1) i
  rw [heq, PMF.uniformOfFintype_map_equiv (ZMod.finEquiv r).toEquiv] at h
  simpa only [cappedField, ProbComp.eval_map] using h

/-- The implemented top-up draw uses the hardwired cutoff and at most one capped field draw. -/
noncomputable def cappedTopUpNoise (r n cutoff : ℕ) : ProbComp (ZMod r) := do
  let replaced ← cutoffCoin n cutoff
  if replaced then cappedField r (4 * n) else pure 0

theorem closeTo_cappedTopUpNoise (r n : ℕ) [NeZero r] {τη τ : ℝ} (hτητ : τη ≤ τ) (hτ : τ < 1) :
    CloseTo (cappedTopUpNoise r n (ampTopUpCutoff n τη τ)).eval
      (replacementNoise r (topUpRate τη τ))
      (ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ + ENNReal.ofReal ((1 / 2 : ℝ) ^ (4 * n))) := by
  rw [cappedTopUpNoise, ProbComp.eval_bind, replacementNoise]
  refine (closeTo_cutoffCoin_topUpCoin n hτητ hτ).bind fun b _ => ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le
  · exact closeTo_cappedField_uniform r (4 * n)

/-- The implemented top-up vector draws the hardwired noise independently at each label. -/
noncomputable def cappedTopUpVector (r n cutoff m : ℕ) : ProbComp (Fin m → ZMod r) :=
  OracleComp.pi fun _ => cappedTopUpNoise r n cutoff

theorem closeTo_cappedTopUpVector (r n m : ℕ) [NeZero r] {τη τ : ℝ}
    (hτητ : τη ≤ τ) (hτ : τ < 1) :
    CloseTo (cappedTopUpVector r n (ampTopUpCutoff n τη τ) m).eval
      (replacementNoiseVec r (topUpRate τη τ) m)
      (m * (ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ + ENNReal.ofReal ((1 / 2 : ℝ) ^ (4 * n)))) := by
  rw [cappedTopUpVector, ProbComp.eval_pi_eq_piFin, replacementNoiseVec, ← PMF.piFin_eq_pi]
  exact CloseTo.piFin fun _ => closeTo_cappedTopUpNoise r n hτητ hτ

end LevelledHE.Lib.AmpSize

end
