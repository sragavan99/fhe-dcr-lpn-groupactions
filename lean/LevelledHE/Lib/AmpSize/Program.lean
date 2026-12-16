module

public import LevelledHE.Lib.AmpSize.Advice
public import LevelledHE.Lib.AmpSize.Indices
public import LevelledHE.Lib.AmpSize.KernelLaw

/-! The bounded-draw amplifier and its pointwise comparison to the exact-draw construction. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open scoped Matrix ENNReal

/-- One prefix-oracle invocation, keeping the probabilistic program for its fair coins. -/
abbrev AmpProgramTest (r n : ℕ) :=
  Matrix (Fin (2 * n + 1)) (Fin (4 * n + 1)) (ZMod r) →
    (Fin (2 * n + 1) → ZMod r) → ProbComp Bool

/-- One fixed choice of ordered basis for each trial matrix of full column rank. -/
abbrev AmpTrialBasis (r n : ℕ) :=
  Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r) →
    Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r)

/-- Run the advised test on the encoded matrix and label vector. -/
def prefixProgram (D : AdvisedTest) (r n k : ℕ) (a : List Bool) : AmpProgramTest r n :=
  fun B y => D.atSize k a (encPrefixInput r (2 * n + 1) (4 * n + 1) (B, y))

/-- Independent capped field draws in a vector. -/
noncomputable def cappedVector (r length attempts : ℕ) : ProbComp (Fin length → ZMod r) :=
  OracleComp.pi fun _ => cappedField r attempts

/-- Statistical allowance for one draw charged by the amplifier. -/
noncomputable def ampSampleError (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹

/-- One capped reference experiment before recording its Boolean result. -/
noncomputable def cappedReferenceRun (r n : ℕ) (test : AmpProgramTest r n) : ProbComp Bool := do
  let B ← cappedMatrix r (2 * n + 1) (4 * n + 1) (4 * n)
  let u ← cappedVector r (2 * n + 1) (4 * n)
  test B u

/-- One support experiment, using a capped full-row-rank matrix and a capped replacement column. -/
noncomputable def cappedSupportRun (r n : ℕ) (test : AmpProgramTest r n)
    (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) (i : Fin (4 * n + 1)) : ProbComp Bool := do
  let M ← cappedRankMatrix r (2 * n + 1) (3 * n + 1) (4 * n) (4 * n)
  let col ← cappedVector r (2 * n + 1) (4 * n)
  test ((M * G).updateCol i col) (M *ᵥ y)

/-- Compare support and reference success counts to the advised integer threshold. -/
def supportFromCounts {d reps : ℕ} (threshold : ℕ) (ref : Fin reps → Bool)
    (o : Fin d → Fin reps → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i =>
    (((Finset.univ.filter fun j => o i j = true).card : ℤ) -
      (Finset.univ.filter fun j => ref j = true).card).natAbs ≤ threshold

/-- The capped support test uses the advised count comparison and solves the restricted system. -/
noncomputable def cappedSupportTest (r n reps threshold : ℕ) (test : AmpProgramTest r n)
    (ref : Fin reps → Bool) (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) : ProbComp (Option (Fin (4 * n + 1) → ZMod r)) :=
  (fun o => supportTestDecode G y (supportFromCounts threshold ref o)) <$>
    (OracleComp.pi fun i => OracleComp.pi fun _ : Fin reps => cappedSupportRun r n test G y i)

/-- A trial's capped ordered indices and nonzero factors. -/
noncomputable def cappedTrialDraw (r n m : ℕ) (hr : 2 ≤ r) (h : 4 * n + 1 ≤ m) :
    ProbComp ((Fin (4 * n + 1) ↪ Fin m) × (Fin (4 * n + 1) → ZMod r)) := do
  let idx ← cappedEmbedding (4 * n) (4 * n + 1) m h
  (fun ξ => (idx, ξ)) <$> (OracleComp.pi fun _ => cappedNonzero r (4 * n) hr)

/-- One trial of the capped amplifier. A rank-deficient trial emits no candidate. -/
noncomputable def cappedTrial (r n m reps threshold : ℕ) (hr : 2 ≤ r)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n) (ref : Fin reps → Bool)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (o' : Fin m → ZMod r) :
    ProbComp (Option (Fin n → ZMod r)) := by
  classical
  exact if h : 4 * n + 1 ≤ m then do
    let p ← cappedTrialDraw r n m hr h
    let At := trialMatrix A p.1 p.2
    let ot := trialLabels o' p.1 p.2
    if At.rank < n then pure none else do
      let G ← cappedKernelBasis r n (3 * n + 1) (basis At)
      trialCandidate At ot <$> cappedSupportTest r n reps threshold test ref G (G *ᵥ ot)
  else pure none

/-- The capped amplifier with its integer parameters supplied by advice. Top-up and reference
outputs are drawn once and retained across the independent trials. -/
noncomputable def cappedAmplifier (r n reps trials threshold cutoff : ℕ) (hr : 2 ≤ r)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    ProbComp Bool := by
  classical
  exact do
    let e ← cappedTopUpVector r n cutoff (ampSamples n)
    let ref ← OracleComp.pi fun _ : Fin reps => cappedReferenceRun r n test
    let o' := o + e
    (fun cands => decide (∃ (j : Fin trials) (s' : Fin n → ZMod r),
      cands j = some s' ∧ IsValidCandidate A o' s')) <$>
      (OracleComp.pi fun _ : Fin trials => cappedTrial r n (ampSamples n) reps threshold hr
        test basis ref A o')

private theorem small_error_le (n : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (4 * n)) ≤ ampSampleError n := by
  apply ENNReal.ofReal_le_ofReal
  rw [← inv_pow, ← one_div]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private theorem closeTo_eval_pi {α : Type} [Finite α] {m : ℕ}
    {p : Fin m → ProbComp α} {q : Fin m → PMF α} {ε : ℝ≥0∞}
    (h : ∀ i, CloseTo (p i).eval (q i) ε) :
    CloseTo (ProbComp.eval (OracleComp.pi p)) (PMF.pi q) (m * ε) := by
  rw [ProbComp.eval_pi_eq_piFin, ← PMF.piFin_eq_pi]
  exact CloseTo.piFin h

private theorem closeTo_cappedVector (r n length : ℕ) [NeZero r] :
    CloseTo (cappedVector r length (4 * n)).eval (PMF.uniformOfFintype (Fin length → ZMod r))
      (length * ampSampleError n) := by
  rw [cappedVector, ← PMF.pi_uniformOfFintype]
  exact closeTo_eval_pi fun _ =>
    (closeTo_cappedField_uniform r (4 * n)).mono (small_error_le n)

theorem closeTo_cappedReferenceRun (r n : ℕ) [NeZero r] (test : AmpProgramTest r n) :
    CloseTo (cappedReferenceRun r n test).eval (referenceRun fun B u => (test B u).eval)
      (((2 * n + 1) * (4 * n + 2) : ℕ) * ampSampleError n) := by
  have hmat := (closeTo_cappedMatrix_uniform r (2 * n + 1) (4 * n + 1) (4 * n)).mono
    (mul_le_mul_of_nonneg_left (small_error_le n) zero_le)
  have h := hmat.bind fun B _ =>
    (closeTo_cappedVector r n (2 * n + 1)).bind fun u _ => CloseTo.refl (test B u).eval
  simp only [cappedReferenceRun, referenceRun, ProbComp.eval_bind]
  convert h using 1
  push_cast
  ring

theorem closeTo_cappedSupportRun (r n : ℕ) [Fact r.Prime] (hr : 3 ≤ r) (hn : 16 ≤ n)
    (test : AmpProgramTest r n) (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) (i : Fin (4 * n + 1)) :
    CloseTo (cappedSupportRun r n test G y i).eval
      (supportTestExperiment (fun B u => (test B u).eval) G y i)
      (((1 + (2 * n + 1)) : ℕ) * ampSampleError n) := by
  have hmat := closeTo_cappedRankMatrix r n (2 * n + 1) (3 * n + 1) hr hn (by omega) le_rfl
  have h := hmat.bind fun M _ =>
    (closeTo_cappedVector r n (2 * n + 1)).bind fun col _ =>
      CloseTo.refl (test ((M * G).updateCol i col) (M *ᵥ y)).eval
  simp only [cappedSupportRun, supportTestExperiment, ProbComp.eval_bind, replaceCol, PMF.bind_map,
    Function.comp_def]
  convert h using 1
  simp only [ampSampleError]
  push_cast
  ring

theorem closeTo_cappedSupportTest (r n : ℕ) [Fact r.Prime] (hr : 3 ≤ r) (hn : 16 ≤ n)
    (test : AmpProgramTest r n) {γ : ℝ} (hγ : 0 < γ)
    (ref : Fin (ampReps n γ) → Bool)
    (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r)) (y : Fin (3 * n + 1) → ZMod r) :
    CloseTo (cappedSupportTest r n (ampReps n γ) (ampThreshold n γ) test ref G y).eval
      (supportTest (fun B u => (test B u).eval) (ampReps n γ) γ (fractionTrue ref) G y)
      (((4 * n + 1) * ampReps n γ * (1 + (2 * n + 1)) : ℕ) * ampSampleError n) := by
  have h := closeTo_eval_pi (m := 4 * n + 1) fun i =>
    closeTo_eval_pi (m := ampReps n γ) fun _ => closeTo_cappedSupportRun r n hr hn test G y i
  have hs (o : Fin (4 * n + 1) → Fin (ampReps n γ) → Bool) :
      supportEstimate γ (fractionTrue ref) o = supportFromCounts (ampThreshold n γ) ref o :=
    Sanity.Amplifier.supportEstimate_eq_threshold (Nat.succ_le_of_lt (ampReps_pos hγ)) hγ.le ref o
  simp only [cappedSupportTest, supportTest, ProbComp.eval_map, hs]
  have hm := h.map (fun o => supportTestDecode G y (supportFromCounts (ampThreshold n γ) ref o))
  convert hm using 1
  push_cast
  ring

theorem closeTo_cappedTrialDraw (r n m : ℕ) [NeZero r] (hr : 2 ≤ r) (h : 4 * n + 1 ≤ m) :
    CloseTo (cappedTrialDraw r n m hr h).eval (trialDraw r (4 * n + 1) m h)
      ((2 * (4 * n + 1) : ℕ) * ampSampleError n) := by
  have hidx := (closeTo_cappedEmbedding_uniform (4 * n) (4 * n + 1) m h).mono
    (mul_le_mul_of_nonneg_left (small_error_le n) zero_le)
  have hξ := closeTo_eval_pi (m := 4 * n + 1) fun _ =>
    (closeTo_cappedNonzero_uniform r (4 * n) hr).mono (small_error_le n)
  have hmain := hidx.bind fun idx _ => hξ.map fun ξ => (idx, ξ)
  simp only [cappedTrialDraw, trialDraw, ProbComp.eval_bind, ProbComp.eval_map]
  convert hmain using 1
  push_cast
  ring

theorem closeTo_cappedTrial (r n m : ℕ) [Fact r.Prime] (hr : 3 ≤ r) (hn : 16 ≤ n)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n)
    (hbasis : ∀ At, n ≤ At.rank → IsLeftKernelBasis (basis At) At)
    {γ : ℝ} (hγ : 0 < γ) (ref : Fin (ampReps n γ) → Bool)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (o' : Fin m → ZMod r) :
    CloseTo (cappedTrial r n m (ampReps n γ) (ampThreshold n γ) (by omega) test basis ref A o').eval
      (amplifierTrial r n m γ (fun B u => (test B u).eval) (ampReps n γ) A o' (fractionTrue ref))
      ((2 * (4 * n + 1) + 1 + (4 * n + 1) * ampReps n γ * (1 + (2 * n + 1)) : ℕ) *
        ampSampleError n) := by
  classical
  by_cases hm : 4 * n + 1 ≤ m
  · simp only [cappedTrial, amplifierTrial, dite_eq_left hm, ProbComp.eval_bind]
    refine ((closeTo_cappedTrialDraw r n m (by omega) hm).bind
      (δ := ampSampleError n +
        ((4 * n + 1) * ampReps n γ * (1 + (2 * n + 1)) : ℕ) * ampSampleError n)
      (fun p _ => ?_)).mono ?_
    · by_cases hRank : (trialMatrix A p.1 p.2).rank < n
      · simp only [hRank, ite_true, ProbComp.eval_pure]
        exact (CloseTo.refl _).mono zero_le
      · simp only [hRank, ite_false, ProbComp.eval_bind, ProbComp.eval_map]
        exact (closeTo_cappedKernelBasis hr hn le_rfl
          (hbasis _ (le_of_not_gt hRank))).bind fun G _ =>
            (closeTo_cappedSupportTest r n hr hn test hγ ref G
              (G *ᵥ trialLabels o' p.1 p.2)).map
                (trialCandidate (trialMatrix A p.1 p.2) (trialLabels o' p.1 p.2))
    · apply le_of_eq
      push_cast
      ring
  · simp only [cappedTrial, amplifierTrial, dite_eq_right hm, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le

/-- Charging one unit of statistical error per capped draw bounds the distance on each individual
input. The basis may be computed by any deterministic elimination preserving its specification. -/
theorem closeTo_cappedAmplifier (r n : ℕ) [Fact r.Prime] (hr : 3 ≤ r) (hn : 16 ≤ n)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n)
    (hbasis : ∀ At, n ≤ At.rank → IsLeftKernelBasis (basis At) At)
    {τη τ γ : ℝ} (hτητ : τη ≤ τ) (hτ : τ < 1) (hγ : 0 < γ)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    CloseTo (cappedAmplifier r n (ampReps n γ) (ampTrials γ) (ampThreshold n γ)
      (ampTopUpCutoff n τη τ) (by omega) test basis A o).eval
      (amplifier r n τη τ γ (fun B u => (test B u).eval) A o)
      (ampDrawCount n (ampReps n γ) (ampTrials γ) * ampSampleError n) := by
  classical
  set ε := ampSampleError n
  set K := ampReps n γ
  set T := ampTrials γ
  set c : ℕ := (2 * n + 1) * (4 * n + 2)
  set t : ℕ := 2 * (4 * n + 1) + 1 + (4 * n + 1) * K * (1 + (2 * n + 1))
  have hTop : CloseTo (cappedTopUpVector r n (ampTopUpCutoff n τη τ) (ampSamples n)).eval
      (replacementNoiseVec r (topUpRate τη τ) (ampSamples n)) ((2 * ampSamples n : ℕ) * ε) := by
    refine (closeTo_cappedTopUpVector r n (ampSamples n) hτητ hτ).mono ?_
    calc
      _ ≤ (ampSamples n : ℕ) * (ε + ε) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (small_error_le n)) zero_le
      _ = _ := by push_cast; ring
  have hRef := closeTo_eval_pi (m := K) fun _ => closeTo_cappedReferenceRun r n test
  simp only [cappedAmplifier, amplifier, ProbComp.eval_bind, ProbComp.eval_map, referenceEstimate,
    PMF.bind_map, Function.comp_def]
  refine (hTop.bind (δ := K * (c * ε) + T * (t * ε)) (fun e _ => ?_)).mono ?_
  · refine hRef.bind (δ := T * (t * ε)) fun ref _ => ?_
    exact (closeTo_eval_pi fun _ => closeTo_cappedTrial r n (ampSamples n) hr hn test basis
      hbasis hγ ref A (o + e)).map fun cands => decide (∃ (j : Fin T) (s' : Fin n → ZMod r),
        cands j = some s' ∧ IsValidCandidate A (o + e) s')
  · apply le_of_eq
    simp only [ampDrawCount, t, c]
    push_cast
    ring

end LevelledHE.Lib.AmpSize

end
