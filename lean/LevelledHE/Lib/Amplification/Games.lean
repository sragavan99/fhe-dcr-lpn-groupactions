module

public import LevelledHE.Sanity.Amplifier
public import LevelledHE.Statements.lem_validation
public import CslibFrontier.Probability.PMF.EventCalculus
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.Uniform

@[expose] public section

namespace LevelledHE.Lib.Amplification

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.Sanity.Amplifier
open scoped Matrix

variable {r n m : ℕ} [Fact r.Prime]

/-- The real LPN input law, before applying a test. -/
noncomputable def realInputLaw (r m n : ℕ) [NeZero r]
    (noise : PMF (Fin m → ZMod r)) :
    PMF (Matrix (Fin m) (Fin n) (ZMod r) × (Fin m → ZMod r)) :=
  (PMF.uniformOfFintype (Fin n → ZMod r)).bind fun s =>
    noise.bind fun e =>
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod r))).map
        fun A => (A, A *ᵥ s + e)

theorem realGame_eq_bind (noise : PMF (Fin m → ZMod r))
    (D : Matrix (Fin m) (Fin n) (ZMod r) → (Fin m → ZMod r) → ProbComp Bool) :
    LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod r)) noise D =
      (realInputLaw r m n noise).bind fun p => ProbComp.eval (D p.1 p.2) := by
  simp only [LWE.realGame, LWE.eval_realExperiment, PMF.monad_bind_eq_bind, realInputLaw,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]

theorem randomGame_eq_bind
    (D : Matrix (Fin m) (Fin n) (ZMod r) → (Fin m → ZMod r) → ProbComp Bool) :
    LWE.randomGame D =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod r) × (Fin m → ZMod r))).bind
        fun p => ProbComp.eval (D p.1 p.2) := by
  rw [← PMF.uniformOfFintype_prod]
  simp only [LWE.randomGame, LWE.eval_randomExperiment, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]

/-- The exact amplifier's real game uses the real LPN input law. -/
noncomputable def idealRealGame (r n : ℕ) [Fact r.Prime] (τη τ γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) : Game :=
  (realInputLaw r (ampSamples n) n (replacementNoiseVec r τη (ampSamples n))).bind
    fun p => amplifier r n τη τ γ T p.1 p.2

/-- The exact amplifier's random game uses independent uniform matrix and labels. -/
noncomputable def idealRandomGame (r n : ℕ) [Fact r.Prime] (τη τ γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) : Game :=
  (PMF.uniformOfFintype
      (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r) × (Fin (ampSamples n) → ZMod r))).bind
    fun p => amplifier r n τη τ γ T p.1 p.2

private theorem uniform_bind_noise {G β : Type} [AddGroup G] [Fintype G]
    (μ : PMF G) (f : G → PMF β) :
    (PMF.uniformOfFintype G).bind (fun u => μ.bind fun e => f (u + e)) =
      (PMF.uniformOfFintype G).bind f := by
  rw [PMF.bind_comm (PMF.uniformOfFintype G)]
  simp only [PMF.uniformOfFintype_bind_add_right, PMF.bind_const]

private theorem idealRandomGame_eq_noTopUp (τη τ γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) :
    idealRandomGame r n τη τ γ T =
      (PMF.uniformOfFintype
        (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r) × (Fin (ampSamples n) → ZMod r))).bind
        fun p => ampNoTopUp r n γ T p.1 p.2 := by
  unfold idealRandomGame
  rw [← PMF.uniformOfFintype_prod]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, amplifier_eq_topUp]
  apply congrArg (PMF.bind (PMF.uniformOfFintype (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))))
  funext A
  exact uniform_bind_noise _ (ampNoTopUp r n γ T A)

open Classical in
private theorem ampNoTopUp_true_le (γ : ℝ) (T : PrefixTest r (2 * n + 1) (4 * n + 1))
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    ampNoTopUp r n γ T A o true ≤ (PMF.pure (decide (∃ s, IsValidCandidate A o s))) true := by
  classical
  by_cases h : ∃ s, IsValidCandidate A o s
  · simpa only [decide_eq_true h, PMF.pure_apply_self] using
      (PMF.coe_le_one (ampNoTopUp r n γ T A o) true)
  · rw [decide_eq_false_iff_not.mpr h, PMF.pure_apply_of_ne false true (by decide)]
    unfold ampNoTopUp
    refine PMF.bind_apply_le_on_support _ ?_
    intro aStar _
    have hno (cands : Fin (ampTrials γ) → Option (Fin n → ZMod r)) :
        ¬ ∃ j s, cands j = some s ∧ IsValidCandidate A o s :=
      fun ⟨_, s, _, hs⟩ => h ⟨s, hs⟩
    rw [PMF.map_decide_apply_true]
    exact le_of_eq (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun cands _ => hno cands)

private theorem validation_error_le (hn : 1 ≤ n) (hrn : r ≤ n) :
    (r : ℝ) ^ n * Real.exp (-(ampSamples n : ℝ) / 18) ≤ Real.exp (-(n : ℝ) ^ 8) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (Fact.out : Nat.Prime r).pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hlog : Real.log r ≤ n := (Real.log_le_sub_one_of_pos hr).trans (by linarith only [hrn'])
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ hn1 (by decide)
  rw [← Real.exp_log hr, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp,
    ampSamples]
  push_cast
  rw [mul_pow]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left hlog hn0, hsq]

/-- On uniform labels the top-up preserves uniformity, and acceptance implies that some secret
passes validation. -/
theorem idealRandomGame_succProbability_le (hvalidation : Statements.lem_validation)
    (hr3 : 3 ≤ r) (hn : 1 ≤ n) (hrn : r ≤ n) (τη τ γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) :
    ((idealRandomGame r n τη τ γ T).succProbability : ℝ) ≤ Real.exp (-(n : ℝ) ^ 8) := by
  classical
  let p := PMF.uniformOfFintype
    (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r) × (Fin (ampSamples n) → ZMod r))
  have hprob :
      (p.bind (fun a => ampNoTopUp r n γ T a.1 a.2)) true ≤
        (p.map fun a => decide (∃ s, IsValidCandidate a.1 a.2 s)) true := by
    change _ ≤ (p.bind fun a => PMF.pure (decide (∃ s, IsValidCandidate a.1 a.2 s))) true
    exact PMF.bind_apply_mono_on_support p true fun a _ => ampNoTopUp_true_le γ T a.1 a.2
  rw [idealRandomGame_eq_noTopUp, Game.coe_succProbability]
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hprob).trans ?_
  rw [PMF.map_decide_apply_true]
  exact (hvalidation r hr3 (ampSamples n) n).trans (validation_error_le hn hrn)

theorem implemented_advantage_of_ideal {𝒜 ℬ : AdvisedTest}
    {τη τ γ : ℝ} {k : ℕ} {a a' : List Bool} {Sℬ : ℝ}
    (hsize : AmpRealized ℬ r n a' Sℬ)
    (hclose : AmpCloseToAmplifier 𝒜 ℬ r n τη τ γ k a a' Sℬ)
    (hideal : (95 / 100 : ℝ) - ampDelta r n γ 0 ≤
      ((idealRealGame r n τη τ γ (𝒜.prefixTest k a r (2 * n + 1) (4 * n + 1))).succProbability : ℝ)
        - ((idealRandomGame r n τη τ γ
            (𝒜.prefixTest k a r (2 * n + 1) (4 * n + 1))).succProbability : ℝ)) :
    AmpAdvantage ℬ r n τη γ a' Sℬ := by
  let ε : ℝ := 2 * Sℬ * (2 : ℝ) ^ (-(n : ℤ))
  have hS : 0 ≤ Sℬ := (Nat.cast_nonneg a'.length).trans hsize.1
  have hε : 0 ≤ ε := by positivity
  unfold AmpAdvantage
  rw [realGame_eq_bind, randomGame_eq_bind]
  unfold idealRealGame idealRandomGame at hideal
  simp only [Game.coe_succProbability] at hideal ⊢
  have hreal := CloseTo.bind_right
    (realInputLaw r (ampSamples n) n (replacementNoiseVec r τη (ampSamples n)))
    (fun p _ => hclose p.1 p.2)
  have hrandom := CloseTo.bind_right
    (PMF.uniformOfFintype
      (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r) × (Fin (ampSamples n) → ZMod r)))
    (fun p _ => hclose p.1 p.2)
  have h₁ := hreal.abs_toReal_sub_le hε {true}
  have h₂ := hrandom.abs_toReal_sub_le hε {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h₁ h₂
  unfold ε at h₁ h₂
  simp only [ampDelta, zero_mul, mul_zero, add_zero] at hideal ⊢
  linarith only [hideal, (abs_le.mp h₁).1, (abs_le.mp h₂).2]

end LevelledHE.Lib.Amplification

end
