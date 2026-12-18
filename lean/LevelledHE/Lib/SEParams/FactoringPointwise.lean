module

public import LevelledHE.Lib.SEInfra.FactoringCircuit
public import LevelledHE.Lib.SECycle.FactoringLaw
public import LevelledHE.Lib.SECycle.Advice

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE Cslib Cslib.Circuits Cslib.Probability
open scoped NNReal

set_option maxHeartbeats 1000000

/-- All literal short-exponent DDH samples use five words of four times the prime length. -/
theorem seddh_support_width {P : PrimeSampler} {tOf : ℕ → ℕ} {ell : ℕ} {word : List Bool}
    (h : word ∈ (seddhReal P tOf ell).support ∪ (seddhRandom P tOf ell).support) :
    word.length = 20 * tOf ell := by
  rcases h with h | h
  · rw [seddhReal, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨N, g, x⟩, _, h⟩ := h
    obtain ⟨⟨A, B⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact Lib.SECycle.length_encSEDDHInput _ _
  · rw [seddhRandom, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨N, g, x⟩, _, h⟩ := h
    obtain ⟨⟨A, B⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact Lib.SECycle.length_encSEDDHInput _ _

/-- The modulus lower bound gives the same multiplier as the paper's base-two form. -/
theorem factoring_advantage_multiplier {t : ℕ} (ht : 1 ≤ t) :
    1 - 1 / (Nstar t : ℝ) = 1 - (2 : ℝ) ^ (2 - 2 * (t : ℝ)) := by
  have h : 2 ≤ 2 * t := by omega
  rw [Nstar, Nat.cast_pow, Nat.cast_ofNat, one_div, ← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num), Nat.cast_sub h]
  push_cast
  congr 2
  ring

/-- The same overhead polynomial serves the DDH and cycle factoring testers. -/
theorem exists_factoring_testers :
    ∃ overhead : Polynomial ℕ,
      (∀ (P : PrimeSampler) (ell : ℕ), seT ell ∈ P.lengths →
        let t := seT ell
        let real := seddhReal P seT ell
        let random := seddhRandom P seT ell
        ∀ F : ModulusFactoringCircuit t,
          ∃ A : Circuit Boolean.signature (20 * t) 1,
            A.size ≤ F.size + overhead.eval t ∧
            (∀ word ∈ real.support ∪ random.support,
              cycleCircuitTest A word = pure (factoringChallengeTest t F word)) ∧
            (factoringCircuitSuccess P t F : ℝ) * (1 - (2 : ℝ) ^ (2 - 2 * (t : ℝ))) ≤
              (wordAdvantage real random (cycleCircuitTest A) : ℝ)) ∧
      (∀ (P : PrimeSampler) (lam : ℕ), KeyCycleDefined P lam →
        let p := SE.params lam
        let real := keyCycleGame P lam false
        let random := keyCycleGame P lam true
        ∀ F : ModulusFactoringCircuit p.t,
          ∃ A : Circuit Boolean.signature (keyCycleViewWidth p.t p.J) 1,
            A.size ≤ F.size + overhead.eval p.t ∧
            (∀ word ∈ real.support ∪ random.support,
              cycleCircuitTest A word = pure (factoringChallengeTest p.t F word)) ∧
            (factoringCircuitSuccess P p.t F : ℝ) * (1 - (2 : ℝ) ^ (2 - 2 * (p.t : ℝ))) ≤
              (keyCycleAdvantage P lam (cycleCircuitTest A) : ℝ)) := by
  obtain ⟨overhead, hoverhead⟩ := Lib.SEInfra.exists_factoringChallengeCircuits
  refine ⟨overhead, ?_, ?_⟩
  · intro P ell ht t real random F
    obtain ⟨A, hsize, htest⟩ := hoverhead t (20 * t) (by omega) F
    have he (word : List Bool) (h : word ∈ real.support ∪ random.support) :=
      htest word (seddh_support_width h)
    refine ⟨A, hsize, he, ?_⟩
    rw [Lib.SECycle.wordAdvantage_congr (fun w hw => congrArg ProbComp.eval (he w hw)),
      ← factoring_advantage_multiplier (le_trans (by decide) (P.lengths_ge _ ht))]
    exact Lib.SECycle.seddh_factoring_advantage P seT ell ht F
  · intro P lam ht p real random F
    have hw : 4 * p.t ≤ keyCycleViewWidth p.t p.J := by
      unfold keyCycleViewWidth
      omega
    obtain ⟨A, hsize, htest⟩ := hoverhead p.t (keyCycleViewWidth p.t p.J) hw F
    have he (word : List Bool) (h : word ∈ real.support ∪ random.support) :
        cycleCircuitTest A word = pure (factoringChallengeTest p.t F word) := by
      rcases h with hr | hr
      · exact htest word (Lib.SECycle.length_of_mem_keyCycleGameWith
          (P := P) (lam := lam) (π := p.toTransitionParams) ht.1 ht.2 hr)
      · exact htest word (Lib.SECycle.length_of_mem_keyCycleGameWith
          (P := P) (lam := lam) (π := p.toTransitionParams) ht.1 ht.2 hr)
    refine ⟨A, hsize, he, ?_⟩
    change _ ≤ (wordAdvantage real random (cycleCircuitTest A) : ℝ)
    rw [Lib.SECycle.wordAdvantage_congr (fun w hw => congrArg ProbComp.eval (he w hw)),
      ← factoring_advantage_multiplier (le_trans (by decide) (P.lengths_ge _ ht.2))]
    exact Lib.SECycle.keyCycle_factoring_advantage P lam ht F

end LevelledHE.Lib.SEParams

end
