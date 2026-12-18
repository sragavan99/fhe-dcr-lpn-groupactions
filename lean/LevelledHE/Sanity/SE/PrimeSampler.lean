module

public import LevelledHE.Defs.SE.PrimeSampler
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Probabilistic.Sampling

@[expose] public section

namespace LevelledHE.SE.Sanity

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

def toyPrimeAnswer (b : Bool) : Option ℕ := some (if b then 5 else 7)

/-- The small sampler has length set `{3}` and uses one fair coin there. -/
noncomputable def toyPrimeRun (t : ℕ) : ProbComp (Option ℕ) :=
  if t = 3 then toyPrimeAnswer <$> ProbComp.uniform Bool else pure none

theorem toyPrimeRun_ppt :
    IsPPTOn encUnary (encOption encNat) toyPrimeRun := by
  have htest : ComputableInPolyTime (fun t : ℕ => decide (t = 3)) encUnary encBool :=
    ComputableInPolyTime.decide_eq' (encB := encUnary) .id' (.const 3)
  have hanswer : ComputableInPolyTime toyPrimeAnswer encBool (encOption encNat) :=
    .of_finite toyPrimeAnswer
  have hsample := (isPPTOn_uniform_bool encUnary).map hanswer
  have hfail := (ComputableInPolyTime.const (encIn := encUnary) (encOut := encOption encNat)
    none).isPPTOn
  exact IsPPTOn.ite htest hsample hfail

theorem certifiedToyClock (run : ℕ → ProbComp (Option ℕ))
    (h : IsPPTOn encUnary (encOption encNat) run) :
    ∃ clock : Polynomial ℕ, PrimeSamplerRunsInTime run clock := by
  obtain ⟨T, hpoly, hmachine⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨c, d, hle⟩ := hpoly.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, T, hmachine, ?_⟩
  intro _ t _
  simpa using hle t

theorem toyPrimeRun_three (outcome : Option ℕ) :
    ProbComp.eval (toyPrimeRun 3) outcome =
      if outcome = some 5 ∨ outcome = some 7 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [toyPrimeRun, ite_eq_left (rfl : (3 : ℕ) = 3), ProbComp.eval_map, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [ProbComp.eval_uniform, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    toyPrimeAnswer, Bool.false_eq_true, ite_false, ite_true]
  by_cases h₅ : outcome = some 5
  · subst outcome
    simp
  · by_cases h₇ : outcome = some 7
    · subst outcome
      simp
    · simp [h₅, h₇]

theorem toyPrimeRun_valid : PrimeSamplerValidOutputs toyPrimeRun := by
  intro t _ p hp
  by_cases ht : t = 3
  · subst t
    rw [PMF.mem_support_iff, toyPrimeRun_three] at hp
    by_cases h₅ : p = 5
    · subst p
      unfold IsBitPrime
      decide
    · by_cases h₇ : p = 7
      · subst p
        unfold IsBitPrime
        decide
      · simp [h₅, h₇] at hp
  · simp [toyPrimeRun, ht, ProbComp.eval_pure] at hp

/-- A sampler with checked support, one machine clock, no exhaustion and atom bound one half. -/
noncomputable def toySampler : PrimeSampler where
  run := toyPrimeRun
  clock := (certifiedToyClock toyPrimeRun toyPrimeRun_ppt).choose
  lengths := {3}
  delta := fun _ => 0
  epsilon := fun _ => 1 / 2
  lengths_ge := by simp
  validOutputs := toyPrimeRun_valid
  runsInTime := (certifiedToyClock toyPrimeRun toyPrimeRun_ppt).choose_spec
  failure_le := by
    intro t ht
    have ht' : t = 3 := ht
    subst t
    rw [toyPrimeRun_three]
    norm_num
  atom_le := by
    intro t ht p _
    have ht' : t = 3 := ht
    subst t
    rw [toyPrimeRun_three]
    split <;> norm_num [ENNReal.toReal_inv]
  bound_lt_one := by norm_num

/-- The negative control returns 5 with probability one on the designated length. -/
def toyCertainPrimeRun (t : ℕ) : ProbComp (Option ℕ) :=
  if t = 3 then pure (some 5) else pure none

example : ¬ (∀ t ∈ ({3} : Set ℕ), ∀ p : ℕ, p.Prime →
    (ProbComp.eval (toyCertainPrimeRun t) (some p)).toReal ≤ 1 / 2) := by
  intro h
  have hp := h 3 (by simp) 5 (by decide)
  norm_num [toyCertainPrimeRun, ProbComp.eval_pure, PMF.pure_apply] at hp

/-- The same procedure is admissible with an empty length set. This is a sampler
whose two runs at length 3 always collide, suitable for testing KeyGen. -/
noncomputable def toyCollidingSampler : PrimeSampler where
  run := toyCertainPrimeRun
  clock := (certifiedToyClock toyCertainPrimeRun htime).choose
  lengths := ∅
  delta := fun _ => 0
  epsilon := fun _ => 1 / 2
  lengths_ge := by simp
  validOutputs := by
    intro t _ p h
    by_cases ht : t = 3
    · have hp : p = 5 := by simpa [toyCertainPrimeRun, ht, ProbComp.eval_pure] using h
      subst t
      subst p
      unfold IsBitPrime
      decide
    · simp [toyCertainPrimeRun, ht, ProbComp.eval_pure] at h
  runsInTime := (certifiedToyClock toyCertainPrimeRun htime).choose_spec
  failure_le := by simp
  atom_le := by simp
  bound_lt_one := by simp
where
  htime : IsPPTOn encUnary (encOption encNat) toyCertainPrimeRun := by
    have htest : ComputableInPolyTime (fun t : ℕ => decide (t = 3)) encUnary encBool :=
      ComputableInPolyTime.decide_eq' (encB := encUnary) .id' (.const 3)
    have h : ComputableInPolyTime (fun t : ℕ => if t = 3 then some 5 else none)
        encUnary (encOption encNat) := by
      simpa only [decide_eq_true_eq] using
        htest.ite' (.const (encOut := encOption encNat) (some 5)) (.const none)
    exact h.isPPTOn.congr fun t => by
      by_cases ht : t = 3 <;> simp [toyCertainPrimeRun, ht]

example : drawModulus toyCollidingSampler 3 = pure none := by
  simp [drawModulus, drawPrimePair, toyCollidingSampler, toyCertainPrimeRun, distinctPrimePair]

/-- Both orientations of distinct successful pairs occur; equal prime outcomes feed the
failure branch of the same two-call program. -/
theorem toyPairSupport {p q : ℕ} (hp : p = 5 ∨ p = 7) (hq : q = 5 ∨ q = 7) :
    distinctPrimePair (some p) (some q) ∈ (ProbComp.eval (drawModulus toySampler 3)).support := by
  have supported (z : ℕ) (hz : z = 5 ∨ z = 7) :
      some z ∈ (ProbComp.eval (toyPrimeRun 3)).support := by
    rw [PMF.mem_support_iff, toyPrimeRun_three]
    have hor : some z = some 5 ∨ some z = some 7 := by simpa using hz
    rw [ite_eq_left hor]
    norm_num
  unfold drawModulus drawPrimePair
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨some p, supported p hp, ?_⟩
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨some q, supported q hq, by simp [ProbComp.eval_pure]⟩

theorem toyModulus_support :
    some (5, 7) ∈ (toySampler.modulusLaw 3).support ∧
      some (7, 5) ∈ (toySampler.modulusLaw 3).support ∧
      none ∉ (toySampler.modulusLaw 3).support := by
  have hp : some (5, 7) ∈ (ProbComp.eval (drawModulus toySampler 3)).support :=
    toyPairSupport (p := 5) (q := 7) (Or.inl rfl) (Or.inr rfl)
  have hq : some (7, 5) ∈ (ProbComp.eval (drawModulus toySampler 3)).support :=
    toyPairSupport (p := 7) (q := 5) (Or.inr rfl) (Or.inl rfl)
  have hs : ∃ o ∈ {o : Option (ℕ × ℕ) | o.isSome = true},
      o ∈ (ProbComp.eval (drawModulus toySampler 3)).support := ⟨some (5, 7), rfl, hp⟩
  rw [PrimeSampler.modulusLaw, OracleComp.totalConditionedSome_of_exists _ hs,
    OracleComp.conditionedSome]
  exact ⟨(PMF.mem_support_filter_iff _).mpr ⟨rfl, hp⟩,
    (PMF.mem_support_filter_iff _).mpr ⟨rfl, hq⟩,
    fun h => Bool.noConfusion (PMF.mem_support_filter_iff _ |>.mp h).1⟩

example : none ∈ (ProbComp.eval (drawModulus toySampler 3)).support :=
  toyPairSupport (p := 5) (q := 5) (Or.inl rfl) (Or.inl rfl)

/-- Coverage includes an exact fourth power at the threshold. The set that excludes 81
starts covering fourth powers at 82. -/
example (P : PrimeSampler) (h : P.lengths = {t | 81 < t}) :
    P.CoversFourthPowersFrom 82 ∧ ¬ P.CoversFourthPowersFrom 81 := by
  constructor
  · intro v hv
    rw [h]
    exact Nat.lt_of_succ_le hv
  · intro covers
    have h₈₁ : 81 ∈ P.lengths := covers 3 (by decide)
    rw [h] at h₈₁
    exact (Nat.lt_irrefl 81) h₈₁

end LevelledHE.SE.Sanity

end
