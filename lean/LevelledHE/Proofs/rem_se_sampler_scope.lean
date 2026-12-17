module

public import LevelledHE.Statements.rem_se_sampler_scope
public import LevelledHE.Lib.SEParams.FactoringTransfer
public import LevelledHE.Lib.SEParams.FactoringAtom
public import LevelledHE.Lib.SEPairsAlt.SmoothCircuit

@[expose] public section

namespace LevelledHE

open SE Cslib Cslib.Probability Lib.SEParams
open scoped NNReal

/-- A smooth-predecessor divisor circuit succeeds on the conditioned modulus law at
every game length, because its two primes occur in the single-run support. -/
private theorem smooth_sampler_factoring
    (P : PrimeSampler) (B : Polynomial ℕ)
    (hB : ∀ t ∈ P.lengths, ∀ p, some p ∈ (ProbComp.eval (P.run t)).support →
      ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ≤ B.eval t) :
    ∃ size : Polynomial ℕ, ∀ t : ℕ,
      ((∃ ell, (1 ≤ ell ∧ seT ell ∈ P.lengths) ∧ seT ell = t) ∨
        (∃ lam, KeyCycleDefined P lam ∧ (SE.params lam).t = t)) →
      ∃ F : ModulusFactoringCircuit t,
        4 * t + F.size ≤ size.eval t ∧ 1 / 2 ≤ factoringCircuitSuccess P t F := by
  obtain ⟨size, hsize⟩ := Lib.SEPairsAlt.exists_smooth_factoringCircuits B
  refine ⟨size, fun t hdom => ?_⟩
  have ht : t ∈ P.lengths := by
    rcases hdom with ⟨ell, hd, rfl⟩ | ⟨lam, hc, rfl⟩
    · exact hd.2
    · exact hc.2
  obtain ⟨F, hFsize, hF⟩ := hsize t
  refine ⟨F, hFsize, ?_⟩
  suffices he : factoringCircuitSuccess P t F = 1 by rw [he]; norm_num
  apply factoringCircuitSuccess_eq_one_of_proper_divisor P t ht F
  intro p q hpq
  have hq0 := (tsub_pos_of_lt (drawModulus_none_lt_one P ht)).ne'
  have hraw : ProbComp.eval (SE.drawModulus P t) (some (p, q)) ≠ 0 := by
    rw [(modulusLaw_factorization P ht).2]
    exact mul_ne_zero hq0 ((PMF.mem_support_iff _ _).mp hpq)
  have hne : p ≠ q := by
    intro he
    simp [SE.drawModulus, drawPrimePair_some, he] at hraw
  rw [SE.drawModulus, drawPrimePair_some, ite_eq_left hne, mul_ne_zero_iff] at hraw
  have hp := (PMF.mem_support_iff _ _).mpr hraw.1
  have hq := (PMF.mem_support_iff _ _).mpr hraw.2
  have ht3 := P.lengths_ge _ ht
  obtain ⟨hpp, hpl, hpu⟩ := P.validOutputs t ht3 p hp
  obtain ⟨hqp, hql, hqu⟩ := P.validOutputs t ht3 q hq
  have hbit : 2 ^ 2 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hF p q hpp hqp hne (by omega) (by omega) hpu hqu (hB t ht p hp) (hB t ht q hq)

theorem rem_se_sampler_scope : Statements.rem_se_sampler_scope := by
  refine ⟨not_seddh_of_length_gaps, ?_, not_seddh_of_factoring, not_cycle_of_factoring, ?_,
    fun P t z ht _ => atom_le_modulus_dvd P t z ht, exists_atom_factoring_circuit,
    uniform_covers_fourth_powers⟩
  · obtain ⟨overhead, hDDH, hCycle⟩ := exists_factoring_testers
    exact ⟨overhead, fun P ell h => hDDH P ell h.2, hCycle⟩
  · intro P B hB
    have hF := smooth_sampler_factoring P B hB
    exact ⟨hF, not_assumptions_of_factoring_coverage P hF⟩

end LevelledHE

end
