module

public import LevelledHE.Defs.LevelledMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Probabilistic.Time

/-! Time bounds for composing computations on overlapping supported input sets. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

theorem timedOn_mono {ι α β : Type} {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    {f : α → ProbComp β} {S : ι → Set α} {p q : ι → α → ℕ}
    (hf : TimedOn ein eout f S p) (hpq : ∀ i a, p i a ≤ q i a) :
    TimedOn ein eout f S q := by
  obtain ⟨T, hT, hp⟩ := hf
  exact ⟨T, hT, fun i a ha => (hp i a ha).trans (hpq i a)⟩

theorem detTimedOn_mono {ι α β : Type} {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    {f : α → β} {S : ι → Set α} {p q : ι → α → ℕ}
    (hf : DetTimedOn ein eout f S p) (hpq : ∀ i a, p i a ≤ q i a) :
    DetTimedOn ein eout f S q := by
  obtain ⟨T, s, hT, hp⟩ := hf
  exact ⟨T, s, hT, fun i a ha => (hp i a ha).trans (hpq i a)⟩

theorem timedOn_congr {ι α β : Type} {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    {f g : α → ProbComp β} {S : ι → Set α} {p : ι → α → ℕ}
    (hf : TimedOn ein eout f S p) (hfg : ∀ a, ProbComp.eval (f a) = ProbComp.eval (g a)) :
    TimedOn ein eout g S p := by
  obtain ⟨T, hT, hp⟩ := hf
  exact ⟨T, hT.congr hfg, hp⟩

/-- Apply a supported bound on the encoded input to the strict PPT schedule. -/
theorem timedOn_of_isPPTOn {ι α β : Type} {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    {f : α → ProbComp β} {U : ι → Set α} {size : ι → α → ℕ}
    (hf : IsPPTOn ein eout f)
    (hlen : ∃ q : Polynomial ℕ, ∀ i, ∀ a ∈ U i, (ein a).length ≤ q.eval (size i a)) :
    ∃ p : Polynomial ℕ, TimedOn ein eout f U (fun i a => p.eval (size i a)) := by
  obtain ⟨t, ht, hmachine⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hf
  obtain ⟨c, d, hcd⟩ := ht.exists_le
  obtain ⟨q, hq⟩ := hlen
  refine ⟨Polynomial.C c * (q + 1) ^ d, t, hmachine, fun i a ha => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one]
  exact (hcd a).trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (Nat.add_le_add_right (hq i a ha) 1) d))

/-- Apply a supported bound on the encoded input to a deterministic polynomial-time machine. -/
theorem detTimedOn_of_polyTime {ι α β : Type} {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    {f : α → β} {U : ι → Set α} {size : ι → α → ℕ}
    (hf : ComputableInPolyTime f ein eout)
    (hlen : ∃ q : Polynomial ℕ, ∀ i, ∀ a ∈ U i, (ein a).length ≤ q.eval (size i a)) :
    ∃ p : Polynomial ℕ, DetTimedOn ein eout f U (fun i a => p.eval (size i a)) := by
  obtain ⟨t, s, ht, _, hmachine⟩ := hf.exists_bounds
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨q, hq⟩ := hlen
  refine ⟨Polynomial.C c * (q + 1) ^ d, fun a => t (ein a).length,
    fun a => s (ein a).length, hmachine, fun i a ha => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one]
  exact (hcd _).trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (Nat.add_le_add_right (hq i a ha) 1) d))

private theorem finite_support_eval {α : Type} (p : ProbComp α) :
    (ProbComp.eval p).support.Finite := by
  rw [ProbComp.support_eval]
  induction p using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind k cont ih =>
    rw [OracleComp.support, OracleComp.supportWith_freeMBind, OracleComp.supportWith_query]
    simpa only [Set.biUnion_univ] using Set.finite_iUnion ih

/-- Compose a coin-drawing machine with a deterministic continuation using one schedule on every
typed input. The support premise accounts for each requested bound on overlapping domains. -/
theorem timedOn_bind_det {ι α β γ : Type}
    {ein : α ↪ List Bool} {emid : β ↪ List Bool} {eout : γ ↪ List Bool}
    {draw : α → ProbComp β} {f : β → γ} {S : ι → Set α} {U : ι → Set β}
    {p : ι → α → ℕ} {q : ι → β → ℕ} {r : ι → α → ℕ}
    (hdraw : TimedOn ein emid draw S p) (hf : DetTimedOn emid eout f U q)
    (hU : ∀ i, ∀ a ∈ S i, ∀ b ∈ (ProbComp.eval (draw a)).support, b ∈ U i ∧ q i b ≤ r i a) :
    TimedOn ein eout (fun a => do let b ← draw a; pure (f b)) S
      (fun i a => 2 * p i a + r i a + 4) := by
  obtain ⟨drawTime, hdrawTime, hp⟩ := hdraw
  obtain ⟨runTime, s, hrunTime, hq⟩ := hf
  let maxTime (a : α) : ℕ := (finite_support_eval (draw a)).toFinset.sup runTime
  have hsup (a : α) (b : β) (hb : b ∈ (ProbComp.eval (draw a)).support) :
      runTime b ≤ maxTime a :=
    Finset.le_sup ((finite_support_eval (draw a)).mem_toFinset.mpr hb)
  refine ⟨fun a => 2 * drawTime a + maxTime a + 4,
    hdrawTime.bind hrunTime.computesInTimeOn hsup, fun i a ha => ?_⟩
  have hmax : maxTime a ≤ r i a := by
    apply Finset.sup_le
    intro b hb
    have hb' := (finite_support_eval (draw a)).mem_toFinset.mp hb
    exact (hq i b (hU i a ha b hb').1).trans (hU i a ha b hb').2
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (hp i a ha)) hmax) _

end LevelledHE.Lib.Efficiency

end
