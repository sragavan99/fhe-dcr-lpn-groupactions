module

public import LevelledHE.Lib.AmpSize.TimedPhases

/-! Support-dependent clocks for closed, explicitly timed phases. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle

theorem finite_eval_support {α : Type} (p : ProbComp α) : p.eval.support.Finite := by
  rw [ProbComp.support_eval]
  induction p using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind k cont ih =>
    rw [OracleComp.support, OracleComp.supportWith_freeMBind, OracleComp.supportWith_query]
    simpa only [Set.biUnion_univ] using Set.finite_iUnion ih

/-- The maximum cost over the outputs of a closed, finite-branching program. -/
noncomputable def supportClock {α : Type} (program : ProbComp α) (cost : α → ℕ) : ℕ :=
  (finite_eval_support program).toFinset.sup cost

theorem le_supportClock {α : Type} {program : ProbComp α} {cost : α → ℕ} {x : α}
    (hx : x ∈ program.eval.support) : cost x ≤ supportClock program cost :=
  Finset.le_sup ((Set.Finite.mem_toFinset _).mpr hx)

theorem supportClock_le {α : Type} {program : ProbComp α} {cost : α → ℕ} {bound : ℕ}
    (h : ∀ x ∈ program.eval.support, cost x ≤ bound) : supportClock program cost ≤ bound :=
  Finset.sup_le fun x hx => h x ((Set.Finite.mem_toFinset _).mp hx)

theorem mem_eval_support_of_runWith_sample {α State Op : Type} (p : ProbComp α)
    (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State) (z : α × State)
    (hz : z ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.sample p) s).support) :
    z.1 ∈ p.eval.support := by
  rw [ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at hz
  obtain ⟨b, hb, rfl⟩ := hz
  exact hb

/-- Compose closed phases without paying the continuation's cost on unreachable outputs. -/
theorem tidy_bind_closed {α β γ : Type} {ei : α ↪ List Bool} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {p : α → ProbComp β} {q : β → ProbComp γ} {t : α → ℕ} {u : β → ℕ}
    (hp : ComputesTidilyInTimeOn (Operation := Empty) ei em t (fun a => ProbOracleComp.sample (p a)))
    (hq : ComputesTidilyInTimeOn (Operation := Empty) em eo u (fun b => ProbOracleComp.sample (q b))) :
    ComputesTidilyInTimeOn (Operation := Empty) ei eo (fun a => 5 * t a + supportClock (p a) u + 9)
      (fun a => ProbOracleComp.sample (p a >>= q)) := by
  simpa only [ProbOracleComp.sample_bind] using
    hp.bind hq (u := fun a => supportClock (p a) u) (fun a _ oracle s z hz =>
      le_supportClock (mem_eval_support_of_runWith_sample (p a) oracle s z hz))

/-- Taking a closed sample after a deterministic encoding produces the same supported phase law. -/
theorem tidy_congr_eval {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {p q : α → ProbComp β} {t : α → ℕ}
    (h : ComputesTidilyInTimeOn (Operation := Empty) ei eo t (fun a => ProbOracleComp.sample (p a)))
    (heq : ∀ a, (p a).eval = (q a).eval) :
    ComputesTidilyInTimeOn (Operation := Empty) ei eo t (fun a => ProbOracleComp.sample (q a)) := by
  obtain ⟨hop, _, _, _, M, hM⟩ := h
  refine ⟨hop, _, _, inferInstance, M, fun a => (hM a).congr fun _ _ _ => ?_⟩
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, heq]

theorem sample_iterate {σ Op : Type} (step : σ → ProbComp σ) (count : ℕ) (initial : σ) :
    ProbOracleComp.sample (spec := fun _ : Op × List Bool => List Bool)
      (OracleComp.iterate count step initial) =
        OracleComp.iterate count (fun s => ProbOracleComp.sample (step s)) initial := by
  induction count with
  | zero => simp only [OracleComp.iterate_zero, ProbOracleComp.sample_pure]
  | succ count ih => simp only [OracleComp.iterate_succ, ProbOracleComp.sample_bind, ih]

end LevelledHE.Lib.AmpSize

end
