module

public import LevelledHE.Lib.GTransition.LatentPhase
public import CslibFrontier.Probability.PMF.Pointwise

@[expose] public section

namespace LevelledHE.Lib.GTransition

open Cslib.Probability

private theorem pi_fin_cons {A : Type*} [Finite A] {m : ℕ} (p : Fin (m + 1) → PMF A) :
    PMF.pi p = (p 0).bind (fun head => (PMF.pi fun i : Fin m => p i.succ).map (Fin.cons head)) := by
  ext f
  rw [PMF.bind_map_apply_eq_of_unique _ (a₀ := f 0) (b₀ := Fin.tail f) (Fin.cons_self_tail f)
    (fun a _ g _ h => ⟨by rw [← h]; rfl, by rw [← h]; rfl⟩),
    PMF.pi_apply, Fin.prod_univ_succ, PMF.pi_apply]
  rfl

theorem phaseSumsOnJobs_ofFn {b n m : ℕ} {D : G.GroupAction b} {acc : Fin n}
    (J : ℕ) (jobs : Fin m → PhaseJob D n acc) :
    phaseSumsOnJobs J (List.ofFn jobs) = (PMF.pi fun k => phaseJobSum J (jobs k)).map List.ofFn := by
  induction m with
  | zero =>
    have h : (PMF.pi fun k : Fin 0 => phaseJobSum J (jobs k)) = PMF.pure Fin.elim0 := by
      ext f
      simp [PMF.pi_apply, PMF.pure_apply, Subsingleton.elim f Fin.elim0]
    rw [h, PMF.pure_map, List.ofFn_zero, phaseSumsOnJobs]
    rfl
  | succ m ih =>
    rw [List.ofFn_succ, phaseSumsOnJobs, pi_fin_cons, PMF.map_bind]
    congr 1
    funext x
    rw [ih, PMF.map_comp, PMF.map_comp]
    congr 1
    funext f
    simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

end LevelledHE.Lib.GTransition

end
