module

public import LevelledHE.Defs.Samplers
public import CslibFrontier.Probability.PMF.Bind

/-! Reordering an independent draw at a selected list position. -/

@[expose] public section

namespace LevelledHE.Lib.SecureAlt

open Cslib

theorem mapM_if_eq_of_not_mem {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} [DecidableEq α] {a : α} {xs : List α} (ha : a ∉ xs)
    (p : m β) (g : α → m β) :
    (xs.mapM fun x => if x = a then p else g x) = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := not_or.mp (fun h => ha (List.mem_cons.mpr h))
    simp only [List.mapM_cons, ite_eq_right (Ne.symm h.1), ih h.2]

/-- Pull the law of a selected computation outside the list traversal. -/
theorem evalWith_mapM_replace {α β σ : Type} [DecidableEq α]
    (o : SamplerRequest → PMF (Option ℕ)) (xs : List α) (hxs : xs.Nodup)
    (a : α) (g : α → DrawComp β) (p : DrawComp β) (μ : PMF σ) (f : σ → DrawComp β)
    (hp : OracleComp.evalWith o p = μ.bind fun z => OracleComp.evalWith o (f z)) :
    OracleComp.evalWith o (xs.mapM fun x => if x = a then p else g x) =
      μ.bind fun z =>
        OracleComp.evalWith o (xs.mapM fun x => if x = a then f z else g x) := by
  induction xs with
  | nil =>
    simp only [List.mapM_nil, OracleComp.evalWith_pure, PMF.bind_const]
  | cons x xs ih =>
    have h := List.nodup_cons.mp hxs
    by_cases heq : x = a
    · subst x
      simp only [List.mapM_cons, ite_true, mapM_if_eq_of_not_mem h.1,
        OracleComp.evalWith_bind, OracleComp.evalWith_pure]
      rw [hp, PMF.bind_bind]
    · simp only [List.mapM_cons, ite_eq_right heq, OracleComp.evalWith_bind,
        OracleComp.evalWith_pure, ih h.2, PMF.bind_bind]
      exact PMF.bind_comm _ _ _

/-- Restrict congruence of a monadic list traversal to entries of the list. -/
theorem listMapM_congr {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (xs : List α) {f g : α → m β}
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Extract an independent draw from a continuation. -/
theorem evalWith_bind_factor {α β σ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (p : DrawComp α) (f : α → DrawComp β) (μ : PMF σ) (g : σ → α → DrawComp β)
    (h : ∀ x, OracleComp.evalWith o (f x) = μ.bind fun z => OracleComp.evalWith o (g z x)) :
    OracleComp.evalWith o (p >>= f) = μ.bind fun z => OracleComp.evalWith o (p >>= g z) := by
  simp only [OracleComp.evalWith_bind, h]
  exact PMF.bind_comm _ _ _

/-- Extract an independent draw from a selected continuation of a list traversal. -/
theorem evalWith_mapM_factor {α β σ : Type} [DecidableEq α]
    (o : SamplerRequest → PMF (Option ℕ)) (xs : List α) (hxs : xs.Nodup)
    (a : α) (f : α → DrawComp β) (μ : PMF σ) (g : σ → α → DrawComp β)
    (hp : OracleComp.evalWith o (f a) = μ.bind fun z => OracleComp.evalWith o (g z a))
    (h : ∀ x ∈ xs, x ≠ a → ∀ z, f x = g z x) :
    OracleComp.evalWith o (xs.mapM f) = μ.bind fun z => OracleComp.evalWith o (xs.mapM (g z)) := by
  rw [show xs.mapM f = xs.mapM (fun x => if x = a then f a else f x) from
    listMapM_congr _ fun x _ => by split <;> simp_all only]
  rw [evalWith_mapM_replace o xs hxs a f (f a) μ (fun z => g z a) hp]
  congr 1
  funext z
  congr 1
  apply listMapM_congr
  intro x hx
  split
  · next he => rw [he]
  · next he => exact h x hx he z

/-- Turn a pure replacement into a mixture over the result of the extracted computation. -/
theorem evalWith_as_pure_mixture {α : Type} (o : SamplerRequest → PMF (Option ℕ))
    (p : DrawComp α) :
    OracleComp.evalWith o p = (OracleComp.evalWith o p).bind
      (fun x => OracleComp.evalWith o (pure x : DrawComp α)) := by
  simp only [OracleComp.evalWith_pure, PMF.bind_pure]

end LevelledHE.Lib.SecureAlt

end
