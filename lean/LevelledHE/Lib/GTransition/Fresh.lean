module

public import LevelledHE.Lib.GInfra.Placement

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum Matrix
open LevelledHE.Sanity.P2.Quantum (basis_entry)

/-- The given wires are in the zero basis state. Equivalently, the full density has
matrix entries only between words that are zero on these wires. -/
def FreshOn {k n : ℕ} (wires : Fin k ↪ Fin n) (ρ : Density (QWord n)) : Prop :=
  ρ.SupportedOn {x | x ∘ wires = fun _ => false}

theorem freshOn_basis_zero {k n : ℕ} (wires : Fin k ↪ Fin n) :
    FreshOn wires (Density.basis (fun _ => false)) := by
  intro x y h
  rw [basis_entry, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact h.elim (fun h => h rfl) (fun h => h rfl)

private theorem split_zero_entry {k n : ℕ} (wires : Fin k ↪ Fin n) (localState : Density (QWord k))
    (rest : Density (OutsideWires wires)) (x y : QWord n) :
    ((localState.tensor rest).reindex (splitEquiv wires)).val x y =
      localState.val (x ∘ wires) (y ∘ wires) * rest.val (splitEquiv wires x).2 (splitEquiv wires y).2 := rfl

/-- Unused wires factor from the other wires, which may carry an arbitrary density. -/
theorem FreshOn.split_zero {k n : ℕ} {wires : Fin k ↪ Fin n} {ρ : Density (QWord n)}
    (h : FreshOn wires ρ) :
    ∃ rest : Density (OutsideWires wires),
      ρ = (((Density.basis (fun _ => false)).tensor rest).reindex (splitEquiv wires)) := by
  classical
  let rest := (ρ.reindex (splitEquiv wires).symm).discardFirst
  refine ⟨rest, Subtype.ext ?_⟩
  have hrest (x y : OutsideWires wires) :
      rest.val x y = ρ.val ((splitEquiv wires).symm ((fun _ => false), x))
        ((splitEquiv wires).symm ((fun _ => false), y)) := by
    change partialTraceLeft ((ρ.val).submatrix (splitEquiv wires).symm (splitEquiv wires).symm) x y = _
    rw [partialTraceLeft_apply]
    simp only [submatrix_apply]
    refine Finset.sum_eq_single (fun _ => false) ?_ (by simp)
    intro z _ hz
    apply h _ _ (Or.inl ?_)
    have hp := congrArg Prod.fst ((splitEquiv wires).apply_symm_apply (z, x))
    exact fun heq => hz (hp.symm.trans heq)
  ext x y
  rw [split_zero_entry, basis_entry, hrest]
  split
  · rename_i hxy
    obtain ⟨hx, hy⟩ := hxy
    have eqX : ((fun _ : Fin k => false), (splitEquiv wires x).2) = splitEquiv wires x :=
      Prod.ext hx.symm rfl
    have eqY : ((fun _ : Fin k => false), (splitEquiv wires y).2) = splitEquiv wires y :=
      Prod.ext hy.symm rfl
    rw [eqX, eqY, Equiv.symm_apply_apply, Equiv.symm_apply_apply, one_mul]
  · rename_i hxy
    rw [zero_mul]
    exact h x y (not_and_or.mp hxy)

private theorem clearWires_apply_of_outside {m n : ℕ} (wires : Fin m ↪ Fin n) (x : QWord n)
    (i : Fin n) (h : ¬∃ j, wires j = i) :
    (splitEquiv wires).symm ((fun _ => false), (splitEquiv wires x).2) i = x i := by
  have hp := congrArg Prod.snd
    ((splitEquiv wires).apply_symm_apply ((fun _ => false), (splitEquiv wires x).2))
  exact congrFun hp ⟨i, h⟩

/-- Replacing a factor on fresh wires preserves freshness of any disjoint wires. -/
theorem FreshOn.replace_disjoint {m k n : ℕ} (first : Fin m ↪ Fin n) (second : Fin k ↪ Fin n)
    (hdisj : ∀ i j, first i ≠ second j) (rest : Density (OutsideWires first))
    (h : FreshOn second (((Density.basis (fun _ => false)).tensor rest).reindex (splitEquiv first)))
    (post : Density (QWord m)) :
    FreshOn second ((post.tensor rest).reindex (splitEquiv first)) := by
  intro x y hxy
  let clear (x : QWord n) := (splitEquiv first).symm ((fun _ => false), (splitEquiv first x).2)
  have hdisj' (x : QWord n) : clear x ∘ second = x ∘ second := by
    funext j
    exact clearWires_apply_of_outside first x (second j) (fun ⟨i, hi⟩ => hdisj i j hi)
  have hxy' : clear x ∉ {z | z ∘ second = fun _ => false} ∨ clear y ∉ {z | z ∘ second = fun _ => false} := by
    simpa only [Set.mem_ofPred_eq, hdisj'] using hxy
  have hzero := h (clear x) (clear y) hxy'
  rw [split_zero_entry] at hzero ⊢
  change (Density.basis (fun _ => false)).val (splitEquiv first (clear x)).1
    (splitEquiv first (clear y)).1 * rest.val (splitEquiv first (clear x)).2
      (splitEquiv first (clear y)).2 = 0 at hzero
  simp only [clear, Equiv.apply_symm_apply, basis_entry, and_self, ite_true, one_mul] at hzero
  rw [hzero, mul_zero]

/-- The output of a procedure on fresh wires leaves all disjoint fresh wires untouched,
for every possible record and measurement outcome. -/
theorem FreshOn.rewire_support {b width m k n : ℕ} {α : Type}
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (p : P2.Program b width m α) (first : Fin m ↪ Fin n) (second : Fin k ↪ Fin n)
    (hdisj : ∀ i j, first i ≠ second j) (ρ : Density (QWord n))
    (hfirst : FreshOn first ρ) (hsecond : FreshOn second ρ) (history record : List Bool)
    (result : List Bool × List Bool × α × Density (QWord n))
    (hr : result ∈ (G.Program.runJointFrom ideal schedule (p.rewire first) ρ history record).support) :
    FreshOn second result.2.2.2 := by
  obtain ⟨rest, rfl⟩ := hfirst.split_zero
  rw [GInfra.runJointFrom_rewire] at hr
  obtain ⟨⟨_, _, _, post⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact FreshOn.replace_disjoint first second hdisj rest hsecond post

end LevelledHE.Lib.GTransition

end
