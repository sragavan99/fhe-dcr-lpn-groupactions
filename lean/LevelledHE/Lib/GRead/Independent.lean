module

public import LevelledHE.Lib.GRead.BasisLaw

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.GInfra Cslib.Quantum
open P2 (Density QWord OutsideWires)

variable {b width n m total : ℕ} {A : Type}

/-- Index the unused wires of the first placement by the second placement. -/
noncomputable def outsideWireEquiv (e : Fin n ↪ Fin total) (f : Fin m ↪ Fin total)
    (hd : ∀ i j, e i ≠ f j) (hc : ∀ k, (∃ i, e i = k) ∨ (∃ j, f j = k)) :
    Fin m ≃ { k // ¬ ∃ i, e i = k } :=
  Equiv.ofBijective (fun j => ⟨f j, fun ⟨i, h⟩ => hd i j h⟩) (by
    constructor
    · intro i j h
      exact f.injective (congrArg Subtype.val h)
    · intro k
      exact (hc k.val).elim (fun h => (k.property h).elim) (fun ⟨j, h⟩ => ⟨j, Subtype.ext h⟩))

/-- The layout given by two placements whose disjoint images partition all the wires. -/
noncomputable def splitPlaced (e : Fin n ↪ Fin total) (f : Fin m ↪ Fin total)
    (hd : ∀ i j, e i ≠ f j) (hc : ∀ k, (∃ i, e i = k) ∨ (∃ j, f j = k)) :
    QWord total ≃ QWord n × QWord m :=
  (splitEquiv e).trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.arrowCongr (outsideWireEquiv e f hd hc).symm (Equiv.refl Bool)))

theorem splitPlaced_fst_apply (e : Fin n ↪ Fin total) (f : Fin m ↪ Fin total)
    (hd : ∀ i j, e i ≠ f j) (hc : ∀ k, (∃ i, e i = k) ∨ (∃ j, f j = k))
    (x : QWord total) (i : Fin n) : (splitPlaced e f hd hc x).1 i = x (e i) := rfl

theorem splitPlaced_snd_apply (e : Fin n ↪ Fin total) (f : Fin m ↪ Fin total)
    (hd : ∀ i j, e i ≠ f j) (hc : ∀ k, (∃ i, e i = k) ∨ (∃ j, f j = k))
    (x : QWord total) (j : Fin m) : (splitPlaced e f hd hc x).2 j = x (f j) := rfl

/-- Consecutive prefix and suffix placements agree with the standard word split. -/
theorem splitPlaced_eq_splitWord (hd : ∀ i : Fin n, ∀ j : Fin m, Fin.castAdd m i ≠ Fin.natAdd n j)
    (hc : ∀ k : Fin (n + m), (∃ i : Fin n, Fin.castAdd m i = k) ∨ (∃ j : Fin m, Fin.natAdd n j = k)) :
    splitPlaced (Fin.castAddEmb m) (Fin.natAddEmb n) hd hc = P2.splitWord n m := by
  ext x <;> rfl

theorem runResult_rewire_left (ideal : Gate (b + width + width)) (s : FixedSchedule b width)
    (e : Fin n ↪ Fin total) (f : Fin m ↪ Fin total)
    (hd : ∀ i j, e i ≠ f j) (hc : ∀ k, (∃ i, e i = k) ∨ (∃ j, f j = k))
    (p : P2.Program b width n A) (ρ : Density (QWord n)) (σ : Density (QWord m)) :
    runResult ideal s (p.rewire e) ((ρ.tensor σ).reindex (splitPlaced e f hd hc)) =
      (runResult ideal s p ρ).map fun (a, ρ') => (a, (ρ'.tensor σ).reindex (splitPlaced e f hd hc)) := by
  classical
  let outside : OutsideWires e ≃ QWord m :=
    Equiv.arrowCongr (outsideWireEquiv e f hd hc).symm (Equiv.refl Bool)
  have he (ρ' : Density (QWord n)) :
      (ρ'.tensor (σ.reindex outside)).reindex (splitEquiv e) =
        (ρ'.tensor σ).reindex (splitPlaced e f hd hc) := rfl
  unfold runResult
  rw [← he, runJointFrom_rewire, PMF.map_comp, PMF.map_comp]
  congr 1

private theorem tensor_splitPlaced_swap (e : Fin n ↪ Fin total) (f : Fin m ↪ Fin total)
    (hd : ∀ i j, e i ≠ f j) (hc : ∀ k, (∃ i, e i = k) ∨ (∃ j, f j = k))
    (ρ : Density (QWord n)) (σ : Density (QWord m)) :
    (σ.tensor ρ).reindex (splitPlaced f e (fun j i h => hd i j h.symm) (fun k => (hc k).symm)) =
      (ρ.tensor σ).reindex (splitPlaced e f hd hc) := by
  apply Subtype.ext
  ext i j
  change σ.val (fun k => i (f k)) (fun k => j (f k)) * ρ.val (fun k => i (e k)) (fun k => j (e k)) =
    ρ.val (fun k => i (e k)) (fun k => j (e k)) * σ.val (fun k => i (f k)) (fun k => j (f k))
  exact mul_comm _ _

theorem runResult_rewire_right (ideal : Gate (b + width + width)) (s : FixedSchedule b width)
    (e : Fin n ↪ Fin total) (f : Fin m ↪ Fin total)
    (hd : ∀ i j, e i ≠ f j) (hc : ∀ k, (∃ i, e i = k) ∨ (∃ j, f j = k))
    (p : P2.Program b width m A) (ρ : Density (QWord n)) (σ : Density (QWord m)) :
    runResult ideal s (p.rewire f) ((ρ.tensor σ).reindex (splitPlaced e f hd hc)) =
      (runResult ideal s p σ).map fun (a, σ') => (a, (ρ.tensor σ').reindex (splitPlaced e f hd hc)) := by
  rw [← tensor_splitPlaced_swap e f hd hc ρ σ, runResult_rewire_left]
  apply congrArg (PMF.map · _)
  funext ⟨a, σ'⟩
  exact congrArg (a, ·) (tensor_splitPlaced_swap e f hd hc ρ σ')

end LevelledHE.Lib.GRead

end
