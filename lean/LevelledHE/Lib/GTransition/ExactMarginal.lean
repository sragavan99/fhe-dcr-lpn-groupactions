module

public import LevelledHE.Lib.GRead.Marginal
public import LevelledHE.Lib.GInfra.Placement

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum
open GRead (placedMarginal placedMarginal_place_applyUnitary placedMarginal_measure)
open GInfra (density_reindex_trans density_reindex_refl applyUnitary_reindex place_eq_reindex_onFirst place_trans)

private theorem exactAction_placeRun {b width n : ℕ}
    (wires : Fin (b + width + width) ↪ Fin n)
    (ideal : Gate (b + width + width)) (ρ : Density (QWord n)) :
    (PrimitiveCode.action (κ := b) (p := width)).placeRun wires
      ((.exact : G.FixedSchedule b width).runLocal ideal) ρ =
        PMF.pure ([], ρ.applyUnitary (place wires ideal)) := by
  classical
  simp only [PrimitiveCode.placeRun, PrimitiveCode.restore, G.FixedSchedule.runLocal, PMF.pure_map]
  congr 2
  change ((ρ.reindex (splitEquiv wires).symm).applyUnitary (onFirst ideal)).reindex (splitEquiv wires) =
    ρ.applyUnitary (place wires ideal)
  rw [← applyUnitary_reindex, density_reindex_trans, Equiv.self_trans_symm, density_reindex_refl,
    place_eq_reindex_onFirst]

/-- The result, records and retained marginal of an exact placed program depend only on the
input marginal on that program's wires. The surrounding registers may be entangled with it. -/
theorem runJointFrom_rewire_exact_marginal {b width n total : ℕ} {α : Type}
    (wires : Fin n ↪ Fin total) (ideal : Gate (b + width + width))
    (p : P2.Program b width n α) (ρ : Density (QWord total)) (history record : List Bool) :
    (G.Program.runJointFrom ideal .exact (p.rewire wires) ρ history record).map
      (fun (history', record', result, post) => (history', record', result, placedMarginal wires post)) =
      G.Program.runJointFrom ideal .exact p (placedMarginal wires ρ) history record := by
  classical
  induction p generalizing ρ history record with
  | done => simp only [P2.Program.rewire, G.Program.runJointFrom, PMF.pure_map]
  | gate g valid next ih =>
    cases g with
    | h i =>
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he : P2.oneWire (wires ⟨i, valid⟩) = (P2.oneWire ⟨i, valid⟩).trans wires := rfl
      rw [he, ← place_trans, ih, placedMarginal_place_applyUnitary]
    | t i =>
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he : P2.oneWire (wires ⟨i, valid⟩) = (P2.oneWire ⟨i, valid⟩).trans wires := rfl
      rw [he, ← place_trans, ih, placedMarginal_place_applyUnitary]
    | cnot i j =>
      obtain ⟨hi, hj, hij⟩ := valid
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he (h₁ : Function.Injective (![wires ⟨i, hi⟩, wires ⟨j, hj⟩] : Fin 2 → Fin total))
          (h₂ : Function.Injective (![⟨i, hi⟩, ⟨j, hj⟩] : Fin 2 → Fin n)) :
          (⟨_, h₁⟩ : Fin 2 ↪ Fin total) = (⟨_, h₂⟩ : Fin 2 ↪ Fin n).trans wires := by
        ext a
        fin_cases a <;> rfl
      rw [he, ← place_trans, ih, placedMarginal_place_applyUnitary]
  | measure i next ih =>
    simp only [P2.Program.rewire, G.Program.runJointFrom, PMF.map_bind]
    simp_rw [fun r : Bool × Density (QWord total) => ih r.1 r.2
      (history ++ [r.1]) (record ++ [r.1])]
    rw [← placedMarginal_measure wires ρ (· i), PMF.bind_map]
    rfl
  | primitive code localWires next ih =>
    cases code with
    | action =>
      simp only [P2.Program.rewire, G.Program.runJointFrom, exactAction_placeRun, PMF.pure_bind, List.append_nil]
      rw [← place_trans, ih, placedMarginal_place_applyUnitary]
    | fourier =>
      exact ih Fin.elim0 ρ history record
    | rotated =>
      exact ih (fun _ => false) ρ history record


/-- Taking the marginal on a subset of wires and then on a subset of those wires agrees
with taking the marginal on the composed embedding. -/
theorem placedMarginal_trans {k n total : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total)
    (ρ : Density (QWord total)) :
    placedMarginal inner (placedMarginal outer ρ) = placedMarginal (inner.trans outer) ρ := by
  classical
  apply Subtype.ext
  ext x y
  simp only [placedMarginal, Density.discardSecond, Density.reindex, partialTraceRight_apply,
    Matrix.submatrix_apply]
  let f (r : OutsideWires inner × OutsideWires outer) : ℂ :=
    ρ.val ((splitEquiv outer).symm ((splitEquiv inner).symm (x, r.1), r.2))
      ((splitEquiv outer).symm ((splitEquiv inner).symm (y, r.1), r.2))
  change (∑ r, ∑ s, f (r, s)) = _
  rw [← Fintype.sum_prod_type f]
  symm
  refine Fintype.sum_equiv (GInfra.outsideTransEquiv inner outer) _ _ ?_
  intro r
  have eqWord (z : QWord k) :
      (splitEquiv (inner.trans outer)).symm (z, r) =
        (splitEquiv outer).symm
          ((splitEquiv inner).symm (z, (GInfra.outsideTransEquiv inner outer r).1),
            (GInfra.outsideTransEquiv inner outer r).2) := by
    apply (splitEquiv outer).injective
    rw [Equiv.apply_symm_apply, GInfra.splitEquiv_trans_symm]
  rw [eqWord, eqWord]

/-- Retaining a wire within the local factor discards an independent outside register. -/
theorem retainQubit_tensor_placement {n total : ℕ} (wires : Fin n ↪ Fin total) (wire : Fin n)
    (ρ : Density (QWord n)) (outside : Density (OutsideWires wires)) :
    retainQubit (wires wire) ((ρ.tensor outside).reindex (splitEquiv wires)) = retainQubit wire ρ := by
  classical
  change placedMarginal ((oneWire wire).trans wires) _ = placedMarginal (oneWire wire) _
  rw [← placedMarginal_trans]
  congr 1
  unfold placedMarginal
  rw [density_reindex_trans, Equiv.symm_trans_self, density_reindex_refl,
    GInfra.density_discardSecond_tensor]

end LevelledHE.Lib.GTransition

end
