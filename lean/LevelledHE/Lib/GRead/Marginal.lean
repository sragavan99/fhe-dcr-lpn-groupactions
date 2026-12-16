module

public import LevelledHE.Lib.GRead.LaneProgram
public import LevelledHE.Lib.GInfra.Density
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.GInfra Cslib.Quantum
open P2 (Density QWord OutsideWires)
open scoped Kronecker

section Abstract

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem discardSecond_applyUnitary (ρ : Density (ι × κ)) (U : Matrix.unitaryGroup ι ℂ) :
    (ρ.applyUnitary (onFirst U)).discardSecond = ρ.discardSecond.applyUnitary U := by
  apply Subtype.ext
  change partialTraceRight ((onFirst U).val * ρ.val * star (onFirst U).val) =
    U.val * partialTraceRight ρ.val * star U.val
  simp only [coe_onFirst, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul]

private theorem partialTraceRight_classicalDensityBranch
    {A : Type*} [DecidableEq A] (ρ : Matrix (ι × κ) (ι × κ) ℂ) (read : ι → A) (a : A) :
    partialTraceRight (classicalDensityBranch (read ∘ Prod.fst) a ρ) =
      classicalDensityBranch read a (partialTraceRight ρ) := by
  apply Matrix.ext
  intro i j
  rw [partialTraceRight_apply, classicalDensityBranch_apply]
  simp_rw [classicalDensityBranch_apply, Function.comp_apply]
  by_cases hi : read i = a <;> by_cases hj : read j = a <;> simp [hi, hj]

theorem measure_discardSecond {A : Type*} [DecidableEq A]
    (ρ : Density (ι × κ)) (read : ι → A) :
    (ρ.measure (read ∘ Prod.fst)).map (fun (a, post) => (a, post.discardSecond)) =
      ρ.discardSecond.measure read := by
  classical
  let f := read ∘ (Prod.fst : ι × κ → ι)
  let law := (POVM.basis.measureDensity ρ.val ρ.property).map f
  let post (a : A) : Density (ι × κ) :=
    if h : a ∈ law.support then
      ⟨normalizeDensity (classicalDensityBranch f a ρ.val),
        isDensityMatrix_normalize_classicalDensityBranch f ρ.val ρ.property a h⟩
    else ρ
  have hbranch (a : A) : classicalDensityBranch f a ρ.val = (law a).toReal • (post a).val := by
    by_cases h : a ∈ law.support
    · simp only [post, dite_eq_left h, law, map_measureDensity_basis_apply,
        ENNReal.toReal_ofReal (trace_classicalDensityBranch_pos_of_mem_support f ρ.val ρ.property a h).le]
      exact (trace_smul_normalizeDensity
        (classicalDensityBranch_posSemidef f a ρ.property.posSemidef)).symm
    · have hz : law a = 0 := not_not.mp (by simpa only [PMF.mem_support_iff] using h)
      rw [hz, ENNReal.toReal_zero, zero_smul]
      exact classicalDensityBranch_eq_zero_of_not_mem_support f ρ.val ρ.property a h
  rw [Sanity.P2.Quantum.measure_of_branches ρ f law post hbranch, PMF.map_comp]
  symm
  apply Sanity.P2.Quantum.measure_of_branches
  intro a
  change classicalDensityBranch read a (partialTraceRight ρ.val) =
    (law a).toReal • partialTraceRight (post a).val
  rw [← partialTraceRight_classicalDensityBranch, hbranch]
  change partialTraceRight (((law a).toReal : ℂ) • (post a).val) =
    ((law a).toReal : ℂ) • partialTraceRight (post a).val
  exact partialTraceRight_smul _ _

end Abstract

/-- The state on a subset of wires, in their order in the embedding. -/
noncomputable def placedMarginal {n total : ℕ} (wires : Fin n ↪ Fin total)
    (ρ : Density (QWord total)) : Density (QWord n) := by
  classical
  exact (ρ.reindex (splitEquiv wires).symm).discardSecond

theorem placedMarginal_place_applyUnitary {n total : ℕ} (wires : Fin n ↪ Fin total)
    (ρ : Density (QWord total)) (U : Gate n) :
    placedMarginal wires (ρ.applyUnitary (place wires U)) =
      (placedMarginal wires ρ).applyUnitary U := by
  classical
  unfold placedMarginal
  rw [place_eq_reindex_onFirst]
  have he : ρ = (ρ.reindex (splitEquiv wires).symm).reindex (splitEquiv wires) := by
    rw [density_reindex_trans, Equiv.self_trans_symm, density_reindex_refl]
  conv_lhs => rw [he]
  rw [applyUnitary_reindex, density_reindex_trans, Equiv.symm_trans_self, density_reindex_refl]
  exact discardSecond_applyUnitary _ _

theorem placedMarginal_measure {n total : ℕ} (wires : Fin n ↪ Fin total)
    (ρ : Density (QWord total)) (read : QWord n → Bool) :
    (ρ.measure (fun word => read ((splitEquiv wires word).1))).map
      (fun (a, post) => (a, placedMarginal wires post)) =
        (placedMarginal wires ρ).measure read := by
  classical
  have he : ρ = (ρ.reindex (splitEquiv wires).symm).reindex (splitEquiv wires) := by
    rw [density_reindex_trans, Equiv.self_trans_symm, density_reindex_refl]
  conv_lhs => rw [he]
  rw [show (fun word => read (splitEquiv wires word).1) = (read ∘ Prod.fst) ∘ splitEquiv wires from rfl,
    measure_reindex, PMF.map_comp]
  convert measure_discardSecond (ρ.reindex (splitEquiv wires).symm) read using 2
  funext a
  rcases a with ⟨outcome, post⟩
  simp only [Function.comp_apply, placedMarginal, density_reindex_trans, Equiv.symm_trans_self,
    density_reindex_refl]
  rfl

/-- Marginalizing the outside of a placed, primitive-free program preserves the two
controller records and output even if the input was entangled with the outside. -/
theorem runJointFrom_rewire_marginal {b width n total : ℕ} {α : Type}
    (wires : Fin n ↪ Fin total) (ideal : Gate (b + width + width)) (s : G.FixedSchedule b width)
    (p : P2.Program b width n α) (h : p.maxOperations true = 0)
    (ρ : Density (QWord total)) (history record : List Bool) :
    (G.Program.runJointFrom ideal s (p.rewire wires) ρ history record).map
      (fun (history', record', result, post) => (history', record', result, placedMarginal wires post)) =
      G.Program.runJointFrom ideal s p (placedMarginal wires ρ) history record := by
  classical
  induction p generalizing ρ history record with
  | done => simp [P2.Program.rewire, G.Program.runJointFrom]
  | gate g valid next ih =>
    have hn : next.maxOperations true = 0 := by simpa [P2.Program.maxOperations] using h
    cases g with
    | h i =>
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he : P2.oneWire (wires ⟨i, valid⟩) = (P2.oneWire ⟨i, valid⟩).trans wires := rfl
      rw [he, ← place_trans, ih hn, placedMarginal_place_applyUnitary]
    | t i =>
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he : P2.oneWire (wires ⟨i, valid⟩) = (P2.oneWire ⟨i, valid⟩).trans wires := rfl
      rw [he, ← place_trans, ih hn, placedMarginal_place_applyUnitary]
    | cnot i j =>
      obtain ⟨hi, hj, hij⟩ := valid
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he (h₁ : Function.Injective (![wires ⟨i, hi⟩, wires ⟨j, hj⟩] : Fin 2 → Fin total))
          (h₂ : Function.Injective (![⟨i, hi⟩, ⟨j, hj⟩] : Fin 2 → Fin n)) :
          (⟨_, h₁⟩ : Fin 2 ↪ Fin total) = (⟨_, h₂⟩ : Fin 2 ↪ Fin n).trans wires := by
        ext a
        fin_cases a <;> rfl
      rw [he, ← place_trans, ih hn, placedMarginal_place_applyUnitary]
  | measure i next ih =>
    simp only [P2.Program.maxOperations, ite_true, Nat.zero_add, max_eq_zero] at h
    have hn (a : Bool) : (next a).maxOperations true = 0 := by
      cases a
      · exact h.1
      · exact h.2
    simp only [P2.Program.rewire, G.Program.runJointFrom, PMF.map_bind]
    simp_rw [fun r : Bool × Density (QWord total) => ih r.1 (hn r.1) r.2
      (history ++ [r.1]) (record ++ [r.1])]
    rw [← placedMarginal_measure wires ρ (· i), PMF.bind_map]
    rfl
  | primitive _ _ _ _ => simp [P2.Program.maxOperations] at h

end LevelledHE.Lib.GRead

end
