module

public import LevelledHE.Lib.GInfra.Reference

@[expose] public section

namespace LevelledHE.Lib.GInfra

open LevelledHE.P2 (Density QWord OutsideWires)
open Cslib.Quantum Matrix
open scoped Kronecker

variable {k n m : ℕ}

private abbrev Unused {k n : ℕ} (wires : Fin k ↪ Fin n) :=
  {j // ¬ ∃ i, wires i = j}

private def outsideTransIndex (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m) :
    Unused inner ⊕ Unused outer → Unused (inner.trans outer)
  | .inl ⟨j, hj⟩ => ⟨outer j, fun ⟨i, hi⟩ => hj ⟨i, outer.injective hi⟩⟩
  | .inr ⟨j, hj⟩ => ⟨j, fun ⟨i, hi⟩ => hj ⟨inner i, hi⟩⟩

private theorem outsideTransIndex_bijective (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m) :
    Function.Bijective (outsideTransIndex inner outer) := by
  constructor
  · intro x y h
    have hval := congrArg Subtype.val h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext (outer.injective hval))
      | inr y => exact (y.property ⟨x.val, hval⟩).elim
    | inr x =>
      cases y with
      | inl y => exact (x.property ⟨y.val, hval.symm⟩).elim
      | inr y => exact congrArg Sum.inr (Subtype.ext hval)
  · intro j
    by_cases hj : ∃ i, outer i = j.val
    · obtain ⟨i, hi⟩ := hj
      have his : i ∈ {a | ¬ ∃ l, inner l = a} := by
        rintro ⟨l, hl⟩
        exact j.property ⟨l, (congrArg outer hl).trans hi⟩
      exact ⟨.inl ⟨i, his⟩, Subtype.ext hi⟩
    · exact ⟨.inr ⟨j.val, hj⟩, rfl⟩

/-- Unused wires of the composed placement split into unused local wires and wires outside
the outer placement. -/
@[no_expose] noncomputable def outsideTransEquiv (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m) :
    OutsideWires (inner.trans outer) ≃ OutsideWires inner × OutsideWires outer :=
  (Equiv.arrowCongr (Equiv.ofBijective _ (outsideTransIndex_bijective inner outer)).symm
    (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

private theorem outsideTransEquiv_fst (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m)
    (r : OutsideWires (inner.trans outer)) (j : Unused inner) :
    (outsideTransEquiv inner outer r).1 j = r (outsideTransIndex inner outer (.inl j)) := rfl

private theorem outsideTransEquiv_snd (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m)
    (r : OutsideWires (inner.trans outer)) (j : Unused outer) :
    (outsideTransEquiv inner outer r).2 j = r (outsideTransIndex inner outer (.inr j)) := rfl

/-- Splitting the outer placement agrees with splitting the composed placement in stages. -/
theorem splitEquiv_trans_symm (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m)
    (x : QWord k) (r : OutsideWires (inner.trans outer)) :
    splitEquiv outer ((splitEquiv (inner.trans outer)).symm (x, r)) =
      ((splitEquiv inner).symm (x, (outsideTransEquiv inner outer r).1),
        (outsideTransEquiv inner outer r).2) := by
  apply Prod.ext
  · apply (splitEquiv inner).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      simp only [splitEquiv_apply_fst, Function.comp_apply]
      exact splitEquiv_symm_apply_wire (inner.trans outer) x r i
    · funext i
      simp only [splitEquiv_apply_snd, splitEquiv_apply_fst, Function.comp_apply,
        outsideTransEquiv_fst]
      exact splitEquiv_symm_apply_of_not (inner.trans outer) x r _
        (outsideTransIndex inner outer (.inl i)).property
  · funext j
    rw [splitEquiv_apply_snd, outsideTransEquiv_snd]
    exact splitEquiv_symm_apply_of_not (inner.trans outer) x r _
      (outsideTransIndex inner outer (.inr j)).property

private theorem openPlacement (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m)
    (ρ : Density (QWord n)) (σ : Density (OutsideWires outer)) :
    ((ρ.tensor σ).reindex (splitEquiv outer)).reindex (splitEquiv (inner.trans outer)).symm =
      extendReference (outsideTransEquiv inner outer) (ρ.reindex (splitEquiv inner).symm) σ := by
  apply Subtype.ext
  ext i j
  change (ρ.val ⊗ₖ σ.val)
      (splitEquiv outer ((splitEquiv (inner.trans outer)).symm i))
      (splitEquiv outer ((splitEquiv (inner.trans outer)).symm j)) = _
  obtain ⟨ix, ir⟩ := i
  obtain ⟨jx, jr⟩ := j
  rw [splitEquiv_trans_symm, splitEquiv_trans_symm]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem closePlacement (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m)
    (ρ : Density (QWord k × OutsideWires inner)) (σ : Density (OutsideWires outer)) :
    (extendReference (outsideTransEquiv inner outer) ρ σ).reindex
        (splitEquiv (inner.trans outer)) =
      ((ρ.reindex (splitEquiv inner)).tensor σ).reindex (splitEquiv outer) := by
  have h := openPlacement inner outer (ρ.reindex (splitEquiv inner)) σ
  have cancel {X Y : Type} [Fintype X] [Fintype Y] (ρ' : Density X) (e : Y ≃ X) :
      (ρ'.reindex e).reindex e.symm = ρ' := by
    rw [density_reindex_trans, Equiv.symm_trans_self, density_reindex_refl]
  rw [cancel ρ (splitEquiv inner)] at h
  rw [← h]
  exact cancel _ _

/-- A scheduled action on a subregister commutes with enclosing the entire program register
in a larger independent register. -/
theorem placeRun_action_rewire {b width : ℕ}
    (inner : Fin (b + width + width) ↪ Fin n) (outer : Fin n ↪ Fin m)
    (schedule : G.FixedSchedule b width) (ideal : Gate (b + width + width))
    (ρ : Density (QWord n)) (σ : Density (OutsideWires outer)) :
    (P2.PrimitiveCode.action (κ := b) (p := width)).placeRun (inner.trans outer)
        (schedule.runLocal ideal) ((ρ.tensor σ).reindex (splitEquiv outer)) =
      ((P2.PrimitiveCode.action (κ := b) (p := width)).placeRun inner
        (schedule.runLocal ideal) ρ).map
        (fun (outcome, post) => (outcome, (post.tensor σ).reindex (splitEquiv outer))) := by
  classical
  simp only [P2.PrimitiveCode.placeRun, P2.PrimitiveCode.restore, openPlacement,
    runLocal_extend, PMF.map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Rewiring a program into a larger register preserves its joint law, with the outside state
remaining independent throughout execution. -/
theorem runJointFrom_rewire {b width : ℕ} {α : Type}
    (outer : Fin n ↪ Fin m) (schedule : G.FixedSchedule b width)
    (ideal : Gate (b + width + width)) (prog : P2.Program b width n α)
    (ρ : Density (QWord n)) (σ : Density (OutsideWires outer)) (history record : List Bool) :
    G.Program.runJointFrom ideal schedule (prog.rewire outer)
        ((ρ.tensor σ).reindex (splitEquiv outer)) history record =
      (G.Program.runJointFrom ideal schedule prog ρ history record).map
        (fun (h, r, a, post) => (h, r, a, (post.tensor σ).reindex (splitEquiv outer))) := by
  classical
  induction prog generalizing ρ history record with
  | done a =>
    simp only [P2.Program.rewire, G.Program.runJointFrom, PMF.pure_map]
  | gate g valid body ih =>
    cases g with
    | h i =>
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he : P2.oneWire (outer ⟨i, valid⟩) = (P2.oneWire ⟨i, valid⟩).trans outer := rfl
      rw [he, ← place_trans, applyUnitary_place_tensor]
      exact ih _ _ _
    | t i =>
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he : P2.oneWire (outer ⟨i, valid⟩) = (P2.oneWire ⟨i, valid⟩).trans outer := rfl
      rw [he, ← place_trans, applyUnitary_place_tensor]
      exact ih _ _ _
    | cnot i j =>
      obtain ⟨hi, hj, hij⟩ := valid
      simp only [P2.Program.rewire, G.Program.runJointFrom, P2.PaperGate.matrix]
      have he (h₁ : Function.Injective (![outer ⟨i, hi⟩, outer ⟨j, hj⟩] : Fin 2 → Fin m))
          (h₂ : Function.Injective (![⟨i, hi⟩, ⟨j, hj⟩] : Fin 2 → Fin n)) :
          (⟨_, h₁⟩ : Fin 2 ↪ Fin m) = (⟨_, h₂⟩ : Fin 2 ↪ Fin n).trans outer := by
        ext a
        fin_cases a <;> rfl
      rw [he, ← place_trans, applyUnitary_place_tensor]
      exact ih _ _ _
  | measure wire body ih =>
    simp only [P2.Program.rewire, G.Program.runJointFrom]
    change (((ρ.tensor σ).reindex (splitEquiv outer)).measure
      ((fun x : QWord n × OutsideWires outer => x.1 wire) ∘ splitEquiv outer)).bind _ = _
    rw [measure_reindex, measure_tensor ρ σ (fun x : QWord n => x wire),
      PMF.map_comp, PMF.bind_map, PMF.map_bind]
    congr 1
    funext x
    obtain ⟨bit, post⟩ := x
    exact ih bit post _ _
  | primitive code wires body ih =>
    cases code with
    | action =>
      simp only [P2.Program.rewire, G.Program.runJointFrom, placeRun_action_rewire,
        PMF.bind_map, PMF.map_bind]
      congr 1
      funext x
      obtain ⟨outcome, post⟩ := x
      exact ih Fin.elim0 post _ _
    | fourier =>
      simpa only [P2.Program.rewire, G.Program.runJointFrom] using ih Fin.elim0 _ _ _
    | rotated =>
      simpa only [P2.Program.rewire, G.Program.runJointFrom] using ih (fun _ => false) _ _ _

theorem runJoint_rewire {b : ℕ} {α : Type} (D : G.GroupAction b)
    (outer : Fin n ↪ Fin m) (schedule : G.FixedSchedule b D.pointBits)
    (prog : P2.Program b D.pointBits n α)
    (ρ : Density (QWord n)) (σ : Density (OutsideWires outer)) :
    G.Program.runJoint D schedule (prog.rewire outer) ((ρ.tensor σ).reindex (splitEquiv outer)) =
      (G.Program.runJoint D schedule prog ρ).map
        (fun (h, r, a, post) => (h, r, a, (post.tensor σ).reindex (splitEquiv outer))) :=
  runJointFrom_rewire outer schedule D.coherentGate prog ρ σ [] []

/-- A basis state splits into the two independent basis states along a wire embedding. -/
theorem density_basis_split (outer : Fin n ↪ Fin m) (x : QWord m) :
    ((Density.basis (splitEquiv outer x).1).tensor
        (Density.basis (splitEquiv outer x).2)).reindex (splitEquiv outer) = Density.basis x := by
  rw [Sanity.P2.Quantum.tensor_basis, Sanity.P2.Quantum.reindex_basis, Equiv.symm_apply_apply]

/-- Running a freshly allocated procedure and observing the controller record and output is
invariant under placement in a larger freshly allocated register. -/
theorem runWithSchedule_rewire {b : ℕ} {α : Type} (D : G.GroupAction b)
    (schedule : G.FixedSchedule b D.pointBits)
    (proc : P2.Procedure b D.pointBits α) (outer : Fin proc.qubits ↪ Fin m) :
    G.Procedure.runWithSchedule D schedule ⟨m, proc.program.rewire outer⟩ =
      G.Procedure.runWithSchedule D schedule proc := by
  unfold G.Procedure.runWithSchedule P2.Procedure.initialState
  change (G.Program.runJoint D schedule (proc.program.rewire outer)
    (Density.basis (fun _ : Fin m => false))).map _ = _
  rw [← density_basis_split outer (fun _ => false), runJoint_rewire, PMF.map_comp]
  rfl

/-- Placing an exact primitive inside two nested independent registers preserves its result
and the outer register. -/
theorem placeExact_rewire {b k' outcomes : ℕ} (D : P2.GroupAction b)
    (code : P2.PrimitiveCode b D.pointBits k k' outcomes)
    (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m)
    (ρ : Density (QWord n)) (σ : Density (OutsideWires outer)) :
    code.placeExact D (inner.trans outer) ((ρ.tensor σ).reindex (splitEquiv outer)) =
      (code.placeExact D inner ρ).map
        (fun (outcome, post) => (outcome, (post.tensor σ).reindex (splitEquiv outer))) := by
  classical
  simp only [P2.PrimitiveCode.placeExact, P2.PrimitiveCode.placeRun, openPlacement,
    primitiveExact_extend, PMF.map_comp]
  congr 1
  funext x
  obtain ⟨outcome, post⟩ := x
  simp only [Function.comp_apply, primitiveRestore_extend, closePlacement]

private theorem forall_support_map_iff {A B : Type*} (law : PMF A) (f : A → B) (P : B → Prop) :
    (∀ a ∈ (law.map f).support, P a) ↔ ∀ a ∈ law.support, P (f a) := by
  constructor
  · intro h a ha
    exact h (f a) ((PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, rfl⟩)
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact h a ha

set_option backward.isDefEq.respectTransparency false in
/-- The exact-run support requirements hold for a placed program if and only if they hold
for the standalone program on the same local input. -/
theorem supportedCalls_rewire {b : ℕ} {α : Type}
    (D : P2.GroupAction b) (prog : P2.Program b D.pointBits n α) (outer : Fin n ↪ Fin m)
    (ρ : Density (QWord n)) (σ : Density (OutsideWires outer)) :
    (prog.rewire outer).SupportedCalls D ((ρ.tensor σ).reindex (splitEquiv outer)) ↔
      prog.SupportedCalls D ρ := by
  classical
  induction prog generalizing ρ with
  | done a => rfl
  | gate g valid body ih =>
    cases g with
    | h i =>
      simp only [P2.Program.rewire, P2.Program.SupportedCalls, P2.PaperGate.matrix]
      have he : P2.oneWire (outer ⟨i, valid⟩) = (P2.oneWire ⟨i, valid⟩).trans outer := rfl
      rw [he, ← place_trans, applyUnitary_place_tensor]
      exact ih _
    | t i =>
      simp only [P2.Program.rewire, P2.Program.SupportedCalls, P2.PaperGate.matrix]
      have he : P2.oneWire (outer ⟨i, valid⟩) = (P2.oneWire ⟨i, valid⟩).trans outer := rfl
      rw [he, ← place_trans, applyUnitary_place_tensor]
      exact ih _
    | cnot i j =>
      obtain ⟨hi, hj, hij⟩ := valid
      simp only [P2.Program.rewire, P2.Program.SupportedCalls, P2.PaperGate.matrix]
      have he (h₁ : Function.Injective (![outer ⟨i, hi⟩, outer ⟨j, hj⟩] : Fin 2 → Fin m))
          (h₂ : Function.Injective (![⟨i, hi⟩, ⟨j, hj⟩] : Fin 2 → Fin n)) :
          (⟨_, h₁⟩ : Fin 2 ↪ Fin m) = (⟨_, h₂⟩ : Fin 2 ↪ Fin n).trans outer := by
        ext a
        fin_cases a <;> rfl
      rw [he, ← place_trans, applyUnitary_place_tensor]
      exact ih _
  | measure wire body ih =>
    have hmeasure :
        (((ρ.tensor σ).reindex (splitEquiv outer)).measure (fun w => w (outer wire))) =
          (ρ.measure (fun w => w wire)).map
            (fun (bit, post) => (bit, (post.tensor σ).reindex (splitEquiv outer))) := by
      change ((ρ.tensor σ).reindex (splitEquiv outer)).measure
        ((fun x : QWord n × OutsideWires outer => x.1 wire) ∘ splitEquiv outer) = _
      rw [measure_reindex, measure_tensor ρ σ (fun w : QWord n => w wire), PMF.map_comp]
      rfl
    simp only [P2.Program.rewire, P2.Program.SupportedCalls, hmeasure, forall_support_map_iff]
    exact forall_congr' fun x => forall_congr' fun _ => ih x.1 x.2
  | primitive code wires body ih =>
    simp only [P2.Program.rewire, P2.Program.SupportedCalls, openPlacement, placeExact_rewire,
      forall_support_map_iff, supportedOn_extend_iff]
    exact and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun _ => ih x.1 x.2)

end LevelledHE.Lib.GInfra
end
