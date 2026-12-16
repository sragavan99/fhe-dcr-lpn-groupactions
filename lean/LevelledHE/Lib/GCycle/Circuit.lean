module

public import LevelledHE.Defs.P2.LevelledReduction
public import LevelledHE.Lib.GInfra.Density
public import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GCycle

open P2 Cslib.Quantum Matrix
open scoped Kronecker

theorem placedWireNumber_lt {n m : ℕ} (wires : Fin n ↪ Fin m) (j : ℕ) (hj : j < n) :
    placedWireNumber wires j < m := by
  simpa only [placedWireNumber, dite_eq_left hj] using (wires ⟨j, hj⟩).isLt

theorem placedWireNumber_ne {n m : ℕ} (wires : Fin n ↪ Fin m)
    {j k : ℕ} (hj : j < n) (hk : k < n) (hne : j ≠ k) :
    placedWireNumber wires j ≠ placedWireNumber wires k := by
  simp only [placedWireNumber, dite_eq_left hj, dite_eq_left hk]
  exact fun h => hne (congrArg Fin.val (wires.injective (Fin.ext h)))

theorem valid_placed_step {n m : ℕ} (wires : Fin n ↪ Fin m) (offset : ℕ) (step : QuantumStep)
    (hvalid : step.2.WellFormed n) :
    (step.place (placedWireNumber wires) offset).2.WellFormed m := by
  rcases step with ⟨control, op⟩
  cases op with
  | measure j => exact placedWireNumber_lt wires j hvalid
  | gate g =>
    cases g with
    | h j => exact placedWireNumber_lt wires j hvalid
    | t j => exact placedWireNumber_lt wires j hvalid
    | cnot j k => exact ⟨placedWireNumber_lt wires j hvalid.1,
        placedWireNumber_lt wires k hvalid.2.1,
        placedWireNumber_ne wires hvalid.1 hvalid.2.1 hvalid.2.2⟩

theorem placed_step_isMeasurement (rename : ℕ → ℕ) (offset : ℕ) (step : QuantumStep) :
    (step.place rename offset).2.isMeasurement = step.2.isMeasurement := by
  rcases step with ⟨control, op⟩
  cases op with
  | measure j => rfl
  | gate g => cases g <;> rfl

theorem placed_step_control (rename : ℕ → ℕ) (offset : ℕ) (step : QuantumStep) :
    (step.place rename offset).1 = step.1.map (fun (k, b) => (offset + k, b)) := rfl

/-- Append a placed suffix. Its existing measurement guards are shifted by the prefix length. -/
def appendPlaced {n m : ℕ} (prep : QuantumCircuit m) (suffix : QuantumCircuit n)
    (wires : Fin n ↪ Fin m) : QuantumCircuit m where
  steps := prep.steps ++ suffix.steps.map (QuantumStep.place (placedWireNumber wires) prep.steps.length)
  valid_op i := by
    simp only [Fin.getElem_fin]
    by_cases hi : i.val < prep.steps.length
    · rw [List.getElem_append_left hi]
      exact prep.valid_op ⟨i.val, hi⟩
    · have hi' : i.val - prep.steps.length < suffix.steps.length := by
        have hb := i.isLt
        simp only [List.length_append, List.length_map] at hb
        omega
      rw [List.getElem_append_right (Nat.le_of_not_gt hi), List.getElem_map]
      exact valid_placed_step wires prep.steps.length _ (suffix.valid_op ⟨_, hi'⟩)
  valid_control i k b h := by
    simp only [Fin.getElem_fin] at h
    by_cases hi : i.val < prep.steps.length
    · rw [List.getElem_append_left hi] at h
      obtain ⟨hk, hk'⟩ := prep.valid_control ⟨i.val, hi⟩ k b h
      exact ⟨hk, (List.getElem_append_left (hk.trans hi)) ▸ hk'⟩
    · have hp : prep.steps.length ≤ i.val := Nat.le_of_not_gt hi
      have hi' : i.val - prep.steps.length < suffix.steps.length := by
        have hb := i.isLt
        simp only [List.length_append, List.length_map] at hb
        omega
      rw [List.getElem_append_right hp, List.getElem_map, placed_step_control] at h
      generalize hctl : (suffix.steps[i.val - prep.steps.length]'hi').1 = ctl at h
      cases ctl with
      | none => simp at h
      | some guard =>
        rcases guard with ⟨j, c⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hj, hj'⟩ := suffix.valid_control ⟨_, hi'⟩ j c hctl
        change j < i.val - prep.steps.length at hj
        refine ⟨by omega, ?_⟩
        simp only [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_map,
          placed_step_isMeasurement, Nat.add_sub_cancel_left]
        exact hj'

theorem appendPlaced_get_left {n m : ℕ} (prep : QuantumCircuit m) (suffix : QuantumCircuit n)
    (wires : Fin n ↪ Fin m) {i : ℕ} (hi : i < prep.steps.length) :
    (appendPlaced prep suffix wires).steps[i]'(by simp [appendPlaced]; omega) =
      prep.steps[i] := List.getElem_append_left hi

theorem appendPlaced_get_right {n m : ℕ} (prep : QuantumCircuit m) (suffix : QuantumCircuit n)
    (wires : Fin n ↪ Fin m) {i : ℕ} (hi : i < suffix.steps.length) :
    (appendPlaced prep suffix wires).steps[prep.steps.length + i]'(by simp [appendPlaced, hi]) =
      suffix.steps[i].place (placedWireNumber wires) prep.steps.length := by
  simp only [appendPlaced, List.getElem_append_right (Nat.le_add_right _ _), List.getElem_map,
    Nat.add_sub_cancel_left]

/-- A designated suffix output remains designated at its shifted instruction index. -/
def appendPlaced_output {n m : ℕ} (prep : QuantumCircuit m) (suffix : QuantumCircuit n)
    (wires : Fin n ↪ Fin m) (output : suffix.Output) : (appendPlaced prep suffix wires).Output :=
  ⟨⟨prep.steps.length + output.val.val, by simp [appendPlaced, output.val.isLt]⟩, by
    simp only [Fin.getElem_fin]
    rw [appendPlaced_get_right prep suffix wires output.val.isLt, placed_step_control,
      placed_step_isMeasurement]
    have h := output.property
    simp only [Fin.getElem_fin] at h
    rw [h.1, Option.map_none]
    exact ⟨rfl, h.2⟩⟩

/-- Shifting both the guard indices and the circuit history preserves which steps run. -/
theorem enabled_place_of_length {n m : ℕ} (wires : Fin n ↪ Fin m) (step : QuantumStep)
    (earlier history : List (Option Bool)) :
    (step.place (placedWireNumber wires) earlier.length).enabled (earlier ++ history) =
      step.enabled history := by
  unfold QuantumStep.enabled
  rw [placed_step_control]
  rcases step with ⟨control, op⟩
  cases control with
  | none => rfl
  | some guard =>
    rcases guard with ⟨k, b⟩
    simp only [Option.map_some]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

def appendPlacedTest (A : QuantumTest) (input work : ℕ)
    (prep : QuantumCircuit (input + A.adviceQubits + work))
    (wires : Fin A.qubits ↪ Fin (input + A.adviceQubits + work)) : QuantumTest where
  inputQubits := input
  adviceQubits := A.adviceQubits
  workQubits := work
  circuit := appendPlaced prep A.circuit wires
  advice := A.advice
  output := appendPlaced_output prep A.circuit wires A.output

theorem appendPlacedTest_size (A : QuantumTest) (input work : ℕ)
    (prep : QuantumCircuit (input + A.adviceQubits + work))
    (wires : Fin A.qubits ↪ Fin (input + A.adviceQubits + work)) :
    (appendPlacedTest A input work prep wires).size + A.qubits =
      A.size + (input + A.adviceQubits + work) + prep.steps.length := by
  simp only [appendPlacedTest, QuantumTest.size, appendPlaced, QuantumCircuit.size,
    List.length_append, List.length_map, QuantumTest.qubits]
  omega

theorem appendPlacedTest_runsOnce (A : QuantumTest) (input work : ℕ)
    (prep : QuantumCircuit (input + A.adviceQubits + work))
    (wires : Fin A.qubits ↪ Fin (input + A.adviceQubits + work))
    (hadvice : ∀ (i : Fin A.adviceQubits) (h : A.inputQubits + i.val < A.qubits),
      (wires ⟨A.inputQubits + i.val, h⟩).val = input + i.val)
    (habove : ∀ i, input ≤ (wires i).val)
    (hfresh : ∀ step ∈ prep.steps, ∀ wire ∈ step.2.wireNumbers,
      ∀ i : Fin A.qubits, A.inputQubits ≤ i.val → wire ≠ (wires i).val) :
    (appendPlacedTest A input work prep wires).RunsOnce A := by
  refine ⟨wires, prep.steps.length, rfl, rfl, hadvice, habove, ?_, ?_, ?_, rfl⟩
  · simp only [appendPlacedTest, appendPlaced, List.length_append, List.length_map]
    omega
  · intro step hs wire hw i hi
    simp only [appendPlacedTest, appendPlaced, List.take_left] at hs
    exact hfresh step hs wire hw i hi
  · exact List.drop_left

noncomputable def liftedFrame {n m : ℕ} (wires : Fin n ↪ Fin m) :
    QWord m × Unit ≃ (QWord n × Unit) × OutsideWires wires where
  toFun x := (((splitEquiv wires x.1).1, x.2), (splitEquiv wires x.1).2)
  invFun x := ((splitEquiv wires).symm (x.1.1, x.2), x.1.2)
  left_inv x := by
    change ((splitEquiv wires).symm (splitEquiv wires x.1), x.2) = x
    rw [Equiv.symm_apply_apply, Prod.eta]
  right_inv x := by
    dsimp only
    rw [Equiv.apply_symm_apply]

noncomputable def liftDensity {n m : ℕ} (wires : Fin n ↪ Fin m)
    (ρ : Density (QWord n × Unit)) (outside : Density (OutsideWires wires)) :
    Density (QWord m × Unit) := (ρ.tensor outside).reindex (liftedFrame wires)

private theorem onFirst_place {n m : ℕ} (wires : Fin n ↪ Fin m) (U : Gate n) :
    onFirst (κ := Unit) (place wires U) =
      reindexUnitary (liftedFrame wires).symm
        (onFirst (κ := OutsideWires wires) (onFirst (κ := Unit) U)) := by
  apply Subtype.ext
  ext y x
  simp only [coe_onFirst, reindexUnitary_coe, Equiv.symm_symm, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, liftedFrame, Equiv.coe_fn_mk]
  rw [GInfra.place_eq_reindex_onFirst, reindexUnitary_coe, Equiv.symm_symm,
    Matrix.submatrix_apply, coe_onFirst, Matrix.kroneckerMap_apply]
  have hunit₁ : (1 : Matrix Unit Unit ℂ) y.2 x.2 = 1 := by
    rw [Subsingleton.elim y.2 x.2, Matrix.one_apply_eq]
  simp only [hunit₁, mul_one]

set_option maxHeartbeats 500000 in
private theorem placedGate_matrix {n m : ℕ} (wires : Fin n ↪ Fin m) (g : PaperGate)
    (h : g.WellFormed n) (offset : ℕ) (hg : PaperGate) (hh : hg.WellFormed m)
    (he : (QuantumStep.place (placedWireNumber wires) offset (none, .gate g)).2 = .gate hg) :
    hg.matrix hh = place wires (g.matrix h) := by
  cases g with
  | h i =>
    have hi : i < n := h
    simp only [QuantumStep.place, ElementaryOp.gate.injEq, placedWireNumber, dite_eq_left hi] at he
    subst hg
    change place (oneWire (wires ⟨i, hi⟩)) Gate.hadamard =
      place wires (place (oneWire ⟨i, hi⟩) Gate.hadamard)
    rw [GInfra.place_trans]
    rfl
  | t i =>
    have hi : i < n := h
    simp only [QuantumStep.place, ElementaryOp.gate.injEq, placedWireNumber, dite_eq_left hi] at he
    subst hg
    change place (oneWire (wires ⟨i, hi⟩)) Gate.phaseT =
      place wires (place (oneWire ⟨i, hi⟩) Gate.phaseT)
    rw [GInfra.place_trans]
    rfl
  | cnot i j =>
    have hi : i < n := h.1
    have hj : j < n := h.2.1
    simp only [QuantumStep.place, ElementaryOp.gate.injEq, placedWireNumber, dite_eq_left hi,
      dite_eq_left hj] at he
    subst hg
    let src : Fin 2 ↪ Fin n := ⟨![⟨i, hi⟩, ⟨j, hj⟩], by
      intro u v heq
      fin_cases u <;> fin_cases v <;> simp_all [Fin.ext_iff, eq_comm, PaperGate.WellFormed]⟩
    let dst : Fin 2 ↪ Fin m := ⟨![wires ⟨i, hi⟩, wires ⟨j, hj⟩], by
      intro u v heq
      apply src.injective
      apply wires.injective
      fin_cases u <;> fin_cases v <;> exact heq⟩
    change place dst Gate.cnot = place wires (place src Gate.cnot)
    rw [GInfra.place_trans]
    have hdst : dst = src.trans wires := Function.Embedding.ext fun k => by fin_cases k <;> rfl
    rw [hdst]

private theorem placedOp_run {n m : ℕ} (wires : Fin n ↪ Fin m) (offset : ℕ)
    (step : QuantumStep) (valid : step.2.WellFormed n)
    (ρ : Density (QWord n × Unit)) (outside : Density (OutsideWires wires)) :
    QuantumCircuit.runOp (step.place (placedWireNumber wires) offset).2
      (valid_placed_step wires offset step valid) (liftDensity wires ρ outside) =
    (QuantumCircuit.runOp step.2 valid ρ).map (fun (outcome, post) =>
      (outcome, liftDensity wires post outside)) := by
  rcases step with ⟨guard, op⟩
  cases op with
  | gate g =>
    have hg : g.WellFormed n := valid
    let mapped := (QuantumStep.place (placedWireNumber wires) offset (guard, .gate g)).2
    have hm : ∃ g', mapped = .gate g' := by cases g <;> exact ⟨_, rfl⟩
    obtain ⟨g', he⟩ := hm
    have hv : g'.WellFormed m := by
      have hh := valid_placed_step wires offset (guard, .gate g) valid
      change mapped.WellFormed m at hh
      rwa [he] at hh
    have he' : (QuantumStep.place (placedWireNumber wires) offset (none, .gate g)).2 = .gate g' := by
      cases g <;> exact he
    have hmat := placedGate_matrix wires g hg offset g' hv he'
    change QuantumCircuit.runOp mapped _ _ = _
    have hop : ∀ (raw : ElementaryOp) (hv' : raw.WellFormed m), raw = .gate g' →
        QuantumCircuit.runOp raw hv' (liftDensity wires ρ outside) =
          PMF.pure (none, (liftDensity wires ρ outside).applyUnitary (onFirst (g'.matrix hv))) := by
      rintro _ _ rfl
      rfl
    rw [hop mapped _ he]
    simp only [QuantumCircuit.runOp, PMF.pure_map, liftDensity, hmat, onFirst_place,
      GInfra.applyUnitary_reindex, GInfra.applyUnitary_tensor]
  | measure j =>
    have hj : j < n := valid
    let i := wires ⟨j, hj⟩
    have he : (QuantumStep.place (placedWireNumber wires) offset (guard, .measure j)).2 =
        .measure i.val := by
      simp only [QuantumStep.place, i, placedWireNumber, dite_eq_left hj]
    have readEq : (fun x : QWord m × Unit => x.1 i) =
        (fun x : (QWord n × Unit) × OutsideWires wires => x.1.1 ⟨j, hj⟩) ∘ liftedFrame wires := rfl
    have hop : ∀ (raw : ElementaryOp) (hv' : raw.WellFormed m), raw = .measure i.val →
        QuantumCircuit.runOp raw hv' (liftDensity wires ρ outside) =
        ((liftDensity wires ρ outside).measure (fun x => x.1 i)).map
          (fun (b, state) => (some b, state)) := by
      rintro _ _ rfl
      rfl
    rw [hop _ _ he, liftDensity, readEq, GInfra.measure_reindex, GInfra.measure_tensor ρ outside (fun x => x.1 ⟨j, hj⟩)]
    simp only [QuantumCircuit.runOp, liftDensity, PMF.map_comp, Function.comp_def]

abbrev CircuitState (n : ℕ) := List (Option Bool) × Density (QWord n × Unit)

private noncomputable def execStep {n : ℕ} (step : QuantumStep) (valid : step.2.WellFormed n)
    (state : CircuitState n) : PMF (CircuitState n) :=
  if step.enabled state.1 then
    (QuantumCircuit.runOp step.2 valid state.2).map fun (outcome, post) =>
      (state.1 ++ [outcome], post)
  else PMF.pure (state.1 ++ [none], state.2)

private noncomputable def stepKernel {n : ℕ} (C : QuantumCircuit n)
    (i : Fin C.steps.length) (state : CircuitState n) : PMF (CircuitState n) :=
  execStep C.steps[i] (C.valid_op i) state

private noncomputable def applyStep {n : ℕ} (C : QuantumCircuit n)
    (law : PMF (CircuitState n)) (i : Fin C.steps.length) : PMF (CircuitState n) :=
  law.bind (stepKernel C i)

private theorem run_eq_fold {n : ℕ} (C : QuantumCircuit n) (ρ : Density (QWord n × Unit)) :
    C.run ρ = (List.finRange C.steps.length).foldl (applyStep C) (PMF.pure ([], ρ)) := rfl

private theorem execStep_congr {n : ℕ} {p q : QuantumStep} (h : p = q)
    (hp : p.2.WellFormed n) (hq : q.2.WellFormed n) (x : CircuitState n) :
    execStep p hp x = execStep q hq x := by subst q; rfl

private theorem stepKernel_eq {n : ℕ} {C D : QuantumCircuit n}
    {i : Fin C.steps.length} {j : Fin D.steps.length} (h : C.steps[i] = D.steps[j])
    (x : CircuitState n) : stepKernel C i x = stepKernel D j x :=
  execStep_congr h _ _ x

private theorem applyStep_eq {n : ℕ} {C D : QuantumCircuit n}
    {i : Fin C.steps.length} {j : Fin D.steps.length} (h : C.steps[i] = D.steps[j])
    (law : PMF (CircuitState n)) : applyStep C law i = applyStep D law j := by
  unfold applyStep
  congr 1
  funext x
  exact stepKernel_eq h x

private def leftStep {n m : ℕ} (prep : QuantumCircuit m) (suffix : QuantumCircuit n)
    (wires : Fin n ↪ Fin m) (i : Fin prep.steps.length) :
    Fin (appendPlaced prep suffix wires).steps.length :=
  ⟨i.val, by simp only [appendPlaced, List.length_append, List.length_map]; omega⟩

private def rightStep {n m : ℕ} (prep : QuantumCircuit m) (suffix : QuantumCircuit n)
    (wires : Fin n ↪ Fin m) (i : Fin suffix.steps.length) :
    Fin (appendPlaced prep suffix wires).steps.length :=
  ⟨prep.steps.length + i.val, by simp [appendPlaced, i.isLt]⟩

private theorem finRange_appendPlaced {n m : ℕ} (prep : QuantumCircuit m)
    (suffix : QuantumCircuit n) (wires : Fin n ↪ Fin m) :
    List.finRange (appendPlaced prep suffix wires).steps.length =
      (List.finRange prep.steps.length).map (leftStep prep suffix wires) ++
      (List.finRange suffix.steps.length).map (rightStep prep suffix wires) := by
  apply List.ext_getElem
  · rw [List.length_finRange, List.length_append, List.length_map, List.length_map,
      List.length_finRange, List.length_finRange]
    exact List.length_append.trans (by rw [List.length_map])
  · intro i hi hj
    simp only [List.getElem_finRange]
    apply Fin.ext
    by_cases hp : i < prep.steps.length
    · have hpos : i < ((List.finRange prep.steps.length).map (leftStep prep suffix wires)).length := by
        simpa only [List.length_finRange, List.length_map] using hp
      simp only [List.getElem_append_left hpos, List.getElem_map, List.getElem_finRange,
        leftStep, Fin.val_cast]
    · have hneg : ((List.finRange prep.steps.length).map (leftStep prep suffix wires)).length ≤ i := by
        simpa only [List.length_finRange, List.length_map] using Nat.le_of_not_gt hp
      simp only [List.getElem_append_right hneg, List.getElem_map, List.getElem_finRange,
        List.length_finRange, List.length_map, rightStep, Fin.val_cast, Fin.val_mk]
      omega

private noncomputable def liftCircuitState {n m : ℕ} (wires : Fin n ↪ Fin m)
    (earlier : List (Option Bool)) (outside : Density (OutsideWires wires))
    (x : CircuitState n) : CircuitState m := (earlier ++ x.1, liftDensity wires x.2 outside)

private theorem stepKernel_placed {n m : ℕ} (prep : QuantumCircuit m)
    (suffix : QuantumCircuit n) (wires : Fin n ↪ Fin m) (i : Fin suffix.steps.length)
    (earlier : List (Option Bool)) (hprior : earlier.length = prep.steps.length)
    (outside : Density (OutsideWires wires)) (x : CircuitState n) :
    stepKernel (appendPlaced prep suffix wires) (rightStep prep suffix wires i)
      (liftCircuitState wires earlier outside x) =
    (stepKernel suffix i x).map (liftCircuitState wires earlier outside) := by
  have hstep :
      (appendPlaced prep suffix wires).steps[rightStep prep suffix wires i] =
        suffix.steps[i].place (placedWireNumber wires) prep.steps.length :=
    appendPlaced_get_right prep suffix wires i.isLt
  unfold stepKernel execStep
  have he :
      (appendPlaced prep suffix wires).steps[rightStep prep suffix wires i].enabled
        (liftCircuitState wires earlier outside x).1 = suffix.steps[i].enabled x.1 := by
    rw [hstep, ← hprior]
    exact enabled_place_of_length wires suffix.steps[i] earlier x.1
  rw [he]
  split
  · have h := placedOp_run wires prep.steps.length suffix.steps[i]
      (suffix.valid_op i) x.2 outside
    have hop : ∀ (op : ElementaryOp) (valid : op.WellFormed m),
        op = (suffix.steps[i].place (placedWireNumber wires) prep.steps.length).2 →
        QuantumCircuit.runOp op valid (liftDensity wires x.2 outside) =
          (QuantumCircuit.runOp suffix.steps[i].2 (suffix.valid_op i) x.2).map
            (fun (outcome, post) => (outcome, liftDensity wires post outside)) := by
      intro op valid ho
      subst op
      exact h
    simp only [liftCircuitState]
    rw [hop _ _ (congrArg Prod.snd hstep)]
    simp only [PMF.map_comp, liftCircuitState, Function.comp_def, List.append_assoc]
  · simp only [PMF.pure_map, liftCircuitState, List.append_assoc]

private theorem applyStep_map_placed {n m : ℕ} (prep : QuantumCircuit m)
    (suffix : QuantumCircuit n) (wires : Fin n ↪ Fin m) (i : Fin suffix.steps.length)
    (earlier : List (Option Bool)) (hprior : earlier.length = prep.steps.length)
    (outside : Density (OutsideWires wires)) (law : PMF (CircuitState n)) :
    applyStep (appendPlaced prep suffix wires) (law.map (liftCircuitState wires earlier outside))
      (rightStep prep suffix wires i) =
    (applyStep suffix law i).map (liftCircuitState wires earlier outside) := by
  simp only [applyStep, PMF.bind_map, PMF.map_bind, Function.comp_def,
    stepKernel_placed prep suffix wires i earlier hprior outside]

private theorem fold_applyStep_placed {n m : ℕ} (prep : QuantumCircuit m)
    (suffix : QuantumCircuit n) (wires : Fin n ↪ Fin m) (earlier : List (Option Bool))
    (hprior : earlier.length = prep.steps.length) (outside : Density (OutsideWires wires))
    (indices : List (Fin suffix.steps.length)) (law : PMF (CircuitState n)) :
    indices.foldl (fun μ i => applyStep (appendPlaced prep suffix wires) μ
      (rightStep prep suffix wires i)) (law.map (liftCircuitState wires earlier outside)) =
    (indices.foldl (applyStep suffix) law).map (liftCircuitState wires earlier outside) := by
  induction indices generalizing law with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.foldl_cons]
    rw [applyStep_map_placed prep suffix wires i earlier hprior outside, ih]

private theorem fold_applyStep_bind {n : ℕ} (C : QuantumCircuit n) {α : Type}
    (indices : List (Fin C.steps.length)) (μ : PMF α) (f : α → PMF (CircuitState n)) :
    indices.foldl (applyStep C) (μ.bind f) =
      μ.bind (fun input => indices.foldl (applyStep C) (f input)) := by
  induction indices generalizing f with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.foldl_cons]
    have h : applyStep C (μ.bind f) i = μ.bind (fun input => applyStep C (f input) i) :=
      PMF.bind_bind _ _ _
    rw [h, ih]

/-- Evaluate the prefix, then evaluate the placed suffix from each resulting history and state. -/
private theorem run_appendPlaced {n m : ℕ} (prep : QuantumCircuit m) (suffix : QuantumCircuit n)
    (wires : Fin n ↪ Fin m) (ρ : Density (QWord m × Unit)) :
    (appendPlaced prep suffix wires).run ρ =
      (prep.run ρ).bind (fun state => (List.finRange suffix.steps.length).foldl
        (fun law i => applyStep (appendPlaced prep suffix wires) law (rightStep prep suffix wires i))
        (PMF.pure state)) := by
  have hleft (law : PMF (CircuitState m)) (i : Fin prep.steps.length) :
      applyStep (appendPlaced prep suffix wires) law (leftStep prep suffix wires i) =
        applyStep prep law i :=
    applyStep_eq (C := appendPlaced prep suffix wires) (D := prep)
      (i := leftStep prep suffix wires i) (j := i) (appendPlaced_get_left _ _ _ i.isLt) law
  rw [run_eq_fold, run_eq_fold, finRange_appendPlaced, List.foldl_append]
  rw [List.foldl_map (l := List.finRange prep.steps.length)]
  simp only [hleft]
  let prefLaw := (List.finRange prep.steps.length).foldl (applyStep prep) (PMF.pure ([], ρ))
  change ((List.finRange suffix.steps.length).map (rightStep prep suffix wires)).foldl
    (applyStep (appendPlaced prep suffix wires)) prefLaw = _
  conv_lhs => rw [← PMF.bind_pure prefLaw]
  rw [fold_applyStep_bind]
  congr 1
  funext state
  exact List.foldl_map

private theorem stepKernel_length {n : ℕ} (C : QuantumCircuit n) (i : Fin C.steps.length)
    (initial result : CircuitState n) (h : result ∈ (stepKernel C i initial).support) :
    result.1.length = initial.1.length + 1 := by
  unfold stepKernel execStep at h
  split at h
  · obtain ⟨⟨outcome, state⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    rw [List.length_append, List.length_singleton]
  · rw [PMF.mem_support_pure_iff] at h
    subst result
    rw [List.length_append, List.length_singleton]

private theorem fold_applyStep_length {n : ℕ} (C : QuantumCircuit n)
    (indices : List (Fin C.steps.length)) (law : PMF (CircuitState n)) (len : ℕ)
    (hlaw : ∀ state ∈ law.support, state.1.length = len)
    (result : CircuitState n) (h : result ∈ (indices.foldl (applyStep C) law).support) :
    result.1.length = len + indices.length := by
  induction indices generalizing law len with
  | nil => simpa only [List.length_nil, Nat.add_zero] using hlaw result h
  | cons i indices ih =>
    have h' : ∀ state ∈ (applyStep C law i).support, state.1.length = len + 1 := by
      intro state hs
      obtain ⟨initial, hini, hstate⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      exact (stepKernel_length C i initial state hstate).trans (by rw [hlaw initial hini])
    have heq := ih (applyStep C law i) (len + 1) h' h
    simp only [List.length_cons] at *
    omega

theorem run_history_length {n : ℕ} (C : QuantumCircuit n) (ρ : Density (QWord n × Unit))
    {state : CircuitState n} (h : state ∈ (C.run ρ).support) :
    state.1.length = C.steps.length := by
  rw [run_eq_fold] at h
  have hlen := fold_applyStep_length C _ _ 0
    (by intro x hx; rw [PMF.mem_support_pure_iff] at hx; subst x; rfl) state h
  simpa only [Nat.zero_add, List.length_finRange] using hlen

private theorem fold_placed_lift {n m : ℕ} (prep : QuantumCircuit m)
    (suffix : QuantumCircuit n) (wires : Fin n ↪ Fin m) (earlier : List (Option Bool))
    (hprior : earlier.length = prep.steps.length) (outside : Density (OutsideWires wires))
    (ρ : Density (QWord n × Unit)) :
    (List.finRange suffix.steps.length).foldl
      (fun law i => applyStep (appendPlaced prep suffix wires) law (rightStep prep suffix wires i))
      (PMF.pure (earlier, liftDensity wires ρ outside)) =
    (suffix.run ρ).map (liftCircuitState wires earlier outside) := by
  rw [run_eq_fold, ← fold_applyStep_placed prep suffix wires earlier hprior outside, PMF.pure_map,
    liftCircuitState, List.append_nil]

theorem appendPlaced_read_output {n m : ℕ} (prep : QuantumCircuit m)
    (suffix : QuantumCircuit n) (wires : Fin n ↪ Fin m) (output : suffix.Output)
    (earlier history : List (Option Bool)) (hprior : earlier.length = prep.steps.length) :
    (appendPlaced_output prep suffix wires output).read (earlier ++ history) = output.read history := by
  unfold QuantumCircuit.Output.read
  change (((earlier ++ history)[prep.steps.length + output.val.val]?).join).getD false = _
  rw [List.getElem?_append_right (by omega), hprior, Nat.add_sub_cancel_left]

/-- Exact output law of an advised suffix given the classical word and outside state supplied by
each supported prefix branch. -/
theorem appendPlacedTest_run (A : QuantumTest) (input work : ℕ)
    (prep : QuantumCircuit (input + A.adviceQubits + work))
    (wires : Fin A.qubits ↪ Fin (input + A.adviceQubits + work)) (word : List Bool)
    (view : CircuitState (input + A.adviceQubits + work) → List Bool)
    (hstate : ∀ state ∈ (prep.run ((appendPlacedTest A input work prep wires).initialState word
        |>.tensor (Density.basis ()))).support,
      ∃ outside : Density (OutsideWires wires),
        state.2 = liftDensity wires ((A.initialState (view state)).tensor (Density.basis ())) outside) :
    (appendPlacedTest A input work prep wires).run word =
      ((prep.run ((appendPlacedTest A input work prep wires).initialState word
        |>.tensor (Density.basis ()))).map view).bind A.run := by
  let B := appendPlacedTest A input work prep wires
  let law := prep.run ((B.initialState word).tensor (Density.basis ()))
  unfold QuantumTest.run QuantumCircuit.outputLaw
  rw [PMF.map_comp]
  change ((appendPlaced prep A.circuit wires).run
    ((B.initialState word).tensor (Density.basis ()))).map
      (fun state => (appendPlaced_output prep A.circuit wires A.output).read state.1) =
    (law.map view).bind (fun w => ((A.circuit.run
      ((A.initialState w).tensor (Density.basis ()))).map
      (fun state => [A.output.read state.1])).map (fun bits => bits.headD false))
  rw [run_appendPlaced prep A.circuit wires ((B.initialState word).tensor (Density.basis ())),
    PMF.map_bind, PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro state hs
  obtain ⟨outside, houtside⟩ := hstate state hs
  have hprior : state.1.length = prep.steps.length := run_history_length prep _ hs
  have hstate' : state = (state.1, liftDensity wires
      ((A.initialState (view state)).tensor (Density.basis ())) outside) :=
    Prod.ext rfl houtside
  conv_lhs =>
    rw [show PMF.pure state = PMF.pure (state.1, liftDensity wires
      ((A.initialState (view state)).tensor (Density.basis ())) outside) from congrArg PMF.pure hstate']
    erw [fold_placed_lift prep A.circuit wires state.1 hprior outside
      ((A.initialState (view state)).tensor (Density.basis ()))]
  simp only [PMF.map_comp, Function.comp_apply]
  congr 1
  funext result
  exact appendPlaced_read_output prep A.circuit wires A.output state.1 result.1 hprior

/-- If the prefix is indexed by a classical law, run the advised suffix on its word in
each branch. The indexing need not be recoverable from the state. -/
theorem appendPlacedTest_run_of_map {R : Type} (A : QuantumTest) (input work : ℕ)
    (prep : QuantumCircuit (input + A.adviceQubits + work))
    (wires : Fin A.qubits ↪ Fin (input + A.adviceQubits + work)) (word : List Bool)
    (law : PMF R) (history : R → List (Option Bool)) (view : R → List Bool)
    (outside : R → Density (OutsideWires wires))
    (hprefix : prep.run ((appendPlacedTest A input work prep wires).initialState word
        |>.tensor (Density.basis ())) =
      law.map (fun r => (history r,
        liftDensity wires ((A.initialState (view r)).tensor (Density.basis ())) (outside r)))) :
    (appendPlacedTest A input work prep wires).run word = law.bind fun r => A.run (view r) := by
  let B := appendPlacedTest A input work prep wires
  unfold QuantumTest.run QuantumCircuit.outputLaw
  rw [PMF.map_comp]
  change ((appendPlaced prep A.circuit wires).run
    ((B.initialState word).tensor (Density.basis ()))).map
      (fun state => (appendPlaced_output prep A.circuit wires A.output).read state.1) = _
  rw [run_appendPlaced prep A.circuit wires ((B.initialState word).tensor (Density.basis ())),
    hprefix, PMF.map_bind, PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  have hprior : (history r).length = prep.steps.length := by
    have hmem : (history r, liftDensity wires ((A.initialState (view r)).tensor (Density.basis ()))
        (outside r)) ∈ (prep.run ((B.initialState word).tensor (Density.basis ()))).support := by
      rw [hprefix, PMF.mem_support_map_iff]
      exact ⟨r, hr, rfl⟩
    exact run_history_length prep _ hmem
  simp only [Function.comp_apply]
  erw [fold_placed_lift prep A.circuit wires _ hprior]
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext result
  exact appendPlaced_read_output prep A.circuit wires A.output (history r) result.1 hprior

/-- The same circuit on a selected register of a larger state. -/
def placeCircuit {n m : ℕ} (C : QuantumCircuit n) (wires : Fin n ↪ Fin m) :
    QuantumCircuit m :=
  appendPlaced ⟨[], fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ C wires

theorem placeCircuit_steps {n m : ℕ} (C : QuantumCircuit n) (wires : Fin n ↪ Fin m) :
    (placeCircuit C wires).steps = C.steps.map (QuantumStep.place (placedWireNumber wires) 0) := rfl

theorem placeCircuit_run {n m : ℕ} (C : QuantumCircuit n) (wires : Fin n ↪ Fin m)
    (ρ : Density (QWord n × Unit)) (outside : Density (OutsideWires wires)) :
    (placeCircuit C wires).run (liftDensity wires ρ outside) =
      (C.run ρ).map (fun state => (state.1, liftDensity wires state.2 outside)) := by
  let prep : QuantumCircuit m := ⟨[], fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  change (appendPlaced prep C wires).run _ = _
  rw [run_appendPlaced prep C wires (liftDensity wires ρ outside)]
  have heq : prep.run (liftDensity wires ρ outside) =
      PMF.pure ([], liftDensity wires ρ outside) := rfl
  rw [heq, PMF.pure_bind, fold_placed_lift prep C wires [] rfl outside ρ]
  rfl

end LevelledHE.Lib.GCycle

end
