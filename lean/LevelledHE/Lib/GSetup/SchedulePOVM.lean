module

public import LevelledHE.Lib.GSetup.POVM
public import LevelledHE.Lib.GSetup.Adaptive

@[expose] public section

namespace LevelledHE.Lib.GSetup

open Cslib Cslib.Probability Cslib.Quantum P2

theorem circuit_hasPOVMSemantics {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (C : QuantumCircuit n) :
    HasPOVMSemantics (fun ρ : Density (QWord n × R) => C.run ρ) := by
  let step (i : Fin C.steps.length) (history : List (Option Bool))
      (state : Density (QWord n × R)) : PMF (List (Option Bool) × Density (QWord n × R)) :=
    if C.steps[i].enabled history then
      (QuantumCircuit.runOp C.steps[i].2 (C.valid_op i) state).map fun (outcome, state') =>
        (history ++ [outcome], state')
    else PMF.pure (history ++ [none], state)
  have hrunOp (op : ElementaryOp) (valid : op.WellFormed n) :
      HasPOVMSemantics (fun state : Density (QWord n × R) => QuantumCircuit.runOp op valid state) := by
    cases op with
    | gate g => exact HasPOVMSemantics.unitary none (onFirst (g.matrix valid))
    | measure j =>
      exact (HasPOVMSemantics.measure fun w : QWord n × R => w.1 ⟨j, valid⟩).map some
  have hstep (i : Fin C.steps.length) (history : List (Option Bool)) :
      HasPOVMSemantics (step i history) := by
    unfold step
    split
    · exact (hrunOp C.steps[i].2 (C.valid_op i)).map (fun outcome => history ++ [outcome])
    · exact HasPOVMSemantics.pure _
  have fold (indices : List (Fin C.steps.length))
      (run : Density (QWord n × R) → PMF (List (Option Bool) × Density (QWord n × R)))
      (h : HasPOVMSemantics run) :
      HasPOVMSemantics (fun ρ => indices.foldl
        (fun law i => law.bind fun (history, state) => step i history state) (run ρ)) := by
    induction indices generalizing run with
    | nil => exact h
    | cons i indices ih =>
      simp only [List.foldl_cons]
      apply ih
      exact h.bind (hstep i)
  exact fold _ _ (HasPOVMSemantics.pure [])

theorem implementation_hasPOVMSemantics {input retained outcomes : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (I : CircuitImplementation input retained outcomes) :
    HasPOVMSemantics (fun ρ : Density (QWord input × R) => I.runWithRecord ρ) := by
  classical
  let e := (Equiv.prodCongr (splitWord input I.ancillas) (Equiv.refl R)).trans
    (swapLastRegisters _ _ _)
  let split := (Equiv.prodCongr (splitEquiv I.keptWires) (Equiv.refl R)).trans
    (swapLastRegisters _ _ _)
  have hinit : HasPOVMSemantics (fun ρ : Density (QWord input × R) =>
      PMF.pure ((), (ρ.tensor (Density.basis (fun _ : Fin I.ancillas => false))).reindex e)) := by
    simpa only [PMF.pure_bind] using
      (HasPOVMSemantics.appendBasis () (fun _ : Fin I.ancillas => false)).bind
        (fun _ => HasPOVMSemantics.reindex () e)
  have hrun : HasPOVMSemantics (fun ρ : Density (QWord input × R) =>
      I.circuit.run ((ρ.tensor (Density.basis (fun _ : Fin I.ancillas => false))).reindex e)) := by
    simpa only [PMF.pure_bind] using
      hinit.bind (fun _ => circuit_hasPOVMSemantics I.circuit (R := R))
  have hpost (history : List (Option Bool)) :
      HasPOVMSemantics (fun σ : Density (QWord (input + I.ancillas) × R) =>
        PMF.pure ((history.filterMap id, fun i => (I.measured i).read history),
          (σ.reindex split.symm).discardSecond)) := by
    simpa only [PMF.pure_bind] using
      (HasPOVMSemantics.reindex () split.symm).bind
        (fun _ => HasPOVMSemantics.discardSecond
          (history.filterMap id, fun i => (I.measured i).read history))
  have h := hrun.bind hpost
  simpa only [PMF.map, Function.comp_def, CircuitImplementation.runWithRecord,
    e, split] using h

theorem runLocal_hasPOVMSemantics {b width : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : G.FixedSchedule b width) (ideal : Gate (b + width + width)) :
    HasPOVMSemantics (fun ρ : Density (QWord (b + width + width) × R) => s.runLocal ideal ρ) := by
  cases s with
  | exact => exact HasPOVMSemantics.unitary [] (onFirst ideal)
  | implemented I =>
    exact (implementation_hasPOVMSemantics I).map Prod.fst
  | taped n select =>
    simp only [G.FixedSchedule.runLocal, BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
    exact HasPOVMSemantics.mixture _ fun bits =>
      (implementation_hasPOVMSemantics (select (List.ofFn bits))).map
        fun (record, _) => List.ofFn bits ++ record

theorem actionState_hasPOVMSemantics {b n : ℕ} (D : G.GroupAction b)
    (s : G.FixedSchedule b D.pointBits) (wires : Fin (b + D.pointBits + D.pointBits) ↪ Fin n) :
    HasPOVMSemantics (fun ρ => (actionState D s wires ρ).map fun σ => ((), σ)) := by
  classical
  have h := (HasPOVMSemantics.reindex () (splitEquiv wires).symm).bind
    (fun _ => runLocal_hasPOVMSemantics s D.coherentGate)
  have h' := h.bind (fun _ => HasPOVMSemantics.reindex () (splitEquiv wires))
  simpa only [PMF.pure_bind, actionState, PrimitiveCode.placeRun, PrimitiveCode.restore,
    Function.comp_def, PMF.map, PMF.bind_bind] using h'

theorem runProjected_hasPOVMSemantics {b n : ℕ} {A : Type} (D : G.GroupAction b)
    (s : G.FixedSchedule b D.pointBits) (p : Program b D.pointBits n A) (history : List Bool)
    (honly : G.Program.OnlyAction p) :
    HasPOVMSemantics (fun ρ => (runProjected D s p ρ history).map fun (h, a, σ) => ((h, a), σ)) := by
  induction p generalizing history with
  | done a =>
    simpa only [runProjected, PMF.pure_map] using
      (HasPOVMSemantics.pure (history, a) (ι := QWord n))
  | gate g valid next ih =>
    have h := (HasPOVMSemantics.unitary () (g.matrix valid)).bind
      (fun _ => ih history honly)
    simpa only [runProjected, PMF.pure_bind] using h
  | measure wire next ih =>
    simp only [runProjected, PMF.map_bind]
    exact (HasPOVMSemantics.measure fun w : QWord n => w wire).bind
      (fun bit => ih bit (history ++ [bit]) (honly bit))
  | primitive code wires next ih =>
    cases code with
    | fourier => exact False.elim honly
    | rotated => exact False.elim honly
    | action =>
      have h := (actionState_hasPOVMSemantics D s wires).bind
        (fun _ => ih Fin.elim0 history honly)
      simpa only [runProjected, PMF.map_bind, PMF.bind_map, Function.comp_def] using h

end LevelledHE.Lib.GSetup
end
