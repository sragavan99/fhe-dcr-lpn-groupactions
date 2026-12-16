module

public import LevelledHE.Lib.GCycleAlt.Readout
public import LevelledHE.Lib.GCycleAlt.TrialPairs

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G P2 Cslib.Quantum Lib.GTransition

private theorem placed_action_reindex {b width n : ℕ} (ideal : Gate (b + width + width))
    (wires : Fin (b + width + width) ↪ Fin n) (ρ : Density (QWord n)) :
    (((ρ.reindex (splitEquiv wires).symm).applyUnitary
      (onFirst ideal)).reindex (splitEquiv wires)) = ρ.applyUnitary (place wires ideal) := by
  rw [Lib.GInfra.place_eq_reindex_onFirst, ← Lib.GInfra.applyUnitary_reindex,
    Lib.GInfra.density_reindex_trans, Equiv.self_trans_symm, Lib.GInfra.density_reindex_refl]

private theorem exactAction_runJointFrom {b width n : ℕ} (ideal : Gate (b + width + width))
    (wires : Fin (b + width + width) ↪ Fin n) (ρ : Density (QWord n)) (history record : List Bool) :
    G.Program.runJointFrom ideal .exact (P2.Program.applyAction wires) ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (place wires ideal)) := by
  simp only [P2.Program.applyAction, G.Program.runJointFrom, G.FixedSchedule.runLocal,
    P2.PrimitiveCode.placeRun, P2.PrimitiveCode.restore, PMF.pure_map, PMF.pure_bind,
    List.append_nil, placed_action_reindex]

/-- State just before the target words are read: rotate the control, load the
controlled input, apply the exact action, and unload the input. -/
noncomputable def trialPreReadout {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (ρ : Density (QWord (phaseRunQubits b D.pointBits))) :
    Density (QWord (phaseRunQubits b D.pointBits)) :=
  let control := phaseRunWire b D.pointBits
  let load := reversibleProgramUnitary (phaseRunQubits b D.pointBits)
    (pointLoadGates b (G.encodePointPair D pair))
  let act := place (trialActionWires b D.pointBits) D.coherentGate
  (((ρ.applyUnitary ((PaperGate.h control.val).matrix control.isLt)).applyUnitary load).applyUnitary
    act).applyUnitary load

/-- Running the trial point program preserves the exact target and both measurement
records before the Fourier tests. -/
theorem trialPoint_runJointFrom_readout {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (ρ : Density (QWord (phaseRunQubits b D.pointBits))) (history record : List Bool) :
    G.Program.runJointFrom D.coherentGate .exact (trialPointProgram b D.pointBits (G.encodePointPair D pair))
      ρ history record =
      ((trialPreReadout D pair ρ).measure (fun w => w ∘ trialTargetWires b D.pointBits)).map
        (fun (bits, σ) => (history ++ List.ofFn bits, record ++ List.ofFn bits, (), σ)) := by
  let raw := G.encodePointPair D pair
  let control := phaseRunWire b D.pointBits
  let load := G.TransitionArithmetic.applyReversible (b := b) (width := D.pointBits)
    (n := phaseRunQubits b D.pointBits) (pointLoadGates b raw)
  change G.Program.runJointFrom D.coherentGate .exact
    ((writeControlledPoint raw).bind fun _ => (P2.Program.applyAction (trialActionWires b D.pointBits)).bind
      fun _ => (writeControlledPoint raw).bind fun _ => (P2.Program.measureWord
        (trialTargetWires b D.pointBits)).bind fun _ => .done ())
    (ρ.applyUnitary ((PaperGate.h control.val).matrix control.isLt)) history record = _
  rw [pointLoadGates_program, Lib.GInfra.runJointFrom_bind, runJointFrom_applyReversible, PMF.pure_bind]
  dsimp only
  rw [Lib.GInfra.runJointFrom_bind, exactAction_runJointFrom, PMF.pure_bind]
  dsimp only
  rw [Lib.GInfra.runJointFrom_bind, runJointFrom_applyReversible, PMF.pure_bind]
  dsimp only
  rw [Lib.GInfra.runJointFrom_bind, measureWord_runJointFrom, PMF.bind_map]
  rfl

/-- The recorded-state law after point measurement, from the flat state at the end of
the load, action and unload prefix. -/
theorem trialPoint_runJointFrom_of_flat {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (shift : D.Group) (ρ : Density (QWord (phaseRunQubits b D.pointBits))) (history record : List Bool)
    (flat : ∀ x y, (trialPreReadout D pair ρ).val x y =
      if x ∈ Set.range (trialPairWords D pair shift) ∧ y ∈ Set.range (trialPairWords D pair shift)
        then (2 * (D.order : ℂ))⁻¹ else 0) :
    ∃ post : D.Group → Density (QWord (phaseRunQubits b D.pointBits)),
      G.Program.runJointFrom D.coherentGate .exact
        (trialPointProgram b D.pointBits (G.encodePointPair D pair)) ρ history record =
        (Cslib.Probability.PMF.uniformOfFintype D.Group).map (fun g =>
          let bits := List.ofFn (pointTarget D pair.1 g)
          (history ++ bits, record ++ bits, (), post g)) ∧
      ∀ ref x y, let t := pointTarget D pair.1 ref
        (post ref).val x y =
          if (x = trialCoreWord D false ref t ∨ x = trialCoreWord D true (ref - shift) t) ∧
            (y = trialCoreWord D false ref t ∨ y = trialCoreWord D true (ref - shift) t)
          then 1 / 2 else 0 := by
  obtain ⟨post, hmeasure, hentry⟩ := measure_trial_target D pair shift _ flat
  refine ⟨post, ?_, hentry⟩
  rw [trialPoint_runJointFrom_readout, hmeasure, PMF.map_comp]
  rfl

end LevelledHE.Lib.GCycleAlt

end
