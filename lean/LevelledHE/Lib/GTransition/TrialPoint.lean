module

public import LevelledHE.Lib.GTransition.PointLoad
public import LevelledHE.Lib.GTransition.Operations
public import LevelledHE.Lib.GRead.LanePlacement
public import LevelledHE.Lib.GRead.LaneProgram

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum
open GRead (placedMarginal supportedCalls_of_zero_primitives program_rewire_bind)

abbrev trialActionWires (b width : ℕ) : Fin (b + width + width) ↪ Fin (phaseRunQubits b width) :=
  Fin.natAddEmb 1

/-- The state before the trial's point load has a canonical actor and a blank point register. -/
def TrialPointInput {b : ℕ} (D : G.GroupAction b) : Set (QWord (phaseRunQubits b D.pointBits)) :=
  {x | (coherentBasisEquiv b D.pointBits (x ∘ trialActionWires b D.pointBits)).1 ∈
      groupBasis D.orderUpper.le ∧ x ∘ pointWires b D.pointBits = fun _ => false}

private def pointPrefix {b width : ℕ} (pair : RawPointPair width) :
    Program b width (phaseRunQubits b width) Unit :=
  (Program.applyGate (.h (phaseRunWire b width).val) (phaseRunWire b width).isLt).bind
    (fun _ => writeControlledPoint pair)

private def pointSuffix {b width : ℕ} (pair : RawPointPair width) :
    Program b width (phaseRunQubits b width) Unit :=
  (writeControlledPoint pair).bind (fun _ =>
    (Program.measureWord ((Fin.natAddEmb (b + width)).trans (trialActionWires b width))).bind
      (fun _ => pure ()))

private theorem pointPrefix_noCalls {b width : ℕ} (pair : RawPointPair width) :
    (pointPrefix (b := b) pair).maxOperations true = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (maxOperations_bind_le true _ _ 0 (fun _ => (writeControlledPoint_noCalls pair).le))

private theorem pointSuffix_noCalls {b width : ℕ} (pair : RawPointPair width) :
    (pointSuffix (b := b) pair).maxOperations true = 0 := by
  unfold pointSuffix
  apply Nat.eq_zero_of_le_zero
  refine (maxOperations_bind_le true _ _ 0 (fun _ => ?_)).trans (by rw [writeControlledPoint_noCalls])
  exact (maxOperations_bind_le true _ _ 0 (fun _ => Nat.le_refl _)).trans (by rw [measureWord_noCalls])

private theorem pointPrefix_supported {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (ρ : Density (QWord (phaseRunQubits b D.pointBits))) (hρ : ρ.SupportedOn (TrialPointInput D))
    (h r : List Bool)
    (result : List Bool × List Bool × Unit × Density (QWord (phaseRunQubits b D.pointBits)))
    (hr : result ∈ (G.Program.runJointFrom D.coherentGate .exact (pointPrefix (G.encodePointPair D pair))
      ρ h r).support) :
    result.2.2.2.SupportedOn {x | x ∘ trialActionWires b D.pointBits ∈ D.coherentBasis} := by
  let control := phaseRunWire b D.pointBits
  have hHad : (ρ.applyUnitary ((PaperGate.h control.val).matrix control.isLt)).SupportedOn
      (TrialPointInput D) := by
    apply supportedOn_hadamard _ _ hρ
    intro x hx y hxy
    have hEq : y ∘ trialActionWires b D.pointBits = x ∘ trialActionWires b D.pointBits := by
      funext i
      apply hxy
      intro hi
      have hv := congrArg Fin.val hi
      change 1 + i.val = 0 at hv
      omega
    refine ⟨?_, ?_⟩
    · rw [hEq]
      exact hx.1
    · change y ∘ pointWires b D.pointBits = fun _ => false
      rw [show y ∘ pointWires b D.pointBits = x ∘ pointWires b D.pointBits from
        congrArg (fun f => f ∘ (Fin.natAddEmb b).trans (Fin.castAddEmb D.pointBits)) hEq]
      exact hx.2
  exact writeControlledPoint_supported D pair _ hHad h r result hr

/-- The point load makes the sole action call valid, including when the placed
trial register is entangled with outside wires. -/
theorem trialPoint_supported_place {b n : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (wires : Fin (phaseRunQubits b D.pointBits) ↪ Fin n) (ρ : Density (QWord n))
    (hρ : ρ.SupportedOn {x | x ∘ wires ∈ TrialPointInput D}) :
    ((trialPointProgram b D.pointBits (G.encodePointPair D pair)).rewire wires).SupportedCalls
      D.toGroupAction ρ := by
  let raw := G.encodePointPair D pair
  let p := pointPrefix (b := b) raw
  let s := pointSuffix (b := b) raw
  let aw := trialActionWires b D.pointBits
  let action : Program b D.pointBits (phaseRunQubits b D.pointBits) Unit := Program.applyAction aw
  have hprog : trialPointProgram b D.pointBits raw = p.bind (fun _ => action.bind (fun _ => s)) := by
    rfl
  rw [hprog, program_rewire_bind]
  have hp : (p.rewire wires).maxOperations true = 0 := by
    rw [maxOperations_rewire, pointPrefix_noCalls]
  have hlocal := (supportedOn_placedMarginal_iff wires ρ (TrialPointInput D)).mpr hρ
  apply supportedCalls_bind_of_run D _ _ ρ (supportedCalls_of_zero_primitives D hp ρ)
  · exact GRead.onlyAction_of_zero_primitives hp
  · intro result hr
    let out := result.2.2.2
    let localResult := (result.1, result.2.1, result.2.2.1, placedMarginal wires out)
    have hrun := (GRead.runJointFrom_rewire_marginal wires D.coherentGate .exact p
      (pointPrefix_noCalls raw) ρ [] [])
    have hlr : localResult ∈ (G.Program.runJointFrom D.coherentGate .exact p
        (placedMarginal wires ρ) [] []).support := by
      rw [← hrun]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨result, hr, by
        cases result
        rfl⟩
    have hLoc := pointPrefix_supported D pair (placedMarginal wires ρ) hlocal [] [] localResult hlr
    have hout := (supportedOn_placedMarginal_iff wires out
      {x | x ∘ aw ∈ D.coherentBasis}).mp hLoc
    change ((action.bind fun _ => s).rewire wires).SupportedCalls D.toGroupAction out
    rw [program_rewire_bind]
    have hAction : (action.rewire wires).SupportedCalls D.toGroupAction out := by
      refine ⟨?_, fun _ _ => trivial⟩
      intro x y hxy
      change out.val ((splitEquiv (aw.trans wires)).symm x) ((splitEquiv (aw.trans wires)).symm y) = _
      have hF (z : QWord (b + D.pointBits + D.pointBits) × OutsideWires (aw.trans wires)) :
          ((splitEquiv (aw.trans wires)).symm z ∘ wires) ∘ aw = z.1 :=
        congrArg Prod.fst ((splitEquiv (aw.trans wires)).apply_symm_apply z)
      change x.1 ∉ D.coherentBasis ∨ y.1 ∉ D.coherentBasis at hxy
      exact hout _ _ (by simpa only [Set.mem_ofPred_eq, hF] using hxy)
    apply GRead.supportedCalls_bind D hAction
    intro _ σ
    apply supportedCalls_of_zero_primitives D _ σ
    rw [maxOperations_rewire]
    exact pointSuffix_noCalls raw

end LevelledHE.Lib.GTransition

end
