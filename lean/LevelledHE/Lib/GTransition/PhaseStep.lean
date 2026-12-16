module

public import LevelledHE.Lib.GTransition.PhasePlan
public import LevelledHE.Lib.GTransition.PhaseFactors
public import LevelledHE.Lib.GTransition.TrialLatent

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability Cslib.Quantum
open P2 (Density QWord PointPair PrimitiveCode Program fusionStep fusionSign)

variable {b n : ℕ} {D : G.GroupAction b} {acc : Fin n}

set_option backward.isDefEq.respectTransparency false in
/-- Replace the first actual Phase trial by its latent label and install the indicated
state before evaluating the continuation. All subsequent trials use disjoint registers. -/
theorem phaseTerm_step_recorded (labelLaw : Statements.lem_g_label) (J : ℕ) (pair : PointPair D.Point)
    (coefficient : ℚ) (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (slot : PhaseSlot b D.pointBits n acc) (slots : List (PhaseSlot b D.pointBits n acc))
    (hseparate : ∀ s ∈ slots, slot.Disjoint s)
    (finish : Option D.Group → Program b D.pointBits (1 + outsideWireCount slot.wires) (Option D.Group))
    (hstop : finish none = .done none) (hfinish : ∀ a, G.Program.OnlyAction (finish a))
    (header running : D.Group) (initial : Density (QWord n)) (fresh : FreshOn slot.wires initial) :
    PrimitiveCode.recordedState (runQubitOutput D .exact
      ((phaseTermOnSlots J pair coefficient (slot :: slots) header running).bind
        (fun o => (finish o).rewire slot.retain)) acc initial) =
    PrimitiveCode.recordedState ((latentTrial b (actorFailureProbability D pair)).bind fun event =>
      let (estimate, state) := latentTrialOutput shift event
      let next := phaseAttemptNext J coefficient acc slot.target (slot.away _).symm
        header running (phaseTermOnSlots J pair coefficient slots) estimate
      runQubitOutput D .exact (next.bind (fun o => (finish o).rewire slot.retain)) acc
        (installTrialState slot.wires (rawTrialWire b D.pointBits) initial state)) := by
  classical
  let acc' := slot.localAccumulator
  let target' := Fin.castAdd (outsideWireCount slot.wires) (0 : Fin 1)
  let hne : acc' ≠ target' := liftedAccumulator_ne_target slot.wires (rawTrialWire b D.pointBits) acc slot.away
  let slots' := slot.liftList slots hseparate
  let after := phaseAttemptNext J coefficient acc' target' hne header running
    (phaseTermOnSlots J pair coefficient slots')
  let next := fun e => (after e).bind finish
  have honly (e : Option D.Group) : G.Program.OnlyAction (after e) := by
    cases e with
    | none => trivial
    | some e =>
      dsimp only [after, phaseAttemptNext]
      split
      · apply onlyAction_bind _ _ (by exact fun _ => trivial)
        intro sign
        cases sign
        · trivial
        · exact phaseTermOnSlots_onlyAction _ _ _ _ _ _
      · exact phaseTermOnSlots_onlyAction _ _ _ _ _ _
  have hsub := substituteRawTrial_full labelLaw D pair shift hidden slot.wires initial fresh
    next (fun e => onlyAction_bind _ _ (honly e) hfinish) hstop acc'
  dsimp only at hsub
  have hm : (latentTrial b (actorFailureProbability D pair)).map (latentTrialOutput shift) =
      (PMF.coin (actorFailureProbability D pair)).bind (fun failed =>
        if failed then PMF.pure (none, Density.basis (fun _ => false)) else trialSuccessEnsemble b shift) :=
    latentTrial_map_output _ _ _
  change PrimitiveCode.recordedState (runQubitOutput D .exact
    (((rawTrialProcedure D pair).program.rewire slot.wires).bind (fun e => (next e).rewire slot.retain))
      (slot.retain acc') initial) =
    PrimitiveCode.recordedState (((PMF.coin (actorFailureProbability D pair)).bind (fun failed =>
      if failed then PMF.pure (none, Density.basis (fun _ => false)) else trialSuccessEnsemble b shift)).bind
        fun (e, state) => runQubitOutput D .exact ((next e).rewire slot.retain) (slot.retain acc')
          (installTrialState slot.wires (rawTrialWire b D.pointBits) initial state)) at hsub
  rw [← hm, PMF.bind_map, slot.retain_localAccumulator] at hsub
  let physical := phaseAttemptNext J coefficient acc slot.target (slot.away _).symm header running
    (phaseTermOnSlots J pair coefficient slots)
  have hafter (e : Option D.Group) : (after e).rewire slot.retain = physical e := by
    dsimp only [after, physical]
    rw [phaseAttemptNext_rewire]
    simp only [slots', phaseTermOnSlots_liftList]
    have he (x z : Fin n) (hx : x = acc) (hz : z = slot.target) (hd : x ≠ z) :
        phaseAttemptNext J coefficient x z hd header running (phaseTermOnSlots J pair coefficient slots) e =
          phaseAttemptNext J coefficient acc slot.target (slot.away _).symm header running
            (phaseTermOnSlots J pair coefficient slots) e := by
      subst x
      subst z
      rfl
    exact he _ _ slot.retain_localAccumulator slot.retain_localTarget _
  have hnext (e : Option D.Group) :
      (next e).rewire slot.retain = (physical e).bind (fun o => (finish o).rewire slot.retain) := by
    dsimp only [next]
    rw [GRead.program_rewire_bind, hafter]
  rw [phaseTermOnSlots_cons]
  have hb : (((slot.attempt pair).1.bind physical).bind (fun o => (finish o).rewire slot.retain)) =
      (slot.attempt pair).1.bind (fun e => (physical e).bind (fun o => (finish o).rewire slot.retain)) :=
    bind_assoc (m := Program b D.pointBits n) _ _ _
  change PrimitiveCode.recordedState (runQubitOutput D .exact
    (((slot.attempt pair).1.bind physical).bind (fun o => (finish o).rewire slot.retain)) acc initial) = _
  rw [hb]
  simp_rw [hnext] at hsub
  exact hsub

end LevelledHE.Lib.GTransition

end
