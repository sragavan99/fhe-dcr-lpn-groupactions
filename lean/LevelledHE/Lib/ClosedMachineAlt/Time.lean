module

public import LevelledHE.Lib.ClosedMachineAlt.Soundness
public import LevelledHE.Lib.Efficiency.ParameterInput
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineTime
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Time composition for a closed lane, using the prepared-lane slot certificate. -/

@[expose] public section

namespace LevelledHE.Lib.ClosedMachineAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime
open Lib.EfficiencyAlt (encLaneInput encLaneInput_mk_polyTime preparedLane LaneSupported TidyTimedOn)

abbrev ClosedDerivedInput := ℕ × TransitionData

abbrev encClosedDerivedInput : ClosedDerivedInput ↪ List Bool := encProd encUnary encTransitionData

abbrev encClosedLaneWithBits : ClosedLaneInput × List ℕ ↪ List Bool :=
  encProd encClosedLaneInput (encList encNat)

/-- The supported input for sampling encrypted key bits. -/
def ClosedDerivedSupported (S : LevelledSetup) (a : ClosedDerivedInput) : Prop :=
  S.Tests a.1 ∧ a.2.WellFormed (S.tp a.1) ∧ a.2.N' = a.2.N

/-- The deterministic preparation uses unary widths and level counts and the binary CRT modulus. -/
theorem prepared_closed_input_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ClosedLaneInput × List ℕ => preparedClosedInput S a.1 a.2)
      encClosedLaneWithBits encLaneInput := by
  let encTail := encProd encClosedNodeType (encList (encList encNat))
  let encRest := encProd encTransitionData encTail
  have ha := fst encClosedLaneInput (encList encNat)
  have hbits := snd encClosedLaneInput (encList encNat)
  have hlam := (fst encUnary encRest).comp ha
  have hd := (fst encTransitionData encTail).comp ((snd encUnary encRest).comp ha)
  have hargs := (snd encTransitionData encTail).comp ((snd encUnary encRest).comp ha)
  have hty := (fst encClosedNodeType (encList (encList encNat))).comp hargs
  have hrows := (snd encClosedNodeType (encList (encList encNat))).comp hargs
  have hN := encTransitionData_N_polyTime hd
  have hwidth := (Efficiency.unary_t_at_lambda S htable).comp hlam
  have ha' := (unary_clog_const 2).comp (unary_mul' (const 64) (unary_add' hwidth (const 1)))
  have hlevels : ComputableInPolyTime
      (fun a : ClosedLaneInput × List ℕ => (S.paramTable a.1.1).Gamma) encClosedLaneWithBits encUnary :=
    unary_add' (unary_mul' (const 9) ((unary_pow 3).comp ha')) (const 1)
  have hQ := encParamTable_Q_polyTime (htable.comp hlam)
  have hrowOut := adjust_operands_polyTime hN hQ hrows
  have hbool : ComputableInPolyTime nodeIsNand encClosedNodeType encBool :=
    ComputableInPolyTime.of_eq (fun _ => rfl)
  exact encLaneInput_mk_polyTime hlam hwidth hlevels hN (replicate hlevels hd)
    hbits (hbool.comp hty) hrowOut

/-- The capped derived-bit sampler and drawn-slot machines give a tidy closed lane with a
polynomial bound in the full encoded lane input on the supported domain. -/
theorem closed_lane_tidy (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) {p q : Polynomial ℕ}
    (hbits : TidyTimedOn encClosedDerivedInput (encList encNat)
      (fun a : ClosedDerivedInput => (drawDerivedBits (a.2.toPublic (S.tp a.1))).run)
      (fun _ : Unit => {a | ClosedDerivedSupported S a})
      (fun _ a => p.eval (encClosedDerivedInput a).length))
    (hslot : TidyTimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => q.eval (encSlotDrawnInput a).length)) :
    ∃ p : Polynomial ℕ, TidyTimedOn encClosedLaneInput encNat (closedLaneProgram S)
      (fun _ : Unit => {a | ClosedLaneSupported S a}) (fun _ a => p.eval (encClosedLaneInput a).length) := by
  let encTail := encProd encClosedNodeType (encList (encList encNat))
  let encRest := encProd encTransitionData encTail
  let f := fun a : ClosedLaneInput => (a.1, a.2.1)
  let U : Unit → Set ClosedLaneInput := fun _ => {a | ClosedLaneSupported S a}
  have hf : ComputableInPolyTime f encClosedLaneInput encClosedDerivedInput :=
    (fst encUnary encRest).prod ((fst encTransitionData encTail).comp (snd encUnary encRest))
  obtain ⟨r, hdraw⟩ := hbits.preprocess_polytime (U := U) hf (fun _ _ ha => ha)
  obtain ⟨s, hpair⟩ := hdraw.pair (id' (encIn := encClosedLaneInput))
  have hp : TidyTimedOn encClosedLaneInput encClosedLaneWithBits
      (fun a => (fun bits => (a, bits)) <$> (drawDerivedBits (a.2.1.toPublic (S.tp a.1))).run) U
      (fun _ a => (s + r).eval (encClosedLaneInput a).length) := by
    simpa only [Polynomial.eval_add, f] using hpair
  obtain ⟨t, hprep⟩ := hp.map_polytime (prepared_closed_input_polyTime S htable)
  obtain ⟨_, hlane⟩ := EfficiencyAlt.prepared_lane_tidy_of_slot S hgen hslot
  obtain ⟨u, h⟩ := hprep.bind_polynomial hlane (fun _ a ha b hb => by
    simp only [ProbComp.eval_map, PMF.map_comp, PMF.mem_support_map_iff, Function.comp_apply] at hb
    obtain ⟨bits, hbits, rfl⟩ := hb
    exact prepared_closed_input_supported S a ha hbits)
  refine ⟨u, h.congr fun a => ?_⟩
  simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.map_comp, PMF.bind_map,
    closedLaneProgram]
  rfl

end LevelledHE.Lib.ClosedMachineAlt

end
