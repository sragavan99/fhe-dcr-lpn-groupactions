module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachineInvariant
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSquareRows
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineTidy
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts

/-! Sampling, squaring and generating the exact input-dependent slot schedule. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev encRows : List (List ℕ) ↪ List Bool := encList (encList encNat)
private abbrev encLaneBatch : LaneInput × List (List ℕ) ↪ List Bool := encProd encLaneInput encRows

private def squareLaneBatch (a : LaneInput × List (List ℕ)) : LaneInput × List (List ℕ) :=
  (a.1, squareRows ((a.1.modulus, 4 * a.1.width), a.2.flatten))

private theorem square_lane_batch_eq (a : LaneInput) (selected : List (List ℕ)) :
    (squareLaneBatch (a, selected)).2 = laneSquareRows a selected := by
  simp only [squareLaneBatch, squareRows, squaringRow, laneSquareRows, List.bind_eq_flatMap]
  have hcast : selected.flatten.flatMap (fun c : ℕ => (pure (c : ZMod (a.modulus ^ 2)) :
      List (ZMod (a.modulus ^ 2)))) =
      selected.flatten.map (fun c : ℕ => (c : ZMod (a.modulus ^ 2))) :=
    List.flatMap_pure_eq_map (fun c : ℕ => (c : ZMod (a.modulus ^ 2))) selected.flatten
  rw [hcast, List.map_map]
  rfl

private theorem square_lane_batch_timed (S : LevelledSetup) :
    ∃ p : Polynomial ℕ, DetTimedOn encLaneBatch encLaneBatch squareLaneBatch
      (fun _ : Unit => {a | LaneSupported S a.1}) (fun _ a => p.eval (encLaneBatch a).length) := by
  let prepare (a : LaneInput × List (List ℕ)) : (ℕ × ℕ) × List ℕ :=
    ((a.1.modulus, 4 * a.1.width), a.2.flatten)
  have hf := fst encLaneInput encRows
  have hs := snd encLaneInput encRows
  have hprep : ComputableInPolyTime prepare encLaneBatch encSquareRowsInput :=
    ((encLaneInput_modulus_polyTime hf).prod
      (unary_mul' (const 4) (encLaneInput_width_polyTime hf))).prod ((flatten encNat).comp hs)
  obtain ⟨d, e, hpre⟩ := hprep.exists_degree
  obtain ⟨q, t, s, h, ht⟩ := square_rows_timed
  obtain ⟨k, hlin⟩ := h.exists_space_linear
  have hrow := ComputableInO.of_bounds (T := t) (S := t) hlin (k + 1)
    (fun a => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    (fun a => by rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
    (fun a => (h.length_le a).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  obtain ⟨c, hc, -⟩ := (ComputableInO.fst encLaneInput encRows).prod (hrow.comp hpre.inO)
  obtain ⟨r, hr⟩ := hprep.exists_polynomial_eval_length_le q
  let X : Polynomial ℕ := Polynomial.X
  refine ⟨Polynomial.C c * (X + ((X + 1) ^ d + r) + 1), _, _, hc, ?_⟩
  intro _ a ha
  have ht' := (ht () (prepare a) ha.modulus_pos).trans (hr a)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_one, X]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left ht' _) _) _)

private theorem lane_slot_actions_polyTime :
    ComputableInPolyTime (fun a : ℕ × List (List LevelGate) => laneSlotActions a.1 a.2)
      (encProd encUnary (encList (encList encLevelGate))) (encList encLaneSlotAction) := by
  let encGates := encList (encList encLevelGate)
  let encActions := encList encLaneSlotAction
  let encIn := encProd encUnary encGates
  have hn := fst encUnary encGates
  have hs := snd encUnary encGates
  have hrow : ComputableInPolyTime (fun p : (ℕ × List (List LevelGate)) × ℕ =>
      (p.1.2.getD p.2 []).map some ++ [none]) (encProd encIn encUnary) encActions := by
    have hrows := hs.comp (fst encIn encUnary)
    have hi := snd encIn encUnary
    have hgs := listGetDWithInput hrows hi []
    have hacts := (ComputableInPolyTime.map (optionSome encLevelGate)).comp hgs
    exact (listAppend encLaneSlotAction).comp (hacts.prod (const [none]))
  exact (flatten encLaneSlotAction).comp (mapWithInput (range.comp hn) hrow)

private def generateLaneState (S : LevelledSetup) (v : LaneInput × List (List ℕ)) : LaneSlotState :=
  let a := v.1
  let C := if a.nand then S.nandGen (a.width, a.modulus, v.2)
    else S.identGen (a.width, a.modulus, v.2)
  laneSlotInitial a.lam a.transitions C.layers a.keyBits a.levels

private theorem generate_lane_state_polyTime (S : LevelledSetup)
    (hS : IsLaneCircuitGenerator S.nandGen S.identGen) :
    ComputableInPolyTime (generateLaneState S) encLaneBatch encLaneSlotState := by
  have ha := fst encLaneInput encRows
  have hrows := snd encLaneInput encRows
  have hx := (encLaneInput_width_polyTime ha).prod ((encLaneInput_modulus_polyTime ha).prod hrows)
  have hC := ite (encLaneInput_nand_polyTime ha) (hS.nand_polyTime.comp hx) (hS.ident_polyTime.comp hx)
  have hactions := lane_slot_actions_polyTime.comp
    ((encLaneInput_levels_polyTime ha).prod (encLeveledCircuit_layers_polyTime hC))
  exact encLaneSlotState_mk_polyTime (encLaneInput_lam_polyTime ha)
    (encLaneInput_transitions_polyTime ha) hactions (encLaneInput_keyBits_polyTime ha) (const [])

/-- Select the input lanes and form the initial state for running their generated circuit. -/
noncomputable def lanePrepare (S : LevelledSetup) (a : LaneInput) : ProbComp LaneSlotState := do
  let selected ← (selectLaneRows a.operands).run
  pure (laneSlotInitial a.lam a.transitions (laneGeneratedCircuit S a selected).layers a.keyBits a.levels)

theorem lane_prepare_ready (S : LevelledSetup) (a : LaneInput) (ha : LaneSupported S a)
    {s : LaneSlotState} (hs : s ∈ (lanePrepare S a).eval.support) : LaneSlotReady S s := by
  simp only [lanePrepare, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hs
  obtain ⟨selected, -, rfl⟩ := hs
  exact lane_slot_initial_ready S a (laneGeneratedCircuit S a selected) ha

/-- Exact lane preparation in polynomial time on the shaped lane inputs. -/
theorem lane_prepare_tidy (S : LevelledSetup) (hS : IsLaneCircuitGenerator S.nandGen S.identGen) :
    ∃ p : Polynomial ℕ, TidyTimedOn encLaneInput encLaneSlotState (lanePrepare S)
      (fun _ : Unit => {a | LaneSupported S a}) (fun _ a => p.eval (encLaneInput a).length) := by
  let U : Unit → Set LaneInput := fun _ => {a | LaneSupported S a}
  let V : Unit → Set (LaneInput × List (List ℕ)) := fun _ => {a | LaneSupported S a.1}
  have hdraw := select_lane_rows_ppt.preprocess (encLaneInput_operands_polyTime (id' (encIn := encLaneInput)))
  have hp := hdraw.map_pair (id' (encIn := encLaneBatch))
  obtain ⟨p, hselect⟩ := TidyTimedOn.of_isPPTOn (U := U) (size := fun _ a => (encLaneInput a).length) hp
    ⟨Polynomial.X, fun _ a _ => by simp⟩
  obtain ⟨q, hq⟩ := square_lane_batch_timed S
  obtain ⟨c, hsquare⟩ := TidyTimedOn.of_det hq
  have hsquare' : TidyTimedOn encLaneBatch encLaneBatch (fun a => pure (squareLaneBatch a)) V
      (fun _ a => (Polynomial.C c * (q + 1)).eval (encLaneBatch a).length) := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
      using hsquare
  obtain ⟨r, hsq⟩ := hselect.bind_polynomial hsquare' (fun _ a ha b hb => by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hb
    obtain ⟨selected, -, rfl⟩ := hb
    exact ha)
  obtain ⟨w, hgen⟩ := TidyTimedOn.of_polyTime (U := V) (generate_lane_state_polyTime S hS)
  obtain ⟨v, hprep⟩ := hsq.bind_polynomial hgen (fun _ a ha b hb => by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hb
    obtain ⟨_, ⟨selected, -, rfl⟩, rfl⟩ := hb
    exact ha)
  refine ⟨v, hprep.congr fun a => ?_⟩
  simp only [bind_assoc, pure_bind, lanePrepare, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext selected
  simp only [generateLaneState, laneGeneratedCircuit, square_lane_batch_eq]
  rfl

end LevelledHE.Lib.EfficiencyAlt

end
