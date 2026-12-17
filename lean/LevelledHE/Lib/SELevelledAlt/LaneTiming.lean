module

public import LevelledHE.Lib.SELevelledAlt.LanePrepare
public import LevelledHE.Lib.SELevelledAlt.LaneStateBounds
public import LevelledHE.Lib.SELevelledAlt.LaneStepTime
import LevelledHE.Lib.FHE.ClosedCountdown
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Probability Polynomial Turing.MultiTapeTM ComputableInPolyTime
open EfficiencyAlt (TidyTimedOn encLaneSlotAction laneSlotActions)

private theorem laneState_decreases (a : LaneState) (ha : 0 < a.actions.length) (b : LaneState)
    (hb : b ∈ (laneStateStep a).eval.support) : b.actions.length + 1 = a.actions.length := by
  cases h : a.actions with
  | nil => simp [h] at ha
  | cons act rest =>
    cases act with
    | none =>
      rw [laneStateStep, h, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
      subst b
      simp only [laneStateCommit, List.length_cons]
    | some g =>
      rw [laneStateStep, h, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
      obtain ⟨c, _, rfl⟩ := hb
      simp only [laneStateStore, List.length_cons]

private theorem laneState_test_polyTime :
    ComputableInPolyTime (fun a : LaneState => if a.actions.length = 0 then [] else [true])
      encLaneState encBits := by
  have h := (listIsEmpty' encLaneSlotAction).comp (encLaneState_actions_polyTime id')
  exact (ite h (const (encOut := encBits) []) (const [true])).of_enc_eq fun a => by
    simp only [Function.comp_apply, List.isEmpty_iff_length_eq_zero]

private def finishLane (s : LaneState) : SE.Pair := s.below.getD 0 (1, 1)

private theorem finishLane_polyTime : ComputableInPolyTime finishLane encLaneState SE.encSEPair :=
  listGetDWithInput (encLaneState_below_polyTime id') (const 0) (1, 1)

private theorem laneFinish_tidy :
    ∃ q : Polynomial ℕ, TidyTimedOn encLaneState SE.encSEPair
      (fun s => finishLane <$> OracleComp.iterate s.actions.length laneStateStep s)
      (fun _ : Unit => {s | LaneStateReady s}) (fun _ s => q.eval (encLaneState s).length) := by
  obtain ⟨_, hStep⟩ := laneStateStep_tidy
  obtain ⟨_, hPrefix⟩ := laneState_prefix_length
  have hnonempty (a : LaneState) : encLaneState a ≠ [] := by
    have h : 0 < (encLaneState a).length := by enc_len [encLaneState_apply]
    exact List.ne_nil_of_length_pos h
  have hcount (a : LaneState) : a.actions.length ≤ (encLaneState a).length := by
    have h := Cslib.Encoding.length_le_length_encList encLaneSlotAction a.actions
    enc_len [encLaneState_apply]
  obtain ⟨_, h⟩ := FHE.tidy_countdown_polynomial hStep laneState_test_polyTime hnonempty laneState_decreases
    (fun a _ => hcount a) (fun a ha i _ b hb => ⟨laneState_prefix_ready ha i hb, hPrefix a ha i b hb⟩)
  exact h.map_polytime finishLane_polyTime

private abbrev Seed := SE.LaneInput × List SE.Pair
private abbrev encSeed : Seed ↪ List Bool := encProd SE.encSELaneInput (encList SE.encSEPair)
private abbrev CircuitData := SE.LaneInput × LeveledCircuit
private abbrev encCircuitData : CircuitData ↪ List Bool := encProd SE.encSELaneInput encLeveledCircuit

private theorem actions_polyTime :
    ComputableInPolyTime (fun a : ℕ × List (List LevelGate) => laneSlotActions a.1 a.2)
      (encProd encUnary (encList (encList encLevelGate))) (encList encLaneSlotAction) := by
  let e := encList (encList encLevelGate)
  let inp := encProd encUnary e
  have hi := id' (encIn := encProd inp encUnary)
  have hrow : ComputableInPolyTime (fun p : (ℕ × List (List LevelGate)) × ℕ =>
      (p.1.2.getD p.2 []).map some ++ [none]) (encProd inp encUnary) (encList encLaneSlotAction) := by
    have hgs := listGetDWithInput hi.fst'.snd' hi.snd' []
    have hacts := (ComputableInPolyTime.map (optionSome encLevelGate)).comp hgs
    exact (listAppend encLaneSlotAction).comp (hacts.prod (const [none]))
  exact (flatten encLaneSlotAction).comp (mapWithInput (range.comp (fst encUnary e)) hrow)

private def seedState (a : Seed) (C : LeveledCircuit) : LaneState :=
  laneStateInitial a.1.lam a.1.N a.1.tables.tail C.layers a.2 (SE.params a.1.lam).Gamma

private theorem seedState_polyTime :
    ComputableInPolyTime (fun p : Seed × CircuitData => seedState p.1 p.2.2)
      (encProd encSeed encCircuitData) encLaneState := by
  have hp := id' (encIn := encProd encSeed encCircuitData)
  have ha := hp.fst'.fst'
  have hlam := SE.encSELaneInput_lam_polyTime ha
  have hN := SE.encSELaneInput_N_polyTime ha
  have hkeys := (listTail (encList SE.encSEPair)).comp (SE.encSELaneInput_tables_polyTime ha)
  have hγ : ComputableInPolyTime (fun a : Seed × CircuitData => (SE.params a.1.1.lam).Gamma)
      (encProd encSeed encCircuitData) encUnary :=
    (SECircuit.paramGamma_unary.comp Efficiency.unary_logLam).comp hlam
  have hactions := actions_polyTime.comp (hγ.prod (encLeveledCircuit_layers_polyTime hp.snd'.snd'))
  have h := encLaneState_mk_polyTime hlam hN hkeys hactions hp.fst'.snd' (const [])
  simpa only [seedState, laneStateInitial, Function.comp_apply, id_eq] using h

private noncomputable def seedDraw (a : Seed) : ProbComp LaneState :=
  (fun sel => seedState a (laneSelectedCircuit a.1 sel)) <$> (SE.selectLaneInputs a.1.operands).run

private theorem seedDraw_isPPTOn : IsPPTOn encSeed encLaneState seedDraw := by
  have hC := laneSelectCircuit_isPPTOn.preprocess (fst SE.encSELaneInput (encList SE.encSEPair))
  refine (hC.map_pair seedState_polyTime).congr fun a => ?_
  simp only [seedDraw, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_map]
  exact PMF.bind_pure_comp _ _

private theorem laneInitial_tidy :
    ∃ q : Polynomial ℕ, TidyTimedOn SE.encSELaneInput encLaneState
      (fun a => seedDraw (a, laneDerivedInputs a)) (fun _ : Unit => SE.LaneInvocationSupported)
      (fun _ a => q.eval (SE.encSELaneInput a).length) := by
  let U : Unit → Set SE.LaneInput := fun _ => SE.LaneInvocationSupported
  obtain ⟨p, hd⟩ := laneDerivedInputs_timed
  obtain ⟨c, ⟨t, ht, hb⟩⟩ := TidyTimedOn.of_det hd
  have hd' : TidyTimedOn SE.encSELaneInput (encList SE.encSEPair) (fun a => pure (laneDerivedInputs a)) U
      (fun _ a => (C c * (p + 1)).eval (SE.encSELaneInput a).length) := by
    refine ⟨t, ht, fun i a ha => (hb i a ha).trans ?_⟩
    have hlen : a.lam + (SE.encPairLists a.operands).length ≤ (SE.encSELaneInput a).length := by
      enc_len [SE.encSELaneInput_apply]
    simp only [eval_mul, eval_C, eval_add, eval_one]
    exact Nat.mul_le_mul_left c (Nat.add_le_add_right (Polynomial.eval_mono p hlen) 1)
  obtain ⟨p', hp'⟩ := hd'.pair (id' (encIn := SE.encSELaneInput))
  have hcap : TidyTimedOn SE.encSELaneInput encSeed (fun a => pure (a, laneDerivedInputs a)) U
      (fun _ a => (p' + C c * (p + 1)).eval (SE.encSELaneInput a).length) := by
    simpa only [map_pure, id_eq, eval_add] using hp'
  obtain ⟨_, hseed⟩ := TidyTimedOn.of_isPPTOn (U := fun _ : Unit => Set.univ)
    (size := fun _ a => (encSeed a).length) seedDraw_isPPTOn ⟨X, fun _ _ _ => by simp only [eval_X, le_refl]⟩
  obtain ⟨r, hr⟩ := hcap.bind_polynomial hseed (fun _ _ _ _ _ => Set.mem_univ _)
  exact ⟨r, hr.congr fun a => by simp only [pure_bind]⟩

private theorem finishLane_eq (s : LaneState) :
    finishLane <$> OracleComp.iterate s.actions.length laneStateStep s =
      (fun out : List SE.Pair => out.getD 0 (1, 1)) <$> laneStateRun s := by
  simp only [laneStateRun, Functor.map_map]
  rfl

private theorem lane_selected_eval (a : SE.LaneInput) (selected : List (List SE.Pair)) :
    ProbComp.eval (finishLane <$> OracleComp.iterate
      (seedState (a, laneDerivedInputs a) (laneSelectedCircuit a selected)).actions.length laneStateStep
      (seedState (a, laneDerivedInputs a) (laneSelectedCircuit a selected))) =
      ProbComp.eval (SE.laneWithSelections (SE.params a.lam) a.N
        (SE.laneTables (SE.params a.lam) a.N a.tables).2 (laneDerivedInputs a)
        (if a.nand then .nand else .ident) selected).run := by
  rw [finishLane_eq]
  simp only [seedState, laneStateRun_eq, runLaneRows_eval_laneRun, SE.laneWithSelections]
  have htail (i : ℕ) : a.tables.tail.getD i [] = a.tables.getD (i + 1) [] := by
    cases a.tables <;> rfl
  simp only [htail, laneSelectedCircuit, SE.laneTables]

private theorem laneProgram_eval (a : SE.LaneInput) :
    (seedDraw (a, laneDerivedInputs a) >>= fun s => finishLane <$>
      OracleComp.iterate s.actions.length laneStateStep s).eval = (SE.laneComputation a).eval := by
  simp only [seedDraw, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def,
    SE.laneComputation, SE.laneFromTables, SE.laneWithInputs, SELevelled.eval_draw_bind]
  apply congrArg ((SE.selectLaneInputs a.operands).run.eval.bind)
  funext selected
  simpa only [ProbComp.eval_map, laneDerivedInputs] using lane_selected_eval a selected

/-- The shared local lane has a clean realization on every typed input, with a
polynomial encoded-input clock on supported invocations. -/
theorem laneComputation_tidy :
    ∃ q : Polynomial ℕ, TidyTimedOn SE.encSELaneInput SE.encSEPair SE.laneComputation
      (fun _ : Unit => SE.LaneInvocationSupported) (fun _ a => q.eval (SE.encSELaneInput a).length) := by
  obtain ⟨_, hp⟩ := laneInitial_tidy
  obtain ⟨_, hf⟩ := laneFinish_tidy
  obtain ⟨q, h⟩ := hp.bind_polynomial hf (fun _ a ha b hb => by
    rw [seedDraw, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
    obtain ⟨selected, _, rfl⟩ := hb
    exact laneStateInitial_ready ha (laneSelectedCircuit a selected))
  exact ⟨q, h.congr laneProgram_eval⟩

/-- The same polynomial bounds the parsed-key and repeated-self-transition
invocations in the argument of the frozen lane-cost statement. -/
theorem laneComputation_timed :
    ∃ q : Polynomial ℕ, TimedOn SE.encSELaneInput SE.encSEPair SE.laneComputation
      (fun L => SE.LaneSupported L ∪ SE.LaneInvocationSupported)
      (fun _ a => q.eval (a.lam + (SE.encPairLists a.operands).length)) := by
  obtain ⟨q, h⟩ := laneComputation_tidy
  obtain ⟨p, hp⟩ := laneInput_length_le
  obtain ⟨T, hT, hbound⟩ := h.toTimedOn
  refine ⟨q.comp p, T, hT, fun _ a ha => ?_⟩
  have ha' : a ∈ SE.LaneInvocationSupported := ha.elim laneSupported_invocation id
  simp only [eval_comp]
  exact (hbound () a ha').trans (Polynomial.eval_mono q (hp a ha'))

end LevelledHE.Lib.SELevelledAlt

end
