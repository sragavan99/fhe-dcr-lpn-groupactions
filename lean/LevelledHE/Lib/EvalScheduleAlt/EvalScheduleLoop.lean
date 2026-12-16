module

public import LevelledHE.Lib.EvalScheduleAlt.EvalSchedulePrepare
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidy
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineTidy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! The serial schedule loop, in the countdown form accepted by the tidy machine compiler. -/

/-! Adapted from the first version’s `Lib/EfficiencyAlt/EvalScheduleLoop.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.EvalScheduleAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.EfficiencyAlt

structure EvalLoopState where
  plan : EvalActionPlan
  pending : List EvalAction
  bundles : EvalActionState

enc_structure encEvalLoopState : EvalLoopState where
  plan : encEvalActionPlan,
  pending : (encList encEvalAction),
  bundles : encEvalActionState

def EvalActionPlan.loopStart (p : EvalActionPlan) : EvalLoopState := ⟨p, p.actions, p.entry⟩

def EvalLoopState.remaining (x : EvalLoopState) : ℕ := x.pending.length

def isLaneAction : EvalAction → Bool
  | .lane .. => true
  | _ => false

def EvalLoopState.next (x : EvalLoopState) : EvalAction := x.pending.getD 0 .commitLayer

def updateEvalActionState (x : EvalActionState) (c : ℕ) : EvalAction → EvalActionState
  | .lane .. => appendLane x c
  | .commitWire => commitWire x
  | .commitLayer => commitLayer x

def evalLoopLaneInput (x : EvalLoopState) : LaneInput :=
  match x.next with
  | .lane k nand ops => evalLaneInput x.plan.lam x.plan.width x.plan.levels x.plan.key x.bundles k nand ops
  | _ => ⟨0, 0, 0, 0, [], [], false, []⟩

def storeEvalLoopStep (x : EvalLoopState) (c : ℕ) : EvalLoopState :=
  if x.pending.isEmpty then x
  else ⟨x.plan, x.pending.drop 1, updateEvalActionState x.bundles c x.next⟩

noncomputable def runEvalLoopStep (S : LevelledSetup) (x : EvalLoopState) : ProbComp EvalLoopState :=
  if isLaneAction x.next then storeEvalLoopStep x <$> preparedLane S (evalLoopLaneInput x)
  else pure (storeEvalLoopStep x 0)

theorem runEvalLoopStep_cons (S : LevelledSetup) (p : EvalActionPlan) (s : EvalActionState)
    (a : EvalAction) (as : List EvalAction) :
    runEvalLoopStep S ⟨p, a :: as, s⟩ =
      (fun u => (⟨p, as, u⟩ : EvalLoopState)) <$> runEvalAction S p.lam p.width p.levels p.key s a := by
  cases a <;> simp [runEvalLoopStep, EvalLoopState.next, isLaneAction, storeEvalLoopStep,
    updateEvalActionState, evalLoopLaneInput, runEvalAction, Functor.map_map]
  rfl

/-- Each positive countdown round consumes exactly one action. -/
theorem runEvalLoopStep_remaining (S : LevelledSetup) (x : EvalLoopState) (h : 0 < x.remaining)
    (y : EvalLoopState) (hy : y ∈ (ProbComp.eval (runEvalLoopStep S x)).support) :
    y.remaining + 1 = x.remaining := by
  cases x with
  | mk p pending s =>
    cases pending with
    | nil => simp [EvalLoopState.remaining] at h
    | cons a as =>
      rw [runEvalLoopStep_cons, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
      obtain ⟨_, _, rfl⟩ := hy
      simp [EvalLoopState.remaining]

/-- Each prefix of countdown steps interprets the corresponding action prefix in the same order. -/
theorem runEvalLoop_prefix (S : LevelledSetup) (p : EvalActionPlan) (s : EvalActionState)
    (as : List EvalAction) {i : ℕ} (hi : i ≤ as.length) :
    OracleComp.iterate i (runEvalLoopStep S) ⟨p, as, s⟩ =
      (fun u : EvalActionState => (⟨p, as.drop i, u⟩ : EvalLoopState)) <$>
        (as.take i).foldlM (runEvalAction S p.lam p.width p.levels p.key) s := by
  induction i generalizing as s with
  | zero => simp
  | succ i ih =>
    cases as with
    | nil => simp at hi
    | cons a as =>
      have has : i ≤ as.length := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hi
      simp only [OracleComp.iterate_succ_bind, runEvalLoopStep_cons, bind_map_left, ih _ _ has,
        List.take_succ_cons, List.drop_succ_cons, List.foldlM_cons, map_bind]

/-- A complete countdown and a final readout compute the ordinary Eval plan. -/
theorem runEvalActionPlan_eq_countdown (S : LevelledSetup) (p : EvalActionPlan) :
    runEvalActionPlan S p =
      (fun x : EvalLoopState => evalActionPlanFinish p x.bundles) <$>
        OracleComp.iterate p.actions.length (runEvalLoopStep S) p.loopStart := by
  rw [show p.loopStart = ⟨p, p.actions, p.entry⟩ from rfl, runEvalLoop_prefix S p p.entry p.actions le_rfl]
  simp only [List.take_length, List.drop_length, Functor.map_map, runEvalActionPlan]

abbrev encEvalLanePayload : ℕ × Bool × List ℕ ↪ List Bool :=
  encProd encUnary (encProd encBool (encList encNat))

private theorem evalLoop_next_polytime :
    ComputableInPolyTime EvalLoopState.next encEvalLoopState encEvalAction :=
  listGetDWithInput (encEvalLoopState_pending_polyTime id') (const 0) .commitLayer

theorem evalLoop_isLane_polytime :
    ComputableInPolyTime (fun x : EvalLoopState => isLaneAction x.next) encEvalLoopState encBool := by
  have h := encEvalAction_elim_polyTime (encE := encBool)
    (const (encIn := encProd encUnit encEvalLanePayload) true)
    (const (encIn := encProd encUnit encUnit) false)
    (const (encIn := encProd encUnit encUnit) false)
  refine (h.comp ((const ()).prod evalLoop_next_polytime)).of_enc_eq fun x => ?_
  simp only [Function.comp_apply]
  cases x.next <;> rfl

/-- The prepared lane input is read from the instruction and the previous-layer bundles. -/
theorem evalLoop_laneInput_polytime :
    ComputableInPolyTime evalLoopLaneInput encEvalLoopState encLaneInput := by
  have hx := fst encEvalLoopState encEvalLanePayload
  have hargs := snd encEvalLoopState encEvalLanePayload
  have hp := encEvalLoopState_plan_polyTime hx
  have hbundles := encEvalLoopState_bundles_polyTime hx
  have h := evalLaneInput_polytime (encEvalActionPlan_lam_polyTime hp) (encEvalActionPlan_width_polyTime hp)
    (encEvalActionPlan_levels_polyTime hp) (encEvalActionPlan_key_polyTime hp) hbundles hargs.fst'
    hargs.snd'.fst' hargs.snd'.snd'
  have hd := const (encIn := encProd encEvalLoopState encUnit) (encOut := encLaneInput)
    (⟨0, 0, 0, 0, [], [], false, []⟩ : LaneInput)
  refine ((encEvalAction_elim_polyTime h hd hd).comp (id'.prod evalLoop_next_polytime)).of_enc_eq fun x => ?_
  unfold evalLoopLaneInput
  simp only [Function.comp_apply]
  cases x.next <;> rfl

private theorem updateEvalActionState_polytime :
    ComputableInPolyTime (fun a : (EvalActionState × ℕ) × EvalAction => updateEvalActionState a.1.1 a.1.2 a.2)
      (encProd (encProd encEvalActionState encNat) encEvalAction) encEvalActionState := by
  let ec := encProd encEvalActionState encNat
  have hA := fst ec encEvalLanePayload
  have hW := fst ec encUnit
  have hPrevA := encEvalActionState_previous_polyTime hA.fst'
  have hLayerA := encEvalActionState_layer_polyTime hA.fst'
  have hBundleA := encEvalActionState_bundle_polyTime hA.fst'
  have hLane := encEvalActionState_mk_polyTime hPrevA hLayerA
    (listAppend' hBundleA (cons' hA.snd' (const [])))
  have hPrevW := encEvalActionState_previous_polyTime hW.fst'
  have hLayerW := encEvalActionState_layer_polyTime hW.fst'
  have hBundleW := encEvalActionState_bundle_polyTime hW.fst'
  have hWire := encEvalActionState_mk_polyTime hPrevW
    (listAppend' hLayerW (cons' hBundleW (const []))) (const [])
  have hLayer := encEvalActionState_mk_polyTime hLayerW (const []) (const [])
  refine (encEvalAction_elim_polyTime hLane hWire hLayer).of_enc_eq fun x => ?_
  cases x.2 <;> rfl

/-- The lane result, wire commit or layer commit updates the stored bundles. -/
theorem storeEvalLoopStep_polytime :
    ComputableInPolyTime (fun x : EvalLoopState × ℕ => storeEvalLoopStep x.1 x.2)
      (encProd encEvalLoopState encNat) encEvalLoopState := by
  have hX := fst encEvalLoopState encNat
  have hC := snd encEvalLoopState encNat
  have hActions := encEvalLoopState_pending_polyTime hX
  have hStop := (listIsEmpty' encEvalAction).comp hActions
  have hNext := evalLoop_next_polytime.comp hX
  have hState := encEvalLoopState_bundles_polyTime hX
  have hu := updateEvalActionState_polytime.comp ((hState.prod hC).prod hNext)
  have hRest := listDropWithInput hActions (const 1)
  exact ite hStop hX (encEvalLoopState_mk_polyTime (encEvalLoopState_plan_polyTime hX) hRest hu)

theorem evalLoopStart_polytime :
    ComputableInPolyTime EvalActionPlan.loopStart encEvalActionPlan encEvalLoopState :=
  encEvalLoopState_mk_polyTime id' (encEvalActionPlan_actions_polyTime id') (encEvalActionPlan_entry_polyTime id')

theorem evalLoopTest_polytime : ComputableInPolyTime
    (fun x : EvalLoopState => if x.remaining = 0 then [] else [true]) encEvalLoopState encBits := by
  have hShort := (listIsEmpty' encEvalAction).comp (encEvalLoopState_pending_polyTime id')
  refine (ite (encMid := encBits) hShort (const []) (const [true])).of_enc_eq fun x => ?_
  obtain ⟨_, pending, _⟩ := x
  cases pending <;> rfl

theorem evalLoopFinish_polytime : ComputableInPolyTime
    (fun x : EvalLoopState => evalActionPlanFinish x.plan x.bundles) encEvalLoopState encBits :=
  evalActionPlanFinish_polytime.comp
    ((encEvalLoopState_plan_polyTime id').prod (encEvalLoopState_bundles_polyTime id'))

end LevelledHE.Lib.EvalScheduleAlt

end
