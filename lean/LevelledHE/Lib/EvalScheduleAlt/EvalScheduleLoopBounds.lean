module

public import LevelledHE.Lib.EvalScheduleAlt.EvalScheduleSupport
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleStateBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! Each reachable loop state has a supported lane request and polynomial encoded size. -/

/-! Adapted from the first version’s `Lib/EfficiencyAlt/EvalScheduleLoopBounds.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.EvalScheduleAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.EfficiencyAlt

/-- A state selects a lane request only when its next instruction is a lane instruction. -/
def EvalLoopSupported (S : LevelledSetup) (x : EvalLoopState) : Prop :=
  isLaneAction x.next = true → LaneSupported S (evalLoopLaneInput x)

private theorem length_value_le_state (s : EvalActionState) {c : ℕ} (hc : c ∈ s.values) :
    (encNat c).length ≤ (encEvalActionState s).length := by
  have hf (xs : WireBundles) (h : c ∈ xs.flatten) :
      (encNat c).length ≤ (encList (encList encNat) xs).length := by
    obtain ⟨row, hr, hc⟩ := List.mem_flatten.mp h
    exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) row c hc).trans
      (SizedListEncoding.length_elem_le (encA := encList encNat) (encL := encList (encList encNat)) xs row hr)
  change (encNat c).length ≤ (encProd (encList (encList encNat))
    (encProd (encList (encList encNat)) (encList encNat)) (s.previous, s.layer, s.bundle)).length
  simp only [length_encProd]
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · have := hf _ hc
      omega
    · have := hf _ hc
      omega
  · have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) s.bundle c hc
    omega

private theorem actionPlan_field_lengths (p : EvalActionPlan) :
    (encEvalActionState p.entry).length ≤ (encEvalActionPlan p).length ∧
    p.width ≤ (encEvalActionPlan p).length ∧
    (encList encEvalAction p.actions).length ≤ (encEvalActionPlan p).length := by
  have hlen : (encEvalActionPlan p).length = (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
    (encProd encNat (encProd encEvalKey (encProd encEvalActionState (encList encEvalAction)))))))
    (p.lam, p.width, p.levels, p.count, p.output, p.key, p.entry, p.actions)).length := rfl
  rw [hlen]
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  constructor
  · omega
  · constructor <;> omega

theorem EvalActionPlan.loopStart_actions_length_le (p : EvalActionPlan) :
    p.loopStart.remaining ≤ (encEvalLoopState p.loopStart).length := by
  have h := length_le_length_encList encEvalAction p.actions
  change p.actions.length ≤
    (encProd encEvalActionPlan (encProd (encList encEvalAction) encEvalActionState)
      (p, p.actions, p.entry)).length
  simp only [length_encProd]
  omega

/-- The stored plan and suffix never grow. The bundle store charges at most one item per action. -/
noncomputable def evalLoopSizeBound : Polynomial ℕ :=
  let X := Polynomial.X (R := ℕ)
  let C := Polynomial.C (R := ℕ)
  C 4 * X + C 2 + C 16 * (C 5 * X + 1) * (C 2 * X + 1)

theorem evalLoop_prefix_supported (S : LevelledSetup) (p : EvalActionPlan) (hp : EvalPlanSupported S p)
    {i : ℕ} (hi : i ≤ p.actions.length) {x : EvalLoopState}
    (hx : x ∈ (ProbComp.eval (OracleComp.iterate i (runEvalLoopStep S) p.loopStart)).support) :
    EvalLoopSupported S x ∧ (encEvalLoopState x).length ≤
      evalLoopSizeBound.eval (encEvalLoopState p.loopStart).length := by
  rw [show p.loopStart = ⟨p, p.actions, p.entry⟩ from rfl, runEvalLoop_prefix S p p.entry p.actions hi,
    ProbComp.eval_map, PMF.mem_support_map_iff] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  constructor
  · intro hLane
    cases h : p.actions.drop i with
    | nil =>
      change isLaneAction ((p.actions.drop i).getD 0 .commitLayer) = true at hLane
      simp [h, isLaneAction] at hLane
    | cons a rest =>
      have ha : a ∈ p.actions := (List.drop_sublist i p.actions).subset
        (h.symm ▸ List.mem_cons_self)
      cases a with
      | lane k b ops =>
        simpa only [evalLoopLaneInput, EvalLoopState.next, h, List.getD_cons_zero]
          using hp.lane k b ops ha u
      | commitWire | commitLayer =>
        change isLaneAction ((p.actions.drop i).getD 0 .commitLayer) = true at hLane
        simp [h, isLaneAction] at hLane
  · let B := (encEvalActionState p.entry).length + 4 * p.width
    have hbundles := runEvalActions_state_length_le S p.lam p.width p.levels p.key
      (p.actions.take i) p.entry B (fun c hc =>
        (length_value_le_state p.entry hc).trans (Nat.le_add_right _ _))
      (fun k b ops hm s c hc =>
        (evalPlan_lane_output_length hp ((List.take_sublist i p.actions).subset hm) s hc).trans
          (Nat.le_add_left _ _)) hu
    let n := (encEvalLoopState p.loopStart).length
    have hplan : (encEvalActionPlan p).length ≤ n := by
      change _ ≤ (encProd encEvalActionPlan (encProd (encList encEvalAction) encEvalActionState)
        (p, p.actions, p.entry)).length
      simp only [length_encProd]
      omega
    obtain ⟨he, hw, ha⟩ := actionPlan_field_lengths p
    have hB : B ≤ 5 * n := by
      dsimp only [B]
      omega
    have hCount : (p.actions.take i).length ≤ n :=
      (List.take_sublist i p.actions).length_le.trans p.loopStart_actions_length_le
    have hFoot : p.entry.footprint ≤ n := (p.entry.footprint_le.trans he).trans hplan
    have hPending : (encList encEvalAction (p.actions.drop i)).length ≤ n :=
      ((length_encList_sublist encEvalAction (List.drop_sublist i p.actions)).trans ha).trans hplan
    have huLen : (encEvalActionState u).length ≤ 16 * (5 * n + 1) * (2 * n + 1) :=
      hbundles.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    change (encProd encEvalActionPlan (encProd (encList encEvalAction) encEvalActionState)
      (p, p.actions.drop i, u)).length ≤ evalLoopSizeBound.eval n
    simp only [length_encProd, evalLoopSizeBound, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    omega

end LevelledHE.Lib.EvalScheduleAlt

end
