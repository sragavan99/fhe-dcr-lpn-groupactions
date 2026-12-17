module

public import LevelledHE.Lib.SEInfraAlt.EvalLoop
import LevelledHE.Lib.SELevelledAlt.EvalLayerBounds
import LevelledHE.Lib.FHE.ClosedCountdown
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.EncLen

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Encoding Cslib.Probability Polynomial Turing.MultiTapeTM
open SEInfraAlt
open EfficiencyAlt (TidyTimedOn)

private noncomputable def boardBound : Polynomial ℕ :=
  X + X * (2 * (X * (2 * (6 * (X + 1) + 1) + 1)) + 1)

private structure EvalPrefix (initial s : SEEvalState) : Prop where
  desc_eq : s.desc = initial.desc
  pending : s.pending.Sublist initial.pending
  previous : (SE.encPairLists s.previous).length ≤ boardBound.eval (encSEEvalState initial).length

private theorem EvalPrefix.step {initial s b : SEEvalState} (h : EvalPrefix initial s)
    (hb : b ∈ (stepEvalState s).eval.support) : EvalPrefix initial b := by
  cases hp : s.pending with
  | nil =>
    rw [stepEvalState, ite_eq_left (by simp [hp]), ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hb
    exact hb ▸ h
  | cons row rest =>
    rw [stepEvalState, ite_eq_right (by simp [hp]), ProbComp.eval_map,
      PMF.mem_support_map_iff] at hb
    obtain ⟨ys, hys, rfl⟩ := hb
    refine ⟨h.desc_eq, (List.tail_sublist _).trans h.pending, ?_⟩
    let n := (encSEEvalState initial).length
    have hrowMem : row ∈ initial.pending := h.pending.subset (by simp [hp])
    have hrow : s.layer.row.length ≤ n := by
      change (s.pending.headD []).length ≤ n
      rw [hp, List.headD_cons]
      exact (length_le_length_encList encSchemeScheduledNode row).trans
        ((length_le_encList_of_mem (encList encSchemeScheduledNode) hrowMem).trans
          (encSEEvalState_pending_length_le initial))
    have hdesc := encSEEvalState_desc_length_le initial
    have hn : s.layer.normalCount ≤ n := by
      change s.desc.normalCount ≤ n
      rw [h.desc_eq]
      simpa only [encUnary_apply, List.length_replicate] using
        (encSEEvalDescriptor_normalCount_length_le initial.desc).trans hdesc
    have ho : s.layer.outputCount ≤ n := by
      change s.desc.outputCount ≤ n
      rw [h.desc_eq]
      simpa only [encUnary_apply, List.length_replicate] using
        (encSEEvalDescriptor_outputCount_length_le initial.desc).trans hdesc
    have hN : (encNat s.layer.N).length ≤ n := by
      change (encNat s.desc.key.N).length ≤ n
      rw [h.desc_eq]
      exact (encSEEvalKey_N_length_le initial.desc.key).trans
        ((encSEEvalDescriptor_key_length_le initial.desc).trans hdesc)
    change (SE.encPairLists ys).length ≤ boardBound.eval n
    simp only [boardBound, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    exact (drawEvalLayer_length_le hys hrow hn ho hN).trans (Nat.le_add_left _ _)

private theorem evalState_prefix_length (a : SEEvalState) (i : ℕ) (b : SEEvalState)
    (hb : b ∈ (ProbComp.eval (OracleComp.iterate i stepEvalState a)).support) :
    (encSEEvalState b).length ≤ (4 * X + 2 + boardBound).eval (encSEEvalState a).length := by
  let n := (encSEEvalState a).length
  have hinit : EvalPrefix a a := by
    refine ⟨rfl, List.Sublist.refl _, (encSEEvalState_previous_length_le a).trans ?_⟩
    change n ≤ boardBound.eval n
    simp only [boardBound, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    exact Nat.le_add_right _ _
  have h := ProbComp.iterate_invariant i stepEvalState a (fun _ s => EvalPrefix a s) hinit
    (fun _ _ _ hs _ hz => hs.step hz) b hb
  have hdesc : (encSEEvalDescriptor b.desc).length ≤ n := by
    rw [h.desc_eq]
    exact encSEEvalState_desc_length_le a
  have hpending : (encSchemeSchedule b.pending).length ≤ n :=
    (length_encList_sublist _ h.pending).trans (encSEEvalState_pending_length_le a)
  have hboard : (SE.encPairLists b.previous).length ≤ boardBound.eval n := h.previous
  change (encSEEvalState b).length ≤ (4 * X + 2 + boardBound).eval n
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  enc_len [encSEEvalState_apply]

/-- The countdown has a uniform polynomial clock on all encoded Eval states. -/
theorem evalStateIterate_ppt :
    IsPPTOn encSEEvalState encSEEvalState
      (fun s => OracleComp.iterate s.pending.length stepEvalState s) := by
  obtain ⟨_, hStep⟩ := TidyTimedOn.of_isPPTOn (U := fun _ : Unit => Set.univ)
    (size := fun _ a => (encSEEvalState a).length) stepEvalState_ppt
    ⟨X, fun _ _ _ => by rw [eval_X]⟩
  have hne (a : SEEvalState) : encSEEvalState a ≠ [] :=
    List.ne_nil_of_length_pos (by enc_len [encSEEvalState_apply])
  have hcount (a : SEEvalState) : a.pending.length ≤ (encSEEvalState a).length :=
    (length_le_length_encList (encList encSchemeScheduledNode) a.pending).trans
      (encSEEvalState_pending_length_le a)
  obtain ⟨q, h⟩ := FHE.tidy_countdown_polynomial hStep evalState_hasWork_polyTime hne
    (fun _ ha _ hb => stepEvalState_pending ha hb) (fun a _ => hcount a)
    (fun a _ i _ b hb => ⟨Set.mem_univ _, evalState_prefix_length a i b hb⟩)
  obtain ⟨_, hT, hbound⟩ := h.toTimedOn
  exact hT.isPPTOn ⟨q.eval, PolynomiallyBounded.polynomial_eval q,
    fun a => hbound () a (Set.mem_univ _)⟩

end LevelledHE.Lib.SELevelledAlt

end
