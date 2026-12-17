module

public import LevelledHE.Lib.SELevelled.EvalLaw
public import LevelledHE.Lib.SELevelled.Nodes
public import LevelledHE.Lib.SELevelled.Bounds
public import LevelledHE.Lib.SEClosed.Codecs

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE

variable {m : ℕ} (C : SchemeCircuit m)

/-- A supported history has exactly the prescribed newest-layer bundle lengths. This is
Part I's `Lib.Lanes.length_of_mem_evalLayers` with the history head as the layer marginal,
including the constant gates at layer zero. -/
theorem length_of_mem_evalHistory (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey)
    (cs : List (List Bool)) (i : ℕ) {past : List (Wire m C.size → List SE.Pair)}
    (hp : past ∈ (SE.DrawComp.run (SE.evalHistory lam p key C cs i)).eval.support)
    (w : Wire m C.size) (hw : SE.isNode C key.L w i = true) :
    ((past.headD fun _ => []) w).length =
      if i = 0 then 1 else SE.laneCount lam p key.L C w i := by
  cases i with
  | zero =>
    rw [eval_history_zero, PMF.mem_support_pure_iff] at hp
    subst past
    exact initial_length C p key.N cs key.L w hw
  | succ i =>
    rw [eval_history_succ, PMF.mem_support_bind_iff] at hp
    obtain ⟨before, _, hp⟩ := hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨bs, hb, rfl⟩ := hp
    have hm : bs w ∈ ((SE.DrawComp.run (SE.evalLayer lam p key C i
        (before.headD fun _ => []))).eval.map (fun f => f w)).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨bs, hb, rfl⟩
    rw [evalLayer_map_node C lam p key i _ w hw] at hm
    simpa only [Nat.succ_ne_zero, ite_false, List.headD_cons] using
      length_of_mem_nodeBundle C lam p key i _ w hm

/-- Positive-layer counts, including the padded output count, are powers of two. -/
theorem laneCount_pow (lam : ℕ) (key : SE.EvalKey) (w : Wire m C.size) (i : ℕ) :
    ∃ j, SE.laneCount lam (SE.params lam) key.L C w i = 2 ^ j := by
  unfold SE.laneCount
  split
  · exact nu_pow lam
  · exact ⟨_, rfl⟩

/-- Every present node has a nonempty power-of-two bundle on each supported history. -/
theorem bundle_length_pow (lam : ℕ) (key : SE.EvalKey) (cs : List (List Bool)) (i : ℕ)
    {past : List (Wire m C.size → List SE.Pair)}
    (hp : past ∈ (SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs i)).eval.support)
    (w : Wire m C.size) (hw : SE.isNode C key.L w i = true) :
    ∃ j, ((past.headD fun _ => []) w).length = 2 ^ j := by
  rw [length_of_mem_evalHistory C lam (SE.params lam) key cs i hp w hw]
  split
  · exact ⟨0, rfl⟩
  · exact laneCount_pow C lam key w i

/-- Each operand seen by a node has a nonempty power-of-two bundle. This instantiates
the operand invariant of Part I for the supported SE history before selecting lanes. -/
theorem operand_bundle_length_pow (lam : ℕ) (key : SE.EvalKey) (cs : List (List Bool)) (i : ℕ)
    {past : List (Wire m C.size → List SE.Pair)}
    (hp : past ∈ (SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs i)).eval.support)
    (w : Wire m C.size) (hw : SE.isNode C key.L w (i + 1) = true)
    (u : Wire m C.size) (hu : u ∈ SE.operandWires C w (i + 1)) :
    ∃ j, ((past.headD fun _ => []) u).length = 2 ^ j :=
  bundle_length_pow C lam key cs i hp u (operand_isNode C hw hu)

/-- The raw evaluator writes the fixed ciphertext width on all branches and all operand lists. -/
theorem eval_width (lam : ℕ) (evk : List Bool) (D : Σ m, SchemeCircuit m) (cs : List (List Bool))
    {c : List Bool} (hc : c ∈ (SE.DrawComp.run (SE.levelledEval lam evk D cs)).eval.support) :
    c.length = SE.levelledCiphertextWidth lam := by
  unfold SE.levelledEval at hc
  unfold SE.levelledCiphertextWidth
  by_cases ht : SE.paramsTestsPass lam = true
  · rw [ite_eq_left ht] at hc ⊢
    unfold SE.levelledEvalAt at hc
    cases hr : SE.readEvalKey (SE.params lam) evk with
    | none =>
      rw [hr, eval_draw_pure, PMF.mem_support_pure_iff] at hc
      subst c
      exact List.length_replicate
    | some key =>
      simp only [hr] at hc
      by_cases hd : SE.schemeDepth D.2 > key.L
      · rw [ite_eq_left hd, eval_draw_pure, PMF.mem_support_pure_iff] at hc
        subst c
        exact List.length_replicate
      · rw [ite_eq_right hd, eval_draw_bind, PMF.mem_support_bind_iff] at hc
        obtain ⟨past, hp, hc⟩ := hc
        rw [eval_draw_pure, PMF.mem_support_pure_iff] at hc
        subst c
        rw [SEClosed.length_flatMap_pairWord]
        apply congrArg (fun n => 8 * (SE.params lam).t * n)
        split
        · exact List.length_replicate
        · rename_i hL
          rw [length_of_mem_evalHistory D.2 lam (SE.params lam) key cs key.L hp (SE.outWire D.2)
            (outWire_isNode D.2 (Nat.le_of_not_gt hd)),
            ite_eq_right hL, SE.laneCount, ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right ht] at hc ⊢
    rw [eval_draw_pure, PMF.mem_support_pure_iff] at hc
    subst c
    rfl

end LevelledHE.Lib.SELevelled

end
