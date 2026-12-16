module

public import LevelledHE.Lib.Lanes.Nodes
public import LevelledHE.Lib.Lanes.BundleLaw

/-! Layer marginals and bundle lengths on the support of evaluation. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Probability Cslib.Circuits

variable (S : LevelledSetup) {ℓ : ℕ} (C : Circuit nandSignature ℓ 1)

/-- The initial layer contains exactly the input singleton bundles. -/
theorem eval_run_evalLayers_zero (lam L : ℕ) (ek : EvalKey) (cs : List (List Bool)) :
    ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs 0)) =
      PMF.pure (fun w => match w with
        | .input i => [readInputResidue (S.prm lam).t (ek.boundary.getD 0 0) (cs.getD i [])]
        | .gate _ => []) := by
  simp only [eval_run_eq_evalWith, LevelledSetup.evalLayers, OracleComp.evalWith_pure]
  rfl

/-- A new layer is the kernel determined by the bundles of the preceding layer. -/
theorem eval_run_evalLayers_succ (lam L : ℕ) (ek : EvalKey) (cs : List (List Bool)) (k : ℕ) :
    ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs (k + 1))) =
      (ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs k))).bind
        (fun prev => ProbComp.eval (DrawComp.run (S.evalLayer lam ek L C k prev))) := by
  simp only [eval_run_eq_evalWith, LevelledSetup.evalLayers, OracleComp.evalWith_bind]

/-- The marginal of an evaluated layer at a node is its fresh bundle law. -/
theorem evalLayer_map_node (lam L : ℕ) (ek : EvalKey) (k : ℕ) (prev : Wire ℓ C.size → List ℕ)
    (w : Wire ℓ C.size) (hw : IsNode C L w (k + 1)) :
    (ProbComp.eval (DrawComp.run (S.evalLayer lam ek L C k prev))).map (fun bs => bs w) =
      ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C k prev w)) := by
  classical
  let o := fun q : SamplerRequest => ProbComp.eval q.sampler.run
  let f (u : Wire ℓ C.size) : DrawComp (List ℕ) :=
    if IsNode C L u (k + 1) then S.nodeBundle lam ek L C k prev u else pure []
  let i : Fin (wireList C).length := ⟨(wireList C).idxOf w, List.idxOf_lt_length_iff.mpr (mem_wireList C w)⟩
  have hi : (wireList C).get i = w := by
    rw [List.get_eq_getElem]
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_wireList C w))
  simp only [eval_run_eq_evalWith, LevelledSetup.evalLayer, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
    PMF.map_bind, PMF.pure_map]
  change (OracleComp.evalWith o ((wireList C).mapM f)).map (fun ls => ls.getD i []) = _
  rw [evalWith_mapM_getD o (wireList C) f [] i, hi]
  exact congrArg (OracleComp.evalWith o) (ite_eq_left hw)

/-- A node bundle has its assigned length on every supported run of its sampler. -/
theorem length_of_mem_nodeBundle (lam L : ℕ) (ek : EvalKey) (k : ℕ) (prev : Wire ℓ C.size → List ℕ)
    (w : Wire ℓ C.size) {B : List ℕ}
    (hB : B ∈ (ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C k prev w))).support) :
    B.length = S.laneCount lam L C w (k + 1) := by
  rw [eval_run_eq_evalWith, LevelledSetup.nodeBundle] at hB
  simpa only [List.length_range] using length_of_mem_evalWith_mapM _ _ _ hB

/-- A reachable bundle at a node is a singleton at layer zero and has the assigned length at a
positive layer. -/
theorem length_of_mem_evalLayers (lam L : ℕ) (ek : EvalKey) (cs : List (List Bool))
    (k : ℕ) (prev : Wire ℓ C.size → List ℕ)
    (hprev : prev ∈ (ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs k))).support)
    (w : Wire ℓ C.size) (hw : IsNode C L w k) :
    (prev w).length = if k = 0 then 1 else S.laneCount lam L C w k := by
  cases k with
  | zero =>
    rw [eval_run_evalLayers_zero, PMF.support_pure, Set.mem_singleton_iff] at hprev
    obtain ⟨i, rfl⟩ := isNode_zero_input C hw
    rw [hprev]
    rfl
  | succ k =>
    rw [eval_run_evalLayers_succ, PMF.mem_support_bind_iff] at hprev
    obtain ⟨before, _, hb⟩ := hprev
    have hm : prev w ∈ ((ProbComp.eval (DrawComp.run (S.evalLayer lam ek L C k before))).map
        (fun f => f w)).support := by
      rw [PMF.mem_support_map_iff]
      exact ⟨prev, hb, rfl⟩
    rw [evalLayer_map_node S C lam L ek k before w hw] at hm
    simpa only [Nat.succ_ne_zero, ite_false] using length_of_mem_nodeBundle S C lam L ek k before w hm

/-- In a reachable preceding layer, operand bundles have positive power-of-two length. -/
theorem operand_bundle_length_pow (lam L : ℕ) (ek : EvalKey) (cs : List (List Bool))
    (k : ℕ) (prev : Wire ℓ C.size → List ℕ)
    (hprev : prev ∈ (ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs k))).support)
    (w u : Wire ℓ C.size) (hw : IsNode C L w (k + 1)) (hu : u ∈ operandWires C w (k + 1)) :
    ∃ j, (prev u).length = 2 ^ j := by
  have hlen := length_of_mem_evalLayers S C lam L ek cs k prev hprev u (operand_isNode C hw hu)
  by_cases hk : k = 0
  · exact ⟨0, hlen.trans (ite_eq_left hk)⟩
  · obtain ⟨e, he⟩ := laneCount_pow S lam L C u k
    exact ⟨e, hlen.trans ((ite_eq_right hk).trans he)⟩

end LevelledHE.Lib.Lanes

end
