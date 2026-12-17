module

public import LevelledHE.Lib.SELevelled.Distribution
public import CslibFrontier.Probability.PMF.Marginal
public import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE

variable {m : ℕ} (C : SchemeCircuit m)

theorem mem_wireList (w : Wire m C.size) : w ∈ SE.wireList C := by
  cases w <;> simp [SE.wireList]

/-- The marginal at a present wire is its bundle law, as in Part I's
`Lib.Lanes.evalLayer_map_node`. -/
theorem evalLayer_map_node (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey) (i : ℕ)
    (prev : Wire m C.size → List SE.Pair) (w : Wire m C.size)
    (hw : SE.isNode C key.L w (i + 1) = true) :
    ((SE.DrawComp.run (SE.evalLayer lam p key C i prev)).eval).map (fun f => f w) =
      (SE.DrawComp.run (SE.nodeBundle lam p key C i prev w)).eval := by
  let o := fun q : SE.SamplerRequest => q.sampler.run.eval
  let draw (u : Wire m C.size) : SE.DrawComp (List SE.Pair) :=
    if SE.isNode C key.L u (i + 1) then SE.nodeBundle lam p key C i prev u else pure []
  let j : Fin (SE.wireList C).length := ⟨(SE.wireList C).idxOf w,
    List.idxOf_lt_length_iff.mpr (mem_wireList C w)⟩
  have hj : (SE.wireList C).get j = w := by
    rw [List.get_eq_getElem]
    exact List.getElem_idxOf j.isLt
  simp only [SE.evalLayer, eval_draw, OracleComp.evalWith_bind, OracleComp.evalWith_pure, PMF.map_bind, PMF.pure_map]
  change (OracleComp.evalWith o ((SE.wireList C).mapM draw)).bind
    (PMF.pure ∘ fun ls => ls.getD j []) = OracleComp.evalWith o _
  rw [← PMF.map, Lanes.evalWith_mapM_getD o (SE.wireList C) draw [] j, hj]
  exact congrArg (OracleComp.evalWith o) (ite_eq_left hw)

/-- The fixed-size bundle draw is an independent product of invocations on the same operands. -/
theorem eval_nodeBundle (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey) (i : ℕ)
    (prev : Wire m C.size → List SE.Pair) (w : Wire m C.size) :
    (SE.DrawComp.run (SE.nodeBundle lam p key C i prev w)).eval =
      (PMF.iid (SE.DrawComp.run (SE.lane p key i (SE.nodeType C w (i + 1))
        ((SE.operandWires C w (i + 1)).map prev))).eval
        (SE.laneCount lam p key.L C w (i + 1))).map List.ofFn :=
  eval_draw_repeated _ _

/-- The mass at an ordered bundle is a product, with zero mass at every other length. -/
theorem eval_nodeBundle_apply (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey) (i : ℕ)
    (prev : Wire m C.size → List SE.Pair) (w : Wire m C.size) (B : List SE.Pair) :
    (SE.DrawComp.run (SE.nodeBundle lam p key C i prev w)).eval B =
      if B.length = SE.laneCount lam p key.L C w (i + 1) then
        (B.map (SE.DrawComp.run (SE.lane p key i (SE.nodeType C w (i + 1))
          ((SE.operandWires C w (i + 1)).map prev))).eval).prod
      else 0 := by
  simp only [SE.nodeBundle, eval_draw, Lanes.evalWith_mapM_range_const_apply]

/-- At a supported node the bundle length is the evaluator's prescribed count,
following Part I's `Lib.Lanes.length_of_mem_nodeBundle`. -/
theorem length_of_mem_nodeBundle (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey) (i : ℕ)
    (prev : Wire m C.size → List SE.Pair) (w : Wire m C.size) {B : List SE.Pair}
    (hB : B ∈ (SE.DrawComp.run (SE.nodeBundle lam p key C i prev w)).eval.support) :
    B.length = SE.laneCount lam p key.L C w (i + 1) := by
  unfold SE.nodeBundle at hB
  simpa only [List.length_range] using length_of_mem_draw_mapM _ _ hB

theorem eval_history_zero (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey) (cs : List (List Bool)) :
    (SE.DrawComp.run (SE.evalHistory lam p key C cs 0)).eval =
      PMF.pure [SE.initialBundles p key.N C cs] := by
  rw [SE.evalHistory, eval_draw_pure]

theorem eval_history_succ (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey) (cs : List (List Bool))
    (i : ℕ) :
    (SE.DrawComp.run (SE.evalHistory lam p key C cs (i + 1))).eval =
      (SE.DrawComp.run (SE.evalHistory lam p key C cs i)).eval.bind fun past =>
        (SE.DrawComp.run (SE.evalLayer lam p key C i (past.headD fun _ => []))).eval.map
          (· :: past) := by
  rw [SE.evalHistory, eval_draw_bind]
  congr 1
  funext past
  rw [eval_draw_bind]
  simp only [eval_draw_pure]
  rfl

/-- Conditioning a two-stage draw on one supported history leaves exactly its second-stage law. -/
private theorem conditional_second {α β : Type} (p : PMF α) (kernel : α → PMF β)
    (z : (p.bind fun past => (kernel past).map (past, ·)).support) :
    (((p.bind fun past => (kernel past).map (past, ·)).filter {v | v.1 = z.val.1}
      ⟨z.val, rfl, z.property⟩).map Prod.snd) = kernel z.val.1 := by
  let S : Set α := {past | past = z.val.1}
  let Q := p.bind fun past => (kernel past).map (past, ·)
  have hz : z.val ∈ Q.support := z.property
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨a, ha, hz'⟩ := hz
  rw [PMF.mem_support_map_iff] at hz'
  obtain ⟨b, _, hab⟩ := hz'
  have ha' : z.val.1 ∈ p.support := congrArg Prod.fst hab ▸ ha
  let hs : ∃ a ∈ S, a ∈ p.support := ⟨z.val.1, rfl, ha'⟩
  change (Q.filter (Prod.fst ⁻¹' S) _).map Prod.snd = _
  rw [PMF.filter_bind_pair p kernel S _ hs, Cslib.Probability.PMF.map_snd_bind_pair]
  calc
    _ = (p.filter S hs).bind (fun _ => kernel z.val.1) := by
      apply PMF.bind_congr_on_support
      intro a h
      rw [PMF.mem_support_filter_iff hs] at h
      have ha : a = z.val.1 := h.1
      rw [ha]
    _ = _ := PMF.bind_const _ _

/-- The evaluator's conditional law for a node is its draw from fixed operand bundles.
The sampled history lies in the support before conditioning. -/
theorem conditioned_node (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey) (cs : List (List Bool))
    (i : ℕ) (w : Wire m C.size) (hw : SE.isNode C key.L w (i + 1) = true) :
    let joint := (SE.DrawComp.run (do
      let past ← SE.evalHistory lam p key C cs i
      let next ← SE.evalLayer lam p key C i (past.headD fun _ => [])
      pure (past, next w))).eval
    ∀ z : joint.support,
      z.val.1 ∈ (SE.DrawComp.run (SE.evalHistory lam p key C cs i)).eval.support ∧
      (joint.filter {v | v.1 = z.val.1} ⟨z.val, rfl, z.property⟩).map Prod.snd =
        (SE.DrawComp.run (SE.nodeBundle lam p key C i (z.val.1.headD fun _ => []) w)).eval := by
  dsimp only
  let historyLaw := (SE.DrawComp.run (SE.evalHistory lam p key C cs i)).eval
  let kernel (past : List (Wire m C.size → List SE.Pair)) :=
    (SE.DrawComp.run (SE.nodeBundle lam p key C i (past.headD fun _ => []) w)).eval
  have hj : (SE.DrawComp.run (do
      let past ← SE.evalHistory lam p key C cs i
      let next ← SE.evalLayer lam p key C i (past.headD fun _ => [])
      pure (past, next w))).eval =
      historyLaw.bind fun past => (kernel past).map (past, ·) := by
    simp only [eval_draw_bind, eval_draw_pure]
    congr 1
    funext past
    change ((SE.DrawComp.run (SE.evalLayer lam p key C i (past.headD fun _ => []))).eval).map
      ((past, ·) ∘ (fun (f : Wire m C.size → List SE.Pair) => f w)) = _
    rw [← PMF.map_comp, evalLayer_map_node C lam p key i _ w hw]
  rw [hj]
  intro z
  refine ⟨?_, conditional_second historyLaw kernel z⟩
  have hz := z.property
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨past, hp, hz⟩ := hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨_, _, h⟩ := hz
  exact congrArg Prod.fst h ▸ hp

end LevelledHE.Lib.SELevelled

end
