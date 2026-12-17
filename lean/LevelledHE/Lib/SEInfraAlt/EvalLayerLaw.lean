module

public import LevelledHE.Lib.SEInfraAlt.EvalLayer
public import LevelledHE.Lib.SELevelled.Reachable
import LevelledHE.Lib.SELevelled.LaneSupport
import LevelledHE.Lib.SELevelled.NodeSemantics
import LevelledHE.Lib.SELevelledAlt.LaneInput
import LevelledHE.Lib.SEInfraAlt.RangeMachine
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Map

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Cslib.Probability

def packEvalBundles {m : ℕ} (c : SE.SchemeCircuit m)
    (f : Wire m c.size → List SE.Pair) : List (List SE.Pair) :=
  (SE.wireList c).map f

theorem packEvalBundles_getD {m : ℕ} (c : SE.SchemeCircuit m)
    (f : Wire m c.size → List SE.Pair) (w : Wire m c.size) :
    (packEvalBundles c f).getD w.toNat [] = f w := by
  have hi : (SE.wireList c).idxOf w < (SE.wireList c).length :=
    List.idxOf_lt_length_iff.mpr (SELevelled.mem_wireList c w)
  rw [← schemeWireList_idxOf c w]
  unfold packEvalBundles
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf]

private theorem packedLayer_id {m : ℕ} (c : SE.SchemeCircuit m) (bs : List (List SE.Pair))
    (hlen : bs.length = m + c.size) :
    packEvalBundles c (fun w => bs.getD w.toNat []) = bs := by
  unfold packEvalBundles
  change (SE.wireList c).map ((fun j => bs.getD j []) ∘ Wire.toNat) = bs
  rw [← List.map_map, schemeWireList_toNat]
  apply List.ext_getElem
  · simp [hlen]
  · intro n _ hn
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hn]

private theorem scheduledNode_getD {m : ℕ} (c : SE.SchemeCircuit m) (L i : ℕ) (w : Wire m c.size) :
    (schemeScheduleRow (schemeScheduleData L ⟨m, c⟩) i).getD w.toNat none =
      typedSchemeNode c L (i + 1) w := by
  have hi : (SE.wireList c).idxOf w < (SE.wireList c).length :=
    List.idxOf_lt_length_iff.mpr (SELevelled.mem_wireList c w)
  rw [schemeScheduleRow_eq, ← schemeWireList_idxOf c w,
    List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf]

def exactEvalLayerInput {m : ℕ} (c : SE.SchemeCircuit m) (lam : ℕ) (key : SE.EvalKey) (i : ℕ)
    (prev : Wire m c.size → List SE.Pair) : SEEvalLayerInput :=
  ⟨lam, key.N, key.layerTables (SE.params lam) i, (SE.outWire c).toNat, decide (i + 1 = key.L),
    LevelledHE.nuL lam key.L, (SE.params lam).nu, packEvalBundles c prev,
    schemeScheduleRow (schemeScheduleData key.L ⟨m, c⟩) i⟩

private theorem boundedEvalLane_law {lam i : ℕ} {key : SE.EvalKey} (hN : 1 < key.N) (ty : NodeType)
    (operands : List (List SE.Pair))
    (ha : (⟨lam, key.N, key.layerTables (SE.params lam) i, nodeIsNand ty, operands⟩ : SE.LaneInput) ∈
      SE.LaneInvocationSupported) :
    (boundedEvalLane ⟨lam, key.N, key.layerTables (SE.params lam) i, nodeIsNand ty, operands⟩).eval =
      (SE.lane (SE.params lam) key i ty operands).run.eval := by
  unfold boundedEvalLane
  rw [ProbComp.eval_map, evalLaneKernel_law ha]
  have he :
      SE.laneComputation ⟨lam, key.N, key.layerTables (SE.params lam) i, nodeIsNand ty, operands⟩ =
        (SE.lane (SE.params lam) key i ty operands).run := by
    cases ty <;> rfl
  rw [he]
  have hm : max 1 key.N = key.N := max_eq_right hN.le
  change (((SE.lane (SE.params lam) key i ty operands).run).eval).map
    (SE.canonicalPair (max 1 key.N)) = _
  rw [hm]
  conv_rhs => rw [← PMF.map_id (SE.lane (SE.params lam) key i ty operands).run.eval]
  apply PMF.map_congr_on_support
  intro result hr
  obtain ⟨ha, hb⟩ := SELevelled.range_lane lam key hN i ty operands hr
  exact Prod.ext (Nat.mod_eq_of_lt ha) (Nat.mod_eq_of_lt hb)

private theorem drawEvalBundle_law {m : ℕ} (c : SE.SchemeCircuit m) {lam i : ℕ} {word : List Bool}
    {key : SE.EvalKey} (hs : SE.SetupTests lam) (hk : SE.readEvalKey (SE.params lam) word = some key)
    (hi : i < key.L) (cs : List (List Bool)) {past : List (Wire m c.size → List SE.Pair)}
    (hp : past ∈ ((SE.evalHistory lam (SE.params lam) key c cs i).run).eval.support)
    (w : Wire m c.size) :
    (drawEvalBundle (exactEvalLayerInput c lam key i (past.headD fun _ => [])) w.toNat).eval =
      (if SE.isNode c key.L w (i + 1) then
        (SE.nodeBundle lam (SE.params lam) key c i (past.headD fun _ => []) w).run.eval
      else PMF.pure []) := by
  let prev := past.headD fun _ => []
  let ty := SE.nodeType c w (i + 1)
  let ops := SE.operandWires c w (i + 1)
  let a := exactEvalLayerInput c lam key i prev
  have hRow : a.row.getD w.toNat none = typedSchemeNode c key.L (i + 1) w :=
    scheduledNode_getD c key.L i w
  change (drawEvalBundle a w.toNat).eval = _
  unfold drawEvalBundle
  rw [hRow]
  by_cases hw : SE.isNode c key.L w (i + 1) = true
  · simp only [typedSchemeNode, hw, ite_true]
    have hQuery : layerLaneInput a (nodeIsNand ty, ops.map Wire.toNat) =
        ⟨lam, key.N, key.layerTables (SE.params lam) i, nodeIsNand ty, ops.map prev⟩ := by
      unfold layerLaneInput
      simp only [a, exactEvalLayerInput, List.map_map, Function.comp_def, packEvalBundles_getD]
    have hCount : layerBundleCount a w.toNat = SE.laneCount lam (SE.params lam) key.L c w (i + 1) := by
      unfold layerBundleCount SE.laneCount
      simp only [a, exactEvalLayerInput, decide_eq_true_eq, Wire.toNat_injective.eq_iff]
    change ((List.range (layerBundleCount a w.toNat)).mapM
      (fun _ => boundedEvalLane (layerLaneInput a (nodeIsNand ty, ops.map Wire.toNat)))).eval = _
    rw [hQuery, hCount, SE.nodeBundle, seDrawRun_mapM, ProbComp.eval_mapM, ProbComp.eval_mapM]
    apply List.mapM_congr_left
    intro j _
    have hmod := (SELevelledAlt.parsed_evalKey_shape hk).1
    have hN : 1 < key.N := (one_lt_pow₀ (by decide : 1 < (2 : ℕ))
      (by have := hs.t_ge; omega : 2 * (SE.params lam).t - 2 ≠ 0)).trans_le hmod.2.1
    apply boundedEvalLane_law hN
    apply SELevelledAlt.parsedLayer_invocation hs hk hi
    · rw [List.length_map]
      have hTag (node : NodeType) : (match node with | .nand => 2 | .ident => 1) =
          (if nodeIsNand node then 2 else 1) := by
        cases node <;> rfl
      exact (SELevelled.operand_arity c hw).trans (hTag ty)
    · intro bundle hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
      refine ⟨SELevelled.operand_bundle_length_pow c lam key cs i hp w hw u hu, ?_⟩
      intro src hsrc
      exact SELevelled.range_history c lam key hmod hN cs i hp u
        (SELevelled.operand_isNode c hw hu) hsrc
  · simp only [typedSchemeNode, ite_eq_right hw, ProbComp.eval_pure]

/-- The packed next row is the law of the frozen Eval layer on any supported history. -/
theorem drawEvalLayer_law {m : ℕ} (c : SE.SchemeCircuit m) {lam i : ℕ} {word : List Bool}
    {key : SE.EvalKey} (hs : SE.SetupTests lam) (hk : SE.readEvalKey (SE.params lam) word = some key)
    (hi : i < key.L) (cs : List (List Bool)) {past : List (Wire m c.size → List SE.Pair)}
    (hp : past ∈ ((SE.evalHistory lam (SE.params lam) key c cs i).run).eval.support) :
    (drawEvalLayer (exactEvalLayerInput c lam key i (past.headD fun _ => []))).eval =
      ((SE.evalLayer lam (SE.params lam) key c i (past.headD fun _ => [])).run.eval).map
        (packEvalBundles c) := by
  let a := exactEvalLayerInput c lam key i (past.headD fun _ => [])
  let draw (w : Wire m c.size) : SE.DrawComp (List SE.Pair) :=
    if SE.isNode c key.L w (i + 1) then
      SE.nodeBundle lam (SE.params lam) key c i (past.headD fun _ => []) w else pure []
  let draws := ((SE.wireList c).mapM draw).run
  have hlen : a.row.length = m + c.size := by
    change (schemeScheduleRow (schemeScheduleData key.L ⟨m, c⟩) i).length = _
    simp only [schemeScheduleRow, schemeScheduleData, List.length_map, List.length_range]
    change m + c.code.1.length = m + c.size
    rw [Circuit.length_code_fst]
  have hForward : (drawEvalLayer a).eval = draws.eval := by
    unfold drawEvalLayer draws
    rw [hlen, ← schemeWireList_toNat c, List.mapM_map, seDrawRun_mapM,
      ProbComp.eval_mapM, ProbComp.eval_mapM]
    apply List.mapM_congr_left
    intro w _
    simp only [Function.comp_apply]
    rw [drawEvalBundle_law c hs hk hi cs hp]
    unfold draw
    split <;> simp only [seDrawRun_pure, ProbComp.eval_pure]
  change (drawEvalLayer a).eval = _
  rw [hForward]
  unfold SE.evalLayer
  change draws.eval = (((SE.wireList c).mapM draw >>= fun bs =>
    pure (fun w => bs.getD ((SE.wireList c).idxOf w) [])).run.eval).map (packEvalBundles c)
  simp only [seDrawRun_bind, seDrawRun_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, schemeWireList_idxOf]
  change draws.eval = draws.eval.bind fun bs =>
    PMF.pure (packEvalBundles c (fun w => bs.getD w.toNat []))
  conv_lhs => rw [← PMF.bind_pure draws.eval]
  apply PMF.bind_congr_on_support
  intro bs hb
  apply congrArg PMF.pure
  symm
  apply packedLayer_id c
  unfold draws at hb
  rw [seDrawRun_mapM, ProbComp.mem_support_mapM_iff] at hb
  have ht := hb.length_eq.symm
  simpa [SE.wireList] using ht

end LevelledHE.Lib.SEInfraAlt

end
