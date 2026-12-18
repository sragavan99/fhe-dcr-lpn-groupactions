module

public import LevelledHE.Defs.SE.Levelled
public import LevelledHE.Lib.Lanes.BundleLaw
public import LevelledHE.Lib.Samplers.Field
public import CslibFrontier.Probability.PMF.Filter

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE
open scoped ENNReal

/-- The SE request laws give the capped semantics, as in Part I's
`Lib.Lanes.eval_run_eq_evalWith`. -/
theorem eval_draw {α : Type} (D : SE.DrawComp α) :
    (SE.DrawComp.run D).eval = OracleComp.evalWith
      (fun q : SE.SamplerRequest => q.sampler.run.eval) D :=
  Lib.Samplers.eval_cappedRun _ _

theorem eval_draw_pure {α : Type} (a : α) :
    (SE.DrawComp.run (pure a)).eval = PMF.pure a := by
  rw [eval_draw, OracleComp.evalWith_pure]

theorem eval_draw_bind {α β : Type} (D : SE.DrawComp α) (f : α → SE.DrawComp β) :
    (SE.DrawComp.run (D >>= f)).eval =
      (SE.DrawComp.run D).eval.bind (fun a => (SE.DrawComp.run (f a)).eval) := by
  simp only [eval_draw, OracleComp.evalWith_bind]

theorem eval_draw_map {α β : Type} (D : SE.DrawComp α) (f : α → β) :
    (SE.DrawComp.run (f <$> D)).eval = (SE.DrawComp.run D).eval.map f := by
  simp only [eval_draw, OracleComp.evalWith_map]

/-- The same traversal law as Part I's `Lib.Lanes.eval_run_repeated`. -/
theorem eval_draw_repeated {α : Type} (D : SE.DrawComp α) (n : ℕ) :
    (SE.DrawComp.run ((List.range n).mapM fun _ => D)).eval =
      (PMF.iid (SE.DrawComp.run D).eval n).map List.ofFn := by
  simp only [eval_draw, ← List.map_coe_finRange_eq_range, List.mapM_map,
    Lanes.evalWith_mapM_finRange, Function.comp_def, PMF.piFin_const]

/-- A supported list traversal has the input length. This instantiates Part I's
`Lib.Lanes.length_of_mem_evalWith_mapM` with the short-exponent requests. -/
theorem length_of_mem_draw_mapM {α β : Type} (l : List α) (draw : α → SE.DrawComp β)
    {out : List β} (h : out ∈ (SE.DrawComp.run (l.mapM draw)).eval.support) :
    out.length = l.length := by
  rw [eval_draw] at h
  exact Lanes.length_of_mem_evalWith_mapM _ _ _ h

/-- Short-exponent bit requests have the Part I bit sampler law. -/
theorem eval_draw_bits (k : ℕ) :
    (SE.DrawComp.run (SE.drawBits k)).eval = (DrawComp.run (drawBits k)).eval := by
  simp only [SE.drawBits, SE.DrawComp.ofPartI, eval_draw, OracleComp.evalWith_substitute,
    Lanes.eval_run_eq_evalWith, drawBits, OracleComp.evalWith_bind, OracleComp.evalWith_query,
    OracleComp.evalWith_pure, SE.SamplerRequest.ofPartI, SE.SamplerRequest.sampler]

/-- The independent selections use uniform indices on any nonempty power-of-two bundle. -/
theorem eval_selectLane {B : List SE.Pair} [NeZero B.length]
    (hp : ∃ j, B.length = 2 ^ j) :
    (SE.DrawComp.run (SE.selectLane B)).eval =
      (PMF.uniformOfFintype (Fin B.length)).map B.get := by
  obtain ⟨j, hj⟩ := hp
  have hindex : (SE.DrawComp.run (SE.drawBits (Nat.log 2 B.length))).eval =
      (PMF.uniformOfFintype (Fin B.length)).map Fin.val := by
    rw [eval_draw_bits]
    ext i
    change (DrawComp.run (selectIndex B.length)).eval i = _
    by_cases hi : i < B.length
    · rw [PMF.map_apply_eq_of_unique _ (a₀ := ⟨i, hi⟩) rfl fun _ _ h => Fin.ext h]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
      rw [hj, Lib.Samplers.eval_run_selectIndex, ite_eq_left (hj ▸ hi)]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    · rw [PMF.map_apply_eq_zero_of_forall_ne _ (fun (a : Fin B.length) _ (h : (a : ℕ) = i) => hi (h ▸ a.isLt))]
      rw [hj, Lib.Samplers.eval_run_selectIndex, ite_eq_right (hj ▸ hi)]
  rw [SE.selectLane, eval_draw_bind, show SE.DrawComp.ofPartI (selectIndex B.length) =
    SE.drawBits (Nat.log 2 B.length) from rfl, hindex]
  simp only [eval_draw_pure]
  change ((PMF.uniformOfFintype (Fin B.length)).map Fin.val).bind
    (PMF.pure ∘ fun i => B.getD i (1, 1)) = _
  rw [PMF.bind_pure_comp, PMF.map_comp]
  congr 1
  funext i
  rw [Function.comp_apply, List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]

/-- Each selection is literally a member of its operand bundle. -/
theorem mem_of_mem_selectLane {B : List SE.Pair} (hp : ∃ j, B.length = 2 ^ j)
    {c : SE.Pair} (hc : c ∈ (SE.DrawComp.run (SE.selectLane B)).eval.support) : c ∈ B := by
  obtain ⟨j, hj⟩ := hp
  let : NeZero B.length := ⟨hj.symm ▸ pow_ne_zero _ (by decide)⟩
  rw [eval_selectLane ⟨j, hj⟩, PMF.mem_support_map_iff] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact List.get_mem B i

end LevelledHE.Lib.SELevelled

end
