module

public import LevelledHE.Defs.Samplers
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.PMF.ToReal
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.SupportTsum
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.OfFn

/-! Laws of independent list traversals and the resulting estimates for events. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Probability
open scoped ENNReal

/-- The capped semantics can be calculated directly with the laws of the sampler requests. -/
theorem eval_run_eq_evalWith {α : Type} (p : DrawComp α) :
    ProbComp.eval (DrawComp.run p) =
      OracleComp.evalWith (fun q => ProbComp.eval q.sampler.run) p := by
  rw [DrawComp.run, cappedRun, ProbComp.eval_eq_evalWith, OracleComp.evalWith_interpret]
  rfl

/-- The result of a traversal of an indexed list is the list of independent coordinates. -/
theorem evalWith_mapM_finRange {ι α : Type} {spec : OracleSpec.{0,0} ι}
    (o : (q : ι) → PMF (spec q)) {n : ℕ} (f : Fin n → OracleComp spec α) :
    OracleComp.evalWith o ((List.finRange n).mapM f) =
      (PMF.piFin fun i => OracleComp.evalWith o (f i)).map List.ofFn := by
  have h := OracleComp.map_ofFn_pi f
  calc
    _ = OracleComp.evalWith o (List.ofFn <$> OracleComp.pi f) :=
      congrArg (OracleComp.evalWith o) h.symm
    _ = _ := by rw [OracleComp.evalWith_map, OracleComp.evalWith_pi_eq_piFin]

/-- The result of a traversal is the list of independent coordinates indexed by its inputs. -/
theorem evalWith_mapM {ι α β : Type} {spec : OracleSpec.{0,0} ι}
    (o : (q : ι) → PMF (spec q)) (xs : List α) (f : α → OracleComp spec β) :
    OracleComp.evalWith o (xs.mapM f) =
      (PMF.piFin fun i : Fin xs.length => OracleComp.evalWith o (f (xs.get i))).map List.ofFn := by
  have hxs : (List.finRange xs.length).map xs.get = xs := by
    rw [List.finRange, List.map_ofFn]
    exact List.ofFn_get xs
  conv_lhs => rw [← hxs, List.mapM_map]
  exact evalWith_mapM_finRange o (f ∘ xs.get)

/-- Projecting one supported index of a traversal gives the law of that call. -/
theorem evalWith_mapM_getD {ι α β : Type} {spec : OracleSpec.{0,0} ι}
    (o : (q : ι) → PMF (spec q)) (xs : List α) (f : α → OracleComp spec β) (d : β)
    (i : Fin xs.length) :
    (OracleComp.evalWith o (xs.mapM f)).map (fun ys => ys.getD i d) =
      OracleComp.evalWith o (f (xs.get i)) := by
  rw [evalWith_mapM, PMF.map_comp]
  have hget (v : Fin xs.length → β) : (List.ofFn v).getD i d = v i := by
    have hi : i.val < (List.ofFn v).length := List.length_ofFn.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  simpa only [Function.comp_def, hget] using
    PMF.piFin_map_eval (fun i => OracleComp.evalWith o (f (xs.get i))) i

/-- Every result of a list traversal has the same length as the input. -/
theorem length_of_mem_evalWith_mapM {ι α β : Type} {spec : OracleSpec.{0,0} ι}
    (o : (q : ι) → PMF (spec q)) (xs : List α) (f : α → OracleComp spec β)
    {ys : List β} (h : ys ∈ (OracleComp.evalWith o (xs.mapM f)).support) :
    ys.length = xs.length := by
  rw [evalWith_mapM, PMF.support_map] at h
  obtain ⟨v, _, rfl⟩ := h
  exact List.length_ofFn

/-- Isolating a call of a traversal permits drawing that call after all other calls. -/
theorem evalWith_mapM_split {ι α β : Type} {spec : OracleSpec.{0,0} ι}
    (o : (q : ι) → PMF (spec q)) (xs : List α) (f : α → OracleComp spec β) (i : Fin xs.length) :
    OracleComp.evalWith o (xs.mapM f) =
      (OracleComp.evalWith o ((xs.take i).mapM f)).bind fun a =>
        (OracleComp.evalWith o ((xs.drop (i + 1)).mapM f)).bind fun c =>
          (OracleComp.evalWith o (f (xs.get i))).map fun b => a ++ b :: c := by
  have h : xs.take i ++ xs.get i :: xs.drop (i + 1) = xs := by
    rw [List.get_eq_getElem, ← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
  conv_lhs => rw [← h]
  simp only [List.mapM_append, List.mapM_cons, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind (OracleComp.evalWith o ((xs.take i).mapM f))) (funext fun a => ?_)
  change ((OracleComp.evalWith o (f (xs.get i))).bind fun b =>
      (OracleComp.evalWith o ((xs.drop (i + 1)).mapM f)).bind fun c => PMF.pure (a ++ b :: c)) = _
  exact PMF.bind_comm _ _ _

private theorem piFin_map_dependent : ∀ {n : ℕ} {α β : Fin n → Type}
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i),
    (PMF.piFin fun j => (p j).map (f j)) = (PMF.piFin p).map (fun v j => f j (v j))
  | 0, _, _, _, _ => by
    simp only [PMF.piFin, PMF.pure_map]
    congr 1
    funext j
    exact Fin.elim0 j
  | n + 1, _, _, p, f => by
    simp only [PMF.piFin, PMF.map_bind, PMF.bind_map,
      piFin_map_dependent (fun j => p j.succ) (fun j => f j.succ)]
    congr 1 with a : 1
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1 with v : 1
    funext j
    cases j using Fin.cases <;> rfl

private theorem piFin_eq_pi_dependent : ∀ {n : ℕ} {α : Fin n → Type}
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)), PMF.piFin p = PMF.pi p
  | 0, _, _, p => by
    ext x
    rw [PMF.pi_apply, Fin.prod_univ_zero, PMF.piFin,
      Subsingleton.elim x (fun i => Fin.elim0 i), PMF.pure_apply_self]
  | n + 1, _, _, p => by
    rw [PMF.piFin, PMF.pi_fin_succ_dep, piFin_eq_pi_dependent]

/-- A list traversal whose step laws are images of finite laws has their product pushforward. -/
theorem evalWith_mapM_of_pi {ι α β : Type} {spec : OracleSpec.{0,0} ι}
    (o : (q : ι) → PMF (spec q)) (xs : List α) (f : α → OracleComp spec β)
    {γ : Fin xs.length → Type} [∀ i, Finite (γ i)] (p : ∀ i, PMF (γ i))
    (encode : ∀ i, γ i → β) (h : ∀ i, OracleComp.evalWith o (f (xs.get i)) = (p i).map (encode i)) :
    OracleComp.evalWith o (xs.mapM f) =
      (PMF.pi p).map (fun v => List.ofFn fun i => encode i (v i)) := by
  rw [evalWith_mapM, funext h, piFin_map_dependent, piFin_eq_pi_dependent, PMF.map_comp]
  rfl

/-- The mass of a fixed ordered list of calls on `List.range` is the product of its masses. -/
theorem evalWith_mapM_range_const_apply {ι α : Type} {spec : OracleSpec.{0,0} ι}
    (o : (q : ι) → PMF (spec q)) (n : ℕ) (p : OracleComp spec α) (B : List α) :
    OracleComp.evalWith o ((List.range n).mapM fun _ => p) B =
      if B.length = n then (B.map (OracleComp.evalWith o p)).prod else 0 := by
  classical
  rw [← List.map_coe_finRange_eq_range, List.mapM_map, evalWith_mapM_finRange]
  by_cases h : B.length = n
  · rw [ite_eq_left h]
    let v : Fin n → α := fun i => B.get (Fin.cast h.symm i)
    have hv : List.ofFn v = B := by
      dsimp only [v]
      subst n
      simpa only [Fin.cast_refl, id_eq] using List.ofFn_get B
    rw [PMF.map_apply, tsum_eq_single v, ite_eq_left hv.symm, PMF.piFin_apply]
    · rw [← hv, List.map_ofFn, List.prod_ofFn]
      rfl
    · intro w hw
      rw [ite_eq_right]
      intro he
      exact hw (List.ofFn_injective (he.symm.trans hv.symm))
  · rw [ite_eq_right h, PMF.map_apply, tsum_eq_zero_iff]
    intro w
    rw [ite_eq_right]
    intro he
    exact h (by rw [he, List.length_ofFn])

/-- The union bound on a finite index set in real-valued probability units. -/
theorem prob_iUnion_le_sum {ι α : Type} [Fintype ι] (p : PMF α) (E : ι → Set α) :
    Pr[p, ⋃ i, E i] ≤ ∑ i, Pr[p, E i] := by
  have h := MeasureTheory.measure_iUnion_fintype_le p.toOuterMeasure E
  have hsum : (∑ i, p.toOuterMeasure (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => PMF.toOuterMeasure_ne_top p _
  simpa only [ENNReal.toReal_sum (fun i _ => PMF.toOuterMeasure_ne_top p (E i))] using
    ENNReal.toReal_mono hsum h

/-- A single-step event bound, conditional on every supported input outside `A`. -/
theorem prob_bind_le_add {α β : Type} (μ : PMF α) (p : α → PMF β) (A : Set α) (E : Set β)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ a ∈ μ.support, a ∉ A → Pr[p a, E] ≤ δ) :
    Pr[μ.bind p, E] ≤ Pr[μ, A] + δ := by
  classical
  have hle : (μ.bind p).toOuterMeasure E ≤ μ.toOuterMeasure A + ENNReal.ofReal δ := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_eq_tsum_mul_indicator]
    calc
      ∑' a, μ a * (p a).toOuterMeasure E ≤ ∑' a, μ a * ((if a ∈ A then 1 else 0) + ENNReal.ofReal δ) := by
        apply PMF.tsum_mul_mono_support
        intro a ha
        by_cases hA : a ∈ A
        · rw [ite_eq_left hA]
          exact (PMF.toOuterMeasure_le_one _ _).trans le_self_add
        · rw [ite_eq_right hA, zero_add]
          calc
            (p a).toOuterMeasure E = ENNReal.ofReal (Pr[p a, E]) :=
              (ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (h a ha hA)
      _ = (∑' a, μ a * (if a ∈ A then 1 else 0)) + ENNReal.ofReal δ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hfin : μ.toOuterMeasure A + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top μ A, ENNReal.ofReal_ne_top⟩
  simpa only [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top μ A) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono hfin hle

/-- A conditional bound applying uniformly over the support also holds after averaging. -/
theorem prob_bind_le {α β : Type} (μ : PMF α) (p : α → PMF β) (E : Set β) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ a ∈ μ.support, Pr[p a, E] ≤ δ) : Pr[μ.bind p, E] ≤ δ := by
  simpa only [MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_add] using
    prob_bind_le_add μ p ∅ E hδ (fun a ha _ => h a ha)

end LevelledHE.Lib.Lanes

end
