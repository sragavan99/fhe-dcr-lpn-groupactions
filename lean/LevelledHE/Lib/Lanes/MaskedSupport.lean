module

public import LevelledHE.Sanity.Chain
public import LevelledHE.Sanity.SlotCost
import CslibFrontier.Foundations.Data.List.GetD
import LevelledHE.Sanity.Samplers

/-! The shape, weight bound and field equation of a supported masked exponent draw. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Matrix

private noncomputable abbrev CappedSupport (q : SamplerRequest) : Set (Option ℕ) :=
  (ProbComp.eval q.sampler.run).support

private theorem mapM_support_indexes {α β : Type} (xs : List α) (p : α → DrawComp β)
    {ys : List β} (h : ys ∈ OracleComp.supportWith CappedSupport (xs.mapM p)) :
    ys.length = xs.length ∧
      ∀ (i : Fin xs.length) d, ys.getD i d ∈ OracleComp.supportWith CappedSupport (p (xs.get i)) := by
  have hrel := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ h
  have hlen := hrel.length_eq.symm
  refine ⟨hlen, fun i d => ?_⟩
  have hi : (i : ℕ) < ys.length := hlen.symm ▸ i.isLt
  rw [List.getD_eq_getElem _ _ hi, List.get_eq_getElem]
  exact Sanity.Chain.forall₂_getElem hrel i i.isLt hi

private theorem support_range_constant {α : Type} (n : ℕ) (p : DrawComp α)
    {ys : List α} (h : ys ∈ OracleComp.supportWith CappedSupport ((List.range n).mapM fun _ => p)) :
    ys.length = n ∧ ∀ y ∈ ys, y ∈ OracleComp.supportWith CappedSupport p := by
  have hs := mapM_support_indexes _ _ h
  have hlen := hs.1.trans List.length_range
  refine ⟨hlen, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  let j : Fin (List.range n).length := ⟨i, hs.1 ▸ hi⟩
  have hp := hs.2 j ys[i]
  rw [show (j : ℕ) = i from rfl, List.getD_eq_getElem _ _ hi] at hp
  exact hp

private theorem drawField_lt {t r v : ℕ} (hr : 0 < r)
    (hv : v ∈ OracleComp.supportWith CappedSupport (drawField t r)) : v < r := by
  simp only [drawField, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at hv
  obtain ⟨o, ho, rfl⟩ := hv
  exact Sanity.SlotCost.getD_lt_of_mem_field hr ho

private theorem drawNoise_lt {t r k v : ℕ} (hr : 0 < r)
    (hv : v ∈ OracleComp.supportWith CappedSupport (drawNoise t r k)) : v < r := by
  simp only [drawNoise, OracleComp.mem_supportWith_bind_iff] at hv
  obtain ⟨z, _, hv⟩ := hv
  by_cases hz : z = 0
  · rw [ite_eq_left hz] at hv
    exact drawField_lt hr hv
  · simp only [ite_eq_right hz, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hv
    rwa [hv]

private theorem capMask_spec {f : List ℕ} {d w r : ℕ} (hlen : f.length = d) (hr : 0 < r)
    (hfoo : ∀ v ∈ f, v < r) :
    (capMask w f).length = d ∧ (∀ v ∈ capMask w f, v < r) ∧
      ((capMask w f).filter fun v => v ≠ 0).length ≤ w := by
  by_cases h : w < (f.filter fun v => v ≠ 0).length
  · simp only [capMask, ite_eq_left h]
    refine ⟨by simpa only [List.length_replicate] using hlen, ?_, ?_⟩
    · intro v hv
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hv
      exact hr
    · simp
  · rw [capMask, ite_eq_right h]
    exact ⟨hlen, hfoo, le_of_not_gt h⟩

private theorem list_at_eq_ofFn {α : Type} {d : ℕ} {l : List α} (hlen : l.length = d) (b : α) :
    (List.ofFn fun i : Fin d => l.getD i b) = l := by
  subst d
  calc
    (List.ofFn fun i : Fin l.length => l.getD i b) = List.ofFn l.get := by
      congr 1
      funext i
      rw [List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]
    _ = l := List.ofFn_get l

private theorem zipWith_ofFn {α β γ : Type} {n : ℕ} (p : α → β → γ) (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zipWith p (List.ofFn g) = List.ofFn fun i => p (f i) (g i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

private theorem maskedExponent_eq (t r d : ℕ) (A : List (List ℕ)) (f : List ℕ) (x : ℕ → Bool)
    (hA : A.length = 4 * t) (hrows : ∀ a ∈ A, a.length = d) (hf : f.length = d) :
    (fun i : Fin (4 * t) => ((maskedExponent t r A f x).getD i 0 : ZMod r)) =
      (Matrix.of fun (i : Fin (4 * t)) (j : Fin d) => ((A.getD i []).getD j 0 : ZMod r)) *ᵥ
        (fun j => (f.getD j 0 : ZMod r)) + (fun i : Fin (4 * t) => if x i then 1 else 0) := by
  funext i
  let row := A.getD i []
  have hrow : row.length = d := hrows _ (List.getD_mem _ (hA.symm ▸ i.isLt))
  have hprod :
      (row.zipWith (· * ·) f).sum = ∑ j : Fin d, row.getD j 0 * f.getD j 0 := by
    conv_lhs => rw [← list_at_eq_ofFn hrow 0, ← list_at_eq_ofFn hf 0, zipWith_ofFn, List.sum_ofFn]
  have hi : (i : ℕ) < (maskedExponent t r A f x).length := by
    simp only [maskedExponent, List.length_map, List.length_range]
    exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  simp only [maskedExponent, List.getElem_map, List.getElem_range, ZMod.natCast_mod,
    Pi.add_apply, Matrix.mulVec_apply_eq_sum, Matrix.of_apply]
  change (((row.zipWith (· * ·) f).sum + (if x i then 1 else 0) : ℕ) : ZMod r) = _
  rw [hprod]
  push_cast
  cases x i <;> simp [row]

private theorem weight_eq_filter {r d : ℕ} (hr : 0 < r) {f : List ℕ} (hlen : f.length = d)
    (hbound : ∀ v ∈ f, v < r) :
    weight (fun j : Fin d => (f.getD j 0 : ZMod r)) = (f.filter fun v => v ≠ 0).length := by
  let _ : NeZero r := ⟨hr.ne'⟩
  have hne (j : Fin d) : (f.getD j 0 : ZMod r) ≠ 0 ↔ f.getD j 0 ≠ 0 := by
    rw [ne_eq, ne_eq, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt
      (hbound _ (List.getD_mem _ (hlen.symm ▸ j.isLt)))]
  have hc := List.countP_ofFn (fun j : Fin d => f.getD j 0) (fun v => decide (v ≠ 0))
  rw [list_at_eq_ofFn hlen 0, List.countP_eq_length_filter] at hc
  rw [hc, weight]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact hne j

private noncomputable def drawMaskRow (P : SchemeParams) (x : ℕ → Bool) (r : ℕ) :
    DrawComp (List (List ℕ) × List ℕ × List ℕ) := do
  let π := P.toTransitionParams
  let A ← (List.range (4 * π.t)).mapM fun _ => (List.range (π.d r)).mapM fun _ => drawField π.t r
  let f ← (List.range (π.d r)).mapM fun _ => drawNoise π.t r (tauExp P r)
  let f := capMask (π.w r) f
  pure (A, f, maskedExponent π.t r A f x)

private theorem supported_maskRow (P : SchemeParams) (x : ℕ → Bool) (r : ℕ) (hr : 0 < r)
    (A : List (List ℕ)) (f y : List ℕ)
    (hs : (A, f, y) ∈ OracleComp.supportWith CappedSupport (drawMaskRow P x r)) :
    let π := P.toTransitionParams
    f.length = π.d r ∧ (∀ v ∈ f, v < r) ∧ (f.filter fun v => v ≠ 0).length ≤ π.w r ∧
      A.length = 4 * π.t ∧ (∀ a ∈ A, a.length = π.d r) ∧ y = maskedExponent π.t r A f x := by
  simp only [drawMaskRow, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hs
  obtain ⟨A', hA, f', hf, rfl, rfl, rfl⟩ := hs
  have ha := support_range_constant _ _ hA
  have hf' := support_range_constant _ _ hf
  have hcap := capMask_spec (w := P.toTransitionParams.w r) hf'.1 hr
    (fun v hv => drawNoise_lt hr (hf'.2 v hv))
  exact ⟨hcap.1, hcap.2.1, hcap.2.2, ha.1,
    fun a hac => (support_range_constant _ _ (ha.2 a hac)).1, rfl⟩

/-- The lists returned by a supported masked draw encode a field mask of the promised weight
and satisfy the masked-vector equation in each field. -/
theorem drawMasked_spec (P : SchemeParams) (N N' : ℕ) (A : List (List (List ℕ)))
    (f y : List (List ℕ)) (mons : List ℕ)
    (hrpos : ∀ r ∈ P.toTransitionParams.R, 0 < r)
    (hm : (A, f, y) ∈ (ProbComp.eval (DrawComp.run (drawMasked P
      (fun i => (decExp N P.toTransitionParams.Q).testBit i)))).support) :
    let π := P.toTransitionParams
    let d := (⟨N, N', A, y, mons⟩ : TransitionData).toPublic π
    let mask : Mask π := fun r j => ((f.getD ((rList π).idxOf r) []).getD j 0 : ZMod r)
    ∀ r ∈ π.R,
      (∀ j : Fin (π.d r), (f.getD ((rList π).idxOf r) []).getD j 0 < r) ∧
      weight (mask r) ≤ π.w r ∧
      d.y r = d.A r *ᵥ mask r + fun i => if exponentBits π d.N i then 1 else 0 := by
  let π := P.toTransitionParams
  let x := fun i => (decExp N π.Q).testBit i
  rw [Sanity.Samplers.support_run] at hm
  simp only [drawMasked, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hm
  obtain ⟨rows, hs, rfl, rfl, rfl⟩ := hm
  change rows ∈ OracleComp.supportWith CappedSupport ((rList π).mapM (drawMaskRow P x)) at hs
  have hrel := mapM_support_indexes (rList π) (drawMaskRow P x) hs
  dsimp only
  intro r hr
  have hrlist : r ∈ rList π := by simpa only [rList, Finset.mem_sort] using hr
  let i : Fin (rList π).length := ⟨(rList π).idxOf r, List.idxOf_lt_length_iff.mpr hrlist⟩
  have hi : (rList π).get i = r := by
    rw [List.get_eq_getElem]
    exact List.getElem_idxOf i.isLt
  let empty : List (List ℕ) × List ℕ × List ℕ := ([], [], [])
  let row := rows.getD i empty
  have hrow := hrel.2 i empty
  rw [hi] at hrow
  obtain ⟨hflen, hf, hw, hAlen, hA, hy⟩ := supported_maskRow P x r (hrpos r hr) row.1 row.2.1 row.2.2 hrow
  have eA : (rows.map (·.1)).getD ((rList π).idxOf r) [] = row.1 :=
    List.getD_map rows (d := empty) Prod.fst
  have ef : (rows.map (·.2.1)).getD ((rList π).idxOf r) [] = row.2.1 :=
    List.getD_map rows (d := empty) (fun a => a.2.1)
  have ey : (rows.map (·.2.2)).getD ((rList π).idxOf r) [] = row.2.2 :=
    List.getD_map rows (d := empty) (fun a => a.2.2)
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [ef]
    exact hf _ (List.getD_mem _ (hflen.symm ▸ j.isLt))
  ·
    rw [ef, weight_eq_filter (hrpos r hr) hflen hf]
    exact hw
  · simp only [TransitionData.toPublic, exponentBits]
    rw [eA, ef, ey, hy]
    exact maskedExponent_eq π.t r (π.d r) row.1 row.2.1 x hAlen hA hflen

end LevelledHE.Lib.Lanes

end
