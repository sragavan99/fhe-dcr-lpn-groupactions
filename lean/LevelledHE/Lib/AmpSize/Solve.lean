module

public import LevelledHE.Defs.Amplifier
public import CslibFrontier.Foundations.LinearAlgebra.LinearSolve

/-! The checked field solves used to decode one support estimate and produce a trial candidate. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib.LinearAlgebra
open scoped Matrix

variable {F : Type} [Field F] [DecidableEq F] {d k n : ℕ}

/-- Run elimination and check the returned solution. The check distinguishes an inconsistent
system from a consistent system whose solution is the zero vector. -/
def checkedSolve (A : Matrix (Fin k) (Fin d) F) (y : Fin k → F) : Option (Fin d → F) :=
  let x := vecMulSolve Aᵀ y
  if A *ᵥ x = y then some x else none

theorem checkedSolve_eq_some_iff (A : Matrix (Fin k) (Fin d) F) (y : Fin k → F)
    (hinj : Function.Injective A.mulVec) (x : Fin d → F) :
    checkedSolve A y = some x ↔ A *ᵥ x = y := by
  have hsol : A *ᵥ vecMulSolve Aᵀ y = y ↔ ∃ w, A *ᵥ w = y := by
    simpa only [Matrix.vecMul_transpose, Matrix.transpose_transpose] using
      vecMul_vecMulSolve_iff Aᵀ y
  by_cases h : A *ᵥ vecMulSolve Aᵀ y = y
  · simp only [checkedSolve, h, ↓reduceIte, Option.some.injEq]
    exact ⟨fun heq => heq ▸ h, fun hx => hinj (h.trans hx.symm)⟩
  · simp only [checkedSolve, h, ↓reduceIte, reduceCtorEq, false_iff]
    exact fun hx => h (hsol.mpr ⟨x, hx⟩)

theorem checkedSolve_eq_none_iff (A : Matrix (Fin k) (Fin d) F) (y : Fin k → F) :
    checkedSolve A y = none ↔ ¬ ∃ w, A *ᵥ w = y := by
  rw [checkedSolve, ite_eq_right_iff]
  simp only [reduceCtorEq, imp_false]
  simpa only [Matrix.vecMul_transpose, Matrix.transpose_transpose] using
    not_congr (vecMul_vecMulSolve_iff Aᵀ y)

omit [DecidableEq F] in
theorem mulVec_injective_of_fullColumnRank (A : Matrix (Fin k) (Fin d) F) (h : d ≤ A.rank) :
    Function.Injective A.mulVec := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    A.finrank_span_range_col, Fintype.card_fin]
  exact le_antisymm h A.rank_le_width

section Support

variable {r : ℕ} [Fact r.Prime]

/-- Restrict a matrix to the selected columns in the order in which they will be solved. -/
def restrictSupport (G : Matrix (Fin k) (Fin d) (ZMod r)) {S : Finset (Fin d)} {c : ℕ}
    (order : Fin c ≃ S) : Matrix (Fin k) (Fin c) (ZMod r) :=
  G.submatrix id (fun j => (order j : Fin d))

/-- Scatter the restricted solution into a full vector, filling all other coordinates with zero. -/
def extendSupport {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S)
    (solution : Fin c → ZMod r) : Fin d → ZMod r :=
  fun j => if hj : j ∈ S then solution (order.symm ⟨j, hj⟩) else 0

private theorem extendSupport_eq_zero {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S)
    (solution : Fin c → ZMod r) {j : Fin d} (hj : j ∉ S) :
    extendSupport order solution j = 0 := by
  simp only [extendSupport, dite_eq_right hj]

private theorem extendSupport_apply {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S)
    (solution : Fin c → ZMod r) (j : S) :
    extendSupport order solution j = solution (order.symm j) := by
  exact dite_eq_left j.property

private theorem extendSupport_comp {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S)
    (solution : Fin c → ZMod r) (j : Fin c) :
    extendSupport order solution (order j) = solution j := by
  rw [extendSupport_apply, Equiv.symm_apply_apply]

private theorem extendSupport_restrict {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S)
    (full : Fin d → ZMod r) (hzero : ∀ j, j ∉ S → full j = 0) :
    extendSupport order (fun j => full (order j)) = full := by
  funext j
  by_cases hj : j ∈ S
  · change extendSupport order (fun j => full (order j)) (⟨j, hj⟩ : S) = full j
    rw [extendSupport_apply, Equiv.apply_symm_apply]
  · rw [extendSupport_eq_zero order _ hj, hzero j hj]

private theorem mulVec_extendSupport (G : Matrix (Fin k) (Fin d) (ZMod r))
    {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S) (solution : Fin c → ZMod r) :
    G *ᵥ extendSupport order solution = restrictSupport G order *ᵥ solution := by
  funext i
  simp only [Matrix.mulVec_apply_eq_sum, restrictSupport, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
    rw [extendSupport_eq_zero order solution hj, mul_zero]), ← Finset.sum_coe_sort]
  calc
    _ = ∑ j : Fin c, G i (order j) * extendSupport order solution (order j) :=
      (order.sum_comp (fun j : S => G i j * extendSupport order solution j)).symm
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [extendSupport_comp]

omit [Fact r.Prime] in
private theorem range_restrictSupport (G : Matrix (Fin k) (Fin d) (ZMod r))
    {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S) :
    Set.range (restrictSupport G order).col = (fun j a => G a j) '' (S : Set (Fin d)) := by
  rw [Set.image_eq_range]
  change Set.range ((fun j : S => fun a => G a j) ∘ order) = _
  exact order.surjective.range_comp _

/-- The rank of the restricted matrix checks the independence condition of the support decoder. -/
theorem restrictSupport_rank_iff (G : Matrix (Fin k) (Fin d) (ZMod r))
    {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S) :
    c ≤ (restrictSupport G order).rank ↔ LinearIndependent (ZMod r) (fun j : S => fun a => G a j) := by
  constructor
  · intro hrank
    apply (linearIndependent_equiv order).mp
    exact Matrix.mulVec_injective_iff.mp (mulVec_injective_of_fullColumnRank _ hrank)
  · intro hli
    have hli' : LinearIndependent (ZMod r) (restrictSupport G order).col :=
      (linearIndependent_equiv order).mpr hli
    have heq := linearIndependent_iff_card_eq_finrank_span.mp hli'
    rw [Set.finrank, (restrictSupport G order).finrank_span_range_col, Fintype.card_fin] at heq
    exact heq.le

/-- Integer size and rank checks followed by a checked solve implement support decoding. -/
theorem supportTestDecode_eq_checkedSolve (G : Matrix (Fin k) (Fin d) (ZMod r))
    (y : Fin k → ZMod r) {S : Finset (Fin d)} {c : ℕ} (order : Fin c ≃ S) :
    supportTestDecode G y S =
      if 4 * c ≤ d ∧ c ≤ (restrictSupport G order).rank then
        (checkedSolve (restrictSupport G order) y).map (extendSupport order)
      else none := by
  classical
  have hcard : c = S.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr order
  have hsize : 4 * c ≤ d ↔ (S.card : ℝ) ≤ (d : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← hcard, mul_comm]
    exact_mod_cast (Iff.rfl : _)
  let H := restrictSupport G order
  have hspan :
      y ∈ Submodule.span (ZMod r) ((fun j a => G a j) '' (S : Set (Fin d))) ↔
        ∃ x, H *ᵥ x = y := by
    rw [← range_restrictSupport G order, ← Matrix.range_mulVecLin]
    rfl
  have hchecks : (4 * c ≤ d ∧ c ≤ H.rank) ↔
      (S.card : ℝ) ≤ (d : ℝ) / 4 ∧ LinearIndependent (ZMod r) (fun j : S => fun a => G a j) :=
    and_congr hsize (restrictSupport_rank_iff G order)
  by_cases hcheck : 4 * c ≤ d ∧ c ≤ H.rank
  · have ⟨hS, hli⟩ := hchecks.mp hcheck
    by_cases he : ∃ x, H *ᵥ x = y
    · obtain ⟨x, hx⟩ := he
      have hchoose : (S.card : ℝ) ≤ (d : ℝ) / 4 ∧
          LinearIndependent (ZMod r) (fun j : S => fun a => G a j) ∧
          y ∈ Submodule.span (ZMod r) ((fun j a => G a j) '' (S : Set (Fin d))) :=
        ⟨hS, hli, hspan.mpr ⟨x, hx⟩⟩
      have hinj := mulVec_injective_of_fullColumnRank H hcheck.2
      rw [supportTestDecode, ite_eq_left hchoose, ite_eq_left hcheck,
        (checkedSolve_eq_some_iff H y hinj x).mpr hx, Option.map_some, Option.some.injEq]
      let v := Classical.epsilon
        (fun f' : Fin d → ZMod r => (∀ j, j ∉ S → f' j = 0) ∧ G *ᵥ f' = y)
      change v = extendSupport order x
      have hsolution : (∀ j, j ∉ S → v j = 0) ∧ G *ᵥ v = y :=
        Classical.epsilon_spec (p := fun f' : Fin d → ZMod r =>
          (∀ j, j ∉ S → f' j = 0) ∧ G *ᵥ f' = y)
          ⟨extendSupport order x, fun _ hj => extendSupport_eq_zero order x hj,
            (mulVec_extendSupport G order x).trans hx⟩
      have hv : (fun j : Fin c => v (order j)) = x := by
        apply hinj
        rw [← mulVec_extendSupport G order, extendSupport_restrict order v hsolution.1, hx]
        exact hsolution.2
      rw [← hv, extendSupport_restrict order v hsolution.1]
    · have hnone := (checkedSolve_eq_none_iff H y).2 he
      have hs := mt hspan.mp he
      rw [supportTestDecode, ite_eq_right (fun hc => hs hc.2.2), ite_eq_left hcheck,
        hnone, Option.map_none]
  · have hf := mt hchecks.mpr hcheck
    have hc : ¬ ((S.card : ℝ) ≤ (d : ℝ) / 4 ∧
        LinearIndependent (ZMod r) (fun j : S => fun a => G a j) ∧
        y ∈ Submodule.span (ZMod r) ((fun j a => G a j) '' (S : Set (Fin d)))) :=
      fun h => hf ⟨h.1, h.2.1⟩
    rw [supportTestDecode, ite_eq_right hc, ite_eq_right hcheck]

/-- On a full-column-rank trial matrix, the checked solve agrees with the candidate definition. -/
theorem trialCandidate_eq_checkedSolve (At : Matrix (Fin d) (Fin n) (ZMod r))
    (ot : Fin d → ZMod r) (h : n ≤ At.rank) (res : Option (Fin d → ZMod r)) :
    trialCandidate At ot res = res.bind (fun f' => checkedSolve At (ot - f')) := by
  cases res with
  | none => rfl
  | some f' =>
    simp only [trialCandidate, Option.bind_some]
    by_cases he : ∃ s', At *ᵥ s' = ot - f'
    · rw [dite_eq_left he]
      exact ((checkedSolve_eq_some_iff At _ (mulVec_injective_of_fullColumnRank At h) he.choose).2
        he.choose_spec).symm
    · rw [dite_eq_right he, (checkedSolve_eq_none_iff At _).2 he]

end Support

end LevelledHE.Lib.AmpSize

end
