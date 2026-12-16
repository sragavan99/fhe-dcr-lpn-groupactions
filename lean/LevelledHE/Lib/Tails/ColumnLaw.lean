module

public import LevelledHE.Defs.Prefix
import Mathlib.LinearAlgebra.Matrix.RowCol

/-! # The law of a label after refreshing one column -/

@[expose] public section

namespace LevelledHE.Lib.Tails

open Cslib Cslib.Probability
open scoped Matrix

private theorem uniform_pair_bind {M V B : Type} [Fintype M] [Nonempty M]
    [Fintype V] [Nonempty V] (K : M × V → PMF B) :
    (PMF.uniformOfFintype (M × V)).bind K =
      (PMF.uniformOfFintype M).bind (fun m =>
        (PMF.uniformOfFintype V).bind (fun v => K (m, v))) := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

private theorem updateCol_mulVec_apply {r d₀ d : ℕ} [Fact r.Prime]
    (B : Matrix (Fin d₀) (Fin d) (ZMod r)) (i : Fin d) (c : Fin d₀ → ZMod r)
    (f : Fin d → ZMod r) (j : Fin d₀) :
    ((B.updateCol i c) *ᵥ f) j =
      c j * f i + ∑ k ∈ Finset.univ.erase i, B j k * f k := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Matrix.updateCol_self]
  congr 1
  exact Finset.sum_congr rfl (fun k hk => by rw [Matrix.updateCol_ne (Finset.mem_erase.mp hk).1])

private theorem accCol_swap {r d₀ d : ℕ} [Fact r.Prime]
    (A : PrefixTest r d₀ d) (i : Fin d) (f : Fin d → ZMod r) :
    accCol A i f =
      (((PMF.uniformOfFintype (Matrix (Fin d₀) (Fin d) (ZMod r))).bind fun B =>
        (PMF.uniformOfFintype (Fin d₀ → ZMod r)).bind fun c =>
          A B ((B.updateCol i c) *ᵥ f)) true).toReal := by
  let M := Matrix (Fin d₀) (Fin d) (ZMod r)
  let V := Fin d₀ → ZMod r
  let swap (w : M × V) : M × V := (w.1.updateCol i w.2, fun j => w.1 j i)
  have hswap : Function.Involutive swap := by
    rintro ⟨B, c⟩
    refine Prod.ext ?_ ?_
    · change (B.updateCol i c).updateCol i (fun j => B j i) = B
      ext j k
      by_cases hk : k = i
      · subst k
        rw [Matrix.updateCol_self]
      · rw [Matrix.updateCol_ne hk, Matrix.updateCol_ne hk]
    · funext j
      exact Matrix.updateCol_self
  let K (w : M × V) := A w.1 ((w.1.updateCol i w.2) *ᵥ f)
  have hK (B : M) (c : V) : K (swap (B, c)) = A (B.updateCol i c) (B *ᵥ f) := by
    change A (B.updateCol i c)
      (((B.updateCol i c).updateCol i (fun j => B j i)) *ᵥ f) = _
    have hB : (B.updateCol i c).updateCol i (fun j => B j i) = B :=
      congrArg Prod.fst (hswap (B, c))
    rw [hB]
  have hmap : (PMF.uniformOfFintype (M × V)).map swap = PMF.uniformOfFintype (M × V) :=
    PMF.uniformOfFintype_map_equiv hswap.toPerm
  have hbind := congrArg (fun p : PMF (M × V) => p.bind K) hmap
  rw [PMF.bind_map, Function.comp_def, uniform_pair_bind, uniform_pair_bind] at hbind
  simp_rw [hK] at hbind
  unfold accCol
  simp_rw [replaceCol, PMF.bind_map, Function.comp_def]
  exact congrArg (fun p : PMF Bool => (p true).toReal) hbind

/-- If the refreshed column has coefficient zero, it contributes nothing to the original label. -/
theorem accCol_eq_acc {r d₀ d : ℕ} [Fact r.Prime]
    (A : PrefixTest r d₀ d) (i : Fin d) (f : Fin d → ZMod r) (hf : f i = 0) :
    accCol A i f = acc A f := by
  have hmul (B : Matrix (Fin d₀) (Fin d) (ZMod r)) (c : Fin d₀ → ZMod r) :
      (B.updateCol i c) *ᵥ f = B *ᵥ f := by
    funext j
    conv_rhs => rw [← Matrix.updateCol_eq_self B i, updateCol_mulVec_apply]
    rw [updateCol_mulVec_apply, hf, mul_zero, mul_zero]
  rw [accCol_swap]
  simp_rw [hmul, PMF.bind_const]
  rfl

/-- If the refreshed column has nonzero coefficient, the old column makes the label uniform
even after conditioning on the refreshed matrix. -/
theorem accCol_eq_accStar {r d₀ d : ℕ} [Fact r.Prime]
    (A : PrefixTest r d₀ d) (i : Fin d) (f : Fin d → ZMod r) (hf : f i ≠ 0) :
    accCol A i f = accStar A := by
  let V := Fin d₀ → ZMod r
  have hmap (B : Matrix (Fin d₀) (Fin d) (ZMod r)) :
      (PMF.uniformOfFintype V).map (fun c => (B.updateCol i c) *ᵥ f) =
        PMF.uniformOfFintype V := by
    let rest (j : Fin d₀) := ∑ k ∈ Finset.univ.erase i, B j k * f k
    let e : V ≃ V :=
      { toFun := fun c j => c j * f i + rest j
        invFun := fun u j => (u j - rest j) / f i
        left_inv := fun c => funext fun j => by
          change (c j * f i + rest j - rest j) / f i = c j
          rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hf]
        right_inv := fun u => funext fun j => by
          change (u j - rest j) / f i * f i + rest j = u j
          rw [div_mul_cancel₀ _ hf, sub_add_cancel] }
    have he : (fun c => (B.updateCol i c) *ᵥ f) = ⇑e := by
      funext c j
      exact updateCol_mulVec_apply B i c f j
    rw [he]
    exact PMF.uniformOfFintype_map_equiv e
  rw [accCol_swap]
  unfold accStar
  have hbind (B : Matrix (Fin d₀) (Fin d) (ZMod r)) :
      (PMF.uniformOfFintype (Fin d₀ → ZMod r)).bind (fun c => A B ((B.updateCol i c) *ᵥ f)) =
        (PMF.uniformOfFintype (Fin d₀ → ZMod r)).bind (A B) := calc
    _ = ((PMF.uniformOfFintype V).map (fun c => (B.updateCol i c) *ᵥ f)).bind (A B) := by
      rw [PMF.bind_map]
      rfl
    _ = _ := congrArg (fun p => p.bind (A B)) (hmap B)
  simp_rw [hbind]

end LevelledHE.Lib.Tails

end
