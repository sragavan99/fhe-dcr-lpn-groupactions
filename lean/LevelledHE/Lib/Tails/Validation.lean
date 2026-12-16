module

public import LevelledHE.Statements.lem_hoeffding
public import LevelledHE.Statements.lem_validation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union

/-! # The validation bound for a uniform batch -/

@[expose] public section

namespace LevelledHE.Lib.Tails

open Cslib Cslib.Probability
open scoped Matrix ENNReal

private theorem validation_fixed_secret (hoeffding : Statements.lem_hoeffding)
    (r m n : ℕ) [Fact r.Prime] (hr : 3 ≤ r) (hm : 1 ≤ m) (s : Fin n → ZMod r) :
    Pr[PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod r) × (Fin m → ZMod r)),
        {Ab | (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i => Ab.1 i ⬝ᵥ s = Ab.2 i).card : ℝ)}] ≤
      Real.exp (-(m : ℝ) / 18) := by
  classical
  let F := ZMod r
  let M := Matrix (Fin m) (Fin n) F
  let V := Fin m → F
  let q := PMF.uniformOfFintype F
  let p := PMF.pi (fun _ : Fin m => q)
  let residual : M × V → V := fun Ab i => Ab.2 i - Ab.1 i ⬝ᵥ s
  have hmap : (PMF.uniformOfFintype (M × V)).map residual = p := by
    have hp : p = PMF.uniformOfFintype V := PMF.pi_uniformOfFintype
    rw [hp, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    refine (congrArg (PMF.bind (PMF.uniformOfFintype M)) (funext fun A => ?_)).trans
      (PMF.bind_const _ _)
    rw [PMF.map_comp]
    let e : V ≃ V :=
      { toFun := fun b i => b i - A i ⬝ᵥ s
        invFun := fun b i => b i + A i ⬝ᵥ s
        left_inv := fun b => funext fun i => sub_add_cancel _ _
        right_inv := fun b => funext fun i => add_sub_cancel_right _ _ }
    exact PMF.uniformOfFintype_map_equiv e
  let score : F → ℝ := fun x => if x = 0 then 1 else 0
  let S : V → ℝ := fun v => ∑ i, score (v i)
  have hcount (Ab : M × V) :
      S (residual Ab) = ((Finset.univ.filter fun i => Ab.1 i ⬝ᵥ s = Ab.2 i).card : ℝ) := by
    have h (i : Fin m) : residual Ab i = 0 ↔ Ab.1 i ⬝ᵥ s = Ab.2 i := by
      change Ab.2 i - Ab.1 i ⬝ᵥ s = 0 ↔ _
      rw [sub_eq_zero, eq_comm]
    simp only [S, score, h, Finset.sum_boole]
  have hmean : (∑ v, (p v).toReal * S v) = (m : ℝ) / r := by
    change (∑ v, (PMF.pi (fun _ : Fin m => q) v).toReal * ∑ i : Fin m, score (v i)) = _
    rw [PMF.sum_pi_mul_sum (fun _ : Fin m => q) (fun _ => score)]
    have hq : (∑ x, (q x).toReal * score x) = (r : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single (0 : F)]
      · simp [score, q, PMF.uniformOfFintype_apply, F, ZMod.card, ENNReal.toReal_inv]
      · intro x _ hx
        simp [score, hx]
      · simp
    simp [hq, div_eq_mul_inv, nsmul_eq_mul]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have htail := (hoeffding.1 (Fin m) (fun _ => F) (fun _ => q) (fun _ => score) 1
    (by simpa using hm) one_pos (fun _ => ⟨0, fun x _ => by
      by_cases hx : x = 0 <;> simp [score, hx]⟩) ((m : ℝ) / 6) (by positivity)).1
  change Pr[p, {v | (m : ℝ) / 6 ≤ S v - ∑ x, (p x).toReal * S x}] ≤
    Real.exp (-(2 * ((m : ℝ) / 6) ^ 2) / (Fintype.card (Fin m) * (1 : ℝ) ^ 2)) at htail
  rw [hmean, Fintype.card_fin, one_pow, mul_one,
    show -(2 * ((m : ℝ) / 6) ^ 2) / m = -(m : ℝ) / 18 by
      field_simp; ring] at htail
  have hevent :
      {Ab : M × V | (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i =>
        Ab.1 i ⬝ᵥ s = Ab.2 i).card : ℝ)} = residual ⁻¹' {v | (m : ℝ) / 2 ≤ S v} := by
    ext Ab
    change ((m : ℝ) / 2 ≤ _) ↔ (m : ℝ) / 2 ≤ S (residual Ab)
    rw [hcount]
  change Pr[PMF.uniformOfFintype (M × V), _] ≤ _
  rw [hevent, ← PMF.toOuterMeasure_map_apply, hmap]
  refine le_trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (p.toOuterMeasure.mono ?_)) htail
  intro v hv
  change (m : ℝ) / 2 ≤ S v at hv
  change (m : ℝ) / 6 ≤ S v - (m : ℝ) / r
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hrate : (m : ℝ) / r ≤ (m : ℝ) / 3 := by gcongr
  linarith only [hv, hrate]

/-- The validation bound is the union bound over all fixed candidates. -/
theorem validation_of_hoeffding (hoeffding : Statements.lem_hoeffding) :
    Statements.lem_validation := by
  classical
  intro r _ hr m n
  by_cases hm : m = 0
  · subst m
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans
      (by simpa only [ENNReal.toReal_one] using (one_le_pow₀ (n := n) hr'))
  · let B (s : Fin n → ZMod r) : Set
        (Matrix (Fin m) (Fin n) (ZMod r) × (Fin m → ZMod r)) :=
        {Ab | (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i => Ab.1 i ⬝ᵥ s = Ab.2 i).card : ℝ)}
    simpa only [B, Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Nat.cast_pow]
      using PMF.toOuterMeasure_toReal_le_card_mul (PMF.uniformOfFintype _) Finset.univ B
        (E := {Ab | ∃ s, Ab ∈ B s})
        (fun _ h => let ⟨s, hs⟩ := h; ⟨s, Finset.mem_univ _, hs⟩)
        (fun s _ => validation_fixed_secret hoeffding r m n hr (by omega) s)

end LevelledHE.Lib.Tails

end
