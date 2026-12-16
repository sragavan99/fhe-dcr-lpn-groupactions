module

public import LevelledHE.Lib.GSetup.ParamGrowth
public import LevelledHE.Lib.GRead.GridBounds

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Filter Asymptotics

/-- The grid and dictionary conditions of Lemma g-params(c) follow from the subpolynomial
growth of the dictionary's logarithmic bound in Lemma g-sizes(d). -/
theorem params_grid_bounds
    (hjg : (fun lam : ℕ => (((G.params lam).j * (G.params lam).g : ℕ) : ℝ))
      =o[atTop] (fun lam => ((G.params lam).v : ℝ))) :
    ∀ᶠ lam in atTop,
      let p := G.params lam
      p.J ≤ 2 ^ p.v ∧ 2 ^ 14 * p.J ≤ 2 ^ (p.b - 1) ∧
        actionError p.b * (p.primes.sum : ℝ) ≤ 1 / 1000 := by
  filter_upwards [hjg.bound (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (1 : ℕ)] with
    lam hsize hlam
  dsimp only
  let p := G.params lam
  have hraw : ‖(↑(p.j * p.g) : ℝ)‖ ≤ 1 * ‖(p.v : ℝ)‖ := hsize
  have hcast : (↑(p.j * p.g) : ℝ) ≤ p.v := by
    simpa only [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hraw
  have hjg' : p.j * p.g ≤ p.v := by exact_mod_cast hcast
  have hJ : p.J ≤ 2 ^ p.v :=
    (Lib.GRead.dictionary_le_two_pow p.grid).trans (Nat.pow_le_pow_right (by decide) hjg')
  have hv : 2 ≤ p.v := params_v_ge_two lam hlam
  have hb : p.v ^ 4 + 8 ≤ p.b := params_b_fourth lam
  have hv4 : 16 ≤ p.v ^ 4 := Nat.pow_le_pow_left hv 4
  have hlarge : 24 ≤ p.b := by omega
  have hpower : p.v * 8 ≤ p.v ^ 4 := calc
    _ ≤ p.v * p.v ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 3)
    _ = _ := (pow_succ' p.v 3).symm
  refine ⟨hJ, ?_, ?_⟩
  · calc
      2 ^ 14 * p.J ≤ 2 ^ 14 * 2 ^ p.v := Nat.mul_le_mul_left _ hJ
      _ = 2 ^ (14 + p.v) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (p.b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  · change actionError p.b * (p.primes.sum : ℝ) ≤ 1 / 1000
    rw [actionError, one_div, mul_comm, ← div_eq_mul_inv]
    exact Lib.GRead.grid_sampling_error p.grid hlarge

end LevelledHE.Lib.GSetup
end
