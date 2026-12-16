module

public import LevelledHE.Defs.Amend.SamplesToMask
public import LevelledHE.Sanity.Amplifier

/-! The rank test, top-up noise and secret annihilation in the exact syndrome map. -/

@[expose] public section

namespace LevelledHE.Sanity.Amend

open scoped Matrix

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- The one-row, zero-column matrix has full column rank.
example :
    (samplesToMask 3 0 1 (by decide) 0 0
      (0 : Matrix (Fin 1) (Fin 0) (ZMod 3)) (0 : Fin 1 → ZMod 3)).map Option.isSome =
      PMF.pure true := by
  simp [samplesToMask, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact PMF.map_const _ _

-- The zero matrix with one column has deficient rank.
example :
    samplesToMask 3 1 2 (by decide) 0 0
      (0 : Matrix (Fin 5) (Fin 1) (ZMod 3)) (0 : Fin 5 → ZMod 3) = PMF.pure none := by
  simp [samplesToMask]

private theorem equal_rates_top_up (r d : ℕ) [NeZero r] (τ : ℝ) :
    replacementNoiseVec r (topUpRate τ τ) d = PMF.pure 0 :=
  Sanity.Prefix.replacementNoiseVec_zero _ (by simp [topUpRate])

-- At equal rates the top-up is a point mass at zero, so the syndrome uses the input samples.
example {r n k : ℕ} [Fact r.Prime] (rows_le : k ≤ 3 * n + 1) (τ : ℝ)
    (A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) (hRank : n ≤ A.rank)
    (o : Fin (4 * n + 1) → ZMod r) :
    samplesToMask r n k rows_le τ τ A o =
      (leftKernelBasisLaw r (3 * n + 1) A).map fun G =>
        some (G.submatrix (Fin.castLE rows_le) id, (G *ᵥ o) ∘ Fin.castLE rows_le) := by
  simp only [samplesToMask, ite_eq_right (Nat.not_lt.mpr hRank), equal_rates_top_up,
    PMF.pure_bind, add_zero]

-- With no added noise, every supported syndrome of a full-rank noiseless sample vector is zero.
example {r n k : ℕ} [Fact r.Prime] (rows_le : k ≤ 3 * n + 1) (τ : ℝ)
    (A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) (hRank : n ≤ A.rank)
    (s : Fin n → ZMod r)
    {out : Option (Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r) × (Fin k → ZMod r))}
    (hOut : out ∈ (samplesToMask r n k rows_le τ τ A (A *ᵥ s)).support) :
    ∃ rows, out = some (rows, 0) := by
  simp only [samplesToMask, ite_eq_right (Nat.not_lt.mpr hRank), equal_rates_top_up,
    PMF.pure_bind, add_zero, PMF.mem_support_map_iff] at hOut
  obtain ⟨G, hG, rfl⟩ := hOut
  refine ⟨G.submatrix (Fin.castLE rows_le) id, ?_⟩
  have hKernel := Sanity.Amplifier.mul_eq_zero_of_mem_leftKernelBasisLaw A hG
  rw [Matrix.mulVec_mulVec, hKernel, Matrix.zero_mulVec]
  rfl

private theorem topUpRate_zero_one : topUpRate 0 1 = 1 := by
  norm_num [topUpRate]

-- At rates zero and one, the syndrome map uses the full replacement rate.
example {r n k : ℕ} [Fact r.Prime] (rows_le : k ≤ 3 * n + 1)
    (A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) (hRank : n ≤ A.rank)
    (o : Fin (4 * n + 1) → ZMod r) :
    samplesToMask r n k rows_le 0 1 A o =
      (replacementNoiseVec r 1 (4 * n + 1)).bind fun extra =>
        (leftKernelBasisLaw r (3 * n + 1) A).map fun G =>
          some (G.submatrix (Fin.castLE rows_le) id, (G *ᵥ (o + extra)) ∘ Fin.castLE rows_le) := by
  rw [samplesToMask, ite_eq_right (Nat.not_lt.mpr hRank), topUpRate_zero_one]

end LevelledHE.Sanity.Amend

end
