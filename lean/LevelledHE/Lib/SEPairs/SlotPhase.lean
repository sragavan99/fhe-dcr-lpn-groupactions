module

public import LevelledHE.Defs.SE.Gates
public import LevelledHE.Lib.SEPairs.BoundedLift

@[expose] public section

namespace LevelledHE.Lib.SEPairs

private noncomputable def bitHalf (b : Bool) : ℝ := (b.toNat : ℝ) / 2

private theorem bitHalf_range (b : Bool) : 0 ≤ bitHalf b ∧ bitHalf b ≤ 1 / 2 := by
  cases b <;> norm_num [bitHalf]

private theorem round_phase_abs_le_one {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (b : Bool) :
    |round (a - bitHalf b)| ≤ 1 := by
  have hlo : (-1 : ℝ) < (round (a - bitHalf b) : ℝ) := by
    linarith [sub_half_lt_round (a - bitHalf b), (bitHalf_range b).2]
  have hhi : (round (a - bitHalf b) : ℝ) < 2 := by
    linarith [round_le_add_half (a - bitHalf b), (bitHalf_range b).1]
  norm_cast at hlo hhi
  rw [abs_le]
  omega

private theorem read_winding (lam : ℕ) (tests : SE.SetupTests lam)
    {k : SE.TransitionKey (SE.params lam).toTransitionParams} (hk : k.Valid)
    {c : SE.Pair} {b : Bool} {E : ℝ} (hc : SE.EncryptsBit k.pub.N k.src c b E)
    (coins : SE.DecCoins (SE.params lam).toTransitionParams)
    (hr : ∀ (P : (SE.params lam).toTransitionParams.P) (r : (SE.params lam).toTransitionParams.R),
      SE.IntervalEvent k.src r (SE.decRead k.pub c P r coins)) :
    let π := (SE.params lam).toTransitionParams
    ∃ w : ℤ, ∃ e : ℝ, |(w : ℝ)| ≤ (π.K : ℝ) + 3 ∧
      |e| ≤ E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 ∧
      (SE.decPolyValue k.pub c coins (SE.truePoint k.src) : ℝ) / (k.pub.N : ℝ) ^ 2 =
        (w : ℝ) + bitHalf b + e := by
  let π := (SE.params lam).toTransitionParams
  let N := k.pub.N
  obtain ⟨μ, hμ, hphase⟩ := hc
  have hNs : 0 < (Nstar π.t : ℝ) := by unfold Nstar; positivity
  have hNsN : (Nstar π.t : ℝ) ≤ N := by exact_mod_cast hk.modulus.2.1
  have hN : 0 < (N : ℝ) := hNs.trans_le hNsN
  have hμN : (μ : ℝ) < N := by exact_mod_cast hμ.2.1
  let y := (μ : ℝ) / N - bitHalf b
  have hy : |y - ↑(round y)| ≤ E := hphase
  have hrnd : |round y| ≤ 1 := round_phase_abs_le_one (div_nonneg (by positivity) hN.le)
    ((div_lt_one hN).mpr hμN) b
  obtain ⟨j, l, hj0, hjK, hl, hd⟩ := decPoly_bounded_lift lam tests k.pub hk.modulus c
    hμ.1.1 coins k.src μ hk.src_lt hμ hr
  have hζ : |((l + round y : ℤ) : ℝ)| ≤ (π.K : ℝ) + 3 := by
    have hl' : (|l| : ℝ) ≤ (π.K : ℝ) + 2 := by exact_mod_cast hl
    have hr' : (|round y| : ℝ) ≤ 1 := by exact_mod_cast hrnd
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (by linarith only [hl', hr'])
  have hj0' : 0 ≤ (j : ℝ) := by exact_mod_cast hj0
  have hjK' : (j : ℝ) ≤ π.K := by exact_mod_cast hjK.le
  have hfrac : (j : ℝ) / N ^ 2 ≤ (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 := by
    calc
      _ ≤ (π.K : ℝ) / N ^ 2 := div_le_div_of_nonneg_right hjK' (sq_nonneg _)
      _ ≤ _ := by gcongr
  refine ⟨l + round y, y - (round y : ℝ) + (j : ℝ) / N ^ 2, hζ, ?_, ?_⟩
  · calc
      _ ≤ |y - (round y : ℝ)| + |(j : ℝ) / N ^ 2| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (div_nonneg hj0' (sq_nonneg _))]
        exact add_le_add hy hfrac
  · have hd' : (SE.decPolyValue k.pub c coins (SE.truePoint k.src) : ℝ) =
        (N : ℝ) * μ + (j : ℝ) + (l : ℝ) * (N : ℝ) ^ 2 := by exact_mod_cast hd
    rw [hd']
    change (_ : ℝ) / (N : ℝ) ^ 2 = _
    rw [Int.cast_add]
    dsimp only [y]
    field_simp
    ring

private theorem phase_compose (a s b A B : ℝ) (w : ℤ)
    (ha : distToInt (a - s) ≤ A) (hb : |s - b - (w : ℝ)| ≤ B) :
    distToInt (a - b) ≤ B + A := by
  let r := round (a - s)
  calc
    _ ≤ |a - b - ((r + w : ℤ) : ℝ)| := round_le _ _
    _ = |(s - b - (w : ℝ)) + (a - s - (r : ℝ))| := by rw [Int.cast_add]; ring_nf
    _ ≤ |s - b - (w : ℝ)| + |a - s - (r : ℝ)| := abs_add_le _ _
    _ ≤ _ := add_le_add hb ha

private theorem nand_residue (b₁ b₂ : Bool) (w₁ w₂ : ℤ) (e₁ e₂ : ℝ) :
    1 / 2 - 2 * (w₁ + bitHalf b₁ + e₁) * (w₂ + bitHalf b₂ + e₂) - bitHalf (!(b₁ && b₂)) -
        ((-(2 * w₁ * w₂ + w₁ * (b₂.toNat : ℤ) + w₂ * (b₁.toNat : ℤ)) : ℤ) : ℝ) =
      -(2 * (w₁ + bitHalf b₁) * e₂ + 2 * (w₂ + bitHalf b₂) * e₁ + 2 * e₁ * e₂) := by
  cases b₁ <;> cases b₂ <;> norm_num [bitHalf] <;> ring

private theorem nand_residue_bound {K E : ℝ} {w₁ w₂ : ℤ} {e₁ e₂ : ℝ}
    (b₁ b₂ : Bool) (hw₁ : |(w₁ : ℝ)| ≤ K + 3) (hw₂ : |(w₂ : ℝ)| ≤ K + 3)
    (he₁ : |e₁| ≤ E) (he₂ : |e₂| ≤ E) :
    |2 * (w₁ + bitHalf b₁) * e₂ + 2 * (w₂ + bitHalf b₂) * e₁ + 2 * e₁ * e₂| ≤
      4 * (K + 4) * E + 2 * E ^ 2 := by
  have hshift (b : Bool) {w : ℤ} (hw : |(w : ℝ)| ≤ K + 3) : |↑w + bitHalf b| ≤ K + 4 := by
    have hphase := bitHalf_range b
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hphase.1]; linarith [hphase.2])
  have hE := (abs_nonneg _).trans he₁
  have hK := (abs_nonneg _).trans (hshift b₁ hw₁)
  have hterm (b : Bool) {w : ℤ} {e : ℝ} (hw : |(w : ℝ)| ≤ K + 3) (he : |e| ≤ E) :
      |2 * (w + bitHalf b) * e| ≤ 2 * (K + 4) * E := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact hshift b hw
  have hproduct : |2 * e₁ * e₂| ≤ 2 * E ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_two, mul_assoc]
    gcongr
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by linarith [hterm b₁ hw₁ he₂, hterm b₂ hw₂ he₁, hproduct])

/-- Combine the two lifted phases with the NAND formula. This is the pair version of
`Lib.Slots.nand_slot_encryptsBit`. -/
theorem nand_slot_phase (lam : ℕ) (tests : SE.SetupTests lam)
    {k : SE.TransitionKey (SE.params lam).toTransitionParams} (hk : k.Valid)
    {c₁ c₂ : SE.Pair} {b₁ b₂ : Bool} {E : ℝ} {coins : SE.SlotCoins (SE.params lam).toTransitionParams}
    (hc₁ : SE.EncryptsBit k.pub.N k.src c₁ b₁ E) (hc₂ : SE.EncryptsBit k.pub.N k.src c₂ b₂ E)
    (hr : SE.SlotReadsInInterval k coins (.nand c₁ c₂))
    (m : ℕ) (hm : SE.IsPairPlaintext k.pub.N k.dst (SE.slotOutput k.pub (.nand c₁ c₂) coins) m)
    (hround : distToInt ((m : ℝ) / k.pub.N -
      (SE.slotPsi k.pub coins (.nand c₁ c₂) (SE.truePoint k.src) : ℝ)) ≤
        (SE.numMonomials (SE.params lam).toTransitionParams : ℝ) / (2 * Nstar (SE.params lam).t)) :
    let π := (SE.params lam).toTransitionParams
    let E' := E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2
    SE.EncryptsBit k.pub.N k.dst (SE.slotOutput k.pub (.nand c₁ c₂) coins) (!(b₁ && b₂))
      (4 * (π.K + 4 : ℝ) * E' + 2 * E' ^ 2 + SE.numMonomials π / (2 * (Nstar π.t : ℝ))) := by
  obtain ⟨w₁, e₁, hw₁, he₁, hd₁⟩ := read_winding lam tests hk hc₁ (coins 0) hr.1
  obtain ⟨w₂, e₂, hw₂, he₂, hd₂⟩ := read_winding lam tests hk hc₂ (coins 1) hr.2
  have hψ : (SE.slotPsi k.pub coins (.nand c₁ c₂) (SE.truePoint k.src) : ℝ) =
      1 / 2 - 2 * (w₁ + bitHalf b₁ + e₁) * (w₂ + bitHalf b₂ + e₂) := by
    simp only [SE.slotPsi]
    push_cast
    have hmul (a b n : ℝ) : 2 * a * b / n ^ 4 = 2 * (a / n ^ 2) * (b / n ^ 2) := by ring
    rw [hmul, hd₁, hd₂]
  refine ⟨m, hm, phase_compose _ _ (bitHalf (!(b₁ && b₂))) _ _
    (-(2 * w₁ * w₂ + w₁ * (b₂.toNat : ℤ) + w₂ * (b₁.toNat : ℤ))) hround ?_⟩
  rw [hψ, nand_residue, abs_neg]
  exact nand_residue_bound b₁ b₂ hw₁ hw₂ he₁ he₂

/-- The lifted identity phase differs from the input half turn by its small error modulo an
integer, as in `Lib.Slots.id_slot_encryptsBit`. -/
theorem id_slot_phase (lam : ℕ) (tests : SE.SetupTests lam)
    {k : SE.TransitionKey (SE.params lam).toTransitionParams} (hk : k.Valid)
    {c : SE.Pair} {b : Bool} {E : ℝ} {coins : SE.SlotCoins (SE.params lam).toTransitionParams}
    (hc : SE.EncryptsBit k.pub.N k.src c b E) (hr : SE.SlotReadsInInterval k coins (.id c))
    (m : ℕ) (hm : SE.IsPairPlaintext k.pub.N k.dst (SE.slotOutput k.pub (.id c) coins) m)
    (hround : distToInt ((m : ℝ) / k.pub.N -
      (SE.slotPsi k.pub coins (.id c) (SE.truePoint k.src) : ℝ)) ≤
        (SE.numMonomials (SE.params lam).toTransitionParams : ℝ) / (2 * Nstar (SE.params lam).t)) :
    let π := (SE.params lam).toTransitionParams
    SE.EncryptsBit k.pub.N k.dst (SE.slotOutput k.pub (.id c) coins) b
      (E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 + SE.numMonomials π / (2 * (Nstar π.t : ℝ))) := by
  obtain ⟨w, e, _, he, hd⟩ := read_winding lam tests hk hc (coins 0) hr
  have hψ : (SE.slotPsi k.pub coins (.id c) (SE.truePoint k.src) : ℝ) = (w : ℝ) + bitHalf b + e := by
    simpa only [SE.slotPsi, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast] using hd
  refine ⟨m, hm, phase_compose _ _ (bitHalf b) _ _ w hround ?_⟩
  rw [hψ, show (w : ℝ) + bitHalf b + e - bitHalf b - (w : ℝ) = e by ring]
  exact he

end LevelledHE.Lib.SEPairs

end
