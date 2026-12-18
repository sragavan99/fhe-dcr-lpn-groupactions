module

public import LevelledHE.Lib.SEParams.Range
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE Cslib Cslib.Probability
open scoped ENNReal

/-- The mass of a uniform range image is the fiber cardinality divided by the range size. -/
theorem map_uniformRange_apply {β : Type} [DecidableEq β] {m : ℕ} (hm : 0 < m)
    (f : ℕ → β) (b : β) :
    ((uniformRange m).map f) b =
      ((Finset.range m).filter (fun j => f j = b)).card * (m : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.range m)]
  · simp only [← Finset.sum_filter, eq_comm (a := b)]
    calc
      _ = ∑ _j ∈ (Finset.range m).filter (fun j => f j = b), (m : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact (uniformRange_apply hm j).trans
          (ite_eq_left (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · intro j hj
    rw [uniformRange_apply hm, ite_eq_right (fun he => hj (Finset.mem_range.mpr he))]
    split <;> rfl

/-- A power with exponent below the order has the mass of its residue class. -/
theorem power_atom {G : Type} [Group G] [DecidableEq G] (g : G)
    {m j : ℕ} (hm : 0 < m) (hj : j < orderOf g) :
    (((uniformRange m).map (g ^ ·)) (g ^ j)).toReal =
      (((m / orderOf g) + if j < m % orderOf g then 1 else 0 : ℕ) : ℝ) / m := by
  have ho : 0 < orderOf g := by omega
  rw [map_uniformRange_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  simp only [pow_inj_mod]
  change (((Finset.range m).filter (· ≡ j [MOD orderOf g])).card : ℝ) * _ = _
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ ho, Nat.mod_eq_of_lt hj]

private theorem range_powers_zero {G : Type} [Group G] [DecidableEq G] (g : G)
    (ho : 0 < orderOf g) (m : ℕ) {u : G}
    (hu : u ∉ (Finset.range (orderOf g)).image (g ^ ·)) :
    ((uniformRange m).map (g ^ ·)) u = 0 := by
  apply PMF.map_apply_eq_zero_of_forall_ne
  intro j _ he
  exact hu (Finset.mem_image.mpr
    ⟨j % orderOf g, Finset.mem_range.mpr (Nat.mod_lt _ ho), (pow_mod_orderOf g j).trans he⟩)

/-- The excess over the uniform power law comes from exactly the first remainder classes. -/
theorem power_distance {G : Type} [Group G] [DecidableEq G] (g : G)
    {m : ℕ} (hm : 0 < m) (ho : 0 < orderOf g) :
    let o := orderOf g
    let a := (uniformRange m).map (g ^ ·)
    let b := (uniformRange o).map (g ^ ·)
    (∑' u, (a u - b u)).toReal = (m % o : ℕ) * ((o : ℝ) - (m % o : ℕ)) / (o * (m : ℝ)) := by
  let o := orderOf g
  let a := (uniformRange m).map (g ^ ·)
  let b := (uniformRange o).map (g ^ ·)
  let r := m % o
  have hoR : (0 : ℝ) < o := by exact_mod_cast ho
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : r < o := Nat.mod_lt _ ho
  have hdiv : (r : ℝ) + (o : ℝ) * ((m / o : ℕ) : ℝ) = m := by
    exact_mod_cast Nat.mod_add_div m o
  have ha (j : ℕ) (hj : j < o) :
      (a (g ^ j)).toReal = (((m / o + if j < r then 1 else 0 : ℕ) : ℝ)) / m :=
    power_atom g hm hj
  have hb (j : ℕ) (hj : j < o) : (b (g ^ j)).toReal = (o : ℝ)⁻¹ := by
    have h := power_atom g (m := o) ho hj
    change (b (g ^ j)).toReal = (((o / o + if j < o % o then 1 else 0 : ℕ) : ℝ)) / o at h
    rwa [Nat.div_self ho, Nat.mod_self, ite_eq_right (Nat.not_lt_zero _), Nat.add_zero,
      Nat.cast_one, one_div] at h
  have hterm (j : ℕ) (hj : j ∈ Finset.range o) :
      (a (g ^ j) - b (g ^ j)).toReal =
        if j < r then ((o : ℝ) - r) / (o * (m : ℝ)) else 0 := by
    have hj' := Finset.mem_range.mp hj
    by_cases h : j < r
    · rw [ite_eq_left h]
      have hdiff : (a (g ^ j)).toReal - (b (g ^ j)).toReal =
          ((o : ℝ) - r) / (o * (m : ℝ)) := by
        rw [ha j hj', hb j hj', ite_eq_left h, Nat.cast_add, Nat.cast_one]
        field_simp
        linarith only [hdiv]
      have hpos : 0 ≤ ((o : ℝ) - r) / (o * (m : ℝ)) :=
        div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hr.le)) (by positivity)
      rw [ENNReal.toReal_sub_of_le _ (PMF.apply_ne_top _ _), hdiff]
      apply (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      exact sub_nonneg.mp (hdiff.symm ▸ hpos)
    · rw [ite_eq_right h]
      have hle : (a (g ^ j)).toReal ≤ (b (g ^ j)).toReal := by
        rw [ha j hj', hb j hj', ite_eq_right h, Nat.add_zero,
          ← one_div, div_le_div_iff₀ hmR hoR]
        linarith only [hdiv, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      rw [tsub_eq_zero_of_le ((ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)).mp hle), ENNReal.toReal_zero]
  change (∑' u, (a u - b u)).toReal = (r : ℝ) * ((o : ℝ) - r) / (o * (m : ℝ))
  rw [tsum_eq_sum (s := (Finset.range o).image (g ^ ·))]
  · rw [ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ _) tsub_le_self),
      Finset.sum_image (f := fun u => (a u - b u).toReal) (by
        intro i hi j hj hij
        exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hf : (Finset.range o).filter (· < r) = Finset.range r := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun hj => ⟨hj.trans hr, hj⟩⟩
    rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (mul_div_assoc _ _ _).symm
  · intro u hu
    rw [show a u = 0 from range_powers_zero g ho m hu, zero_tsub]

/-- The positive-part sum of two probability distributions is finite and witnesses closeness. -/
theorem closeTo_of_real_excess {α : Type} {a b : PMF α} {d : ℝ}
    (h : (∑' u, (a u - b u)).toReal ≤ d) : CloseTo a b (ENNReal.ofReal d) := by
  have htop : (∑' u, (a u - b u)) ≠ ⊤ := by
    have he : (∑' u, (a u - b u)) ≤ 1 := (tsum_le_tsum fun _ => tsub_le_self).trans_eq a.tsum_coe
    exact ne_top_of_le_ne_top (by simp) he
  exact closeTo_iff_tsum_tsub_le.mpr
    ((ENNReal.le_ofReal_iff_toReal_le htop (ENNReal.toReal_nonneg.trans h)).mpr h)

/-- Zero positive-part mass is equivalent to equality of two laws. -/
theorem eq_of_zero_excess {α : Type} {a b : PMF α}
    (h : (∑' u, (a u - b u)).toReal = 0) : a = b := by
  have hc := closeTo_of_real_excess h.le
  rw [ENNReal.ofReal_zero] at hc
  ext u
  have h₁ := hc {u}
  have h₂ := hc.symm {u}
  simp only [PMF.toOuterMeasure_apply_singleton, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end LevelledHE.Lib.SEParams

end
