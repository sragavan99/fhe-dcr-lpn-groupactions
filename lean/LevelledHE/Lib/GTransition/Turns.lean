module

public import LevelledHE.Defs.G.TransitionLaws
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace LevelledHE.Lib.GTransition

open P2 G
open scoped BigOperators

/-- Equal real turns in the unit circle differ by an integral number of turns. -/
theorem coe_turn_eq_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = y ↔ ∃ winding : ℤ, x = y + (winding : ℝ) := by
  have h : (x : AddCircle (1 : ℝ)) = y ↔ x - y ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem
  rw [h, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr (fun winding => ?_)
  rw [zsmul_eq_mul, mul_one]
  constructor <;> intro h <;> linarith only [h]

private theorem groupTurns_zero {order : ℕ} : groupTurns (0 : ZMod order) = 0 := by
  simp [groupTurns]

/-- A representative of a residue computes the same turns up to its Euclidean quotient. -/
theorem groupTurns_intCast {order : ℕ} [NeZero order] (z : ℤ) :
    (z : ℝ) / (order : ℝ) = groupTurns (z : ZMod order) + (↑(z / (order : ℤ)) : ℝ) := by
  have hz := ZMod.val_intCast (n := order) z
  have h : (((z : ZMod order).val : ℕ) : ℤ) + (order : ℤ) * (z / (order : ℤ)) = z := by
    rw [hz, Int.emod_add_mul_ediv]
  have hR : ((z : ZMod order).val : ℝ) + (order : ℝ) * (↑(z / (order : ℤ)) : ℝ) = (z : ℝ) := by
    exact_mod_cast h
  unfold groupTurns
  have ho : (order : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne order)
  field_simp
  linarith only [hR]

/-- The residue group's additive homomorphism into turns modulo one. -/
noncomputable def turnsHom (order : ℕ) [NeZero order] : ZMod order →+ AddCircle (1 : ℝ) where
  toFun x := (groupTurns x : AddCircle (1 : ℝ))
  map_zero' := by rw [groupTurns_zero]; rfl
  map_add' a b := by
    rw [← AddCircle.coe_add]
    symm
    rw [coe_turn_eq_iff]
    let z : ℤ := (a.val : ℤ) + b.val
    have hz : (z : ZMod order) = a + b := by
      simp [z, ZMod.natCast_val, ZMod.cast_id]
    refine ⟨z / (order : ℤ), ?_⟩
    rw [← hz, ← groupTurns_intCast]
    unfold groupTurns
    push_cast [z]
    ring

private theorem coe_turn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : AddCircle (1 : ℝ)) = ∑ i ∈ s, (f i : AddCircle (1 : ℝ)) :=
  map_sum (QuotientAddGroup.mk' _) f s

private theorem turn_signed {order : ℕ} [NeZero order] (x : ZMod order) (z : Bool) :
    ((fusionSign z (groupTurns x) : ℝ) : AddCircle (1 : ℝ)) = turnsHom order (fusionSign z x) := by
  cases z
  · rfl
  · change ((-groupTurns x : ℝ) : AddCircle (1 : ℝ)) = turnsHom order (-x)
    rw [AddCircle.coe_neg, map_neg]
    rfl

/-- Summing the term-specific running labels gives the header accumulated by all fusions. -/
theorem sum_phaseRunningSum {order m fusions : ℕ} (terms : Fin fusions → Fin m)
    (labels : Fin fusions → ZMod order) (signs : List Bool) :
    (∑ k : Fin m, phaseRunningSum terms labels signs k) =
      ∑ i : Fin fusions, fusionSign (signs[i.val]?.getD false) (labels i) := by
  unfold phaseRunningSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  simp

/-- The signed sum of fused phase angles gives the actor part of the header and the bit-weighted
running sums modulo an integer. -/
theorem phase_sum_decompose {order m fusions : ℕ} [NeZero order] (a : ZMod order)
    (bits : Fin m → Bool) (terms : Fin fusions → Fin m)
    (labels : Fin fusions → ZMod order) (signs : List Bool) :
    let signed := fun i : Fin fusions => fusionSign (signs[i.val]?.getD false) (labels i)
    let φ := ∑ i : Fin fusions, fusionSign (signs[i.val]?.getD false)
      (groupTurns (labels i * (a + (bitNat (bits (terms i)) : ZMod order))))
    let sums := phaseRunningSum terms labels signs
    ∃ winding : ℤ, φ = groupTurns ((∑ i, signed i) * a) +
      (∑ k : Fin m, groupTurns ((bitNat (bits k) : ZMod order) * sums k)) + winding := by
  dsimp only
  apply (coe_turn_eq_iff _ _).mp
  rw [coe_turn_sum, AddCircle.coe_add, coe_turn_sum]
  simp only [turn_signed]
  change (∑ i : Fin fusions, turnsHom order (fusionSign (signs[i.val]?.getD false)
    (labels i * (a + (bitNat (bits (terms i)) : ZMod order))))) =
    turnsHom order ((∑ i : Fin fusions, fusionSign (signs[i.val]?.getD false) (labels i)) * a) +
    (∑ k : Fin m, turnsHom order ((bitNat (bits k) : ZMod order) * phaseRunningSum terms labels signs k))
  simp only [← map_sum, ← map_add]
  congr 1
  let signed := fun i : Fin fusions => fusionSign (signs[i.val]?.getD false) (labels i)
  have pull (z : Bool) (x y : ZMod order) : fusionSign z (x * y) = fusionSign z x * y := by
    cases z <;> simp [fusionSign]
  simp only [pull]
  change (∑ i : Fin fusions, signed i * (a + (bitNat (bits (terms i)) : ZMod order))) = _
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  simp only [phaseRunningSum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  simp [signed, mul_comm]

/-- The exact circular filter allows a signed error of the indicated width after choosing
an integral winding. -/
theorem phaseFilter_error {order : ℕ} [NeZero order] {J : ℕ} (hJ : 1 ≤ J)
    (x : ZMod order) (q : ℚ) (h : phaseFilter J x q = true) :
    ∃ (ζ : ℝ) (winding : ℤ), |ζ| ≤ phaseFilterWidth J order ∧
      groupTurns x = (q : ℝ) + ζ + winding := by
  let scale : ℕ := order * q.den
  let z : ℤ := (q.den : ℤ) * x.val - (order : ℤ) * q.num
  let r : ℕ := LevelledHE.res z scale
  have hs : 0 < scale := Nat.mul_pos (NeZero.pos order) q.den_pos
  have hsI : 0 < (scale : ℤ) := by exact_mod_cast hs
  have hsR : 0 < (scale : ℝ) := by exact_mod_cast hs
  have ho : (0 : ℝ) < order := by exact_mod_cast NeZero.pos order
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hJR : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have rI : (r : ℤ) = z % (scale : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hsI.ne')
  have r_lt : r < scale := by exact_mod_cast (rI ▸ Int.emod_lt_of_pos z hsI)
  have hmodI : (r : ℤ) + (scale : ℤ) * (z / (scale : ℤ)) = z := by
    rw [rI, Int.emod_add_mul_ediv]
  have hmod : (r : ℝ) + (scale : ℝ) * (↑(z / (scale : ℤ)) : ℝ) = (z : ℝ) := by
    exact_mod_cast hmodI
  have hturn : groupTurns x = (q : ℝ) + (r : ℝ) / scale + (↑(z / (scale : ℤ)) : ℝ) := by
    rw [Rat.cast_def, groupTurns]
    have hscale : (scale : ℝ) = (order : ℝ) * q.den := by simp [scale]
    rw [hscale] at hmod ⊢
    simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hmod
    field_simp
    linarith only [hmod]
  have hfilter : 2 ^ 14 * J * min r (scale - r) ≤ scale + 2 ^ 14 * J * q.den := by
    simpa only [phaseFilter, decide_eq_true_eq] using h
  have hfR : (2 : ℝ) ^ 14 * J * min (r : ℝ) ((scale : ℝ) - r) ≤
      (scale : ℝ) + (2 : ℝ) ^ 14 * J * q.den := by
    have hR : (2 : ℝ) ^ 14 * J * ((min r (scale - r) : ℕ) : ℝ) ≤
        (scale : ℝ) + (2 : ℝ) ^ 14 * J * q.den := by exact_mod_cast hfilter
    simpa only [Nat.cast_min, Nat.cast_sub r_lt.le] using hR
  have hbound : min (r : ℝ) ((scale : ℝ) - r) / scale ≤ phaseFilterWidth J order := by
    have hscale : (scale : ℝ) = (order : ℝ) * q.den := by simp [scale]
    rw [phaseFilterWidth, div_le_iff₀ hsR]
    have hp : 0 < (2 : ℝ) ^ 14 * J := by positivity
    apply le_of_mul_le_mul_right _ hp
    have ht : (1 / ((2 : ℝ) ^ 14 * J) + 1 / (order : ℝ)) * (scale : ℝ) * ((2 : ℝ) ^ 14 * J) =
        (scale : ℝ) + (2 : ℝ) ^ 14 * J * q.den := by
      rw [hscale]
      field_simp
    rw [ht]
    simpa only [mul_comm (min (r : ℝ) ((scale : ℝ) - r))] using hfR
  by_cases hr : (r : ℝ) ≤ (scale : ℝ) - r
  · refine ⟨(r : ℝ) / scale, z / (scale : ℤ), ?_, hturn⟩
    rwa [min_eq_left hr, ← abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hsR.le)] at hbound
  · have hr' : (scale : ℝ) - r ≤ r := le_of_lt (lt_of_not_ge hr)
    have hnonneg : 0 ≤ (scale : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast r_lt.le)
    refine ⟨-(((scale : ℝ) - r) / scale), z / (scale : ℤ) + 1, ?_, ?_⟩
    · rwa [abs_neg, abs_of_nonneg (div_nonneg hnonneg hsR.le), ← min_eq_right hr']
    · rw [hturn, Int.cast_add, Int.cast_one]
      field_simp
      ring

/-- The completed terms' filter bounds add after weighting by the hidden bits. -/
theorem phase_completed {order m J : ℕ} [NeZero order] (hJ : 1 ≤ J)
    (coefficients : Fin m → ℚ) (bits : Fin m → Bool) (sums : Fin m → ZMod order)
    (complete : ∀ k, if coefficients k = 0 then sums k = 0 else phaseFilter J (sums k) (coefficients k)) :
    ∃ (ζ : ℝ) (winding : ℤ), |ζ| ≤ (m : ℝ) * phaseFilterWidth J order ∧
      (∑ k : Fin m, groupTurns ((bitNat (bits k) : ZMod order) * sums k)) =
        phaseTarget coefficients bits + ζ + winding := by
  classical
  have hwidth : 0 ≤ phaseFilterWidth J order := by unfold phaseFilterWidth; positivity
  have hterm (k : Fin m) : ∃ (ζ : ℝ) (winding : ℤ), |ζ| ≤ phaseFilterWidth J order ∧
      groupTurns ((bitNat (bits k) : ZMod order) * sums k) =
        (coefficients k : ℝ) * (bitNat (bits k) : ℝ) + ζ + winding := by
    cases hbit : bits k
    · exact ⟨0, 0, by simpa using hwidth, by simp [bitNat, groupTurns_zero]⟩
    · by_cases hq : coefficients k = 0
      · have hs : sums k = 0 := by simpa only [hq, ite_true] using complete k
        exact ⟨0, 0, by simpa using hwidth, by simp [hq, hs, groupTurns_zero]⟩
      · have hfilter : phaseFilter J (sums k) (coefficients k) = true := by
          simpa only [hq, ite_false] using complete k
        simpa only [hbit, bitNat, ite_true, Nat.cast_one, one_mul, mul_one] using
          phaseFilter_error hJ (sums k) (coefficients k) hfilter
  choose errors windings hb heq using hterm
  refine ⟨∑ k, errors k, ∑ k, windings k, ?_, ?_⟩
  · calc
      _ ≤ ∑ k : Fin m, |errors k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, phaseFilterWidth J order := Finset.sum_le_sum fun k _ => hb k
      _ = _ := by rw [Finset.sum_const]; simp [nsmul_eq_mul]
  · simp_rw [heq, Finset.sum_add_distrib]
    simp only [phaseTarget, Int.cast_sum]

end LevelledHE.Lib.GTransition

end
