module

public import LevelledHE.Defs.SE.Samplers
public import LevelledHE.Defs.SE.Assumptions
public import LevelledHE.Lib.Samplers.Field
public import LevelledHE.Lib.Samplers.Unit

@[expose] public section

namespace LevelledHE.Lib.SEParams

open Cslib Cslib.Probability
open scoped ENNReal

/-- Point masses of a nonempty exact natural range. -/
theorem uniformRange_apply {m : ℕ} (hm : 0 < m) (a : ℕ) :
    SE.uniformRange m a = if a < m then (m : ℝ≥0∞)⁻¹ else 0 := by
  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  rw [SE.uniformRange, dite_eq_left hne, PMF.uniformOfFinset_apply]
  simp only [Finset.card_range, Finset.mem_range]

/-- The Part I field sampler's lower success bound uses only a range of size at least two. -/
theorem range_success_gt (t m : ℕ) (hm : 2 ≤ m) :
    1 / 2 < (SE.SamplerRequest.range t m).sampler.successProb := by
  change 1 / 2 < (SamplerRequest.field t m).sampler.successProb
  rw [Lib.Samplers.successProb_field, ENNReal.lt_div_iff_mul_lt (Or.inl (by simp)) (Or.inl (by simp))]
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
  have hk : Nat.clog 2 m = (Nat.clog 2 m).pred + 1 :=
    (Nat.succ_pred_eq_of_pos hpos).symm
  nth_rw 1 [hk]
  rw [pow_succ', ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
  exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m)

/-- The Part I field sampler's cap and exact law extend to all nontrivial natural ranges. -/
theorem range_sampler (t m : ℕ) (ht : 64 ≤ t) (hm : 2 ≤ m) :
    let s := (SE.SamplerRequest.range t m).sampler
    s.exhaustion < ((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹ ∧
    (∀ a : ℕ, ProbComp.eval s.run (some a) =
      (1 - s.exhaustion) * SE.uniformRange m a) ∧
    SE.DrawComp.exactEval (SE.drawRange t m) = SE.uniformRange m := by
  let s := (SE.SamplerRequest.range t m).sampler
  have hs := range_success_gt t m hm
  have hs_le : s.successProb ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  have hes : s.exhaustion < ((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹ := by
    have hf : 1 - s.successProb < (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top (by simp) hs_le) hs_le]
      have hh : (1 : ℝ≥0∞) = 2⁻¹ + 1 / 2 := by
        simpa only [one_div] using (ENNReal.add_halves 1).symm
      rw [hh]
      exact ENNReal.add_lt_add_left (by simp) hs
    rw [Lib.Samplers.exhaustion_eq s, show s.cap = t ^ 2 from rfl, ENNReal.inv_pow]
    exact (ENNReal.pow_lt_pow_left_iff (by positivity : t ^ 2 ≠ 0)).mpr hf
  have hmpos : 0 < m := by omega
  refine ⟨hes, fun a => ?_, ?_⟩
  · have hne : s.successProb ≠ 0 := (lt_of_le_of_lt zero_le hs).ne'
    rw [Lib.Samplers.eval_run_some s hne, uniformRange_apply hmpos,
      show s.exact (some a) = _ from Sanity.Samplers.exact_field t m hmpos a]
  · rw [SE.drawRange, ite_eq_right (by omega : ¬m ≤ 1)]
    have h : SE.DrawComp.exactEval (SE.DrawComp.ofPartI (drawField t m)) =
        DrawComp.exactEval (drawField t m) := rfl
    rw [h]
    unfold DrawComp.exactEval exactRun drawField
    rw [OracleComp.evalWith_bind, OracleComp.evalWith_query]
    change (s.exact.map (fun o => o.getD 0)) = SE.uniformRange m
    ext a
    rw [PMF.map_apply_eq_of_unique s.exact (a₀ := some a)
      (f := fun o : Option ℕ => o.getD 0) (b := a) rfl]
    · exact (Sanity.Samplers.exact_field t m hmpos a).trans (uniformRange_apply hmpos a).symm
    · intro o ho he
      cases o with
      | some z => cases he; rfl
      | none =>
        exact False.elim
          ((PMF.mem_support_iff _ _).mp ho (Sanity.Samplers.exact_field_none t m hmpos))

end LevelledHE.Lib.SEParams

end
