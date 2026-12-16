module

public import LevelledHE.Statements.lem_masked_read

/-! Proof of the masked read identity. -/

@[expose] public section

namespace LevelledHE

open scoped Matrix

theorem lem_masked_read : Statements.lem_masked_read := by
  intro r m d hr A f x y ω hy
  let : NeZero r := ⟨hr.ne_zero⟩
  have hread : ω ⬝ᵥ x = ω ⬝ᵥ y - (Aᵀ *ᵥ ω) ⬝ᵥ f := by
    rw [hy, dotProduct_add, ← Matrix.dotProduct_transpose_mulVec A f ω,
      dotProduct_comm f, add_comm, add_sub_cancel_right]
  refine ⟨hread, ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_sum, Int.cast_mul]
  have hterm (j : Fin d) :
      ∑ a ∈ Finset.Ioo 0 r, (-(a : ZMod r) * (Aᵀ *ᵥ ω) j) *
        ((if f j = (a : ZMod r) then (1 : ℤ) else 0) : ZMod r) =
      -((Aᵀ *ᵥ ω) j * f j) := by
    by_cases hzero : f j = 0
    · rw [hzero, mul_zero, neg_zero]
      refine Finset.sum_eq_zero fun a ha => ?_
      obtain ⟨ha0, har⟩ := Finset.mem_Ioo.mp ha
      have hne : (0 : ZMod r) ≠ (a : ZMod r) := by
        intro he
        have hv := congrArg ZMod.val he
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt har] at hv
        omega
      rw [ite_eq_right hne, mul_zero]
    · have hv : (f j).val ∈ Finset.Ioo 0 r :=
        Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun he => hzero ((ZMod.val_eq_zero _).mp he)),
          ZMod.val_lt _⟩
      rw [Finset.sum_eq_single_of_mem (f j).val hv]
      · rw [ZMod.natCast_zmod_val, ite_eq_left rfl, Int.cast_one, mul_one, neg_mul, mul_comm (f j)]
      · intro a ha hne
        have hae : f j ≠ (a : ZMod r) := by
          intro he
          have hv' := congrArg ZMod.val he
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_Ioo.mp ha).2] at hv'
          exact hne hv'.symm
        rw [ite_eq_right hae, mul_zero]
  simp only [apply_ite, Int.cast_one, Int.cast_zero] at hterm ⊢
  simp_rw [hterm, Finset.sum_neg_distrib]
  simpa only [dotProduct, sub_eq_add_neg] using hread

end LevelledHE

end
