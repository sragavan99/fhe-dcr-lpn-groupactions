module

public import LevelledHE.Defs.Transition
import Mathlib.FieldTheory.Finite.Basic

/-! The discrete logarithms used by the transition checksum. -/

@[expose] public section

namespace LevelledHE.Lib.Checksum

/-- The least generator is a positive representative of an element of order `P - 1`. -/
theorem leastGenerator_spec {P : ℕ} (hP : P.Prime) :
    0 < leastGenerator P ∧ leastGenerator P < P ∧
      orderOf (leastGenerator P : ZMod P) = P - 1 := by
  classical
  have : Fact P.Prime := ⟨hP⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod P)ˣ)
  have hex : ∃ a : ℕ, 0 < a ∧ a < P ∧ orderOf (a : ZMod P) = P - 1 := by
    refine ⟨(g : ZMod P).val, ?_, ZMod.val_lt _, ?_⟩
    · exact Nat.pos_of_ne_zero fun h => g.ne_zero ((ZMod.val_eq_zero _).mp h)
    · rw [ZMod.natCast_zmod_val, orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [leastGenerator, dite_eq_left hex]
  exact Nat.find_spec hex

/-- The checksum logarithm is at most `P - 2`, including at multiples of `P`. -/
theorem dlog_le_sub_two {P : ℕ} (a : ℕ) : dlog P a ≤ P - 2 := by
  classical
  unfold dlog
  split_ifs with h
  · have := (Nat.find_spec h).1
    omega
  · exact Nat.zero_le _

/-- Exponentiating the checksum logarithm recovers each nonzero residue. -/
theorem pow_dlog_eq {P a : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) :
    (leastGenerator P : ZMod P) ^ dlog P a = (a : ZMod P) := by
  classical
  have : Fact P.Prime := ⟨hP⟩
  obtain ⟨hgpos, hglt, hgorder⟩ := leastGenerator_spec hP
  have hg : (leastGenerator P : ZMod P) ≠ 0 := fun h =>
    hglt.not_ge (Nat.le_of_dvd hgpos ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let g := Units.mk0 (leastGenerator P : ZMod P) hg
  let u := Units.mk0 (a : ZMod P) (fun h => ha ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have horder : orderOf g = P - 1 := (orderOf_units (y := g)).symm.trans hgorder
  have htop : Subgroup.zpowers g = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers, horder, Nat.card_eq_fintype_card, ZMod.card_units]
  have hu : u ∈ Submonoid.powers g := by
    rw [mem_powers_iff_mem_zpowers, htop]
    exact Subgroup.mem_top u
  rw [mem_powers_iff_mem_range_orderOf, Finset.mem_image] at hu
  obtain ⟨e, he, heu⟩ := hu
  have hex : ∃ e, e < P - 1 ∧ (leastGenerator P : ZMod P) ^ e = (a : ZMod P) ∧ ¬ P ∣ a := by
    rw [Finset.mem_range, horder] at he
    exact ⟨e, he, ((Units.val_pow_eq_pow_val g e).symm.trans
      (congrArg (fun z : (ZMod P)ˣ => (z : ZMod P)) heu)), ha⟩
  rw [dlog, dite_eq_left hex]
  exact (Nat.find_spec hex).2.1

end LevelledHE.Lib.Checksum

end
