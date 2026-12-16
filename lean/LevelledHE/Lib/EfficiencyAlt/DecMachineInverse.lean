module

public import Mathlib.Data.ZMod.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd

/-! The extended Euclidean loop used to compute the exact `ZMod` inverse on Dec inputs. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Turing.MultiTapeTM.BinaryGcd

private theorem cast_modInvNext {m : ℕ} (hm : 0 < m) (q a b : ℕ) :
    (modInvNext m q a b : ZMod m) = (a : ZMod m) - (q : ZMod m) * (b : ZMod m) := by
  have hsub : (q * b) % m ≤ a + m :=
    (Nat.mod_lt _ hm).le.trans (Nat.le_add_left m a)
  simp only [modInvNext, ZMod.natCast_mod, Nat.cast_sub hsub,
    Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_mul]

private theorem cast_modInvCoeff0_eq_xgcdAux {m : ℕ} (hm : 0 < m)
    (n : ℕ) (s : (ℕ × ℕ) × (ℕ × ℕ)) (a b c d : ℤ)
    (ha : (a : ZMod m) = (s.2.1 : ZMod m)) (hb : (b : ZMod m) = (s.2.2 : ZMod m))
    (hhalt : ((modInvStep m)^[n] s).1.2 = 0) :
    (((modInvStep m)^[n] s).2.1 : ZMod m) =
      ((Nat.xgcdAux s.1.2 b d s.1.1 a c).2.1 : ZMod m) := by
  induction n generalizing s a b c d with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hhalt ⊢
    rw [hhalt, Nat.xgcd_zero_left]
    exact ha.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hhalt ⊢
    by_cases hs : s.1.2 = 0
    · have hstep : modInvStep m s = s := by simp only [modInvStep, modInvRem1, ite_eq_left hs]
      rw [hstep] at hhalt ⊢
      exact ih s a b c d ha hb hhalt
    · have hstep : modInvStep m s =
          ((s.1.2, s.1.1 % s.1.2), (s.2.2, modInvNext m (s.1.1 / s.1.2) s.2.1 s.2.2)) := by
        simp only [modInvStep, modInvRem0, modInvRem1, modInvCoeff0, modInvCoeff1, ite_eq_right hs]
      rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero hs)]
      refine (ih (modInvStep m s) b (a - (s.1.1 / s.1.2 : ℕ) * b)
        d (c - (s.1.1 / s.1.2 : ℕ) * d) ?_ ?_ hhalt).trans ?_
      · rw [hstep]
        exact hb
      · simp only [hstep, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ha, hb, cast_modInvNext hm]
      · simp only [hstep, Int.natCast_ediv]

private theorem fst_iterate_modInvStep (m : ℕ) (s : (ℕ × ℕ) × (ℕ × ℕ)) (n : ℕ) :
    ((modInvStep m)^[n] s).1 = gcdStep^[n] s.1 := by
  refine (show Function.Semiconj Prod.fst (modInvStep m) gcdStep from fun u => ?_).iterate_right n s
  by_cases hu : u.1.2 = 0
  · simp only [modInvStep, modInvRem1, gcdStep, ite_eq_left hu]
  · simp only [modInvStep, modInvRem0, modInvRem1, gcdStep, ite_eq_right hu]

/-- Reducing the argument before the unsigned Euclidean loop gives the exact inverse used by
`ZMod` for every positive modulus, including when the residue is not a unit. -/
theorem modInv_mod_eq_zmod_inv_val (a : ℕ) {m : ℕ} (hm : 0 < m) :
    modInv (a % m) m = ((a : ZMod m)⁻¹).val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have : NeZero (m + 1) := ⟨hm.ne'⟩
  let r := a % (m + 1)
  let s := modInvInit r (m + 1)
  let n := gcdCount (m + 1, r)
  have hhalt : ((modInvStep (m + 1))^[n] s).1.2 = 0 := by
    rw [fst_iterate_modInvStep]
    change (gcdStep^[gcdCount (m + 1, r)] (m + 1, r)).2 = 0
    rw [iterate_gcdStep_eq]
  have hzero : ((0 : ℤ) : ZMod (m + 1)) = (s.2.1 : ZMod (m + 1)) := by
    simp only [s, modInvInit, Int.cast_zero, Nat.cast_zero]
  have hone : ((1 : ℤ) : ZMod (m + 1)) = (s.2.2 : ZMod (m + 1)) := by
    simp only [s, modInvInit, Int.cast_one]
    split
    · rename_i h
      have h1 : m + 1 = 1 := by omega
      rw [Nat.cast_zero, ZMod.one_eq_zero_iff.mpr h1]
    · rw [Nat.cast_one]
  have hcast := cast_modInvCoeff0_eq_xgcdAux hm n s 0 1 1 0 hzero hone hhalt
  have hinv : ((a : ZMod (m + 1))⁻¹) = ((Nat.gcdA r (m + 1) : ℤ) : ZMod (m + 1)) := by
    change ((Nat.gcdA (a : ZMod (m + 1)).val (m + 1) : ℤ) : ZMod (m + 1)) = _
    rw [ZMod.val_natCast]
  have hi : (modInv r (m + 1) : ZMod (m + 1)) = ((Nat.gcdA r (m + 1) : ℤ) : ZMod (m + 1)) := by
    rw [modInv]
    exact hcast
  rw [hinv, ← hi, ZMod.val_natCast_of_lt (modInv_lt hm)]

end LevelledHE.Lib.EfficiencyAlt

end
