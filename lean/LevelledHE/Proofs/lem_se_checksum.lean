module

public import LevelledHE.Statements.lem_se_checksum
public import LevelledHE.Proofs.lem_se_admissible
public import LevelledHE.Lib.SEPairs.Representatives
public import LevelledHE.Lib.Checksum.DiscreteLog

@[expose] public section

namespace LevelledHE

open Lib.Checksum Lib.TransitionAlt Lib.SEPairs

/-- Part I's CRT table identity depends on the first prime set only. -/
private theorem se_tab_eq {π : SE.TransitionParams} (N P s : ℕ) (hP : 0 < P) :
    SE.tab π N P s =
      (((((leastGenerator P : ZMod P) ^ s) * ((π.Q / P : ℕ) : ZMod P)⁻¹).val :
        ZMod (N ^ 2)) * ((P : ZMod (N ^ 2))⁻¹)).val := by
  let old : LevelledHE.TransitionParams := {
    t := π.t
    Kstar := π.Kstar
    T := π.T
    w := fun _ => π.ell
    P := π.P
    R := π.R
    d := fun _ => π.d
    W := π.W }
  exact tabNat_eq old N P s hP

private theorem se_checksum_of_admissible {π : SE.TransitionParams} (ha : π.Admissible)
    (N : ℕ) (hN : SE.IsKeyModulus π N) (c : SE.Pair) (P : ℕ) (hP : P ∈ π.P)
    (z : SE.Var π → Bool) :
    let X := SE.representativeProduct π N c z
    let S := SE.checksum π N c P z
    S ≤ (π.ell + 1) * (P - 2) ∧ (π.ell + 1) * (P - 2) ≤ π.T ∧
      (leastGenerator P : ZMod P) ^ S = (X : ZMod P) ∧
      SE.tab π N P S =
        ((((X : ZMod P) * ((π.Q / P : ℕ) : ZMod P)⁻¹).val : ZMod (N ^ 2)) *
          ((P : ZMod (N ^ 2))⁻¹)).val := by
  intro X S
  let R (j : Fin (π.ell + 1)) := representative π.P N (SE.readBase π N c j)
  let w := SE.checksumWeights π N c P
  have hp := ha.prime_P P hP
  have hw (j : Fin (π.ell + 1)) : w j ≤ P - 2 := by
    change dlogNat P (R j) ≤ P - 2
    rw [dlogNat_eq]
    exact dlog_le_sub_two _
  have hpow (j : Fin (π.ell + 1)) : (leastGenerator P : ZMod P) ^ w j = (R j : ZMod P) := by
    change (leastGenerator P : ZMod P) ^ dlogNat P (R j) = (R j : ZMod P)
    rw [dlogNat_eq]
    exact pow_dlog_eq hp ((representativeSearch_se_spec ha hN (SE.readBase π N c j)).2.2.2.1 P hP)
  have hS : S ≤ (π.ell + 1) * (P - 2) := by
    calc
      S ≤ (P - 2) + ∑ _i : SE.Var π, (P - 2) :=
        Nat.add_le_add (hw 0) (Finset.sum_le_sum fun i _ => by
          cases z i
          · exact Nat.zero_le _
          · exact hw i.succ)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hX : (leastGenerator P : ZMod P) ^ S = (X : ZMod P) := by
    change _ ^ (w 0 + ∑ i : SE.Var π, if z i then w i.succ else 0) =
      ((R 0 * ∏ i : SE.Var π, if z i then R i.succ else 1 : ℕ) : ZMod P)
    rw [pow_add, hpow, ← Finset.prod_pow_eq_pow_sum, Nat.cast_mul, Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    cases hi : z i
    · simp
    · simpa only [hi, ite_true] using hpow i.succ
  exact ⟨hS, ha.T_ge P hP, hX, (se_tab_eq N P S hp.pos).trans (by rw [hX])⟩

theorem lem_se_checksum : Statements.lem_se_checksum := by
  intro lam tests
  exact fun N hN c _ P hp z => @se_checksum_of_admissible (SE.params lam).toTransitionParams
    (((lem_se_admissible lam (lam_pos_of_tests tests)).2.2 tests).1) N hN c P hp z

end LevelledHE

end
