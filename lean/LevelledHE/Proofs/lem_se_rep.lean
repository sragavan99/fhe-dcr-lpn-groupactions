module

public import LevelledHE.Statements.lem_se_rep
public import LevelledHE.Proofs.lem_se_admissible
public import LevelledHE.Lib.SEPairs.Representatives

@[expose] public section

namespace LevelledHE

open Lib.SEPairs

private theorem se_rep_of_admissible {π : SE.TransitionParams} (ha : π.Admissible) :
    ∀ N : ℕ, SE.IsKeyModulus π N → ∀ c : SE.Pair, SE.PairInRange N c →
    let b := SE.readBase π N c
    let R (j : Fin (π.ell + 1)) := LevelledHE.representative π.P N (b j)
    -- (a)
    (∀ j,
      let search := LevelledHE.representativeSearch π.P N (b j)
      let offset := LevelledHE.representativeOffset π.P N (b j)
      search.1 = some offset ∧ offset ≤ π.K ∧ search.2 ≤ π.K * (π.K + 1) ∧
        (∀ P ∈ π.P, ¬ P ∣ R j) ∧
        (∀ h < offset, ∃ P ∈ π.P, P ∣ b j + h * N ^ 2)) ∧
    -- (b)
    (∀ j, 1 ≤ R j ∧ R j < (π.K + 1) * N ^ 2 ∧
      (R j : ZMod (N ^ 2)) = (b j : ZMod (N ^ 2))) ∧
    -- (c)
    (∀ z : SE.Var π → Bool,
      let X := SE.representativeProduct π N c z
      let size := SE.TransitionParams.crtProductBound π.ell π.t π.Kstar
      0 < X ∧ X < size ∧ size < π.Q ∧
      (X : ZMod (N ^ 2)) =
        (b 0 : ZMod (N ^ 2)) * (∏ i : SE.Var π, if z i then (b i.succ : ZMod (N ^ 2)) else 1) ∧
      (∀ P ∈ π.P, ¬ P ∣ X)) ∧
    -- (d)
    (∀ (x μ : ℕ), x < 2 ^ π.ell → SE.IsPairPlaintext N x c μ →
      (SE.representativeProduct π N c (SE.truePoint x) : ZMod (N ^ 2)) =
        SE.pairCore N x c ^ π.Q ∧
      SE.pairCore N x c ^ π.Q =
        1 + (N : ZMod (N ^ 2)) * ((π.Q * μ % N : ℕ) : ZMod (N ^ 2))) := by
  intro N hN c _
  let : NeZero (N ^ 2) := ⟨pow_ne_zero _ (keyModulus_pos hN).ne'⟩
  let b := SE.readBase π N c
  let R (j : Fin (π.ell + 1)) := representative π.P N (b j)
  have hsearch (j : Fin (π.ell + 1)) := representativeSearch_se_spec ha hN (b j)
  have hbound (j : Fin (π.ell + 1)) :
      1 ≤ R j ∧ R j < (π.K + 1) * N ^ 2 ∧
        (R j : ZMod (N ^ 2)) = (b j : ZMod (N ^ 2)) := by
    obtain ⟨P, hP⟩ := ha.nonempty_P
    have hpos : 1 ≤ R j := Nat.one_le_iff_ne_zero.mpr fun h => by
      apply (hsearch j).2.2.2.1 P hP
      change P ∣ R j
      rw [h]
      exact dvd_zero P
    refine ⟨hpos, ?_, ?_⟩
    · unfold R representative
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (π.K * N ^ 2) (N ^ 2)]
      exact Nat.add_lt_add_of_lt_of_le (readBase_lt c j) (Nat.mul_le_mul_right _ (hsearch j).2.1)
    · simp only [R, representative, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  have hprod (z : SE.Var π → Bool) :
      let X := SE.representativeProduct π N c z
      let size := SE.TransitionParams.crtProductBound π.ell π.t π.Kstar
      0 < X ∧ X < size ∧ size < π.Q ∧
        (X : ZMod (N ^ 2)) = (b 0 : ZMod (N ^ 2)) *
          (∏ i : SE.Var π, if z i then (b i.succ : ZMod (N ^ 2)) else 1) ∧
        (∀ P ∈ π.P, ¬ P ∣ X) := by
    let f : Fin (π.ell + 1) → ℕ := Fin.cases (R 0) (fun i => if z i then R i.succ else 1)
    have hX : SE.representativeProduct π N c z = ∏ j, f j := by
      rw [Fin.prod_univ_succ]
      rfl
    have hf (j : Fin (π.ell + 1)) : 0 < f j := by
      cases j using Fin.cases with
      | zero => exact (hbound 0).1
      | succ i =>
        change 0 < if z i then R i.succ else 1
        split
        · exact (hbound i.succ).1
        · decide
    refine ⟨hX ▸ Finset.prod_pos (fun i _ => hf i), ?_, ha.Q_gt, ?_, ?_⟩
    · rw [hX, SE.TransitionParams.crtProductBound, SE.TransitionParams.crtExponent,
        mul_comm (π.ell + 1), pow_mul]
      let cap := 2 ^ (4 * π.t + Nat.clog 2 (π.Kstar + 1))
      have hK : π.K ≤ π.Kstar := by
        obtain ⟨P, hP⟩ := ha.nonempty_P
        exact (ha.K_lt_P P hP).le.trans (ha.le_Kstar P hP)
      have hcap : (π.K + 1) * N ^ 2 ≤ cap := by
        rw [show cap = 2 ^ Nat.clog 2 (π.Kstar + 1) * 2 ^ (4 * π.t) by
          rw [← pow_add, add_comm]]
        exact Nat.mul_le_mul ((Nat.succ_le_succ hK).trans (Nat.le_pow_clog (by decide) _))
          (keyModulus_sq_lt hN).le
      have hcap₁ : 1 < cap := (hbound 0).1.trans_lt ((hbound 0).2.1.trans_le hcap)
      have hlt (j : Fin (π.ell + 1)) : f j < cap := by
        cases j using Fin.cases with
        | zero => exact (hbound 0).2.1.trans_le hcap
        | succ i =>
          change (if z i then R i.succ else 1) < cap
          split
          · exact (hbound i.succ).2.1.trans_le hcap
          · exact hcap₁
      calc
        _ < ∏ _j : Fin (π.ell + 1), cap := Finset.prod_lt_prod_of_nonempty₀
          (fun i _ => hf i) (fun i _ => hlt i) ⟨0, Finset.mem_univ _⟩
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · dsimp only [SE.representativeProduct]
      change ((R 0 * ∏ i : SE.Var π, if z i then R i.succ else 1 : ℕ) : ZMod (N ^ 2)) = _
      rw [Nat.cast_mul, (hbound 0).2.2, Nat.cast_prod]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by
        cases hi : z i
        · simp
        · simpa using (hbound i.succ).2.2
    · intro P hP hd
      let : Fact P.Prime := ⟨ha.prime_P P hP⟩
      rw [hX] at hd
      have hz := (ZMod.natCast_eq_zero_iff (∏ j, f j) P).mpr hd
      rw [Nat.cast_prod] at hz
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
      cases j using Fin.cases with
      | zero => exact (hsearch 0).2.2.2.1 P hP ((ZMod.natCast_eq_zero_iff _ P).mp hj)
      | succ i =>
        change ((if z i then R i.succ else 1 : ℕ) : ZMod P) = 0 at hj
        split at hj
        · exact (hsearch i.succ).2.2.2.1 P hP ((ZMod.natCast_eq_zero_iff _ P).mp hj)
        · simp at hj
  refine ⟨hsearch, hbound, hprod, ?_⟩
  intro x μ hx hμ
  refine ⟨(hprod (SE.truePoint x)).2.2.2.1.trans (readBase_product_cast c hx), ?_⟩
  let F : ZMod (N ^ 2) := 1 + (N : ZMod (N ^ 2))
  have hpow : F ^ (π.Q * μ % N) = F ^ (π.Q * μ) := by
    have hord : orderOf F = N := ZMod.orderOf_one_add_natCast (keyModulus_pos hN)
    simpa only [hord] using pow_mod_orderOf F (π.Q * μ)
  rw [hμ.2.2, ← pow_mul, mul_comm μ π.Q]
  change F ^ (π.Q * μ) = _
  rw [← hpow]
  simp only [F, ZMod.one_add_natCast_pow, mul_comm]

theorem lem_se_rep : Statements.lem_se_rep := by
  intro lam tests
  exact @se_rep_of_admissible (SE.params lam).toTransitionParams
    (((lem_se_admissible lam (lam_pos_of_tests tests)).2.2 tests).1)

end LevelledHE

end
