module

public import LevelledHE.Lib.SEPairs.DecryptionPolynomial
public import LevelledHE.Lib.SEPairs.Algebra
public import LevelledHE.Proofs.lem_crt_identity
public import LevelledHE.Proofs.lem_se_checksum
public import LevelledHE.Proofs.lem_se_rep

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open scoped BigOperators

private theorem inverse_factor {Q P m : ℕ} (hPQ : P ∣ Q)
    (hP : P.Coprime m) (hQ : Q.Coprime m) :
    (Q : ZMod m)⁻¹ * ((Q / P : ℕ) : ZMod m) = (P : ZMod m)⁻¹ := by
  have hfactor : ((Q / P : ℕ) : ZMod m) * (P : ZMod m) = (Q : ZMod m) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hPQ]
  calc
    _ = (Q : ZMod m)⁻¹ * ((Q / P : ℕ) : ZMod m) * ((P : ZMod m) * (P : ZMod m)⁻¹) := by
      rw [ZMod.coe_mul_inv_eq_one _ hP, mul_one]
    _ = ((Q : ZMod m)⁻¹ * (((Q / P : ℕ) : ZMod m) * P)) * (P : ZMod m)⁻¹ := by ring
    _ = _ := by rw [hfactor, mul_comm (Q : ZMod m)⁻¹, ZMod.coe_mul_inv_eq_one _ hQ, one_mul]

private theorem scale_modulus (N n : ℕ) :
    (N : ZMod (N ^ 2)) * ((n % N : ℕ) : ZMod (N ^ 2)) = (N : ZMod (N ^ 2)) * n := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, pow_two]
  exact (Nat.mod_modEq n N).mul_left' N

/-- Bound the winding of an integer known modulo the squared modulus, using the interval
estimate of Part I's `Lib.Transition.bounded_lift_of_table_eval`. -/
private theorem winding_of_cast {N K μ : ℕ} {v k : ℤ}
    (hN : 0 < N) (hμ : μ < N) (hk : 0 ≤ k ∧ k < K)
    (hv : -(N : ℤ) ^ 2 ≤ v ∧ v ≤ (K : ℤ) * (N : ℤ) ^ 2)
    (hmod : (v : ZMod (N ^ 2)) = (((N : ℤ) * μ + k : ℤ) : ZMod (N ^ 2))) :
    ∃ l : ℤ, |l| ≤ (K : ℤ) + 2 ∧ v = (N : ℤ) * μ + k + l * (N : ℤ) ^ 2 := by
  let D : ℤ := (N : ℤ) ^ 2
  have hD : 1 ≤ D := by
    have h : 0 < (N : ℤ) := by exact_mod_cast hN
    have : 0 < D := by dsimp [D]; positivity
    omega
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod.symm
  rw [Nat.cast_pow] at hl
  change v - ((N : ℤ) * μ + k) = D * l at hl
  have hbase : 0 ≤ (N : ℤ) * μ := by positivity
  have hbase' : (N : ℤ) * μ ≤ D := by
    rw [show D = (N : ℤ) * N by simp [D, pow_two]]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hμ.le) (Int.natCast_nonneg _)
  have hKD : (K : ℤ) ≤ K * D := by
    simpa using mul_le_mul_of_nonneg_left hD (Int.natCast_nonneg K)
  obtain ⟨hmin, hmax⟩ := hv
  change -D ≤ v at hmin
  change v ≤ (K : ℤ) * D at hmax
  have hupper : l ≤ (K : ℤ) :=
    le_of_mul_le_mul_left (by linarith [mul_comm D (K : ℤ)]) (by omega : 0 < D)
  have hlower : -((K : ℤ) + 2) ≤ l := le_of_mul_le_mul_left
    (show D * (-((K : ℤ) + 2)) ≤ D * l by
      rw [mul_neg, mul_add, mul_comm D (K : ℤ), mul_comm D 2]
      linarith [hk.2]) (by omega)
  refine ⟨l, abs_le.mpr ⟨hlower, by omega⟩, ?_⟩
  change v = (N : ℤ) * μ + k + l * D
  linarith [mul_comm l D]

set_option maxHeartbeats 500000 in
/-- The affine checksum table gives the same scaled CRT carry as
Part I's `Lib.Transition.bounded_lift_of_table_eval`. -/
theorem decPoly_bounded_lift (lam : ℕ) (tests : SE.SetupTests lam)
    (pub : SE.TransitionPublic (SE.params lam).toTransitionParams)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams pub.N) (c : SE.Pair)
    (hc : SE.PairInRange pub.N c) (coins : SE.DecCoins (SE.params lam).toTransitionParams)
    (x μ : ℕ) (hx : x < 2 ^ (SE.params lam).ell) (hμ : SE.IsPairPlaintext pub.N x c μ)
    (hgood : ∀ (P : (SE.params lam).toTransitionParams.P)
      (r : (SE.params lam).toTransitionParams.R), SE.IntervalEvent x r (SE.decRead pub c P r coins)) :
    let π := (SE.params lam).toTransitionParams
    ∃ k l : ℤ, 0 ≤ k ∧ k < (π.K : ℤ) ∧ |l| ≤ (π.K : ℤ) + 2 ∧
      SE.decPolyValue pub c coins (SE.truePoint x) =
        (pub.N : ℤ) * μ + k + l * (pub.N : ℤ) ^ 2 := by
  classical
  let π := (SE.params lam).toTransitionParams
  let N := pub.N
  let z : SE.Var π → Bool := SE.truePoint x
  let X := SE.representativeProduct π N c z
  let A (P : ℕ) := ((X : ZMod P) * ((π.Q / P : ℕ) : ZMod P)⁻¹).val
  let S (P : ℕ) := SE.checksum π N c P z
  let v := SE.decPolyValue pub c coins z
  have hpos : 0 < N := keyModulus_pos hN
  let : NeZero N := ⟨hpos.ne'⟩
  let : NeZero (N ^ 2) := ⟨pow_ne_zero _ hpos.ne'⟩
  have ha : π.Admissible := ((lem_se_admissible lam (lam_pos_of_tests tests)).2.2 tests).1
  have hQcop : π.Q.Coprime (N ^ 2) := hN.2.2.2.symm.pow_right _
  have hPQ (P : ℕ) (hP : P ∈ π.P) : P ∣ π.Q := Finset.dvd_prod_of_mem id hP
  have hPcop (P : ℕ) (hP : P ∈ π.P) : P.Coprime (N ^ 2) :=
    hQcop.coprime_dvd_left (hPQ P hP)
  obtain ⟨_, _, hrep, hplain⟩ := lem_se_rep lam tests N hN c hc
  have hXlt : (X : ℤ) < ∏ P ∈ π.P, (P : ℤ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (hrep z).2.1.trans (hrep z).2.2.1
  have hX : (X : ZMod (N ^ 2)) = 1 + (N : ZMod (N ^ 2)) *
      ((π.Q * μ % N : ℕ) : ZMod (N ^ 2)) := (hplain x μ hx hμ).1.trans (hplain x μ hx hμ).2
  obtain ⟨k, hk0, hkK, hsum⟩ := lem_crt_identity π.P ha.nonempty_P ha.prime_P X (by positivity) hXlt
  have hsum' : (∑ P ∈ π.P, ((π.Q / P : ℕ) : ℤ) * (A P : ℤ)) = (X : ℤ) + k * (π.Q : ℤ) := by
    simpa only [A, Int.cast_natCast, Nat.cast_prod, SE.TransitionParams.Q] using hsum
  have hsumZ := congrArg (fun i : ℤ => (i : ZMod (N ^ 2))) hsum'
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum] at hsumZ
  have hchecks (P : ℕ) (hP : P ∈ π.P) := lem_se_checksum lam tests N hN c hc P hP z
  have htab (P : ℕ) (hP : P ∈ π.P) :
      SE.tab π N P (S P) = ((A P : ZMod (N ^ 2)) * (P : ZMod (N ^ 2))⁻¹).val :=
    (hchecks P hP).2.2.2
  have hv : v = (∑ P ∈ π.P, (SE.tab π N P (S P) : ℤ)) - SE.inverseResidue N π.Q := by
    have hsel := decPolyValue_of_interval ha pub c coins x
      (fun P => (hchecks P P.property).1.trans (hchecks P P.property).2.1) hgood
    exact hsel.trans (congrArg (fun s : ℤ => s - (SE.inverseResidue N π.Q : ℤ))
      (Finset.sum_coe_sort π.P (fun P => (SE.tab π N P (S P) : ℤ))))
  have hsumTab : (∑ P ∈ π.P, (SE.tab π N P (S P) : ZMod (N ^ 2))) =
      (π.Q : ZMod (N ^ 2))⁻¹ * ((X : ZMod (N ^ 2)) + (k : ZMod (N ^ 2)) * π.Q) := by
    rw [← hsumZ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P hP
    rw [htab P hP, ZMod.natCast_zmod_val, ← inverse_factor (hPQ P hP)
      (hPcop P hP) hQcop]
    ring
  have hQunit : IsUnit (π.Q : ZMod (N ^ 2)) := (ZMod.isUnit_iff_coprime _ _).mpr hQcop
  have hvZ : (v : ZMod (N ^ 2)) = (((N : ℤ) * μ + k : ℤ) : ZMod (N ^ 2)) := by
    rw [hv]
    push_cast
    rw [hsumTab, inverseResidue_cast hQunit, hX, scale_modulus, Nat.cast_mul]
    calc
      _ = ((π.Q : ZMod (N ^ 2)) * (π.Q : ZMod (N ^ 2))⁻¹) * (N * μ + (k : ZMod (N ^ 2))) := by
        ring
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ hQcop, one_mul]
  have htsum : (∑ P ∈ π.P, (SE.tab π N P (S P) : ℤ)) ≤ (π.K : ℤ) * (N : ℤ) ^ 2 := by
    calc
      _ ≤ ∑ _P ∈ π.P, (N : ℤ) ^ 2 := by
        apply Finset.sum_le_sum
        intro P hP
        rw [htab P hP]
        exact_mod_cast (ZMod.val_lt _).le
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, SE.TransitionParams.K]
  have hinv : (SE.inverseResidue N π.Q : ℤ) ≤ (N : ℤ) ^ 2 := by
    rw [SE.inverseResidue, ite_eq_left hQcop, TransitionAlt.invNat_eq]
    exact_mod_cast (ZMod.val_lt _).le
  have hmin : -(N : ℤ) ^ 2 ≤ v := by
    rw [hv]
    linarith [Finset.sum_nonneg (s := π.P) (fun P _ => Int.natCast_nonneg (SE.tab π N P (S P)))]
  have hmax : v ≤ (π.K : ℤ) * (N : ℤ) ^ 2 := by
    rw [hv]
    exact (sub_le_self _ (Int.natCast_nonneg _)).trans htsum
  obtain ⟨l, hl, hval⟩ := winding_of_cast hpos hμ.2.1 ⟨hk0, hkK⟩ ⟨hmin, hmax⟩ hvZ
  exact ⟨k, l, hk0, hkK, hl, hval⟩

end LevelledHE.Lib.SEPairs

end
