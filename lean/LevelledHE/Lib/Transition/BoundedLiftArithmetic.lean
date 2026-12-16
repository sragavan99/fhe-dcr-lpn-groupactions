module

public import LevelledHE.Proofs.lem_checksum
public import LevelledHE.Statements.lem_crt_identity
public import LevelledHE.Statements.lem_paillier
public import Mathlib.Data.Nat.GCD.BigOperators
public import CslibFrontier.Foundations.Data.Nat.Bits

/-! Scaled CRT recombination of integer representatives and bounds for its integer lift.

Adapted from the first version's `LevelledHE.Lib.BoundedLift.Arithmetic`. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

private theorem sum_bit_weights {w n : ℕ} (hn : n < 2 ^ w) :
    (∑ i : Fin w, if n.testBit i then 2 ^ (i : ℕ) else 0) = n := by
  have hbits : List.ofFn (fun i : Fin w => n.testBit i) = (List.range w).map n.testBit := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  calc
    (∑ i : Fin w, if n.testBit i then 2 ^ (i : ℕ) else 0) =
        ∑ i : Fin w, (n.testBit i).toNat * 2 ^ (i : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases n.testBit i <;> simp
    _ = (List.ofFn (fun i : Fin w => n.testBit i)).foldr Nat.bit 0 :=
      (Nat.foldr_bit_ofFn _).symm
    _ = n := by rw [hbits, Nat.foldr_bit_testBit (Nat.size_le.mpr hn)]

private theorem cast_prod_squarings {π : TransitionParams} {N : ℕ} [NeZero (N ^ 2)]
    (c : ZMod (N ^ 2)) (hD : decExp N π.Q < 2 ^ (4 * π.t)) :
    ((∏ i : Fin (4 * π.t), if exponentBits π N i then squarings N c i else 1 : ℕ) : ZMod (N ^ 2)) =
      (c ^ decExp N π.Q : ZMod (N ^ 2)) := by
  rw [Nat.cast_prod]
  calc
    (∏ i : Fin (4 * π.t), ((if exponentBits π N i then squarings N c i else 1 : ℕ) :
        ZMod (N ^ 2))) =
      ∏ i : Fin (4 * π.t), c ^ (if exponentBits π N i then 2 ^ (i : ℕ) else 0) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : exponentBits π N i <;> simp [hi, squarings]
    _ = c ^ decExp N π.Q := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (fun d : ℕ => c ^ d) (sum_bit_weights hD)

private theorem inv_mul_div_eq_inv {m Q P : ℕ} (hPQ : P ∣ Q)
    (hP : P.Coprime m) (hQ : Q.Coprime m) :
    (Q : ZMod m)⁻¹ * ((Q / P : ℕ) : ZMod m) = (P : ZMod m)⁻¹ := by
  have hfactor : ((Q / P : ℕ) : ZMod m) * (P : ZMod m) = (Q : ZMod m) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hPQ]
  calc
    (Q : ZMod m)⁻¹ * ((Q / P : ℕ) : ZMod m) =
        (Q : ZMod m)⁻¹ * ((Q / P : ℕ) : ZMod m) * ((P : ZMod m) * (P : ZMod m)⁻¹) := by
      rw [ZMod.coe_mul_inv_eq_one P hP, mul_one]
    _ = ((Q : ZMod m) * (Q : ZMod m)⁻¹) * (P : ZMod m)⁻¹ := by
      calc
        _ = (((Q / P : ℕ) : ZMod m) * (P : ZMod m)) *
              (Q : ZMod m)⁻¹ * (P : ZMod m)⁻¹ := by ring
        _ = _ := by rw [hfactor]
    _ = (P : ZMod m)⁻¹ := by rw [ZMod.coe_mul_inv_eq_one Q hQ, one_mul]

private theorem mul_res_eq_mul {N Q μ : ℕ} :
    (N : ZMod (N ^ 2)) * (res ((Q : ℤ) * μ) N : ZMod (N ^ 2)) =
      (N : ZMod (N ^ 2)) * ((Q : ZMod (N ^ 2)) * μ) := by
  have hres : res ((Q : ℤ) * μ) N = (Q * μ) % N := by
    unfold res
    rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
  rw [hres, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  rw [pow_two]
  exact (Nat.mod_modEq (Q * μ) N).mul_left' N

private theorem exists_winding {N K μ : ℕ} {v k : ℤ}
    (hN : 0 < N) (hμ : μ < N) (hk0 : 0 ≤ k) (hkK : k < K)
    (hvmin : -(N : ℤ) ^ 2 ≤ v) (hvmax : v ≤ (K : ℤ) * (N : ℤ) ^ 2)
    (hmod : (v : ZMod (N ^ 2)) = (((N : ℤ) * μ + k : ℤ) : ZMod (N ^ 2))) :
    ∃ l : ℤ, |l| ≤ (K : ℤ) + 2 ∧ v = (N : ℤ) * μ + k + l * (N : ℤ) ^ 2 := by
  let D : ℤ := (N : ℤ) ^ 2
  have hD : 1 ≤ D := by
    have hN' : 0 < (N : ℤ) := by exact_mod_cast hN
    have : 0 < D := by dsimp [D]; positivity
    omega
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod.symm
  rw [Nat.cast_pow] at hl
  change v - ((N : ℤ) * μ + k) = D * l at hl
  have hbase : 0 ≤ (N : ℤ) * μ := by positivity
  have hbase' : (N : ℤ) * μ ≤ D := by
    dsimp [D]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hμ.le) (Int.natCast_nonneg _)
  have hKD : (K : ℤ) ≤ K * D := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (Int.natCast_nonneg K)
  have hvmin' : -D ≤ v := hvmin
  have hvmax' : v ≤ (K : ℤ) * D := hvmax
  have hupper : l ≤ (K : ℤ) := le_of_mul_le_mul_left
    (show D * l ≤ D * (K : ℤ) by linarith [mul_comm D (K : ℤ)]) (by omega)
  have hlower : -((K : ℤ) + 2) ≤ l := le_of_mul_le_mul_left
    (show D * (-((K : ℤ) + 2)) ≤ D * l by
      rw [mul_neg, mul_add, mul_comm D (K : ℤ), mul_comm D 2]
      linarith) (by omega)
  refine ⟨l, abs_le.mpr ⟨hlower, by omega⟩, ?_⟩
  change v = (N : ℤ) * μ + k + l * D
  linarith [mul_comm l D]

theorem bounded_lift_of_table_eval (hchecksum : Statements.lem_checksum)
    (hcrt : Statements.lem_crt_identity) (hpaillier : Statements.lem_paillier)
    {π : TransitionParams} (hπ : π.Admissible)
    {key : TransitionKey π} (hkey : key.Valid) {c : ZMod (key.pub.N ^ 2)} (hc : IsUnit c)
    {coins : DecCoins π}
    (htable : ∀ P : π.P, boolEval (truePoint key.mask) (betaP key.pub c P coins) =
      (tab π key.pub.N P (checksum π key.pub.N c P (exponentBits π key.pub.N)) : ℤ)) :
    ∃ k l : ℤ, 0 ≤ k ∧ k < π.K ∧ |l| ≤ π.K + 2 ∧
      boolEval (truePoint key.mask) (decPoly key.pub c coins) =
        key.pub.N * plaintext key.pub.N c + k + l * key.pub.N ^ 2 := by
  classical
  let N := key.pub.N
  let μ := plaintext N c
  let x := exponentBits π N
  let X := representativeProduct π N (fun i => squarings N c i) x
  let A (P : ℕ) := ((X : ZMod P) * ((π.Q / P : ℕ) : ZMod P)⁻¹).val
  let S (P : ℕ) := checksum π N c P x
  let v := boolEval (truePoint key.mask) (decPoly key.pub c coins)
  have hmodulus : IsModulus π.t N := hkey.modulus
  have hN : 1 < N := by
    obtain ⟨p, q, hp, hq, _, _, _, _, _, hpq⟩ := hmodulus
    rw [hpq]
    exact lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p hq.pos)
  have : NeZero (N ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  have hPcop (P : ℕ) (hP : P ∈ π.P) : P.Coprime (N ^ 2) := by
    obtain ⟨p, q, hp, hq, _, hpLo, _, hqLo, _, hpq⟩ := hmodulus
    have hlt : P < 2 ^ (π.t - 1) := (hπ.le_Kstar P hP).trans_lt hπ.Kstar_lt
    have hPnz := (hπ.prime_P P hP).ne_zero
    rw [hpq]
    exact ((Nat.coprime_of_lt_prime hPnz (hlt.trans_le hpLo) hp).symm.mul_right
      (Nat.coprime_of_lt_prime hPnz (hlt.trans_le hqLo) hq).symm).pow_right 2
  have hQcop : π.Q.Coprime (N ^ 2) := Nat.Coprime.prod_left hPcop
  have hXspec := (lem_rep π hπ N hmodulus (fun i => squarings N c i)
    (fun i => transition_squarings_spec hmodulus hc i)).2.2 x
  obtain ⟨_, hexists, hpowers, hD, hNbound, _⟩ :=
    hpaillier π.t N (by have := hπ.t_ge; omega) hmodulus
  let u := hc.unit
  have hu : (u : ZMod (N ^ 2)) = c := hc.unit_spec
  have hμ : IsPlaintext N c μ := by
    have hex : ∃ μ, IsPlaintext N c μ := by
      obtain ⟨μ, hμ, _⟩ := hexists u
      exact ⟨μ, hu ▸ hμ⟩
    change IsPlaintext N c (plaintext N c)
    rw [plaintext, dite_eq_left hex]
    exact Nat.find_spec hex
  have hX : (X : ZMod (N ^ 2)) =
      1 + (N : ZMod (N ^ 2)) * (res ((π.Q : ℤ) * μ) N : ZMod (N ^ 2)) := by
    have hselected : (X : ZMod (N ^ 2)) =
        ((∏ i : Fin (4 * π.t), if x i then squarings N c i else 1 : ℕ) : ZMod (N ^ 2)) := by
      rw [hXspec.2.2.1, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      cases x i <;> simp
    rw [hselected, cast_prod_squarings c ((hD π.Q).trans hNbound)]
    have hp := (hpowers u μ (by simpa only [hu] using hμ)).2.1 π.Q
    simpa only [Units.val_pow_eq_pow_val, hu] using hp
  have hXlt : X < π.Q := hXspec.2.1
  have hXlt' : (X : ℤ) < ∏ P ∈ π.P, (P : ℤ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hXlt
  obtain ⟨k, hk0, hkK, hsum⟩ := hcrt π.P hπ.nonempty_P hπ.prime_P X (Int.natCast_nonneg _) hXlt'
  have hsum' : (∑ P ∈ π.P, ((π.Q / P : ℕ) : ℤ) * (A P : ℤ)) =
      (X : ℤ) + k * (π.Q : ℤ) := by
    simpa only [A, Int.cast_natCast, Nat.cast_prod, TransitionParams.Q] using hsum
  have hsumZ := congrArg (fun i : ℤ => (i : ZMod (N ^ 2))) hsum'
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum] at hsumZ
  have htableZ (P : ℕ) (hP : P ∈ π.P) :
      (tab π N P (S P) : ZMod (N ^ 2)) =
        ((π.Q : ZMod (N ^ 2))⁻¹ * ((π.Q / P : ℕ) : ZMod (N ^ 2))) * (A P : ZMod (N ^ 2)) := by
    have htab := (hchecksum π hπ N hmodulus c hc P hP x).2.2
    change tab π N P (S P) = _ at htab
    have hPQ : P ∣ π.Q := Finset.dvd_prod_of_mem id hP
    rw [htab, ZMod.natCast_zmod_val, inv_mul_div_eq_inv hPQ (hPcop P hP) hQcop]
    exact mul_comm _ _
  have hv : v = (∑ P ∈ π.P, (tab π N P (S P) : ℤ)) -
      (((π.Q : ZMod (N ^ 2))⁻¹).val : ℤ) := by
    simp only [v, decPoly, boolEval, map_sub, map_sum, MvPolynomial.eval_C]
    change (∑ P : π.P, boolEval (truePoint key.mask) (betaP key.pub c P coins)) - _ = _
    simp only [htable]
    change (∑ P : π.P, (tab π N P (S P) : ℤ)) - _ = _
    rw [Finset.sum_coe_sort π.P (fun P => (tab π N P (S P) : ℤ))]
  have hsumTab : (∑ P ∈ π.P, (tab π N P (S P) : ZMod (N ^ 2))) =
      (π.Q : ZMod (N ^ 2))⁻¹ * ((X : ZMod (N ^ 2)) + (k : ZMod (N ^ 2)) * π.Q) := by
    rw [← hsumZ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P hP => by rw [htableZ P hP, mul_assoc]
  have hQinv : (π.Q : ZMod (N ^ 2))⁻¹ * π.Q = 1 := by
    rw [mul_comm, ZMod.coe_mul_inv_eq_one _ hQcop]
  have hvZ : (v : ZMod (N ^ 2)) = (((N : ℤ) * μ + k : ℤ) : ZMod (N ^ 2)) := by
    rw [hv]
    push_cast
    rw [ZMod.natCast_zmod_val, hsumTab, hX, mul_res_eq_mul]
    calc
      (π.Q : ZMod (N ^ 2))⁻¹ * (1 + (N : ZMod (N ^ 2)) * (π.Q * μ) + (k : ZMod (N ^ 2)) * π.Q) -
          (π.Q : ZMod (N ^ 2))⁻¹ =
        ((π.Q : ZMod (N ^ 2))⁻¹ * π.Q) * ((N : ZMod (N ^ 2)) * μ + (k : ZMod (N ^ 2))) := by ring
      _ = _ := by rw [hQinv, one_mul]
  have htmin : 0 ≤ ∑ P ∈ π.P, (tab π N P (S P) : ℤ) :=
    Finset.sum_nonneg fun P _ => Int.natCast_nonneg _
  have htmax : (∑ P ∈ π.P, (tab π N P (S P) : ℤ)) ≤ (π.K : ℤ) * (N : ℤ) ^ 2 := by
    calc
      (∑ P ∈ π.P, (tab π N P (S P) : ℤ)) ≤ ∑ _P ∈ π.P, (N : ℤ) ^ 2 :=
        Finset.sum_le_sum fun P _ => by
          unfold tab
          exact_mod_cast (ZMod.val_lt _).le
      _ = (π.K : ℤ) * (N : ℤ) ^ 2 := by
        simp [TransitionParams.K]
  have hiMax : (((π.Q : ZMod (N ^ 2))⁻¹).val : ℤ) ≤ (N : ℤ) ^ 2 := by
    exact_mod_cast (ZMod.val_lt ((π.Q : ZMod (N ^ 2))⁻¹)).le
  have hvmin : -(N : ℤ) ^ 2 ≤ v := by rw [hv]; linarith
  have hvmax : v ≤ (π.K : ℤ) * (N : ℤ) ^ 2 := by
    rw [hv]
    exact (sub_le_self _ (Int.natCast_nonneg _)).trans htmax
  obtain ⟨l, hl, hval⟩ := exists_winding (show 0 < N by omega) hμ.1 hk0 hkK hvmin hvmax hvZ
  exact ⟨k, l, hk0, hkK, hl, hval⟩

end LevelledHE.Lib.Transition

end
