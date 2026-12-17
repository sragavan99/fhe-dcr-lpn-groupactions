module

public import LevelledHE.Lib.SEPairs.SlotAlgebra
public import LevelledHE.Proofs.lem_se_pair
public import LevelledHE.Sanity.Gates

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open scoped BigOperators

private theorem abs_roundDown_mul_div {N : ℕ} (hN : 0 < (N : ℝ)) (q : ℚ) :
    |(roundDown ((N : ℚ) * q) : ℝ) / N - (q : ℝ)| ≤ 1 / (2 * (N : ℝ)) := by
  let y : ℚ := (N : ℚ) * q - 1 / 2
  have hlo := (Rat.cast_le_intCast (K := ℝ)).mpr (Int.le_ceil y)
  have hhi := (Rat.intCast_lt_cast (K := ℝ)).mpr (Int.ceil_lt_add_one y)
  simp only [y, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_add] at hlo hhi
  have heq : (roundDown ((N : ℚ) * q) : ℝ) / N - (q : ℝ) =
      ((roundDown ((N : ℚ) * q) : ℝ) - (N : ℝ) * (q : ℝ)) / N := by
    field_simp
  rw [heq, abs_div, abs_of_pos hN, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [roundDown, abs_le]
  constructor <;> linarith only [hlo, hhi]

private theorem monomialValue_le_one {π : SE.TransitionParams} (x : ℕ) (I : Finset (SE.Var π)) :
    SE.monomialValue x I ≤ 1 := by
  unfold SE.monomialValue
  calc
    _ ≤ ∏ _i ∈ I, (1 : ℕ) :=
      Finset.prod_le_prod (fun i _ => by cases SE.truePoint x i <;> decide)
    _ = _ := by simp

/-- Each coefficient contributes at most a half turn divided by the modulus. Reducing
the resulting integer sum does not change distance to the nearest integer. This adapts
`Lib.Transition.slot_rounding` to pair plaintexts. -/
theorem slot_rounding {π : SE.TransitionParams} {k : SE.TransitionKey π} (hk : k.Valid)
    (hd : (∑ r ∈ π.R, 2 * π.W r) = π.d / 2) (g : SE.SlotGate) (coins : SE.SlotCoins π) :
    ∃ m, SE.IsPairPlaintext k.pub.N k.dst (SE.slotOutput k.pub g coins) m ∧
      distToInt ((m : ℝ) / k.pub.N -
        (SE.slotPsi k.pub coins g (SE.truePoint k.src) : ℝ)) ≤
        (SE.numMonomials π : ℝ) / (2 * Nstar π.t) := by
  classical
  let N := k.pub.N
  let Ψ := SE.slotPsi k.pub coins g
  let z : SE.Var π → Bool := SE.truePoint k.src
  let s := SE.dictionary π
  let w (I : Finset (SE.Var π)) := SE.monomialValue k.src I
  let a (I : Finset (SE.Var π)) := roundDown ((N : ℚ) * mobiusCoeff Ψ I)
  let A := ∑ I ∈ s, a I * (w I : ℤ)
  let m := res A N
  have hNs : 0 < (Nstar π.t : ℝ) := by unfold Nstar; positivity
  have hNsN : (Nstar π.t : ℝ) ≤ N := by exact_mod_cast hk.modulus.2.1
  have hN : 0 < (N : ℝ) := hNs.trans_le hNsN
  have hNint : 0 < (N : ℤ) := by exact_mod_cast hN
  have hplain := evalMonomials_plaintext hk (fun I => roundDown ((N : ℚ) * SE.slotCoeff k.pub g coins I))
  have hsum :
      (∑ I ∈ s, roundDown ((N : ℚ) * SE.slotCoeff k.pub g coins I) * (w I : ℤ)) = A := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [SE.slotCoeff, ite_eq_left hI]
  change SE.IsPairPlaintext N k.dst (SE.slotOutput k.pub g coins)
    (res (∑ I ∈ s, roundDown ((N : ℚ) * SE.slotCoeff k.pub g coins I) * (w I : ℤ)) N) at hplain
  rw [hsum] at hplain
  refine ⟨m, hplain, ?_⟩
  have hres : (m : ℤ) = A - (N : ℤ) * (A / (N : ℤ)) := by
    dsimp only [m]
    rw [res, Int.toNat_of_nonneg (Int.emod_nonneg _ hNint.ne'), Int.emod_def]
  have hres' : (m : ℝ) = (A : ℝ) - (N : ℝ) * ((A / (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hres
  have hΨ : (Ψ z : ℝ) = ∑ I ∈ s, ((mobiusCoeff Ψ I : ℚ) : ℝ) * (w I : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (slotPsi_eq_dictionaryValue hd k.pub coins g z)
    change (Ψ z : ℝ) = _ at h
    rw [h]
    simp only [SE.dictionaryValue, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    apply Finset.sum_congr rfl
    intro I _
    congr 1
    change (∏ i ∈ I, ((if z i then 1 else 0 : ℚ) : ℝ)) = (w I : ℝ)
    dsimp only [w]
    rw [SE.monomialValue, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    change ((if z i then 1 else 0 : ℚ) : ℝ) = ((z i).toNat : ℝ)
    cases hz : z i <;> norm_num [hz]
  have hround : (m : ℝ) / N - (Ψ z : ℝ) - (↑(-(A / (N : ℤ))) : ℝ) =
      ∑ I ∈ s, ((a I : ℝ) / N - ((mobiusCoeff Ψ I : ℚ) : ℝ)) * (w I : ℝ) := by
    have hsplit : (m : ℝ) / N - (↑(-(A / (N : ℤ))) : ℝ) = (A : ℝ) / N := by
      rw [hres', Int.cast_neg]
      field_simp
      ring
    rw [sub_right_comm, hsplit, hΨ]
    dsimp only [A]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  change distToInt ((m : ℝ) / N - (Ψ z : ℝ)) ≤ _
  calc
    _ ≤ |(m : ℝ) / N - (Ψ z : ℝ) - (↑(-(A / (N : ℤ))) : ℝ)| := round_le _ _
    _ = |∑ I ∈ s, ((a I : ℝ) / N - ((mobiusCoeff Ψ I : ℚ) : ℝ)) * (w I : ℝ)| := by rw [hround]
    _ ≤ ∑ I ∈ s, |((a I : ℝ) / N - ((mobiusCoeff Ψ I : ℚ) : ℝ)) * (w I : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I ∈ s, 1 / (2 * (Nstar π.t : ℝ)) := by
      apply Finset.sum_le_sum
      intro I _
      have hI := abs_roundDown_mul_div hN (mobiusCoeff Ψ I)
      have hw : (w I : ℝ) ≤ 1 := by
        change (SE.monomialValue k.src I : ℝ) ≤ 1
        exact_mod_cast monomialValue_le_one k.src I
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (w I) : (0 : ℝ) ≤ (w I : ℝ))]
      calc
        _ ≤ |((a I : ℝ) / N - ((mobiusCoeff Ψ I : ℚ) : ℝ))| * 1 :=
          mul_le_mul_of_nonneg_left hw (abs_nonneg _)
        _ ≤ 1 / (2 * (N : ℝ)) := by rw [mul_one]; exact hI
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, show s.card = SE.numMonomials π from
        GRead.card_monomialDictionary π.ell π.d]
      ring

private theorem roundDown_half_nat (N : ℕ) :
    roundDown ((N : ℚ) * (1 / 2)) = ((N / 2 : ℕ) : ℤ) := by
  have hdiv : (2 : ℚ) * ((N / 2 : ℕ) : ℚ) + ((N % 2 : ℕ) : ℚ) = N := by
    exact_mod_cast (show 2 * (N / 2) + N % 2 = N by omega)
  have hmod : ((N % 2 : ℕ) : ℚ) ≤ 1 := by
    exact_mod_cast (show N % 2 ≤ 1 by omega)
  have hmod₀ : 0 ≤ ((N % 2 : ℕ) : ℚ) := by positivity
  rw [roundDown, Int.ceil_eq_iff, Int.cast_natCast]
  constructor <;> linarith only [hdiv, hmod, hmod₀]

/-- The only nonzero coefficient of a constant slot is the empty monomial. Its rounded
value is the exact half-turn plaintext used by the pair decoder. -/
theorem constant_slot_plaintext {π : SE.TransitionParams} {k : SE.TransitionKey π} (hk : k.Valid)
    (b : Bool) (coins : SE.SlotCoins π) :
    SE.IsPairPlaintext k.pub.N k.dst (SE.slotOutput k.pub (.const b) coins) (k.pub.N / 2 * b.toNat) ∧
      SE.EncryptsBit k.pub.N k.dst (SE.slotOutput k.pub (.const b) coins) b
        (1 / (2 * (Nstar π.t : ℝ))) := by
  classical
  let N := k.pub.N
  let s := SE.dictionary π
  let q : ℚ := if b then 1 / 2 else 0
  let m := N / 2 * b.toNat
  have hN : 0 < N := keyModulus_pos hk.modulus
  let : NeZero N := ⟨hN.ne'⟩
  have hm : m < N := by cases b <;> simp [m, hN, Nat.div_lt_self hN]
  have he : roundDown ((N : ℚ) * q) = (m : ℤ) := by
    cases b with
    | false => norm_num [m, q, roundDown]
    | true => simpa [m, q] using roundDown_half_nat N
  have hplain := evalMonomials_plaintext hk
    (fun I => roundDown ((N : ℚ) * SE.slotCoeff k.pub (.const b) coins I))
  have hsum : (∑ I ∈ s, roundDown ((N : ℚ) * SE.slotCoeff k.pub (.const b) coins I) *
      (SE.monomialValue k.src I : ℤ)) = (m : ℤ) := by
    rw [Finset.sum_eq_single ∅]
    · have hmem : ∅ ∈ s := GRead.mem_monomialDictionary.mpr (by simp)
      rw [SE.slotCoeff, ite_eq_left hmem,
        show SE.slotPsi k.pub coins (.const b) = fun _ => q from rfl, Sanity.Gates.mobiusCoeff_const]
      simp [SE.monomialValue, he]
    · intro I hI hne
      rw [SE.slotCoeff, ite_eq_left hI,
        show SE.slotPsi k.pub coins (.const b) = fun _ => q from rfl, Sanity.Gates.mobiusCoeff_const]
      norm_num [hne, roundDown]
    · exact fun hnone => (hnone (GRead.mem_monomialDictionary.mpr (by simp))).elim
  have hmod : res (m : ℤ) N = m := by rw [res_natCast', Nat.mod_eq_of_lt hm]
  change SE.IsPairPlaintext N k.dst (SE.slotOutput k.pub (.const b) coins)
    (res (∑ I ∈ s, roundDown ((N : ℚ) * SE.slotCoeff k.pub (.const b) coins I) *
      (SE.monomialValue k.src I : ℤ)) N) at hplain
  rw [hsum, hmod] at hplain
  refine ⟨hplain, ?_⟩
  have hphase := (lem_se_pair π N k.dst hk.modulus).2.2.2.2.2.1 _ b hplain
  obtain ⟨m', hm', he'⟩ := hphase.1
  exact ⟨m', hm', he'.trans hphase.2.2⟩

end LevelledHE.Lib.SEPairs

end
