module

public import LevelledHE.Defs.Amend.KDM
public import LevelledHE.Sanity.Paillier
public import LevelledHE.Lib.Paillier.Algebra
public import LevelledHE.Statements.lem_paillier
public import Mathlib.Data.Nat.Bitwise
public import CslibFrontier.Foundations.Data.Nat.CeilDiv

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib.Probability
open scoped BigOperators

private theorem sum_bits_eq_ofBits {n : ℕ} (x : Fin n → Bool) :
    (∑ i : Fin n, 2 ^ (i : ℕ) * (x i).toNat) = Nat.ofBits x := by
  induction n with
  | zero => simp [Nat.ofBits]
  | succ n ih =>
    rw [Nat.ofBits_succ, ← ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

/-- The filtered sum of bit weights computes a digit, also for a short final block. -/
theorem digitSum_eq {D n width j : ℕ} (hw : 0 < width) (hD : D < 2 ^ n) :
    (∑ i : Fin n with i.val / width = j,
      2 ^ (i.val % width) * (D.testBit i).toNat) = exponentDigit D width j := by
  have hindex (i : Fin n) (hi : i.val / width = j) :
      width * j + i.val % width = i.val :=
    hi ▸ Nat.div_add_mod i.val width
  have hq (k : Fin width) : (width * j + k.val) / width = j := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt k.isLt, zero_add]
  have hm (k : Fin width) : (width * j + k.val) % width = k.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  have hsum := sum_bits_eq_ofBits (n := width) (fun k =>
    (D / 2 ^ (width * j)).testBit k)
  rw [Nat.ofBits_testBit] at hsum
  calc
    _ = ∑ k : Fin width with width * j + k.val < n,
          2 ^ k.val * (D.testBit (width * j + k.val)).toNat := by
      refine Finset.sum_bij (fun i _ => ⟨i.val % width, Nat.mod_lt _ hw⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hindex i hi']; exact i.isLt⟩
      · intro i hi i' hi' heq
        have hi₁ := hindex i (Finset.mem_filter.mp hi).2
        have hi₂ := hindex i' (Finset.mem_filter.mp hi').2
        apply Fin.ext
        exact hi₁.symm.trans ((congrArg (fun k : Fin width => width * j + k.val) heq).trans hi₂)
      · intro k hk
        refine ⟨⟨width * j + k.val, (Finset.mem_filter.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq k⟩, Fin.ext (hm k)⟩
      · intro i hi
        change 2 ^ (i.val % width) * (D.testBit i.val).toNat =
          2 ^ (i.val % width) * (D.testBit (width * j + i.val % width)).toNat
        rw [hindex i (Finset.mem_filter.mp hi).2]
    _ = ∑ k : Fin width, 2 ^ k.val * (D.testBit (width * j + k.val)).toNat := by
      apply Finset.sum_filter_of_ne
      intro k _ hne
      by_contra! h
      rw [Nat.testBit_eq_false_of_lt (hD.trans_le (Nat.pow_le_pow_right (by decide) h))] at hne
      simp at hne
    _ = exponentDigit D width j := by
      rw [exponentDigit, ← hsum]
      simp only [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private theorem res_nat_of_lt {N a : ℕ} [NeZero N] (ha : a < N) :
    res (a : ℤ) N = a := by
  rw [Lib.Paillier.res_eq_val, Int.cast_natCast, ZMod.val_natCast_of_lt ha]

/-- The ciphertext product is an encryption of the grouped digit with the corresponding
product of randomizers. -/
theorem exbDigit_plaintext (paillier : Statements.lem_paillier) {π : TransitionParams} {N : ℕ}
    [NeZero N] (ht : 3 ≤ π.t) (hN : IsModulus π.t N)
    {width : ℕ} (hw : 0 < width) (hwidth : 2 ^ width ≤ N)
    (ρ : Fin (4 * π.t) → (ZMod (N ^ 2))ˣ) (j : Fin (4 * π.t ⌈/⌉ width)) :
    let digit := exponentDigit (decExp N π.Q) width j
    let c := exbDigitProduct width j
      (fun i => encrypt N ((exponentBits π N i).toNat : ℤ) (ρ i))
    let digitSum := ∑ i : Fin (4 * π.t) with i.val / width = j,
      2 ^ (i.val % width) * (exponentBits π N i).toNat
    IsUnit c ∧ plaintext N c = res digitSum N ∧ plaintext N c = digit ∧
      c = encrypt N digit (Units.val (exbDigitProduct width j ρ)) := by
  dsimp only
  let b := fun i : Fin (4 * π.t) => (exponentBits π N i).toNat
  let digit := exponentDigit (decExp N π.Q) width j
  let c := exbDigitProduct width j (fun i => encrypt N (b i : ℤ) (ρ i))
  let s := Finset.univ.filter (fun i : Fin (4 * π.t) => i.val / width = j)
  have hdigit : (∑ i ∈ s, 2 ^ (i.val % width) * b i) = digit := by
    have hp := paillier π.t N ht hN
    exact digitSum_eq hw ((hp.2.2.2.1 _).trans hp.2.2.2.2.1)
  have hlt : digit < N :=
    (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < (2 : ℕ)))).trans_le hwidth
  have hres (i : Fin (4 * π.t)) : res (b i : ℤ) N = b i := by
    have hge := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hN).1
    apply res_nat_of_lt
    change (exponentBits π N i).toNat < N
    cases exponentBits π N i <;> simp [hge, Nat.zero_lt_of_lt hge]
  have heq : c = encrypt N digit (Units.val (exbDigitProduct width j ρ)) := by
    unfold c encrypt exbDigitProduct
    simp only [hres, res_nat_of_lt hlt, mul_pow, ← pow_mul, Finset.prod_mul_distrib]
    change (∏ i ∈ s, (1 + (N : ZMod (N ^ 2))) ^ (b i * 2 ^ (i.val % width))) *
      (∏ i ∈ s, (ρ i : ZMod (N ^ 2)) ^ (N * 2 ^ (i.val % width))) =
        (1 + (N : ZMod (N ^ 2))) ^ digit * ((∏ i ∈ s, ρ i ^ (2 ^ (i.val % width))) :
          (ZMod (N ^ 2))ˣ).val ^ N
    congr 1
    · rw [Finset.prod_pow_eq_pow_sum, ← hdigit]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)
    · rw [show ((∏ i ∈ s, ρ i ^ (2 ^ (i.val % width))) : (ZMod (N ^ 2))ˣ).val =
          ∏ i ∈ s, (ρ i : ZMod (N ^ 2)) ^ (2 ^ (i.val % width)) by
        refine (map_prod (Units.coeHom (ZMod (N ^ 2)))
          (fun i => ρ i ^ (2 ^ (i.val % width))) s).trans ?_
        apply Finset.prod_congr rfl
        intro i _
        exact Units.val_pow_eq_pow_val _ _]
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_mul, Nat.mul_comm N]
  have hu := Lib.Paillier.isUnit_encrypt (N := N) (digit : ℤ) (exbDigitProduct width j ρ).isUnit
  have hP := Lib.Paillier.isPlaintext_encrypt (N := N) (digit : ℤ) (exbDigitProduct width j ρ).isUnit
  have hplain : plaintext N c = digit := by
    rw [heq]
    exact (Lib.Paillier.plaintext_eq_of_isPlaintext (paillier π.t N ht hN).1
      (c := hu.unit) (by simpa only [IsUnit.unit_spec] using hP)).trans (res_nat_of_lt hlt)
  change IsUnit c ∧ plaintext N c = res ((∑ i ∈ s, 2 ^ (i.val % width) * b i : ℕ) : ℤ) N ∧
    plaintext N c = digit ∧ c = encrypt N digit (Units.val (exbDigitProduct width j ρ))
  exact ⟨heq ▸ hu, by rw [hdigit, res_nat_of_lt hlt]; exact hplain, hplain, heq⟩

/-- Each digit has a distinct first bit. Grouping a uniform vector of randomizers gives
an independent uniform randomizer for every digit. -/
theorem exbDigit_uniform {G : Type*} [CommGroup G] [Fintype G] {n width : ℕ}
    (hw : 0 < width) :
    (PMF.uniformOfFintype (Fin n → G)).map
      (fun ρ (j : Fin (n ⌈/⌉ width)) => exbDigitProduct width j ρ) =
        PMF.uniformOfFintype (Fin (n ⌈/⌉ width) → G) := by
  let rest (ρ : Fin n → G) (i : Fin n) :=
    ∏ k ∈ (Finset.univ.filter (fun k : Fin n => k.val / width = i.val / width)).erase i,
      ρ k ^ (2 ^ (k.val % width))
  have hrest (ρ σ : Fin n → G)
      (h : ∀ k : Fin n, k.val % width ≠ 0 → ρ k = σ k)
      (i : Fin n) (hi : i.val % width = 0) :
      rest ρ i = rest σ i := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [h k]
    intro hk₀
    have hki := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
    apply (Finset.mem_erase.mp hk).1
    apply Fin.ext
    have h₁ := Nat.div_add_mod k.val width
    have h₂ := Nat.div_add_mod i.val width
    rw [hki, hk₀, add_zero] at h₁
    rw [hi, add_zero] at h₂
    exact h₁.symm.trans h₂
  have hsplit (ρ : Fin n → G) (i : Fin n) (hi : i.val % width = 0) :
      exbDigitProduct width (i.val / width) ρ = ρ i * rest ρ i := by
    unfold exbDigitProduct rest
    let s := Finset.univ.filter (fun k : Fin n => k.val / width = i.val / width)
    have hi' : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    rw [← Finset.mul_prod_erase s (fun k => ρ k ^ (2 ^ (k.val % width))) hi']
    simp only [hi, pow_zero, pow_one, s]
  let e : (Fin n → G) ≃ (Fin n → G) :=
    { toFun := fun ρ i => if i.val % width = 0 then ρ i * rest ρ i else ρ i
      invFun := fun ρ i => if i.val % width = 0 then ρ i * (rest ρ i)⁻¹ else ρ i
      left_inv := by
        intro ρ
        funext i
        by_cases hi : i.val % width = 0
        · simp only [hi, ite_true]
          rw [hrest (fun k => if k.val % width = 0 then ρ k * rest ρ k else ρ k) ρ
            (fun k hk => ite_eq_right hk) i hi]
          exact mul_inv_cancel_right _ _
        · simp only [hi, ite_false]
      right_inv := by
        intro ρ
        funext i
        by_cases hi : i.val % width = 0
        · simp only [hi, ite_true]
          rw [hrest (fun k => if k.val % width = 0 then ρ k * (rest ρ k)⁻¹ else ρ k) ρ
            (fun k hk => ite_eq_right hk) i hi]
          exact inv_mul_cancel_right _ _
        · simp only [hi, ite_false] }
  let first : Fin (n ⌈/⌉ width) ↪ Fin n :=
    ⟨fun j => ⟨width * j.val, by
      by_contra! h
      exact j.isLt.not_ge ((ceilDiv_le_iff_le_mul hw).2 h)⟩,
      by
        intro j j' h
        exact Fin.ext ((Nat.mul_left_cancel_iff hw).1 (congrArg Fin.val h))⟩
  have he (ρ : Fin n → G) (j : Fin (n ⌈/⌉ width)) :
      exbDigitProduct width j ρ = e ρ (first j) := by
    have hm : (first j).val % width = 0 := Nat.mul_mod_right _ _
    have hd : (first j).val / width = j.val := Nat.mul_div_cancel_left _ hw
    exact (hd ▸ hsplit ρ (first j) hm).trans (ite_eq_left hm).symm
  calc
    _ = ((PMF.uniformOfFintype (Fin n → G)).map e).map (fun ρ j => ρ (first j)) := by
      rw [_root_.PMF.map_comp]
      exact congrArg ((PMF.uniformOfFintype (Fin n → G)).map) (funext fun ρ => funext (he ρ))
    _ = _ := by
      rw [PMF.uniformOfFintype_map_equiv e]
      exact PMF.uniformOfFintype_pi_map_comp_embedding first

/-- The paper's sufficient range for digit widths follows from the lower modulus bound. -/
theorem digitWidth_le_modulus {t N width : ℕ} (ht : 1 ≤ t) (hN : IsModulus t N)
    (hw : width ≤ 2 * t - 2) : 2 ^ width ≤ N :=
  (Nat.pow_le_pow_right (by decide) hw).trans (Sanity.Paillier.nstar_le_of_isModulus ht hN).1

end LevelledHE.Lib.KDM

end
