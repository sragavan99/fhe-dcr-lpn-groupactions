module

public import LevelledHE.Lib.SEParams.TestSizes
public import LevelledHE.Lib.GRead.Dictionary

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE

/-- The sorted list of variables, padded with `none`, encodes a monomial.
The argument follows Part I's `Lib.GRead.card_monomialDictionary_le`. -/
theorem dictionary_card_le (π : SE.TransitionParams) : SE.numMonomials π ≤ (π.ell + 1) ^ π.d := by
  rw [SE.numMonomials, ← Lib.GRead.card_monomialDictionary]
  let encode : P2.monomialDictionary π.ell π.d → Fin π.d → Option (Fin π.ell) :=
    fun m i => (m.val.sort)[i.val]?
  have hinj : Function.Injective encode := by
    intro m n he
    apply Subtype.ext
    have hs : m.val.sort = n.val.sort := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < π.d
      · exact congrFun he ⟨i, hi⟩
      · have hm := Lib.GRead.mem_monomialDictionary.mp m.property
        have hn := Lib.GRead.mem_monomialDictionary.mp n.property
        rw [List.getElem?_eq_none (by simpa using (show m.val.card ≤ i by omega)),
          List.getElem?_eq_none (by simpa using (show n.val.card ≤ i by omega))]
    simpa using congrArg List.toFinset hs
  simpa using Fintype.card_le_of_injective encode hinj

private theorem ceilSqrt_ell_A_le {v u ell A : ℕ}
    (hv : 1 ≤ v) (hu : 1 ≤ u) (hell : (ell : ℝ) ≤ 2 * (v : ℝ) ^ (3 / 2 : ℝ))
    (hA : A ≤ 37 * u) :
    let z := (v : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt u
    1 ≤ z ∧ (G.ceilSqrt (ell * A) : ℝ) ≤ 10 * z := by
  let z := (v : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt u
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hvR (by norm_num)) (Real.one_le_sqrt.mpr huR)
  have hzsq : z ^ 2 = (v : ℝ) ^ (3 / 2 : ℝ) * u := by
    rw [show z = _ from rfl, mul_pow, ← Real.rpow_natCast ((v : ℝ) ^ (3 / 4 : ℝ)),
      ← Real.rpow_mul (by positivity), Real.sq_sqrt (by positivity)]
    norm_num
  have hA' : (A : ℝ) ≤ 37 * u := by exact_mod_cast hA
  have hprod : ((ell * A : ℕ) : ℝ) ≤ 74 * z ^ 2 := by
    rw [hzsq, Nat.cast_mul]
    have h := mul_le_mul hell hA' (by positivity) (by positivity)
    nlinarith only [h]
  have hroot : Real.sqrt (ell * A : ℕ) ≤ 9 * z := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith only [hprod, sq_nonneg z]⟩
  exact ⟨hz, (ceilSqrt_bounds (ell * A)).2.trans (by linarith)⟩

/-- A direct bound for the degree of the canonical SE dictionary. -/
theorem cutoff_degree (v : ℕ) (hv : 2 ^ 512 ≤ v) :
    let p := paramsAtV v
    let u := Nat.clog 2 v
    (p.d : ℝ) ≤ 2 ^ 21 * (u : ℝ) ^ 2 * ((v : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt u) := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  let z := (v : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt u
  let b : ℝ := 11 * (256 * u) * z
  obtain ⟨hu, -, -, -⟩ := cutoff_scale_bounds v hv
  obtain ⟨hy, hlen⟩ := cutoff_small_prime_sizes v hv
  obtain ⟨-, -, hA⟩ := cutoff_decoder_sizes v hv
  change 512 ≤ u at hu
  change p.y' ≤ 128 * u at hy
  change p.Rlist.length < 128 * u at hlen
  change p.A ≤ 37 * u at hA
  have hv1 : 1 ≤ v := by omega
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  have hell : (p.ell : ℝ) ≤ 2 * (v : ℝ) ^ (3 / 2 : ℝ) := by
    have h := (ell_real_bounds v).2
    have hpos := Real.one_le_rpow hvR (by norm_num : 0 ≤ (3 / 2 : ℝ))
    linarith
  obtain ⟨hz, hsqrt⟩ := ceilSqrt_ell_A_le hv1 (show 1 ≤ u by omega) hell hA
  have hz' : 1 ≤ z := hz
  have hsqrt' : (G.ceilSqrt (p.ell * p.A) : ℝ) ≤ 10 * z := hsqrt
  have hW (r : ℕ) (hr : r ∈ p.Rlist) : (p.W r : ℝ) ≤ b := by
    have hprime := prime_mem_R_atV v (List.mem_toFinset.mpr hr)
    have hle : r ≤ 256 * u := by
      have h := hprime.2.2
      change r < 2 * p.y' at h
      omega
    have hleR : (r : ℝ) ≤ 256 * u := by exact_mod_cast hle
    have hhalf : (((r - 1) / 2 : ℕ) : ℝ) ≤ r := by
      exact_mod_cast (Nat.div_le_self (r - 1) 2).trans (Nat.sub_le _ _)
    have heq : p.W r = (r - 1) / 2 + r * G.ceilSqrt (p.ell * p.A) := by
      simp only [p, paramsAtV]
    rw [heq, Nat.cast_add, Nat.cast_mul]
    calc
      _ ≤ (r : ℝ) + (r : ℝ) * (10 * z) :=
        add_le_add hhalf (mul_le_mul_of_nonneg_left hsqrt' (by positivity))
      _ ≤ 11 * r * z := by nlinarith only [mul_le_mul_of_nonneg_left hz' (show (0 : ℝ) ≤ r by positivity)]
      _ ≤ b := by
        dsimp only [b]
        gcongr
  have hn : (p.Rlist.length : ℝ) ≤ 128 * u := by exact_mod_cast hlen.le
  have hsum : ((p.Rlist.map p.W).sum : ℝ) ≤ p.Rlist.length * b := by
    have h := List.sum_le_length_nsmul (p.Rlist.map fun r => (p.W r : ℝ)) b (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact hW r hr)
    simpa only [List.length_map, nsmul_eq_mul, Nat.cast_list_sum, List.map_map,
      Function.comp_def] using h
  have hd : p.d = 4 * (p.Rlist.map p.W).sum := by
    simp only [p, paramsAtV]
  change (p.d : ℝ) ≤ 2 ^ 21 * (u : ℝ) ^ 2 * z
  rw [hd, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 4 * (128 * u * b) := by
      have hb : 0 ≤ b := by dsimp only [b]; positivity
      gcongr
      exact hsum.trans (mul_le_mul_of_nonneg_right hn hb)
    _ ≤ _ := by
      dsimp only [b]
      have h := mul_le_mul_of_nonneg_right
        (by norm_num : (4 : ℝ) * 128 * 11 * 256 ≤ 2 ^ 21)
        (show 0 ≤ (u : ℝ) ^ 2 * z by positivity)
      nlinarith only [h]

/-- The polynomial in the logarithmic scale is small enough to give the dictionary budget. -/
theorem cutoff_dictionary (v : ℕ) (hv : 2 ^ 512 ≤ v) : (paramsAtV v).J ≤ 2 ^ v := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  let z := (v : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt u
  obtain ⟨hu, -, hbelow, -⟩ := cutoff_scale_bounds v hv
  obtain ⟨-, -, -, hell, -, -, -⟩ := cutoff_crt_sizes v hv
  have hd : (p.d : ℝ) ≤ 2 ^ 21 * (u : ℝ) ^ 2 * z := cutoff_degree v hv
  change 512 ≤ u at hu
  change 2 ^ (u - 1) < v at hbelow
  change p.ell + 1 ≤ 2 ^ (2 * u) at hell
  have hpoly : (2 : ℝ) ^ (88 : ℕ) * (u : ℝ) ^ 14 < v := by
    exact_mod_cast (dictionary_cutoff_power u hu).trans hbelow
  have hzpow : z ^ 4 = (v : ℝ) ^ 3 * (u : ℝ) ^ 2 := by
    rw [show z = _ from rfl, mul_pow, ← Real.rpow_natCast ((v : ℝ) ^ (3 / 4 : ℝ)),
      ← Real.rpow_mul (by positivity), show (Real.sqrt (u : ℝ)) ^ 4 =
        ((Real.sqrt (u : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    norm_num
  have hpows : ((2 : ℝ) * u * p.d) ^ 4 < (v : ℝ) ^ 4 := by
    calc
      _ ≤ ((2 : ℝ) * u * (2 ^ 21 * (u : ℝ) ^ 2 * z)) ^ 4 := by gcongr
      _ = (2 : ℝ) ^ (88 : ℕ) * (u : ℝ) ^ 14 * (v : ℝ) ^ 3 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hzpow]
        ring
      _ < _ := by
        simpa only [pow_succ'] using mul_lt_mul_of_pos_right hpoly
          (show (0 : ℝ) < (v : ℝ) ^ 3 by
            have : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
            positivity)
  have hdu : 2 * u * p.d ≤ v := by
    have h : (2 : ℝ) * u * p.d ≤ v := by
      by_contra! h
      exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) h.le 4)) hpows
    exact_mod_cast h
  calc
    p.J ≤ (p.ell + 1) ^ p.d := dictionary_card_le p.toTransitionParams
    _ ≤ (2 ^ (2 * u)) ^ p.d := Nat.pow_le_pow_left hell _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hdu

end LevelledHE.Lib.SEParams

end
