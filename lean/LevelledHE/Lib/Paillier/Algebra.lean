module

public import LevelledHE.Defs.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Algebra
import CslibFrontier.Foundations.Data.Nat.Totient

/-! Plaintext uniqueness, homomorphism, and decryption for the base `1 + N`. -/

@[expose] public section

namespace LevelledHE.Lib.Paillier

open Cslib.Crypto.Paillier

/-- Balanced prime moduli with at least three bits per prime are odd and greater than one. -/
theorem one_lt_and_odd_of_isModulus {t N : ℕ} (ht : 3 ≤ t) (hN : IsModulus t N) :
    1 < N ∧ Odd N := by
  obtain ⟨p, q, hp, hq, -, hpLo, -, hqLo, -, rfl⟩ := hN
  have hbits : 4 ≤ (2 : ℕ) ^ (t - 1) :=
    Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 2 ≤ t - 1 by omega)
  exact ⟨lt_of_lt_of_le (by omega : 1 < p) (Nat.le_mul_of_pos_right p hq.pos),
    (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))⟩

/-- The bit-length hypothesis on a modulus gives Frontier's coprimality condition. -/
theorem coprime_totient_of_isModulus {t N : ℕ} (ht : 3 ≤ t) (hN : IsModulus t N) :
    N.Coprime N.totient := by
  obtain ⟨p, q, hp, hq, hpq, hpLo, hpHi, hqLo, hqHi, rfl⟩ := hN
  have hbits : 4 ≤ (2 : ℕ) ^ (t - 1) :=
    Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 2 ≤ t - 1 by omega)
  have hpSizeLo := Nat.lt_size.mpr hpLo
  have hpSizeHi := Nat.size_le.mpr hpHi
  have hqSizeLo := Nat.lt_size.mpr hqLo
  have hqSizeHi := Nat.size_le.mpr hqHi
  exact coprime_totient hp hq hpq (by omega) (by omega) (by omega)

/-- The signed residue is the least representative of the corresponding element of `ZMod N`. -/
theorem res_eq_val {N : ℕ} [NeZero N] (d : ℤ) : res d N = (d : ZMod N).val :=
  (congrArg Int.toNat (ZMod.val_intCast d)).symm

private noncomputable def messageHom {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient) :
    (ZMod (N ^ 2))ˣ →* Multiplicative (ZMod N) :=
  (MonoidHom.fst _ _).comp (unitsEquiv N hcop).symm.toMonoidHom

private theorem isPlaintext_iff {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (c : (ZMod (N ^ 2))ˣ) (μ : ℕ) :
    IsPlaintext N (c : ZMod (N ^ 2)) μ ↔ μ = (Multiplicative.toAdd (messageHom hcop c)).val := by
  let e := unitsEquiv N hcop
  have hf : messageHom hcop c = (e.symm c).1 := rfl
  constructor
  · rintro ⟨hμ, ρ, hρ, heq⟩
    let r := ZMod.unitsMap (dvd_pow_self N two_ne_zero) hρ.unit
    have hr := congrArg Units.val (powSelfHom_unitsMap N hρ.unit)
    rw [powSelfHom_apply, Units.val_pow_eq_pow_val, coe_liftUnit,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hr
    change ((r : ZMod N).val : ZMod (N ^ 2)) ^ N = ρ ^ N at hr
    have hc : e (Multiplicative.ofAdd (μ : ZMod N), r) = c := by
      apply Units.ext
      change ((unitsEquiv N hcop (Multiplicative.ofAdd (μ : ZMod N), r) :
        (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) = (c : ZMod (N ^ 2))
      rw [coe_unitsEquiv_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hμ, hr, heq]
    have hfst : (e.symm c).1 = Multiplicative.ofAdd (μ : ZMod N) :=
      congrArg Prod.fst (e.symm_apply_eq.mpr hc.symm)
    rw [hf, hfst, toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hμ]
  · intro h
    rw [h, hf]
    refine ⟨ZMod.val_lt _, liftUnit N (e.symm c).2, Units.isUnit _, ?_⟩
    have hs := coe_unitsEquiv_ofAdd N hcop (Multiplicative.toAdd (e.symm c).1) (e.symm c).2
    change ((e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm c).1), (e.symm c).2) :
      (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) = _ at hs
    rw [ofAdd_toAdd, Prod.mk.eta, e.apply_symm_apply] at hs
    simpa only [coe_liftUnit] using hs

/-- The group decomposition gives precisely one plaintext for each ciphertext unit. -/
theorem existsUnique_isPlaintext {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (c : (ZMod (N ^ 2))ˣ) : ∃! μ : ℕ, IsPlaintext N (c : ZMod (N ^ 2)) μ := by
  simp only [isPlaintext_iff hcop, existsUnique_eq]

/-- The chosen plaintext of a unit equals any plaintext supported by its representation. -/
theorem plaintext_eq_of_isPlaintext {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {c : (ZMod (N ^ 2))ˣ} {μ : ℕ} (hμ : IsPlaintext N (c : ZMod (N ^ 2)) μ) :
    plaintext N (c : ZMod (N ^ 2)) = μ := by
  classical
  have hex : ∃ k, IsPlaintext N (c : ZMod (N ^ 2)) k := ⟨μ, hμ⟩
  rw [plaintext, dite_eq_left hex]
  exact ((isPlaintext_iff hcop _ _).mp (Nat.find_spec hex)).trans
    ((isPlaintext_iff hcop _ _).mp hμ).symm

/-- Multiplying ciphertexts adds their plaintexts modulo `N`. -/
theorem isPlaintext_mul {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {c c' : (ZMod (N ^ 2))ˣ} {μ μ' : ℕ} (hμ : IsPlaintext N (c : ZMod (N ^ 2)) μ)
    (hμ' : IsPlaintext N (c' : ZMod (N ^ 2)) μ') :
    IsPlaintext N (c * c' : (ZMod (N ^ 2))ˣ) ((μ + μ') % N) := by
  rw [isPlaintext_iff hcop] at hμ hμ' ⊢
  rw [map_mul, toAdd_mul, ZMod.val_add, ← hμ, ← hμ']

/-- Taking an integer power multiplies its plaintext by that integer modulo `N`. -/
theorem isPlaintext_zpow {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {c : (ZMod (N ^ 2))ˣ} {μ : ℕ} (hμ : IsPlaintext N (c : ZMod (N ^ 2)) μ) (d : ℤ) :
    IsPlaintext N (c ^ d : (ZMod (N ^ 2))ˣ) (res (d * μ) N) := by
  rw [isPlaintext_iff hcop] at hμ ⊢
  have hcast : (μ : ZMod N) = Multiplicative.toAdd (messageHom hcop c) := by
    rw [hμ, ZMod.natCast_zmod_val]
  rw [map_zpow, res_eq_val, toAdd_zpow, zsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hcast]

/-- Reducing an exponent modulo `N` preserves the plaintext of its ciphertext power. -/
theorem plaintext_pow_res_eq_zpow {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {c : (ZMod (N ^ 2))ˣ} {μ : ℕ} (hμ : IsPlaintext N (c : ZMod (N ^ 2)) μ) (d : ℤ) :
    plaintext N (c ^ res d N : (ZMod (N ^ 2))ˣ) =
      plaintext N (c ^ d : (ZMod (N ^ 2))ˣ) := by
  rw [← zpow_natCast, plaintext_eq_of_isPlaintext hcop (isPlaintext_zpow hcop hμ _),
    plaintext_eq_of_isPlaintext hcop (isPlaintext_zpow hcop hμ _)]
  simp only [res_eq_val, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Encrypting an integer gives its least residue as plaintext. -/
theorem isPlaintext_encrypt {N : ℕ} [NeZero N] (μ : ℤ) {ρ : ZMod (N ^ 2)} (hρ : IsUnit ρ) :
    IsPlaintext N (encrypt N μ ρ) (res μ N) := by
  refine ⟨?_, ρ, hρ, rfl⟩
  rw [res_eq_val]
  exact ZMod.val_lt _

/-- Encryption with a unit randomizer gives a ciphertext unit. -/
theorem isUnit_encrypt {N : ℕ} [NeZero N] (μ : ℤ) {ρ : ZMod (N ^ 2)} (hρ : IsUnit ρ) :
    IsUnit (encrypt N μ ρ) :=
  ((oneAddUnit N).isUnit.pow (res μ N)).mul (hρ.pow N)

private theorem oneAddUnit_zpow_eq_pow_res (N : ℕ) [NeZero N] (d : ℤ) :
    oneAddUnit N ^ d = oneAddUnit N ^ res d N := by
  have hord : orderOf (oneAddUnit N) = N := by
    calc
      orderOf (oneAddUnit N) = orderOf ((oneAddUnit N : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) :=
        (orderOf_injective (Units.coeHom _) Units.val_injective _).symm
      _ = N := by rw [coe_oneAddUnit, ZMod.orderOf_one_add_natCast (NeZero.pos N)]
  rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff]
  rw [Int.cast_natCast, res_eq_val, ZMod.natCast_zmod_val]

/-- An integer multiple of the totient kills the randomizer and leaves a power of `1 + N`. -/
theorem zpow_eq_one_add_mul_res {N : ℕ} [NeZero N] {c : (ZMod (N ^ 2))ˣ} {μ : ℕ}
    (hμ : IsPlaintext N (c : ZMod (N ^ 2)) μ) (d : ℤ) (hd : (N.totient : ℤ) ∣ d) :
    ((c ^ d : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
      1 + (N : ZMod (N ^ 2)) * (res (d * μ) N : ZMod (N ^ 2)) := by
  obtain ⟨-, ρ, hρ, hrep⟩ := hμ
  have hc : c = oneAddUnit N ^ μ * hρ.unit ^ N := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_oneAddUnit, IsUnit.unit_spec]
      using hrep
  have hperiod : hρ.unit ^ ((N : ℤ) * N.totient) = 1 := by
    rw [← Nat.cast_mul, zpow_natCast, ← Nat.totient_sq]
    exact ZMod.pow_totient _
  have hkill : (hρ.unit ^ N) ^ d = 1 := by
    obtain ⟨k, rfl⟩ := hd
    rw [← zpow_natCast, ← zpow_mul, ← mul_assoc, zpow_mul, hperiod, one_zpow]
  have hbase : (oneAddUnit N ^ μ) ^ d = oneAddUnit N ^ res (d * μ) N := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, oneAddUnit_zpow_eq_pow_res]
  rw [hc, mul_zpow, hbase, hkill, mul_one, Units.val_pow_eq_pow_val, coe_oneAddUnit,
    ZMod.one_add_natCast_pow, mul_comm]

private theorem decExp_natCast {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient) (Q : ℤ) :
    (decExp N Q : ZMod N) = (Q : ZMod N) := by
  rw [decExp, Nat.cast_mul, ZMod.natCast_zmod_val]
  calc
    (N.totient : ZMod N) * ((Q : ZMod N) * (N.totient : ZMod N)⁻¹) =
        (Q : ZMod N) * ((N.totient : ZMod N) * (N.totient : ZMod N)⁻¹) := by ac_rfl
    _ = (Q : ZMod N) := by rw [ZMod.coe_mul_inv_eq_one _ hcop.symm, mul_one]

/-- The exponent associated to `Q` acts on a plaintext by multiplication by `Q`. -/
theorem pow_decExp_eq_one_add_mul_res {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {c : (ZMod (N ^ 2))ˣ} {μ : ℕ} (hμ : IsPlaintext N (c : ZMod (N ^ 2)) μ) (Q : ℤ) :
    ((c ^ decExp N Q : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
      1 + (N : ZMod (N ^ 2)) * (res (Q * μ) N : ZMod (N ^ 2)) := by
  have hdvd : N.totient ∣ decExp N Q := dvd_mul_right _ _
  rw [← zpow_natCast, zpow_eq_one_add_mul_res hμ _ (Int.natCast_dvd_natCast.mpr hdvd)]
  have hres : res ((decExp N Q : ℤ) * μ) N = res (Q * μ) N := by
    simp only [res_eq_val, Int.cast_mul, Int.cast_natCast, decExp_natCast hcop]
  rw [hres]

/-- Ordinary decryption has least representative exactly `1 + N * μ`. -/
theorem val_pow_decExpOne {N : ℕ} [NeZero N] (hN : 1 < N) (hcop : N.Coprime N.totient)
    {c : (ZMod (N ^ 2))ˣ} {μ : ℕ} (hμ : IsPlaintext N (c : ZMod (N ^ 2)) μ) :
    ((c ^ decExpOne N : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val = 1 + N * μ := by
  rw [decExpOne, pow_decExp_eq_one_add_mul_res hcop hμ, one_mul, res_eq_val,
    Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hμ.1,
    mul_comm (N : ZMod (N ^ 2)), ZMod.val_one_add_natCast_mul hN, Nat.mod_eq_of_lt hμ.1,
    mul_comm μ N]

end LevelledHE.Lib.Paillier

end
