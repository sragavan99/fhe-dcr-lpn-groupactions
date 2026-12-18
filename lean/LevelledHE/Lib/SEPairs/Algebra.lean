module

public import LevelledHE.Defs.SE.Pairs
public import LevelledHE.Lib.Paillier.Algebra

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open SE
open Cslib.Crypto.Paillier (oneAddUnit coe_oneAddUnit)
open Lib.Paillier (res_eq_val)

variable {N : ℕ} [NeZero N]

private local instance : NeZero (N ^ 2) := ⟨pow_ne_zero _ (NeZero.ne N)⟩

/-- Part I's message base, viewed as a unit modulo `N²`. -/
abbrev messageUnit (N : ℕ) [NeZero N] : (ZMod (N ^ 2))ˣ := oneAddUnit N

theorem messageUnit_order : orderOf (messageUnit N) = N := by
  rw [← orderOf_injective (Units.coeHom _) Units.val_injective,
    show (Units.coeHom (ZMod (N ^ 2))) (messageUnit N) = 1 + (N : ZMod (N ^ 2)) from rfl,
    ZMod.orderOf_one_add_natCast (NeZero.pos N)]

/-- Reduction of a signed message exponent, following Part I's
`Lib.Paillier.zpow_eq_one_add_mul_res` after cancellation of the randomizer. -/
theorem messageUnit_zpow (e : ℤ) : messageUnit N ^ e = messageUnit N ^ res e N := by
  rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, messageUnit_order, ← ZMod.intCast_eq_intCast_iff]
  rw [Int.cast_natCast, res_eq_val, ZMod.natCast_zmod_val]

theorem res_lt_modulus (e : ℤ) : res e N < N := by
  rw [res_eq_val]
  exact ZMod.val_lt _

theorem res_natCast' (a : ℕ) : res (a : ℤ) N = a % N := by
  rw [res_eq_val, Int.cast_natCast, ZMod.val_natCast]

theorem res_mul_reduce (e : ℤ) (m : ℕ) : res ((res e N : ℤ) * m) N = res (e * m) N := by
  simp only [res_eq_val, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem inverseResidue_cast {c : ℕ} (hc : IsUnit (c : ZMod (N ^ 2))) :
    (inverseResidue N c : ZMod (N ^ 2)) = (c : ZMod (N ^ 2))⁻¹ := by
  rw [inverseResidue, ite_eq_left ((ZMod.isUnit_iff_coprime _ _).mp hc),
    TransitionAlt.invNat_eq, ZMod.natCast_zmod_val]

private theorem inverseResidue_unit {c : ℕ} (u : (ZMod (N ^ 2))ˣ)
    (hc : (c : ZMod (N ^ 2)) = u) :
    (inverseResidue N c : ZMod (N ^ 2)) = (↑u⁻¹ : ZMod (N ^ 2)) := by
  rw [inverseResidue_cast (hc ▸ u.isUnit), hc, ZMod.inv_coe_unit]

theorem residuePow_unit {c : ℕ} (u : (ZMod (N ^ 2))ˣ)
    (hc : (c : ZMod (N ^ 2)) = u) (e : ℤ) :
    residuePow N c e = (↑(u ^ e) : ZMod (N ^ 2)) := by
  cases e with
  | ofNat a => simp [residuePow, hc]
  | negSucc a =>
    rw [residuePow, inverseResidue_unit u hc, zpow_negSucc, ← inv_pow,
      Units.val_pow_eq_pow_val]

/-- Canonical encoding of two units, for componentwise multiplication and signed powers. -/
def encodeUnits (u v : (ZMod (N ^ 2))ˣ) : Pair := (u.val.val, v.val.val)

theorem encodeUnits_valid (u v : (ZMod (N ^ 2))ˣ) : PairUnit N (encodeUnits u v) := by
  refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_, ?_⟩
  · apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa only [encodeUnits, ZMod.natCast_zmod_val] using u.isUnit
  · apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa only [encodeUnits, ZMod.natCast_zmod_val] using v.isUnit

omit [NeZero N] in
theorem exists_encodeUnits {c : Pair} (hc : PairUnit N c) :
    ∃ (u v : (ZMod (N ^ 2))ˣ), c = encodeUnits u v := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hc.2.1
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hc.2.2
  use u, v
  apply Prod.ext
  · simp only [encodeUnits, hu, ZMod.val_natCast, Nat.mod_eq_of_lt hc.1.1]
  · simp only [encodeUnits, hv, ZMod.val_natCast, Nat.mod_eq_of_lt hc.1.2]

theorem encodeUnits_core (x : ℕ) (u v : (ZMod (N ^ 2))ˣ) :
    pairCore N x (encodeUnits u v) = (↑(v * u⁻¹ ^ x) : ZMod (N ^ 2)) := by
  unfold pairCore encodeUnits
  rw [inverseResidue_unit u (ZMod.natCast_zmod_val _)]
  simp

theorem pairMul_encodeUnits (a b c d : (ZMod (N ^ 2))ˣ) :
    pairMul N (encodeUnits a b) (encodeUnits c d) = encodeUnits (a * c) (b * d) := by
  simp [pairMul, encodeUnits]

theorem pairPow_encodeUnits (a b : (ZMod (N ^ 2))ˣ) (e : ℤ) :
    pairPow N (encodeUnits a b) e = encodeUnits (a ^ e) (b ^ e) := by
  unfold pairPow encodeUnits
  rw [residuePow_unit a (ZMod.natCast_zmod_val _) e,
    residuePow_unit b (ZMod.natCast_zmod_val _) e]

theorem residuePow_message (e : ℤ) :
    residuePow N (1 + N) e = 1 + (N : ZMod (N ^ 2)) * (res e N : ZMod (N ^ 2)) := by
  rw [residuePow_unit (messageUnit N) (by simp [messageUnit, coe_oneAddUnit]) e, messageUnit_zpow,
    Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow, mul_comm]

theorem pairPlaintext_unique {x : ℕ} {c : Pair} {μ ν : ℕ}
    (hμ : IsPairPlaintext N x c μ) (hν : IsPairPlaintext N x c ν) : μ = ν := by
  have h : messageUnit N ^ μ = messageUnit N ^ ν := by
    apply Units.ext
    exact hμ.2.2.symm.trans hν.2.2
  rw [pow_inj_mod, messageUnit_order, Nat.mod_eq_of_lt hμ.2.1,
    Nat.mod_eq_of_lt hν.2.1] at h
  exact h

theorem pairPlaintext_eq {x : ℕ} {c : Pair} {μ : ℕ} (hμ : IsPairPlaintext N x c μ) :
    pairPlaintext N x c = μ := by
  unfold pairPlaintext
  cases h : (List.range N).find? (fun μ => decide (IsPairPlaintext N x c μ)) with
  | none =>
    have hn := List.find?_eq_none.mp h μ (List.mem_range.mpr hμ.2.1)
    simp [hμ] at hn
  | some ν =>
    have hν : (fun m => decide (IsPairPlaintext N x c m)) ν = true := List.find?_some (p := fun m => decide (IsPairPlaintext N x c m)) h
    exact pairPlaintext_unique (of_decide_eq_true hν) hμ

theorem encryptPair_plaintext (x g : ℕ) (hg : IsUnit (g : ZMod (N ^ 2))) (e : ℤ) (ρ : ℕ) :
    IsPairPlaintext N x (encryptPair N g ((g : ZMod (N ^ 2)) ^ x).val e ρ) (res e N) := by
  obtain ⟨u, hu⟩ := hg
  have henc : encryptPair N g ((g : ZMod (N ^ 2)) ^ x).val e ρ =
      encodeUnits (u ^ ρ) ((u ^ x) ^ ρ * messageUnit N ^ e) := by
    unfold encryptPair encodeUnits
    rw [residuePow_unit (messageUnit N) (by simp [messageUnit, coe_oneAddUnit]) e]
    simp [← hu]
  rw [henc]
  refine ⟨encodeUnits_valid _ _, res_lt_modulus e, ?_⟩
  rw [encodeUnits_core]
  have h : (u ^ x) ^ ρ * messageUnit N ^ e * (u ^ ρ)⁻¹ ^ x = messageUnit N ^ e := by
    rw [← pow_mul, ← inv_pow, ← pow_mul, mul_comm ρ x]
    calc
      _ = messageUnit N ^ e * (u ^ (x * ρ) * (u ^ (x * ρ))⁻¹) := by rw [inv_pow]; ac_rfl
      _ = _ := by rw [mul_inv_cancel, mul_one]
  rw [h, messageUnit_zpow]
  rfl

theorem pairMul_plaintext {x : ℕ} {c c' : Pair} {μ ν : ℕ}
    (hμ : IsPairPlaintext N x c μ) (hν : IsPairPlaintext N x c' ν) :
    IsPairPlaintext N x (pairMul N c c') ((μ + ν) % N) := by
  obtain ⟨a, b, rfl⟩ := exists_encodeUnits hμ.1
  obtain ⟨c, d, rfl⟩ := exists_encodeUnits hν.1
  have hab : b * a⁻¹ ^ x = messageUnit N ^ μ := Units.ext ((encodeUnits_core x a b).symm.trans hμ.2.2)
  have hcd : d * c⁻¹ ^ x = messageUnit N ^ ν := Units.ext ((encodeUnits_core x c d).symm.trans hν.2.2)
  rw [pairMul_encodeUnits]
  refine ⟨encodeUnits_valid _ _, Nat.mod_lt _ (NeZero.pos N), ?_⟩
  rw [encodeUnits_core]
  have h : b * d * (a * c)⁻¹ ^ x = (b * a⁻¹ ^ x) * (d * c⁻¹ ^ x) := by
    rw [mul_inv_rev, mul_pow]
    ac_rfl
  rw [h, hab, hcd, ← pow_add, ← zpow_natCast, messageUnit_zpow, res_natCast']
  rfl

theorem pairPow_plaintext {x : ℕ} {c : Pair} {μ : ℕ}
    (hμ : IsPairPlaintext N x c μ) (e : ℤ) :
    IsPairPlaintext N x (pairPow N c e) (res (e * μ) N) := by
  obtain ⟨a, b, rfl⟩ := exists_encodeUnits hμ.1
  have hab : b * a⁻¹ ^ x = messageUnit N ^ μ := Units.ext ((encodeUnits_core x a b).symm.trans hμ.2.2)
  rw [pairPow_encodeUnits]
  refine ⟨encodeUnits_valid _ _, res_lt_modulus _, ?_⟩
  rw [encodeUnits_core]
  have h : b ^ e * (a ^ e)⁻¹ ^ x = (b * a⁻¹ ^ x) ^ e := by
    rw [mul_zpow, ← inv_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      mul_comm e (x : ℤ)]
  rw [h, hab, ← zpow_natCast, ← zpow_mul, mul_comm (μ : ℤ), messageUnit_zpow]
  rfl

end LevelledHE.Lib.SEPairs

end
