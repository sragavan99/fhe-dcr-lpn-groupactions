module

public import LevelledHE.Lib.Assumptions.Noise
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sanity checks for `Defs/Assumptions.lean`

Paper: Preliminaries, "Assumptions": `asm:dcr`, `asm:lpn`, `def:replacement-noise`, and the
sentence after it: "A coordinate of law `𝒟_τ` is non-zero with probability `τ(1 - 1/r)` and, given
that it is non-zero, uniform in `𝔽_r ∖ {0}`. So, whenever `η ≤ 1 - 1/r`, the noise of `asm:lpn` has
law `𝒟_τ^m` with `τ = rη/(r-1) ≤ 1`."

Checked here: the modulus law of `asm:dcr` at `t = 3` (the pairs `(5, 7)` and `(7, 5)`, each of mass
`1/2`, which also separates it from the fixed fallback `(5, 7)`, of the same modulus `35`) and the
claim of `dcrPairs`'s docstring that `BalancedModulus.Valid` adds nothing for `t ≥ 3`; that the real
and random DCR inputs at `t = 3` have nested supports but different laws (a check of the two laws
at one size), also against mutant real laws with `ρ²` and with `ρ^{N+1}` in place of `ρ^N` (the
latter by the real input `(35, -1)`); `asm:dcr` written out (`dcrAssumption_iff`), which pins its
size and advantage exponents and its threshold order; the masses of the two noise laws
and the paper's identity between them, for every `r ≥ 2`; that at the noise rate `(r-1)/r` every
distinguisher has LPN advantage `0`; and that `asm:lpn` draws its noise at the rate `n^{-δ}`, which
lies in `[0, 1]` and tends to `0` (with the sign of `δ` flipped the noise would be uniform on
`𝔽_r ∖ {0}`).
-/

@[expose] public section

namespace LevelledHE.Sanity.Assumptions

open LevelledHE Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### The modulus law of `asm:dcr` -/

/-- **`BalancedModulus.Valid` adds nothing for `t ≥ 3`** (the claim of `dcrPairs`'s docstring):
distinct primes in `[2^(t-1), 2^t)` are odd and have bit length `t`. -/
theorem valid_of_mem_interval {t p q : ℕ} (ht : 3 ≤ t) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h1 : 2 ^ (t - 1) ≤ p) (h2 : p < 2 ^ t) (h3 : 2 ^ (t - 1) ≤ q) (h4 : q < 2 ^ t) :
    BalancedModulus.Valid (p, q) := by
  have h4le : 4 ≤ 2 ^ (t - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsize : ∀ x, 2 ^ (t - 1) ≤ x → x < 2 ^ t → x.size = t := by
    intro x hx1 hx2
    apply le_antisymm (Nat.size_le.mpr hx2)
    have := Nat.lt_size.mpr hx1
    omega
  exact ⟨hp, hq, hne, by simp; omega, by simp; omega,
    by simp only; rw [hsize p h1 h2, hsize q h3 h4]⟩

/-- Membership in `dcrPairs t`: distinct primes in the interval (and `Valid`). -/
theorem mem_dcrPairs {t : ℕ} (d : BalancedModulus.Desc) :
    d ∈ dcrPairs t ↔ d.p ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) ∧ d.q ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) := by
  simp [dcrPairs, Finset.mem_subtype, Finset.mem_product]

/-- At `t = 3` the primes of `[4, 8)` are `5` and `7`: the only modulus is `35`. -/
theorem modulus_of_mem_dcrPairs_3 (d : BalancedModulus.Desc) (hd : d ∈ dcrPairs 3) :
    d.modulus = 35 := by
  rw [mem_dcrPairs] at hd
  obtain ⟨⟨p, q⟩, hv⟩ := d
  simp only [Finset.mem_Ico] at hd
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hd
  simp only [BalancedModulus.Desc.modulus, BalancedModulus.Desc.p, BalancedModulus.Desc.q] at *
  norm_num at h1 h2 h3 h4
  have hp := hv.prime_fst; have hq := hv.prime_snd; have hne := hv.fst_ne_snd
  simp only at hp hq hne
  interval_cases p <;> interval_cases q <;> revert hp hq hne <;> norm_num

def d57 : BalancedModulus.Desc := ⟨(5, 7), by decide, by decide, by decide, by decide, by decide,
  by decide⟩

theorem d57_mem : d57 ∈ dcrPairs 3 := by
  rw [mem_dcrPairs]; decide

/-- `dcrModulusLaw 3` draws a valid description of `35`, and `(5, 7)` has positive mass. -/
theorem dcrModulusLaw_3 :
    (∀ d ∈ (dcrModulusLaw 3).support, d.modulus = 35) ∧ d57 ∈ (dcrModulusLaw 3).support := by
  have hne : (dcrPairs 3).Nonempty := ⟨d57, d57_mem⟩
  simp only [dcrModulusLaw, hne, dite_true, PMF.mem_support_uniformOfFinset_iff]
  exact ⟨modulus_of_mem_dcrPairs_3, d57_mem⟩

/-- The description `(7, 5)`. -/
def d75 : BalancedModulus.Desc := ⟨(7, 5), by decide, by decide, by decide, by decide, by decide,
  by decide⟩

/-- At `t = 3` there are exactly two valid ordered pairs, `(5, 7)` and `(7, 5)`. -/
theorem card_dcrPairs_3 : (dcrPairs 3).card = 2 := by decide

/-- **Both ordered pairs have mass `1/2`** under `dcrModulusLaw 3`. This pins the law beyond its
modulus: the fixed fallback `(5, 7)` (used when there is no valid pair) has the same modulus `35`, but
gives mass `1` to `(5, 7)` and `0` to `(7, 5)`. -/
theorem dcrModulusLaw_3_masses : dcrModulusLaw 3 d57 = 1 / 2 ∧ dcrModulusLaw 3 d75 = 1 / 2 := by
  have hne : (dcrPairs 3).Nonempty := ⟨d57, d57_mem⟩
  have h75 : d75 ∈ dcrPairs 3 := by rw [mem_dcrPairs]; decide
  simp only [dcrModulusLaw, hne, dite_true, PMF.uniformOfFinset_apply, d57_mem, h75, ite_true,
    card_dcrPairs_3]
  norm_num

/-- Mutant: pairs with `p = q` allowed. At `t = 3` it contains `(5, 5)`, so `N = 25` would occur. -/
def dcrPairsWithEqual (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico (2 ^ (t - 1)) (2 ^ t)) ×ˢ (Finset.Ico (2 ^ (t - 1)) (2 ^ t))).filter
    fun d => d.1.Prime ∧ d.2.Prime

theorem mutant_dcrPairsWithEqual : (5, 5) ∈ dcrPairsWithEqual 3 ∧
    ∀ d ∈ dcrPairs 3, d.val ≠ (5, 5) := by
  refine ⟨by simp [dcrPairsWithEqual]; norm_num, fun d hd h => ?_⟩
  have := modulus_of_mem_dcrPairs_3 d hd
  simp [BalancedModulus.Desc.modulus, BalancedModulus.Desc.p, BalancedModulus.Desc.q, h] at this

/-- `(2t - 2)^{ε}` at `t = 3`, `ε = 1`: `4`, so the size bound is `2^4` and the advantage bound `2^{-4}`. -/
theorem dcrExponent_3 : dcrExponent 1 3 = 4 := by norm_num [dcrExponent]

/-- The exponent `ε_D` is applied: `(2·3 - 2)^{1/2} = 2`. -/
theorem dcrExponent_3_half : dcrExponent (1 / 2) 3 = 2 := by
  rw [dcrExponent, show (2 * ((3 : ℕ) : ℝ) - 2) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **`asm:dcr` weakens as the exponent decreases**: a larger `ε_D` bounds larger tests by a smaller
advantage. -/
theorem dcrAssumption_mono {ε ε' : ℝ} (hε : ε' ≤ ε) (h : DCRAssumption ε) : DCRAssumption ε' := by
  intro D
  obtain ⟨t₀, ht₀⟩ := h D
  refine ⟨max t₀ 3, fun t ht ht3 a hsize => ?_⟩
  have hbase : (1 : ℝ) ≤ 2 * (t : ℝ) - 2 := by
    have : (3 : ℝ) ≤ t := by exact_mod_cast ht3
    linarith
  have hexp : dcrExponent ε' t ≤ dcrExponent ε t :=
    Real.rpow_le_rpow_of_exponent_le hbase hε
  have hS : (2 : ℝ) ^ dcrExponent ε' t ≤ (2 : ℝ) ^ dcrExponent ε t :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hsize' : D.SizeAtMostOn t a ((dcrReal t).support ∪ (dcrRandom t).support)
      ((2 : ℝ) ^ dcrExponent ε t) :=
    ⟨hsize.1.trans hS, fun x hx => (hsize.2 x hx).trans hS⟩
  exact (ht₀ t (le_of_max_le_left ht) ht3 a hsize').trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp))

/-- **`asm:lpn` weakens as the time exponent decreases** (smaller tests, same advantage bound). -/
theorem lpnAssumption_mono {ε ε' δ : ℝ} (hε : ε' ≤ ε) (h : LPNAssumption ε δ) :
    LPNAssumption ε' δ := by
  intro D m
  obtain ⟨n₀, hn₀⟩ := h D m
  refine ⟨max n₀ 1, fun n hn r _ hr hr2 hrlog a hsize => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hS : (2 : ℝ) ^ ((n : ℝ) ^ ε') ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le hn1 hε)
  exact hn₀ n (le_of_max_le_left hn) r hr hr2 hrlog a
    ⟨hsize.1.trans hS, fun x hx => (hsize.2 x hx).trans hS⟩

/-! ### Real and random DCR inputs -/

/-- Every real input is a random input: `ρ^N` is a unit. -/
theorem dcrReal_support_subset (t : ℕ) : (dcrReal t).support ⊆ (dcrRandom t).support := by
  intro x hx
  simp only [dcrReal, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
  obtain ⟨d, hd, ρ, -, rfl⟩ := hx
  simp only [dcrRandom, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  exact ⟨d, hd, ρ ^ d.modulus, PMF.mem_support_uniformOfFintype _, rfl⟩

theorem totient_1225 : Nat.totient (35 ^ 2) = 840 := by
  rw [show (35 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 2 by norm_num, Nat.totient_mul (by norm_num),
    Nat.totient_prime_pow (by norm_num) (by norm_num),
    Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num

/-- `2` is not a `35`-th power modulo `35²`: `N`-th powers satisfy `y^{φ(N)} = 1`, and
`2^{24} = 841` modulo `1225`. -/
theorem two_not_pow_35 (ρ : (ZMod (35 ^ 2))ˣ) : ((ρ ^ 35 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)) ≠ 2 := by
  intro h
  have h1 : ρ ^ (35 * 24) = 1 := by
    rw [show 35 * 24 = Nat.totient (35 ^ 2) by rw [totient_1225]]
    exact ZMod.pow_totient ρ
  have h2 : ((2 : ZMod (35 ^ 2))) ^ 24 = 1 := by
    rw [← h, ← Units.val_pow_eq_pow_val, ← pow_mul, h1, Units.val_one]
  revert h2; decide

/-- The word `(35, 2)`. -/
def x352 : List Bool := encDCRInput (35, 2)

/-- **The real and random DCR inputs have different laws** at `t = 3`: `(35, 2)` is a random input
but not a real one. (A mutant `dcrReal` that forgot `^N` would be literally `dcrRandom`.) This is a
support check at one size; that `asm:dcr` is not trivially true needs different laws at all large
`t`, which holds (the real mass of `(N, 1)` given `N` is `1/φ(N)`, the random one `1/(Nφ(N))`) but is
not checked here. -/
theorem dcrReal_ne_dcrRandom : x352 ∉ (dcrReal 3).support ∧ x352 ∈ (dcrRandom 3).support := by
  refine ⟨fun hx => ?_, ?_⟩
  · simp only [dcrReal, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨d, hd, ρ, -, h⟩ := hx
    have hmod := dcrModulusLaw_3.1 d hd
    have hinj := encDCRInput.injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨-, hval⟩ := hinj
    clear h
    revert ρ hval
    generalize d.modulus = N at hmod
    subst hmod
    intro ρ hval
    apply two_not_pow_35 ρ
    rw [← ZMod.natCast_zmod_val ((ρ ^ 35 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)), hval]
    rfl
  · simp only [dcrRandom, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨d57, dcrModulusLaw_3.2, ZMod.unitOfCoprime 2 (by show Nat.Coprime 2 (35 ^ 2); norm_num), ?_, ?_⟩
    · exact PMF.mem_support_uniformOfFintype _
    · rfl

/-- `4 = 2²` is not a `35`-th power modulo `35²`: `N`-th powers satisfy `y^{φ(N)} = 1`, and
`4^{24} = 456` modulo `1225`. -/
theorem four_not_pow_35 (ρ : (ZMod (35 ^ 2))ˣ) :
    ((ρ ^ 35 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)) ≠ 4 := by
  intro h
  have h1 : ρ ^ (35 * 24) = 1 := by
    rw [show 35 * 24 = Nat.totient (35 ^ 2) by rw [totient_1225]]
    exact ZMod.pow_totient ρ
  have h2 : ((4 : ZMod (35 ^ 2))) ^ 24 = 1 := by
    rw [← h, ← Units.val_pow_eq_pow_val, ← pow_mul, h1, Units.val_one]
  revert h2; decide

/-- The word `(35, 4)`. -/
def x354 : List Bool := encDCRInput (35, 4)

/-- **`(35, 4)` is a random DCR input at `t = 3` but not a real one**: `4` is a unit, and a square,
but not a `35`-th power modulo `35²`. (The word `(35, 2)` of `dcrReal_ne_dcrRandom` is not a
square either, so it cannot tell `ρ^N` from `ρ²`; this one can, see `mutant_dcrRealSquare`.) -/
theorem dcrReal_ne_dcrRandom_four : x354 ∉ (dcrReal 3).support ∧ x354 ∈ (dcrRandom 3).support := by
  refine ⟨fun hx => ?_, ?_⟩
  · simp only [dcrReal, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨d, hd, ρ, -, h⟩ := hx
    have hmod := dcrModulusLaw_3.1 d hd
    have hinj := encDCRInput.injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨-, hval⟩ := hinj
    clear h
    revert ρ hval
    generalize d.modulus = N at hmod
    subst hmod
    intro ρ hval
    apply four_not_pow_35 ρ
    rw [← ZMod.natCast_zmod_val ((ρ ^ 35 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)), hval]
    rfl
  · simp only [dcrRandom, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨d57, dcrModulusLaw_3.2, ZMod.unitOfCoprime 4 (by show Nat.Coprime 4 (35 ^ 2); norm_num),
      ?_, ?_⟩
    · exact PMF.mem_support_uniformOfFintype _
    · rfl

/-- Mutant: the real DCR input law with the randomizer squared, `(N, [ρ²]_{N²})`, in place of
`(N, [ρ^N]_{N²})`. -/
noncomputable def dcrRealSquare (t : ℕ) : PMF (List Bool) :=
  (dcrModulusLaw t).bind fun d =>
    (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).map fun ρ : (ZMod (d.modulus ^ 2))ˣ =>
      encDCRInput (d.modulus, ZMod.val ((ρ ^ 2 : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)))

/-- **The mutant `dcrRealSquare` is told apart from `dcrReal` by `(35, 4)`**: it is the input of the
mutant at `ρ = 2`, and not a real input. (Every check with `(35, 2)` alone passes on the mutant,
since `2` is not a square modulo `35²` either.) -/
theorem mutant_dcrRealSquare : x354 ∈ (dcrRealSquare 3).support ∧ x354 ∉ (dcrReal 3).support := by
  refine ⟨?_, dcrReal_ne_dcrRandom_four.1⟩
  simp only [dcrRealSquare, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  refine ⟨d57, dcrModulusLaw_3.2, ZMod.unitOfCoprime 2 (by show Nat.Coprime 2 (35 ^ 2); norm_num),
    PMF.mem_support_uniformOfFintype _, ?_⟩
  rfl

/-- The word `(35, 1224)`, with `1224 = -1` modulo `35²`. -/
def x351224 : List Bool := encDCRInput (35, 1224)

/-- **`(35, -1)` is a real DCR input** at `t = 3`: `(-1)^{35} = -1`. -/
theorem x351224_mem_dcrReal : x351224 ∈ (dcrReal 3).support := by
  simp only [dcrReal, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  refine ⟨d57, dcrModulusLaw_3.2, -1, PMF.mem_support_uniformOfFintype _, ?_⟩
  rfl

/-- Mutant: the real DCR input law with the exponent `N + 1` in place of `N`. -/
noncomputable def dcrRealSucc (t : ℕ) : PMF (List Bool) :=
  (dcrModulusLaw t).bind fun d =>
    (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).map fun ρ : (ZMod (d.modulus ^ 2))ˣ =>
      encDCRInput (d.modulus,
        ZMod.val ((ρ ^ (d.modulus + 1) : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)))

/-- `-1` is not a `36`-th power modulo `35²`: modulo `5`, every `36`-th power is `0` or `1`, and
`-1 ≡ 4`. -/
theorem not_pow_36 (ρ : (ZMod (35 ^ 2))ˣ) :
    ((ρ ^ (35 + 1) : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)) ≠ 1224 := by
  intro h
  have h5 := congrArg (ZMod.castHom (show 5 ∣ 35 ^ 2 by norm_num) (ZMod 5)) h
  rw [Units.val_pow_eq_pow_val, map_pow] at h5
  have key : ∀ x : ZMod 5,
      x ^ (35 + 1) ≠ (ZMod.castHom (show 5 ∣ 35 ^ 2 by norm_num) (ZMod 5)) 1224 := by
    decide
  exact key _ h5

/-- **The mutant with the exponent `N + 1` is told apart by `(35, -1)`** (gate 1a external audit,
group 1, finding 6): a real input, but not an input of the mutant. The absence checks with
`(35, 2)` and `(35, 4)` pass on this mutant, since neither is a `36`-th power either. -/
theorem mutant_dcrRealSucc : x351224 ∈ (dcrReal 3).support ∧ x351224 ∉ (dcrRealSucc 3).support := by
  refine ⟨x351224_mem_dcrReal, fun hx => ?_⟩
  simp only [dcrRealSucc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
  obtain ⟨d, hd, ρ, -, h⟩ := hx
  have hmod := dcrModulusLaw_3.1 d hd
  have hinj := encDCRInput.injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨-, hval⟩ := hinj
  clear h
  revert ρ hval
  generalize d.modulus = N at hmod
  subst hmod
  intro ρ hval
  apply not_pow_36 ρ
  rw [← ZMod.natCast_zmod_val ((ρ ^ (35 + 1) : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)), hval]
  rfl

/-- **`asm:dcr` written out** (the analogue of `lpnAssumption_iff_atRate`): the size bound
`2^{(2t-2)^{ε_D}}` on the advice and on the steps on both supports, the advantage bound
`2^{-(2t-2)^{ε_D}}` with the same exponent (real subtraction and power), the threshold `t₀` chosen
after the test and before the size `t` and the advice, and `t ≥ 3`. -/
theorem dcrAssumption_iff (εD : ℝ) : DCRAssumption εD ↔
    ∀ D : AdvisedTest, ∃ t₀ : ℕ, ∀ t ≥ t₀, 3 ≤ t → ∀ a : List Bool,
      ((a.length : ℝ) ≤ (2 : ℝ) ^ ((2 * (t : ℝ) - 2) ^ εD) ∧
        ∀ x ∈ (dcrReal t).support ∪ (dcrRandom t).support,
          (D.time ((t, a), x) : ℝ) ≤ (2 : ℝ) ^ ((2 * (t : ℝ) - 2) ^ εD)) →
      (D.advantage t a (dcrReal t) (dcrRandom t) : ℝ) ≤ (2 : ℝ) ^ (-((2 * (t : ℝ) - 2) ^ εD)) :=
  Iff.rfl

/-! ### Noise laws -/

theorem rate_values : (rate 2 : ℝ) = 1 ∧ (rate (-1) : ℝ) = 0 ∧ (rate (1 / 3) : ℝ) = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rate, Set.projIcc]
  norm_num

theorem rate_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (rate x : ℝ) = x :=
  Lib.Assumptions.rate_of_mem h0 h1

theorem card_erase_zero (r : ℕ) [NeZero r] :
    ((Finset.univ : Finset (ZMod r)).erase 0).card = r - 1 :=
  Lib.Assumptions.card_erase_zero r

theorem uniformOfFintype_apply_toReal' {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    ((PMF.uniformOfFintype α) a).toReal = (Fintype.card α : ℝ)⁻¹ :=
  Lib.Assumptions.uniformOfFintype_apply_toReal' a

/-- `uniformNonzero r`: mass `0` at `0` and `1/(r-1)` elsewhere. -/
theorem uniformNonzero_apply_toReal (r : ℕ) [NeZero r] (hr : 2 ≤ r) (a : ZMod r) :
    (uniformNonzero r a).toReal = if a = 0 then 0 else 1 / ((r : ℝ) - 1) :=
  Lib.Assumptions.uniformNonzero_apply_toReal r hr a

/-- **The noise of `asm:lpn`**: `0` with probability `1 - η`, each non-zero value `η/(r-1)`. -/
theorem lpnNoise_apply_toReal (r : ℕ) [NeZero r] (hr : 2 ≤ r) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (a : ZMod r) : (lpnNoise r η a).toReal = if a = 0 then 1 - η else η / ((r : ℝ) - 1) :=
  Lib.Assumptions.lpnNoise_apply_toReal r hr h0 h1 a

/-- **`𝒟_τ`** (`def:replacement-noise`): each value `τ/r`, plus `1 - τ` at `0`. -/
theorem replacementNoise_apply_toReal (r : ℕ) [NeZero r] {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (a : ZMod r) : (replacementNoise r τ a).toReal = (if a = 0 then 1 - τ else 0) + τ / r :=
  Lib.Assumptions.replacementNoise_apply_toReal r h0 h1 a

/-- At `r = 5`, `η = 1/10`: mass `9/10` at `0` and `1/40` at each non-zero value. -/
theorem lpnNoise_5 : (lpnNoise 5 (1 / 10) 0).toReal = 9 / 10 ∧
    (lpnNoise 5 (1 / 10) 3).toReal = 1 / 40 := by
  rw [lpnNoise_apply_toReal 5 (by norm_num) (by norm_num) (by norm_num),
    lpnNoise_apply_toReal 5 (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨by simp; norm_num, ?_⟩
  rw [ite_eq_right (by decide)]; norm_num

/-- At `r = 5`, `τ = 1/8`: mass `7/8 + 1/40 = 9/10` at `0` and `1/40` at each non-zero value. -/
theorem replacementNoise_5 : (replacementNoise 5 (1 / 8) 0).toReal = 9 / 10 ∧
    (replacementNoise 5 (1 / 8) 3).toReal = 1 / 40 := by
  rw [replacementNoise_apply_toReal 5 (by norm_num) (by norm_num),
    replacementNoise_apply_toReal 5 (by norm_num) (by norm_num)]
  refine ⟨by simp; norm_num, ?_⟩
  rw [ite_eq_right (by decide)]; norm_num

/-- The identity at a specific prime: `r = 5`, `η = 1/10`, `τ = 1/8`. -/
theorem lpnNoise_eq_replacementNoise_5 : lpnNoise 5 (1 / 10) = replacementNoise 5 (1 / 8) := by
  rw [Lib.Assumptions.lpnNoise_eq_replacementNoise 5 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- `𝒟_1` is uniform on `𝔽_r`. -/
theorem replacementNoise_one (r : ℕ) [NeZero r] :
    replacementNoise r 1 = PMF.uniformOfFintype (ZMod r) := by
  ext a
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    replacementNoise_apply_toReal r zero_le_one le_rfl, uniformOfFintype_apply_toReal',
    ZMod.card]
  simp

/-- **The side condition `η ≤ 1 - 1/r` of the paper's identity matters** (gate 1a external audit,
group 1, test D): at `r = 3`, `η = 1` the rate `rη/(r-1) = 3/2` exceeds `1` and is clamped, and
`𝒟_{3/2} = 𝒟_1` has mass `1/3` at `0`, while the noise of `asm:lpn` at rate `1` never gives `0`. -/
theorem lpnNoise_ne_replacementNoise_3_1 :
    (replacementNoise 3 ((3 : ℕ) * 1 / ((3 : ℕ) - 1)) 0).toReal = 1 / 3 ∧
      (lpnNoise 3 1 0).toReal = 0 := by
  have hr : rate ((3 : ℕ) * 1 / ((3 : ℕ) - 1)) = rate 1 :=
    Subtype.ext (by rw [rate_of_mem zero_le_one le_rfl]; simp [rate, Set.projIcc]; norm_num)
  have hrep : replacementNoise 3 ((3 : ℕ) * 1 / ((3 : ℕ) - 1)) = replacementNoise 3 1 := by
    simp only [replacementNoise, hr]
  refine ⟨?_, ?_⟩
  · rw [hrep, replacementNoise_one, uniformOfFintype_apply_toReal', ZMod.card]; norm_num
  · rw [lpnNoise_apply_toReal 3 (by norm_num) zero_le_one le_rfl]; simp

/-- **At the noise rate `η = (r-1)/r` every distinguisher has LPN advantage `0`**: the noise is then
uniform, so `A s + e` is uniform. (With the paper's `η = n^{-δ}` the advantage need not vanish.) -/
theorem lpn_advantage_zero_at_full_noise (r m n : ℕ) [NeZero r] (hr : 2 ≤ r)
    (D : Matrix (Fin m) (Fin n) (ZMod r) → (Fin m → ZMod r) → ProbComp Bool) :
    LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod r))
      (PMF.pi fun _ : Fin m => lpnNoise r (((r : ℝ) - 1) / r)) D = 0 := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have hτ : (r : ℝ) * (((r : ℝ) - 1) / r) / ((r : ℝ) - 1) = 1 := by
    field_simp
  have h := Lib.Assumptions.lpnNoise_eq_replacementNoise r hr (η := ((r : ℝ) - 1) / r)
    (div_nonneg (by linarith) (by linarith)) (by rw [hτ])
  rw [hτ, replacementNoise_one] at h
  rw [h, PMF.pi_uniformOfFintype]
  exact LWE.advantage_uniform_error_eq_zero _ D

/-- Mutant: the noise of `asm:lpn` with a uniform value in all of `𝔽_r` (zero included) at rate `η`,
that is `𝒟_η` instead of `𝒟_{rη/(r-1)}`: its mass at `0` is `9/10 + 1/50` at `r = 5`, `η = 1/10`. -/
theorem mutant_noiseWithZero :
    (replacementNoise 5 (1 / 10) 0).toReal ≠ (lpnNoise 5 (1 / 10) 0).toReal := by
  rw [replacementNoise_apply_toReal 5 (by norm_num) (by norm_num), lpnNoise_5.1]
  simp; norm_num

/-- Mutant: `𝒟_τ` replacing by a uniform *non-zero* value (`lpnNoise` at rate `τ`): at `r = 5`,
`τ = 1/8` its mass at `0` is `7/8`, not `9/10`. -/
theorem mutant_replacementNonzero :
    (lpnNoise 5 (1 / 8) 0).toReal ≠ (replacementNoise 5 (1 / 8) 0).toReal := by
  rw [lpnNoise_apply_toReal 5 (by norm_num) (by norm_num) (by norm_num), replacementNoise_5.1]
  simp; norm_num

/-- Mutant: a coin showing `true` with probability `1 - η` (the rate read the wrong way round). -/
noncomputable def lpnNoiseFlipped (r : ℕ) [NeZero r] (η : ℝ) : PMF (ZMod r) :=
  (PMF.coin (rate (1 - η))).bind fun nonzero => if nonzero then uniformNonzero r else PMF.pure 0

theorem mutant_lpnNoiseFlipped :
    (lpnNoiseFlipped 5 (1 / 10) 0).toReal ≠ (lpnNoise 5 (1 / 10) 0).toReal := by
  rw [lpnNoise_5.1, lpnNoiseFlipped, PMF.bind_apply, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, PMF.coin_apply_toReal, PMF.coin_apply_toReal,
    uniformNonzero_apply_toReal 5 (by norm_num), rate_of_mem (by norm_num) (by norm_num),
    PMF.pure_apply]
  simp; norm_num

/-! ### The noise rate of `asm:lpn` -/

/-- `asm:lpn` with the noise rate as a parameter `η`: word for word `LPNAssumption`, except that the
coordinates of the noise have law `lpnNoise r (η n)`. -/
def LPNAssumptionAtRate (εL : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ D : AdvisedTest, ∀ m : Polynomial ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (r : ℕ) [NeZero r], r.Prime → r ≠ 2 → (r : ℝ) ≤ Real.logb 2 n ^ 2 →
    ∀ a : List Bool,
      D.SizeAtMostOn n a (Set.range (encLPNInput r (m.eval n) n)) ((2 : ℝ) ^ ((n : ℝ) ^ εL)) →
      (LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod r))
          (PMF.pi fun _ : Fin (m.eval n) => lpnNoise r (η n))
          (fun A b => D.run ((n, a), encLPNInput r (m.eval n) n (A, b))) : ℝ) ≤ 1 / 2

/-- The noise rate of `asm:lpn` at dimension `n`: `η = n^{-δ}`. -/
noncomputable def lpnRate (δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-δ)

/-- **`LPNAssumption` draws its noise at the rate `n^{-δ}`** (by definition). This pins the rate:
with the sign of `δ` flipped, or with any other rate, in `LPNAssumption`, this check fails, and the
checks below say what the rate `lpnRate δ` is. -/
theorem lpnAssumption_iff_atRate (εL δ : ℝ) :
    LPNAssumption εL δ ↔ LPNAssumptionAtRate εL (lpnRate δ) :=
  Iff.rfl

/-- **The rate is a probability**: `0 ≤ n^{-δ} ≤ 1` for `n ≥ 1` and `δ ≥ 0`, so `rate` does not clamp
it. With the sign flipped (`n^δ ≥ 1`) the rate would be clamped to `1` (`lpnNoise_rateFlipped`). -/
theorem lpnRate_mem {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ lpnRate δ n ∧ lpnRate δ n ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)⟩

/-- **The rate tends to `0`** for `δ > 0`: the noise of `asm:lpn` is low. It would catch a rate that does
not vanish, such as `n^δ` (sign flipped) or `1 - n^{-δ}`. -/
theorem lpnRate_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (lpnRate δ) Filter.atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop

/-- At `n = 4`, `δ = 1/2`: the rate is `4^{-1/2} = 1/2`. -/
theorem lpnRate_4_half : lpnRate (1 / 2) 4 = 1 / 2 := by
  rw [lpnRate, show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `asm:lpn` speaks about `r = 3` at `n = 4`: `3 ≤ log₂(4)² = 4`. -/
theorem r3_allowed_at_4 : ((3 : ℕ) : ℝ) ≤ Real.logb 2 (4 : ℕ) ^ 2 := by
  have : Real.logb 2 (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
  rw [this]; norm_num

/-- **At `n = 4`, `δ = 1/2` the noise of `asm:lpn` is `0` with probability `1/2`**, for every `r ≥ 2`
(each non-zero value `1/(2(r-1))`); in particular it is not `uniformNonzero r`, which never
gives `0`. -/
theorem lpnNoise_rate_4_half (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    (lpnNoise r (lpnRate (1 / 2) 4) 0).toReal = 1 / 2 ∧
      lpnNoise r (lpnRate (1 / 2) 4) ≠ uniformNonzero r := by
  have h0 : (lpnNoise r (lpnRate (1 / 2) 4) 0).toReal = 1 / 2 := by
    rw [lpnRate_4_half, lpnNoise_apply_toReal r hr (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h0, fun h => ?_⟩
  rw [h, uniformNonzero_apply_toReal r hr] at h0
  norm_num at h0

/-- Mutant: the rate with the sign of the exponent flipped, `n^δ`. -/
noncomputable def lpnRateFlipped (δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ δ

/-- The flipped rate is at least `1`, so `rate` clamps it to `1` and the noise is uniform on
`𝔽_r ∖ {0}`, for every `n ≥ 1` and `δ ≥ 0`: the mutant assumption would speak of full-weight noise. -/
theorem lpnNoise_rateFlipped {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) [NeZero r] :
    lpnNoise r (lpnRateFlipped δ n) = uniformNonzero r := by
  have h1 : (1 : ℝ) ≤ lpnRateFlipped δ n := Real.one_le_rpow (by exact_mod_cast hn) hδ
  have hr : rate (lpnRateFlipped δ n) = 1 := Subtype.ext (by rw [rate, Set.projIcc_of_right_le _ h1]; rfl)
  ext a
  simp only [lpnNoise, hr, PMF.bind_apply, tsum_bool]
  rw [PMF.coin_apply, PMF.coin_apply]
  simp

/-- **The flipped rate is told apart**: at `n = 4`, `δ = 1/2`, `r = 3` (a prime `asm:lpn` speaks
about at `n = 4`, `r3_allowed_at_4`), its noise is `uniformNonzero 3`, while that of `asm:lpn` is not. -/
theorem mutant_lpnRateFlipped :
    lpnNoise 3 (lpnRateFlipped (1 / 2) 4) ≠ lpnNoise 3 (lpnRate (1 / 2) 4) := by
  rw [lpnNoise_rateFlipped (by norm_num) (by norm_num) 3]
  exact fun h => (lpnNoise_rate_4_half 3 (by norm_num)).2 h.symm

end LevelledHE.Sanity.Assumptions

end
