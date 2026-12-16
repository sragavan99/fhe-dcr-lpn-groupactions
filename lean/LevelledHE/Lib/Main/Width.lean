module

public import LevelledHE.Defs.HE
public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Sanity.Width
import LevelledHE.Sanity.Levelled

/-! Fixed-width bit words for the D6 wrapper. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- The width of a secret-key word for either branch, independent of the key generation depth. -/
noncomputable def secretWidth (S : LevelledSetup) (n : ℕ) : ℕ :=
  open Classical in
  if S.Tests n then 2 * (S.prm n).t else 1

/-- The common width for both fresh ciphertexts and evaluated bundles. -/
noncomputable def ciphertextWidth (S : LevelledSetup) (n : ℕ) : ℕ :=
  open Classical in
  if S.Tests n then 4 * (S.prm n).t * (S.prm n).nu else 1

/-- The input width of the one-hop evaluator, before fresh words are padded. -/
noncomputable def freshWidth (S : LevelledSetup) (n : ℕ) : ℕ :=
  open Classical in
  if S.Tests n then 4 * (S.prm n).t else 1

/-- Pad the high end of a little-endian word, clipping a long word to the requested width. -/
def padWord (w : ℕ) (c : List Bool) : List Bool :=
  c.take w ++ List.replicate (w - c.length) false

@[simp] theorem length_padWord (w : ℕ) (c : List Bool) :
    (padWord w c).length = w := by
  simp only [padWord, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Removing the high padding recovers the original word. -/
theorem take_padWord (w : ℕ) (c : List Bool) (h : c.length ≤ w) :
    (padWord w c).take c.length = c := by
  rw [padWord, List.take_of_length_le h, List.take_left]

/-- Require the exact width after evaluation. An interrupted run can return any length. -/
def normalizeWord (w : ℕ) (c : List Bool) : List Bool :=
  if c.length = w then c else List.replicate w false

@[simp] theorem length_normalizeWord (w : ℕ) (c : List Bool) :
    (normalizeWord w c).length = w := by
  unfold normalizeWord
  split
  · assumption
  · exact List.length_replicate

/-- Write each factor in `t` bits, or a single zero on the clear branch. -/
noncomputable def secretWord (S : LevelledSetup) (n : ℕ) (sk : SecretKey) : List Bool :=
  open Classical in
  if S.Tests n then
    let t := (S.prm n).t
    match sk with
    | .empty => List.replicate (2 * t) false
    | .factors p q => writeBits t p ++ writeBits t q
  else [false]

@[simp] theorem length_secretWord (S : LevelledSetup) (n : ℕ) (sk : SecretKey) :
    (secretWord S n sk).length = secretWidth S n := by
  classical
  by_cases h : S.Tests n
  · cases sk <;> simp [secretWord, secretWidth, h, Sanity.Levelled.length_writeBits, two_mul]
  · simp [secretWord, secretWidth, h]

/-- The factors encoded in a secret key word. The clear key contains no factors. -/
noncomputable def secretOfWord (S : LevelledSetup) (n : ℕ) (sk : List Bool) : SecretKey :=
  open Classical in
  if S.Tests n then
    let t := (S.prm n).t
    .factors (natOfBits (sk.take t)) (natOfBits ((sk.drop t).take t))
  else .empty

/-- The two `t`-bit factors survive re-encoding. -/
theorem secretOfWord_factors (S : LevelledSetup) (n p q : ℕ) (h : S.Tests n)
    (hp : p < 2 ^ (S.prm n).t) (hq : q < 2 ^ (S.prm n).t) :
    secretOfWord S n (secretWord S n (.factors p q)) = .factors p q := by
  classical
  let t := (S.prm n).t
  simp only [secretOfWord, secretWord, ite_eq_left h]
  have htₚ := Sanity.Levelled.length_writeBits t p
  have htₛ := Sanity.Levelled.length_writeBits t q
  change SecretKey.factors (natOfBits ((writeBits t p ++ writeBits t q).take t))
    (natOfBits (((writeBits t p ++ writeBits t q).drop t).take t)) = _
  rw [List.take_left' htₚ, List.drop_left' htₚ, List.take_of_length_le htₛ.le,
    Sanity.Levelled.natOfBits_writeBits hp,
    Sanity.Levelled.natOfBits_writeBits hq]

/-- Fresh raw ciphertexts have the live width, even for the dummy key. -/
theorem length_raw_enc (S : LevelledSetup) (n : ℕ) (pk : PublicKey) (b : Bool) (c : List Bool)
    (hc : c ∈ (ProbComp.eval (S.enc n pk b).run).support) : c.length = freshWidth S n := by
  classical
  unfold LevelledSetup.enc at hc
  by_cases h : S.Tests n
  · simp only [ite_eq_left h, freshWidth] at hc ⊢
    cases pk with
    | empty =>
      simp [DrawComp.run, cappedRun] at hc
      subst c
      exact List.length_replicate
    | modulus m =>
      by_cases hm : m = 0
      · simp [hm, DrawComp.run, cappedRun] at hc
        subst c
        exact List.length_replicate
      · simp [hm, DrawComp.run, cappedRun] at hc
        obtain ⟨_, _, rfl⟩ := hc
        exact Sanity.Levelled.length_writeBits _ _
  · simp [h, DrawComp.run, cappedRun] at hc
    subst c
    simp [freshWidth, h]

/-- The fresh ciphertext fits in the common ciphertext width. -/
theorem freshWidth_le_ciphertextWidth (S : LevelledSetup) (n : ℕ) :
    freshWidth S n ≤ ciphertextWidth S n := by
  classical
  by_cases h : S.Tests n
  · simp only [freshWidth, ciphertextWidth, ite_eq_left h]
    have hν := Sanity.Levelled.nu_ge S n
    exact Nat.le_mul_of_pos_right _ (by omega)
  · simp [freshWidth, ciphertextWidth, h]

/-- The absolute ciphertext-width estimate of L20. -/
theorem ciphertextWidth_bound (S : LevelledSetup) (hθ : 1 ≤ S.theta) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (ciphertextWidth S n : ℝ) ≤ 65536 * Real.logb 2 n ^ ((S.theta : ℝ) + 2) := by
  classical
  obtain ⟨n₀, h₀⟩ := Sanity.Width.width_bound S.alpha S.theta S.delta' hθ
  refine ⟨n₀, fun n hn => ?_⟩
  by_cases h : S.Tests n
  · simpa only [ciphertextWidth, ite_eq_left h, LevelledSetup.prm] using (h₀ n hn).1
  · simpa only [ciphertextWidth, ite_eq_right h, Nat.cast_one] using (h₀ n hn).2

/-- Ciphertext width has polynomial growth, as required by compactness. -/
theorem ciphertextWidth_polyBounded (S : LevelledSetup) (hθ : 1 ≤ S.theta) :
    PolynomiallyBounded (ciphertextWidth S) := by
  obtain ⟨n₀, h₀⟩ := ciphertextWidth_bound S hθ
  let q : ℝ := (S.theta : ℝ) + 2
  let k := ⌈q⌉₊
  have hθr : (1 : ℝ) ≤ S.theta := by exact_mod_cast hθ
  refine ⟨k + 1, Filter.eventually_atTop.mpr ⟨max n₀ 65536, fun n hn => ?_⟩⟩
  have hwide : n₀ ≤ n := (le_max_left _ _).trans hn
  have hbig : 65536 ≤ n := (le_max_right _ _).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hbig' : (65536 : ℝ) ≤ n := by exact_mod_cast hbig
  have hlog₀ := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn₁
  have hlog₁ : Real.logb 2 n ≤ n := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hnpos).2
    rw [Real.rpow_natCast]
    exact_mod_cast (show n ≤ 2 ^ n from Nat.lt_two_pow_self.le)
  change ciphertextWidth S n ≤ n ^ (k + 1)
  exact_mod_cast (calc
    (ciphertextWidth S n : ℝ) ≤ 65536 * Real.logb 2 n ^ q := h₀ n hwide
    _ ≤ 65536 * (n : ℝ) ^ q := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hlog₀ hlog₁ (by dsimp [q]; linarith)) (by positivity)
    _ ≤ 65536 * (n : ℝ) ^ (k : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn₁ (Nat.le_ceil q)) (by positivity)
    _ = 65536 * (n : ℝ) ^ k := by rw [Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hbig' (by positivity))

end LevelledHE.Lib.Main

end
