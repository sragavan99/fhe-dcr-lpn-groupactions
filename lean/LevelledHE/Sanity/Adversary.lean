module

public import LevelledHE.Defs.Adversary
public import LevelledHE.Defs.Assumptions
public import CslibFrontier.Tactic.RealizePPT
public import CslibFrontier.Tactic.EncLen
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Data.ZMod.Units

/-!
# Sanity checks for `Defs/Adversary.lean`

Decision L1: "a circuit of size at most `S`" is "one fixed machine, within `S` steps on the inputs
that matter, with an advice word of at most `S` bits". Checked here:
- an `AdvisedTest` exists whose machine reads its input (the first bit of the word): its advantage
  between the point laws at `[true]` and `[false]` is `1`, and its step schedule is polynomial in
  the length of its encoded input (from cslib-frontier's `isPPTOn_iff_exists_polyBounded_computesInTimeOn`);
- an `AdvisedTest` with an explicit schedule (one fair coin, `1` step) has size at most `S` exactly
  when its advice has at most `S` bits and `1 ≤ S` (the step floor), on a nonempty set of inputs;
  its advantage is `0` between any two laws, so it satisfies the conclusion of `asm:dcr` at every
  `t`;
- the input-reading test is within the size bounds of both assumptions for all large sizes, so
  `asm:dcr` and `asm:lpn` both constrain it (for every polynomial `m` and every prime `r ≤ log² n`
  in the case of `asm:lpn`; the odd-prime restriction of `asm:lpn` is not needed for the size
  bound);
- `advantage` is the absolute difference of acceptance probabilities (symmetric, `0` on equal laws);
- an advice-dependent test compares the encoded input with its advice word. At `t = 3` it
  distinguishes the actual DCR laws with advantage `1/840` by testing the encoding of `(35, 36)`.
-/

@[expose] public section

namespace LevelledHE.Sanity.Adversary

open LevelledHE Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### A test that reads its input -/

/-- The program that outputs the first bit of the input word (`false` on the empty word). -/
def readFirstRun : (ℕ × List Bool) × List Bool → ProbComp Bool := fun p => pure (p.2.headD false)

theorem readFirst_ppt : IsPPTOn encAdvisedInput encBool readFirstRun := by
  unfold readFirstRun encAdvisedInput encAdvisedInputWith
  realize_ppt

theorem readFirst_schedule : ∃ time, PolyBounded (fun a => (encAdvisedInput a).length) time ∧
    ComputesInTimeOn encAdvisedInput encBool time readFirstRun :=
  isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp readFirst_ppt

/-- **An advised test whose machine reads its input.** -/
noncomputable def readFirst : AdvisedTest where
  run := readFirstRun
  time := readFirst_schedule.choose
  realized := readFirst_schedule.choose_spec.2

/-- Its step schedule is bounded by a polynomial in the length of its whole encoded input. -/
theorem readFirst_time_poly : ∃ c d : ℕ, ∀ k a x,
    readFirst.time ((k, a), x) ≤ c * ((encAdvisedInput ((k, a), x)).length + 1) ^ d := by
  obtain ⟨c, d, h⟩ := readFirst_schedule.choose_spec.1.exists_le
  exact ⟨c, d, fun k a x => h ((k, a), x)⟩

/-- **It distinguishes `[true]` from `[false]` with advantage `1`**, at every size and advice. (These
point laws are not experiment laws: on encoded DCR or LPN inputs the first bit is the frame of the
first component, the same in both experiments, so the test is blind to the challenge there.) -/
theorem readFirst_advantage (k : ℕ) (a : List Bool) :
    readFirst.advantage k a (PMF.pure [true]) (PMF.pure [false]) = 1 := by
  simp [AdvisedTest.advantage, distinguishingGame, AdvisedTest.atSize, readFirst, readFirstRun,
    Game.advantage, Game.succProbability]

/-! ### A certified test of the DCR challenge and advice -/

private def dcrTarget : List Bool := encDCRInput (35, 36)

private def compareAdviceRun : (ℕ × List Bool) × List Bool → ProbComp Bool :=
  fun p => pure (p.2 == p.1.2)

private theorem compareAdvicePPT : IsPPTOn encAdvisedInput encBool compareAdviceRun := by
  unfold compareAdviceRun encAdvisedInput encAdvisedInputWith
  realize_ppt

private theorem compareAdviceSchedule :
    ∃ time, PolyBounded (fun a => (encAdvisedInput a).length) time ∧
      ComputesInTimeOn encAdvisedInput encBool time compareAdviceRun :=
  isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp compareAdvicePPT

/-- Compare the encoded challenge word with the advice word. -/
private noncomputable def compareAdvice : AdvisedTest where
  run := compareAdviceRun
  time := compareAdviceSchedule.choose
  realized := compareAdviceSchedule.choose_spec.2

/-- At the same size and input word, changing the advice changes the answer.
Discarding the advice would make both runs return false. -/
private theorem compareAdvice_reads_advice :
    compareAdvice.atSize 3 dcrTarget dcrTarget = pure true ∧
      compareAdvice.atSize 3 [] dcrTarget = pure false := by
  constructor <;> rfl

private def dcrSwappedDesc : BalancedModulus.Desc :=
  ⟨(7, 5), by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem dcrPairs_three : dcrPairs 3 = {defaultDesc, dcrSwappedDesc} := by decide

private theorem dcrThree_bind (f : BalancedModulus.Desc → PMF (List Bool))
    (hswap : f dcrSwappedDesc = f defaultDesc) :
    (dcrModulusLaw 3).bind f = f defaultDesc := by
  rw [← PMF.bind_const (dcrModulusLaw 3) (f defaultDesc)]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  have hne : (dcrPairs 3).Nonempty := ⟨defaultDesc, by rw [dcrPairs_three]; simp⟩
  rw [dcrModulusLaw, dite_eq_left hne] at hd
  have hmem := (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hne d).mp hd
  rw [dcrPairs_three, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · rfl
  · exact hswap

private theorem dcrThree_unitCard : Fintype.card (ZMod (defaultDesc.modulus ^ 2))ˣ = 840 := by
  rw [ZMod.card_units_eq_totient, show defaultDesc.modulus ^ 2 = 5 ^ 2 * 7 ^ 2 by rfl,
    Nat.totient_mul (by decide), Nat.totient_prime_pow_succ (show Nat.Prime 5 by decide) 1,
    Nat.totient_prime_pow_succ (show Nat.Prime 7 by decide) 1]
  decide

private theorem dcrThree_real_mass : dcrReal 3 dcrTarget = 0 := by
  unfold dcrReal
  rw [dcrThree_bind _ rfl]
  refine Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun rho _ heq => ?_
  let power := rho ^ defaultDesc.modulus
  have hval : (power : ZMod (defaultDesc.modulus ^ 2)).val = 36 :=
    congrArg Prod.snd (encDCRInput.injective heq)
  have hz : (power : ZMod (defaultDesc.modulus ^ 2)) = 36 :=
    ZMod.val_injective _ (hval.trans (show (36 : ZMod (defaultDesc.modulus ^ 2)).val = 36 from rfl).symm)
  have hpow : rho ^ (defaultDesc.modulus * 24) = 1 := by
    rw [show defaultDesc.modulus * 24 = Fintype.card (ZMod (defaultDesc.modulus ^ 2))ˣ
      from dcrThree_unitCard.symm]
    exact pow_card_eq_one
  rw [pow_mul] at hpow
  have hpow' := congrArg (fun rho : (ZMod (defaultDesc.modulus ^ 2))ˣ =>
    (rho : ZMod (defaultDesc.modulus ^ 2))) hpow
  change ((power ^ 24 : (ZMod (defaultDesc.modulus ^ 2))ˣ) :
    ZMod (defaultDesc.modulus ^ 2)) = 1 at hpow'
  rw [Units.val_pow_eq_pow_val, hz] at hpow'
  exact (by decide : (36 : ZMod (defaultDesc.modulus ^ 2)) ^ 24 ≠ 1) hpow'

private theorem dcrThree_random_mass : dcrRandom 3 dcrTarget = (840 : ℝ≥0∞)⁻¹ := by
  unfold dcrRandom
  rw [dcrThree_bind _ rfl]
  let rho : (ZMod (defaultDesc.modulus ^ 2))ˣ := ZMod.unitOfCoprime 36 (by decide)
  have hrho : (rho : ZMod (defaultDesc.modulus ^ 2)).val = 36 := by
    rw [show (rho : ZMod (defaultDesc.modulus ^ 2)) = 36 from ZMod.coe_unitOfCoprime 36 _]
    rfl
  refine (Cslib.Probability.PMF.map_apply_eq_of_unique _ (a₀ := rho) ?_ ?_).trans ?_
  · rw [hrho]
    rfl
  · intro a _ h
    apply Units.ext
    apply ZMod.val_injective
    exact (congrArg Prod.snd (encDCRInput.injective h)).trans hrho.symm
  · rw [PMF.uniformOfFintype_apply, dcrThree_unitCard, Nat.cast_ofNat]

/-- On the actual DCR laws at size 3, the word for `(35, 36)` has random mass `1/840` and no
real mass. This check distinguishes the real experiment from one that returns the random law. -/
private theorem compareAdvice_dcr_advantage :
    compareAdvice.advantage 3 dcrTarget (dcrReal 3) (dcrRandom 3) = 1 / 840 := by
  have accepts (law : PMF (List Bool)) :
      (distinguishingGame law (compareAdvice.atSize 3 dcrTarget)) true = law dcrTarget := by
    simp only [distinguishingGame_eq_bind, AdvisedTest.atSize, compareAdvice, compareAdviceRun,
      ProbComp.eval_pure]
    have hbeq (x : List Bool) : (x == dcrTarget) = decide (x = dcrTarget) := by
      by_cases h : x = dcrTarget <;> simp [h]
    simp only [hbeq]
    exact Cslib.Probability.PMF.bind_pure_decide_eq_apply_true' law dcrTarget
  simp only [AdvisedTest.advantage, Game.advantage, Game.succProbability, accepts, dcrThree_real_mass,
    dcrThree_random_mass, ENNReal.toNNReal_zero, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  norm_num

/-! ### A test with an explicit schedule -/

/-- One fair coin, in one step, whatever the input. -/
noncomputable def coinTest : AdvisedTest where
  run := fun _ => ProbComp.uniform Bool
  time := fun _ => 1
  realized := ComputesInTimeOn.uniform_bool encAdvisedInput

/-- **Size at most `S`** holds for the coin test, on a nonempty set `X` of inputs, exactly when the
advice has at most `S` bits and `1 ≤ S` (its one step: the time floor). On an empty set the step
clause is vacuous and only the advice is charged. -/
theorem coinTest_sizeAtMostOn (k : ℕ) (a : List Bool) (X : Set (List Bool)) (hX : X.Nonempty)
    (S : ℝ) : coinTest.SizeAtMostOn k a X S ↔ (a.length : ℝ) ≤ S ∧ 1 ≤ S := by
  obtain ⟨x, hx⟩ := hX
  simp only [AdvisedTest.SizeAtMostOn, coinTest, Nat.cast_one]
  exact ⟨fun h => ⟨h.1, h.2 x hx⟩, fun h => ⟨h.1, fun _ _ => h.2⟩⟩

/-- Too much advice: two bits of advice exceed the size bound `1`. -/
theorem coinTest_not_sizeAtMostOn (k : ℕ) (X : Set (List Bool)) :
    ¬ coinTest.SizeAtMostOn k [true, true] X 1 := fun h => by
  have := h.1; norm_num at this

/-- Mutant: size counting steps only, not advice. The coin test with two bits of advice would have
"size at most `1`". -/
def SizeStepsOnly (D : AdvisedTest) (k : ℕ) (a : List Bool) (X : Set (List Bool)) (S : ℝ) : Prop :=
  ∀ x ∈ X, (D.time ((k, a), x) : ℝ) ≤ S

theorem mutant_sizeStepsOnly (k : ℕ) (X : Set (List Bool)) :
    SizeStepsOnly coinTest k [true, true] X 1 := fun _ _ => by simp [coinTest]

/-- The fair coin accepts with probability `1/2` whatever the law of its input, so its advantage is
`0` between any two laws. -/
theorem coinTest_advantage (k : ℕ) (a : List Bool) (P P' : PMF (List Bool)) :
    coinTest.advantage k a P P' = 0 := by
  have h : ∀ Q : PMF (List Bool), distinguishingGame Q (coinTest.atSize k a) =
      ProbComp.eval (ProbComp.uniform Bool) := by
    intro Q
    rw [distinguishingGame_eq_bind]
    simp only [AdvisedTest.atSize, coinTest]
    exact PMF.bind_const _ _
  rw [AdvisedTest.advantage, h, h, Game.advantage_self]

/-- **The coin test satisfies the conclusion of `asm:dcr`** at every `t ≥ 3`, every exponent and
every advice: an assumption about all tests is consistent with this one. -/
theorem coinTest_dcr (εD : ℝ) (t : ℕ) (a : List Bool) :
    (coinTest.advantage t a (dcrReal t) (dcrRandom t) : ℝ) ≤ (2 : ℝ) ^ (-dcrExponent εD t) := by
  rw [coinTest_advantage]; positivity

/-! ### The input-reading test is within the size bound of `asm:dcr` -/

/-- `c (12t + 5)^d ≤ 2^{(2t-2)^ε}` for all large `t`: a polynomial in `t` is eventually below the
size bound of `asm:dcr`. -/
theorem eventually_poly_le (ε : ℝ) (hε : 0 < ε) (c d : ℕ) :
    ∀ᶠ t : ℕ in Filter.atTop, ((c * (12 * t + 5) ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 * (t : ℝ) - 2) ^ ε) := by
  have hu : Filter.Tendsto (fun t : ℕ => 2 * (t : ℝ) - 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlog := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop hε))
    (show 0 < Real.log 2 / (2 * (d + 1)) by positivity)
  have hpow := (tendsto_rpow_atTop hε).eventually_ge_atTop
    ((Real.log (c + 1) + d * Real.log 9) * 2 / Real.log 2)
  have hev : ∀ᶠ u : ℝ in Filter.atTop,
      Real.log (c + 1) + d * Real.log 9 + d * Real.log u ≤ u ^ ε * Real.log 2 := by
    filter_upwards [hlog, hpow, Filter.eventually_ge_atTop 1] with u h1 h2 h3
    have hlu : 0 ≤ Real.log u := Real.log_nonneg h3
    have hup : 0 ≤ u ^ ε := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlu, Real.norm_of_nonneg hup] at h1
    have ha : (d : ℝ) * Real.log u ≤ Real.log 2 / 2 * u ^ ε := by
      have : (d : ℝ) * Real.log u ≤ d * (Real.log 2 / (2 * (d + 1)) * u ^ ε) :=
        mul_le_mul_of_nonneg_left h1 hd
      have h' : (d : ℝ) * (Real.log 2 / (2 * (d + 1))) ≤ Real.log 2 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    have hb : Real.log (c + 1) + d * Real.log 9 ≤ Real.log 2 / 2 * u ^ ε := by
      rw [div_le_iff₀ hl2] at h2
      nlinarith
    linarith
  filter_upwards [hu.eventually hev, Filter.eventually_ge_atTop 4] with t ht ht4
  have ht4' : (4 : ℝ) ≤ t := by exact_mod_cast ht4
  set u := 2 * (t : ℝ) - 2 with hu_def
  have hu1 : 1 ≤ u := by linarith
  have hpos : 0 < ((c : ℝ) + 1) * (9 * u) ^ d := by positivity
  have hle : ((c * (12 * t + 5) ^ d : ℕ) : ℝ) ≤ ((c : ℝ) + 1) * (9 * u) ^ d := by
    push_cast
    have h12 : (12 * (t : ℝ) + 5) ≤ 9 * u := by rw [hu_def]; linarith
    have := pow_le_pow_left₀ (by positivity) h12 d
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 12 * t + 5 by positivity) d]
  refine hle.trans ?_
  rw [← Real.log_le_log_iff hpos (by positivity), Real.log_rpow two_pos,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by linarith)]
  linarith

/-- The encoded input `((1^t, []), (N, y))` has at most `12t + 4` bits when `N < 2^{2t}` and
`y < 2^{4t}`. -/
theorem length_encAdvised_dcr (t N y : ℕ) (hN : N < 2 ^ (2 * t)) (hy : y < 2 ^ (4 * t)) :
    (encAdvisedInput ((t, []), encDCRInput (N, y))).length ≤ 12 * t + 4 := by
  have hNs : (encNat N).length ≤ 2 * t := by
    show N.bits.length ≤ _
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr hN
  have hys : (encNat y).length ≤ 4 * t := by
    show y.bits.length ≤ _
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr hy
  enc_len

/-- Every modulus drawn by `dcrModulusLaw t` is below `2^{2t}` (`t ≥ 3`). -/
theorem modulus_lt (t : ℕ) (ht : 3 ≤ t) (d : BalancedModulus.Desc)
    (hd : d ∈ (dcrModulusLaw t).support) : d.modulus < 2 ^ (2 * t) := by
  have h64 : 64 ≤ 2 ^ (2 * t) :=
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold dcrModulusLaw at hd
  split_ifs at hd with hne
  · rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hd
    simp only [dcrPairs, Finset.mem_subtype, Finset.mem_product, Finset.mem_Ico] at hd
    obtain ⟨⟨-, hp⟩, -, hq⟩ := hd
    show d.val.1 * d.val.2 < _
    rw [show 2 * t = t + t by ring, pow_add]
    exact Nat.mul_lt_mul'' hp hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    show 5 * 7 < _
    omega

/-- Every DCR input at `t ≥ 3`, real or random, is `(N, y)` with `N < 2^{2t}` and `y < 2^{4t}`. -/
theorem dcr_input_bound (t : ℕ) (ht : 3 ≤ t) (x : List Bool)
    (hx : x ∈ (dcrReal t).support ∪ (dcrRandom t).support) :
    ∃ N y, N < 2 ^ (2 * t) ∧ y < 2 ^ (4 * t) ∧ x = encDCRInput (N, y) := by
  have key : ∀ d : BalancedModulus.Desc, d ∈ (dcrModulusLaw t).support →
      ∀ z : ZMod (d.modulus ^ 2), d.modulus < 2 ^ (2 * t) ∧ z.val < 2 ^ (4 * t) := by
    intro d hd z
    have hN := modulus_lt t ht d hd
    refine ⟨hN, (ZMod.val_lt z).trans ?_⟩
    rw [show 4 * t = 2 * t * 2 by ring, pow_mul]
    exact Nat.pow_lt_pow_left hN (by norm_num)
  rcases hx with hx | hx
  · simp only [dcrReal, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨d, hd, ρ, -, rfl⟩ := hx
    have := key d hd ((ρ ^ d.modulus : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2))
    exact ⟨_, _, this.1, this.2, rfl⟩
  · simp only [dcrRandom, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨d, hd, ρ, -, rfl⟩ := hx
    have := key d hd (ρ : ZMod (d.modulus ^ 2))
    exact ⟨_, _, this.1, this.2, rfl⟩

/-- **Non-vacuity of `asm:dcr` for a test that reads its input**: for every `ε > 0`, the test
`readFirst` with empty advice has size at most `2^{(2t-2)^ε}` on the DCR inputs for all large `t`. -/
theorem readFirst_dcr_size (ε : ℝ) (hε : 0 < ε) : ∃ t₀ : ℕ, ∀ t ≥ t₀,
    readFirst.SizeAtMostOn t [] ((dcrReal t).support ∪ (dcrRandom t).support)
      ((2 : ℝ) ^ dcrExponent ε t) := by
  obtain ⟨c, d, hcd⟩ := readFirst_time_poly
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (eventually_poly_le ε hε c d)
  refine ⟨max t₁ 3, fun t ht => ⟨by simp; positivity, fun x hx => ?_⟩⟩
  have ht3 : 3 ≤ t := le_of_max_le_right ht
  obtain ⟨N, y, hN, hy, rfl⟩ := dcr_input_bound t ht3 x hx
  have hlen := length_encAdvised_dcr t N y hN hy
  have h1 : readFirst.time ((t, []), encDCRInput (N, y)) ≤ c * (12 * t + 5) ^ d :=
    (hcd t [] _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
  calc ((readFirst.time ((t, []), encDCRInput (N, y)) : ℕ) : ℝ)
      ≤ ((c * (12 * t + 5) ^ d : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := ht₁ t (le_of_max_le_left ht)

/-- Hence `asm:dcr` bounds the advantage of `readFirst` (with empty advice) for all large `t`: the
assumption is not vacuous for tests that read their input. -/
theorem dcr_constrains_readFirst (ε : ℝ) (hε : 0 < ε) (h : DCRAssumption ε) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, (readFirst.advantage t [] (dcrReal t) (dcrRandom t) : ℝ) ≤
      (2 : ℝ) ^ (-dcrExponent ε t) := by
  obtain ⟨t₁, h₁⟩ := h readFirst
  obtain ⟨t₂, h₂⟩ := readFirst_dcr_size ε hε
  exact ⟨max (max t₁ t₂) 3, fun t ht =>
    h₁ t (le_of_max_le_left (le_of_max_le_left ht)) (le_of_max_le_right ht) []
      (h₂ t (le_of_max_le_right (le_of_max_le_left ht)))⟩

/-! ### The input-reading test is within the size bound of `asm:lpn` -/

/-- An entry of `𝔽_r` is encoded in at most `r + 1` bits. -/
theorem length_encZMod_le (r : ℕ) [NeZero r] (a : ZMod r) :
    (encIntBin (ZMod.cast a : ℤ)).length ≤ r + 1 := by
  rw [length_encIntBin, ZMod.cast_eq_val, Int.natAbs_natCast]
  have : a.val.size ≤ r := Nat.size_le.mpr ((ZMod.val_lt a).trans Nat.lt_two_pow_self)
  omega

theorem length_encZModVec_le (m r : ℕ) [NeZero r] (b : Fin m → ZMod r) :
    (encZModVec m r b).length ≤ m * (2 * (r + 1) + 1) := by
  show (encList encIntBin (List.ofFn fun i : Fin m => ZMod.cast (b i))).length ≤ _
  have h := length_encList_le encIntBin (List.ofFn fun i : Fin m => (ZMod.cast (b i) : ℤ))
    (b := r + 1) fun z hz => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact length_encZMod_le r (b i)
  simpa using h

theorem length_encZModMatrix_le (m n r : ℕ) [NeZero r] (A : Matrix (Fin m) (Fin n) (ZMod r)) :
    (encZModMatrix m n r A).length ≤ m * (2 * (n * (2 * (r + 1) + 1)) + 1) := by
  show (encList (encList encIntBin) (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n =>
    ZMod.cast (A i j))).length ≤ _
  have h := length_encList_le (encList encIntBin) (List.ofFn fun i : Fin m =>
      List.ofFn fun j : Fin n => (ZMod.cast (A i j) : ℤ))
    (b := n * (2 * (r + 1) + 1)) fun row hrow => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      exact length_encZModVec_le n r (A i)
  simpa using h

/-- The encoded input `((1^n, []), (A, b))` of an LPN test, `A ∈ 𝔽_r^{m×n}`, `b ∈ 𝔽_r^m`, has length
polynomial in `n`, `m` and `r`. -/
theorem length_encAdvised_lpn (n m r : ℕ) [NeZero r] (A : Matrix (Fin m) (Fin n) (ZMod r))
    (b : Fin m → ZMod r) :
    (encAdvisedInput ((n, []), encLPNInput r m n (A, b))).length ≤
      4 * n + 2 * (m * (2 * (n * (2 * (r + 1) + 1)) + 1)) + m * (2 * (r + 1) + 1) + 4 := by
  have h1 := length_encZModMatrix_le m n r A
  have h2 := length_encZModVec_le m r b
  enc_len

/-- The primes of `asm:lpn` are small: `r ≤ log₂(n)²` gives the crude bound `r ≤ 4n²` for `n ≥ 1`
(primality is not used). -/
theorem le_of_le_logb_sq {r n : ℕ} (hn : 1 ≤ n) (h : (r : ℝ) ≤ Real.logb 2 n ^ 2) :
    r ≤ 4 * n ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith
  have hlogn : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n); linarith
  have hb : Real.logb 2 n ≤ 2 * n := by
    rw [Real.logb, div_le_iff₀ (by linarith)]; nlinarith
  have hb0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn'
  have : (r : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  exact_mod_cast this

/-- `n^d ≤ 2^{n^ε}` for all large `n`: a polynomial in `n` is eventually below the size bound of
`asm:lpn`. -/
theorem eventually_pow_le_two_rpow (ε : ℝ) (hε : 0 < ε) (d : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ((n ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop hε))
    (show 0 < Real.log 2 / (d + 1) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, Filter.eventually_ge_atTop 1]
    with n h1 hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlu : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hup : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hlu, Real.norm_of_nonneg hup] at h1
  have key : (d : ℝ) * Real.log n ≤ (n : ℝ) ^ ε * Real.log 2 := by
    have h2 : (d : ℝ) * Real.log n ≤ d * (Real.log 2 / (d + 1) * (n : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    have h3 : (d : ℝ) * (Real.log 2 / (d + 1)) ≤ Real.log 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hpos : (0 : ℝ) < ((n ^ d : ℕ) : ℝ) := by
    push_cast; exact pow_pos (by linarith) d
  rw [← Real.log_le_log_iff hpos (by positivity), Real.log_rpow two_pos]
  push_cast
  rw [Real.log_pow]
  linarith

/-- The length bound of `length_encAdvised_lpn` with `r` replaced by the crude upper bound `4n²` on
the primes allowed (`le_of_le_logb_sq`; `4n²` itself is not a prime), and `m = M`. -/
def lpnLenBound (n M : ℕ) : ℕ :=
  4 * n + 2 * (M * (2 * (n * (2 * (4 * n ^ 2 + 1) + 1)) + 1)) + M * (2 * (4 * n ^ 2 + 1) + 1) + 4

/-- **The input-reading test is within the size bound of `asm:lpn`**: for every `ε > 0` and every
polynomial `m`, for all large `n` and every prime `r ≤ log₂(n)²`, `readFirst` with empty advice
halts within `2^{n^ε}` steps on every encoded LPN instance. -/
theorem readFirst_lpn_size (ε : ℝ) (hε : 0 < ε) (m : Polynomial ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (r : ℕ) [NeZero r], (r : ℝ) ≤ Real.logb 2 n ^ 2 →
      readFirst.SizeAtMostOn n [] (Set.range (encLPNInput r (m.eval n) n))
        ((2 : ℝ) ^ ((n : ℝ) ^ ε)) := by
  obtain ⟨c, d, hcd⟩ := readFirst_time_poly
  have hF : PolynomiallyBounded fun n => c * (lpnLenBound n (m.eval n) + 1) ^ d := by
    unfold lpnLenBound
    fun_prop
  obtain ⟨k, hk⟩ := hF
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp ((eventually_pow_le_two_rpow ε hε k).and hk)
  refine ⟨max n₁ 1, fun n hn r _ hr => ⟨by simp; positivity, ?_⟩⟩
  rintro x ⟨⟨A, b⟩, rfl⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hr4 := le_of_le_logb_sq hn1 hr
  have hlen := length_encAdvised_lpn n (m.eval n) r A b
  have hlen' : (encAdvisedInput ((n, []), encLPNInput r (m.eval n) n (A, b))).length ≤
      lpnLenBound n (m.eval n) := by
    refine hlen.trans ?_
    unfold lpnLenBound
    gcongr
  have ht : readFirst.time ((n, []), encLPNInput r (m.eval n) n (A, b)) ≤
      c * (lpnLenBound n (m.eval n) + 1) ^ d :=
    (hcd n [] _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
  obtain ⟨h2, h3⟩ := hn₁ n (le_of_max_le_left hn)
  calc ((readFirst.time ((n, []), encLPNInput r (m.eval n) n (A, b)) : ℕ) : ℝ)
      ≤ ((n ^ k : ℕ) : ℝ) := by exact_mod_cast ht.trans h3
    _ ≤ _ := h2

/-- **Non-vacuity of `asm:lpn` for a test that reads its input** (the analogue of
`dcr_constrains_readFirst`): for every `ε_L > 0` and polynomial `m`, `asm:lpn` bounds the advantage of
`readFirst` (empty advice) by `1/2` for all large `n` and every odd prime `r ≤ log₂(n)²`. The check
needs the size bound to exceed every polynomial in `n` eventually; a bound that does not (for
instance `n^{ε_L}` in place of `2^{n^{ε_L}}`) could not be shown to admit this test. -/
theorem lpn_constrains_readFirst (εL δ : ℝ) (hε : 0 < εL) (m : Polynomial ℕ)
    (h : LPNAssumption εL δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (r : ℕ) [NeZero r], r.Prime → r ≠ 2 →
      (r : ℝ) ≤ Real.logb 2 n ^ 2 →
      (LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod r))
          (PMF.pi fun _ : Fin (m.eval n) => lpnNoise r ((n : ℝ) ^ (-δ)))
          (fun A b => readFirst.run ((n, []), encLPNInput r (m.eval n) n (A, b))) : ℝ) ≤ 1 / 2 := by
  obtain ⟨n₁, h₁⟩ := h readFirst m
  obtain ⟨n₂, h₂⟩ := readFirst_lpn_size εL hε m
  exact ⟨max n₁ n₂, fun n hn r _ hr hr2 hrlog =>
    h₁ n (le_of_max_le_left hn) r hr hr2 hrlog [] (h₂ n (le_of_max_le_right hn) r hrlog)⟩

/-! ### `advantage` -/

/-- The advantage is symmetric in the two laws and `0` when they are equal. -/
theorem advantage_symm_self (D : AdvisedTest) (k : ℕ) (a : List Bool) (P P' : PMF (List Bool)) :
    D.advantage k a P P' = D.advantage k a P' P ∧ D.advantage k a P P = 0 :=
  ⟨Game.advantage_comm _ _, Game.advantage_self _⟩

/-- Mutant: the signed difference `Pr[D(P) = 1] - Pr[D(P') = 1]` (no absolute value). It is negative
for `readFirst` on `([false], [true])`, where the real advantage is `1`. -/
noncomputable def signedAdvantage (D : AdvisedTest) (k : ℕ) (a : List Bool)
    (P P' : PMF (List Bool)) : ℝ :=
  ((distinguishingGame P (D.atSize k a)).succProbability : ℝ) -
    (distinguishingGame P' (D.atSize k a)).succProbability

theorem mutant_signedAdvantage (k : ℕ) (a : List Bool) :
    signedAdvantage readFirst k a (PMF.pure [false]) (PMF.pure [true]) = -1 ∧
      readFirst.advantage k a (PMF.pure [false]) (PMF.pure [true]) = 1 := by
  refine ⟨?_, ?_⟩
  · simp [signedAdvantage, distinguishingGame, AdvisedTest.atSize, readFirst, readFirstRun,
      Game.succProbability]
  · rw [(advantage_symm_self readFirst k a _ _).1, readFirst_advantage]

end LevelledHE.Sanity.Adversary

end
