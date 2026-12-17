module

public import LevelledHE.Defs.SE.Assumptions
public import LevelledHE.Sanity.SE.PrimeSampler
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Tactic.NormNum
public import LevelledHE.Sanity.Adversary
public import LevelledHE.Sanity.Levelled
public import LevelledHE.Lib.Main.FormatTime
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.PMF.UniformPoint
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod

@[expose] public section

namespace LevelledHE.SE.Sanity

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal NNReal

example : seT 0 = 3 ∧ seT 3 = 16 ∧ seT 6 = 81 := by decide

example : baseFromSeed 35 2 = 324 ∧ baseFromSeed 35 2 ≠ publicPower 35 2 35 := by decide

example :
    publicPower 35 324 3 = 99 ∧ seddhRealPairAt 35 324 3 36 = (1, 1) ∧
    seddhRandomPairAt 35 324 36 37 3 = (1, 44) := by decide

/-- Reducing the long exponent modulo N changes the real pair. -/
example : seddhRealPairAt 35 324 3 36 ≠ seddhRealPairAt 35 324 3 (36 % 35) := by decide

example :
    encSEDDHInput 1 (5, 2, 3, 4, 8) =
      [true, false, true, false, false, true, false, false, true, true,
        false, false, false, false, true, false, false, false, false, true] := by decide

/-- Support of the literal interval draw, used for finite witnesses below. -/
theorem uniformRange_support_of_lt {m a : ℕ} (ha : a < m) :
    a ∈ (uniformRange m).support := by
  have h : (Finset.range m).Nonempty := ⟨a, Finset.mem_range.mpr ha⟩
  simp [uniformRange, h, ha]

example : 1224 ∈ (uniformRange (35 ^ 2)).support ∧ 1225 ∉ (uniformRange (35 ^ 2)).support := by
  refine ⟨uniformRange_support_of_lt (by decide), ?_⟩
  have h : (Finset.range (35 ^ 2)).Nonempty := ⟨0, Finset.mem_range.mpr (by decide)⟩
  rw [uniformRange, dite_eq_left h]
  simp

example : uniformRange 4 3 = (4 : ℝ≥0∞)⁻¹ := by
  have h : (Finset.range 4).Nonempty := ⟨3, Finset.mem_range.mpr (by decide)⟩
  rw [uniformRange, dite_eq_left h]
  simp [PMF.uniformOfFinset_apply]

theorem toySeed_support (gamma : ℕ) (hc : Nat.Coprime gamma (35 ^ 2)) (hg : gamma < 35 ^ 2) :
    (35, gamma) ∈ (exactSetupLaw toySampler 3).support := by
  rw [exactSetupLaw, PMF.mem_support_bind_iff]
  refine ⟨some (5, 7), toyModulus_support.1, ?_⟩
  simp only [dite_eq_left (by decide : 0 < 5 * 7)]
  rw [PMF.mem_support_map_iff]
  refine ⟨ZMod.unitOfCoprime gamma hc, PMF.mem_support_uniformOfFintype _, ?_⟩
  change (35, (gamma : ZMod (35 ^ 2)).val) = (35, gamma)
  rw [ZMod.val_natCast_of_lt hg]

/-- There are supported seeds above N, as the unit draw is modulo N². -/
example : (35, 36) ∈ (exactSetupLaw toySampler 3).support := toySeed_support 36 (by decide) (by decide)

theorem toySetup_support : (35, 324, 3) ∈ (seddhSetup toySampler (fun _ => 3) 2).support := by
  rw [seddhSetup, PMF.mem_support_bind_iff]
  refine ⟨(35, 2), toySeed_support 2 (by decide) (by decide), ?_⟩
  rw [PMF.mem_support_map_iff]
  exact ⟨3, uniformRange_support_of_lt (by decide), rfl⟩

/-- At this base, no exponent below N gives the first coordinate of the long draw. -/
example : seddhRealPairAt 35 2 3 36 ∈ (seddhRealPair 35 2 3).support ∧
    (∀ rho : Fin 35, publicPower 35 2 rho ≠ publicPower 35 2 36) := by
  refine ⟨?_, by decide⟩
  rw [seddhRealPair, PMF.mem_support_map_iff]
  exact ⟨36, uniformRange_support_of_lt (by decide), rfl⟩

example : seddhRandomPairAt 35 2 36 37 3 ∈ (seddhRandomPair 35 2).support ∧
    (∀ rho : Fin 35, publicPower 35 2 rho ≠ publicPower 35 2 36) := by
  refine ⟨?_, by decide⟩
  rw [seddhRandomPair, PMF.mem_support_bind_iff]
  refine ⟨36, uniformRange_support_of_lt (by decide), ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨37, uniformRange_support_of_lt (by decide), ?_⟩
  rw [PMF.mem_support_map_iff]
  exact ⟨3, uniformRange_support_of_lt (by decide), rfl⟩

/-- The real encoded experiment permits a long draw above N. -/
example : encSEDDHInput 3 (35, 324, 99, 1, 1) ∈ (seddhReal toySampler (fun _ => 3) 2).support := by
  rw [seddhReal, PMF.mem_support_bind_iff]
  refine ⟨(35, 324, 3), toySetup_support, ?_⟩
  rw [PMF.mem_support_map_iff]
  refine ⟨(1, 1), ?_, rfl⟩
  rw [seddhRealPair, PMF.mem_support_map_iff]
  exact ⟨36, uniformRange_support_of_lt (by decide), rfl⟩

example : encSEDDHInput 3 (35, 324, 99, 1, 44) ∈ (seddhRandom toySampler (fun _ => 3) 2).support := by
  rw [seddhRandom, PMF.mem_support_bind_iff]
  refine ⟨(35, 324, 3), toySetup_support, ?_⟩
  rw [PMF.mem_support_map_iff]
  refine ⟨(1, 44), ?_, rfl⟩
  rw [seddhRandomPair, PMF.mem_support_bind_iff]
  refine ⟨36, uniformRange_support_of_lt (by decide), ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨37, uniformRange_support_of_lt (by decide), ?_⟩
  rw [PMF.mem_support_map_iff]
  exact ⟨3, uniformRange_support_of_lt (by decide), rfl⟩

example : seddhExponent 1 6 = 6 := by norm_num [seddhExponent]

/-- The bound includes the cutoff length itself and uses that length for both thresholds. -/
example (D : AdvisedTest) (advice : List Bool)
    (h : SEDDHBoundFrom toySampler (fun _ => 3) 1 D 2)
    (hs : D.SizeAtMostOn 2 advice
      ((seddhReal toySampler (fun _ => 3) 2).support ∪ (seddhRandom toySampler (fun _ => 3) 2).support)
      ((2 : ℝ) ^ seddhExponent 1 2)) :
    (D.advantage 2 advice (seddhReal toySampler (fun _ => 3) 2) (seddhRandom toySampler (fun _ => 3) 2) : ℝ) ≤
      (2 : ℝ) ^ (-seddhExponent 1 2) :=
  (h 2 (by decide)).2 (by decide) advice hs

/-- Membership in the sampler domain follows at the cutoff without hypotheses on advice. -/
example (D : AdvisedTest) (h : SEDDHBoundFrom toySampler (fun _ => 4) 1 D 2) : False := by
  have hmem := (h 2 (by decide)).1
  exact (by decide : (4 : ℕ) ≠ 3) hmem

example (h : SEDDHAssumption toySampler seT (3 / 4)) (D : AdvisedTest) :
    ∃ ell₀ : ℕ, SEDDHBoundFrom toySampler seT (3 / 4) D ell₀ := h.2.2.2 D

example : ¬ SEDDHAssumption toySampler seT 0 := fun h => (lt_irrefl (0 : ℝ)) h.1

/-! ### Falsifiability at the length-three sampler -/

private theorem toyModulus_only (o : Option (ℕ × ℕ))
    (ho : o ∈ (toySampler.modulusLaw 3).support) : o = some (5, 7) ∨ o = some (7, 5) := by
  have hs : ∃ o ∈ {o : Option (ℕ × ℕ) | o.isSome = true},
      o ∈ (ProbComp.eval (drawModulus toySampler 3)).support :=
    ⟨some (5, 7), rfl, toyPairSupport (Or.inl rfl) (Or.inr rfl)⟩
  rw [PrimeSampler.modulusLaw, OracleComp.totalConditionedSome_of_exists _ hs,
    OracleComp.conditionedSome] at ho
  obtain ⟨hSome, hDraw⟩ := (PMF.mem_support_filter_iff _).mp ho
  unfold drawModulus drawPrimePair at hDraw
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hDraw
  obtain ⟨p, hp, hDraw⟩ := hDraw
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hDraw
  obtain ⟨q, hq, hDraw⟩ := hDraw
  have hP : p = some 5 ∨ p = some 7 := by
    by_contra h
    simp [toySampler, PMF.mem_support_iff, toyPrimeRun_three, h] at hp
  have hQ : q = some 5 ∨ q = some 7 := by
    by_contra h
    simp [toySampler, PMF.mem_support_iff, toyPrimeRun_three, h] at hq
  have hEq : o = distinctPrimePair p q := by simpa [ProbComp.eval_pure] using hDraw
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
    simp_all [distinctPrimePair]

private theorem toyExactSetup : exactSetupLaw toySampler 3 =
    (PMF.uniformOfFintype (ZMod 1225)ˣ).map (fun u : (ZMod 1225)ˣ =>
      ((35 : ℕ), (u : ZMod 1225).val)) := by
  let law := (PMF.uniformOfFintype (ZMod 1225)ˣ).map (fun u : (ZMod 1225)ˣ =>
    ((35 : ℕ), (u : ZMod 1225).val))
  change exactSetupLaw toySampler 3 = law
  rw [← PMF.bind_const (toySampler.modulusLaw 3) law]
  unfold exactSetupLaw
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun o ho => ?_
  rcases toyModulus_only o ho with rfl | rfl <;> rfl

private def toyDdhCheck (word : List Bool) : Bool :=
  decide (powMod 1225 (natOfBits (word.drop 48)) 24 = 1)

private theorem toyDdhCheck_ppt : ComputableInPolyTime toyDdhCheck encBits encBool := by
  have hB := Lib.Main.natOfBits_polyTime.comp (bitsDropWithInput (id' (encIn := encBits)) (const 48))
  exact (computableInPolyTime_powMod (const 1225) hB (const 24)).decide_eq' (const 1)

private def toyDdhRun : (ℕ × List Bool) × List Bool → ProbComp Bool :=
  fun input => pure (toyDdhCheck input.2)

private theorem toyDdhSchedule : ∃ time, PolyBounded (fun input => (encAdvisedInput input).length) time ∧
    ComputesInTimeOn encAdvisedInput encBool time toyDdhRun :=
  isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (toyDdhCheck_ppt.comp (snd (encProd encUnary encBits) encBits)).isPPTOn

private noncomputable def toyDdhTest : AdvisedTest where
  run := toyDdhRun
  time := toyDdhSchedule.choose
  realized := toyDdhSchedule.choose_spec.2

private theorem toyDdhCheck_enc (g h A B : ℕ) (hB : B < 1225) :
    toyDdhCheck (encSEDDHInput 3 (35, g, h, A, B)) =
      decide ((B : ZMod 1225) ^ 24 = 1) := by
  have hdrop : (encSEDDHInput 3 (35, g, h, A, B)).drop 48 = writeBits 12 B := by
    simp only [encSEDDHInput]
    apply List.drop_left'
    simp [LevelledHE.Sanity.Levelled.length_writeBits]
  have hval : (((B : ZMod 1225) ^ 24).val : ℕ) = powMod 1225 B 24 := by
    rw [← Nat.cast_pow, ZMod.val_natCast, powMod_of_ne_zero (by decide)]
  have hOne : (1 : ZMod 1225).val = 1 := rfl
  rw [toyDdhCheck, hdrop, LevelledHE.Sanity.Levelled.natOfBits_writeBits (hB.trans (by decide)),
    ← hval, ← hOne]
  simp only [(ZMod.val_injective _).eq_iff]

private theorem toyBasePow (u : (ZMod 1225)ˣ) :
    ((baseFromSeed 35 (u : ZMod 1225).val : ℕ) : ZMod 1225) ^ 24 = 1 := by
  have hc : Fintype.card (ZMod 1225)ˣ = 840 := by
    rw [ZMod.card_units_eq_totient, show (1225 : ℕ) = 5 ^ 2 * 7 ^ 2 by decide,
      Nat.totient_mul (by decide), Nat.totient_prime_pow_succ (show Nat.Prime 5 by decide) 1,
      Nat.totient_prime_pow_succ (show Nat.Prime 7 by decide) 1]
    decide
  have hp : (u ^ 70) ^ 24 = 1 := by
    rw [← pow_mul, show 70 * 24 = Fintype.card (ZMod 1225)ˣ * 2 by omega,
      pow_mul, pow_card_eq_one, one_pow]
  unfold baseFromSeed
  change (((((u : ZMod 1225).val : ℕ) : ZMod 1225) ^ 70).val : ZMod 1225) ^ 24 = 1
  simpa only [ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun v : (ZMod 1225)ˣ => (v : ZMod 1225)) hp

private theorem toyDdhCheck_real (u : (ZMod 1225)ˣ) (x rho : ℕ) :
    let g := baseFromSeed 35 (u : ZMod 1225).val
    let h := publicPower 35 g x
    let challenge := seddhRealPairAt 35 g x rho
    toyDdhCheck (encSEDDHInput 3 (35, g, h, challenge.1, challenge.2)) = true := by
  dsimp only [seddhRealPairAt]
  rw [toyDdhCheck_enc _ _ _ _ (by unfold publicPower; exact ZMod.val_lt _)]
  simp only [publicPower, ZMod.natCast_zmod_val, decide_eq_true_eq]
  rw [← pow_mul, mul_comm (x * rho), pow_mul, toyBasePow, one_pow]

private theorem toyDdhCheck_random (u : (ZMod 1225)ˣ) (x rho s a : ℕ) (ha : a < 35) :
    let g := baseFromSeed 35 (u : ZMod 1225).val
    let h := publicPower 35 g x
    let (A, B) := seddhRandomPairAt 35 g rho s a
    toyDdhCheck (encSEDDHInput 3 (35, g, h, A, B)) = decide (a = 0) := by
  dsimp only [seddhRandomPairAt]
  rw [toyDdhCheck_enc _ _ _ _ (ZMod.val_lt _)]
  simp only [ZMod.natCast_zmod_val, mul_pow]
  rw [← pow_mul, mul_comm s 24, pow_mul, toyBasePow, one_pow, one_mul]
  have h : ∀ b : Fin 35, decide ((((1 : ZMod 1225) + 35) ^ b.val) ^ 24 = 1)
      = decide (b.val = 0) := by
    decide
  exact h ⟨a, ha⟩

private theorem toyDdhReal_game (ell : ℕ) :
    distinguishingGame (seddhReal toySampler (fun _ => 3) ell) (toyDdhTest.atSize ell []) =
      PMF.pure true := by
  simp only [distinguishingGame_eq_bind, seddhReal, seddhSetup, toyExactSetup, seddhRealPair,
    AdvisedTest.atSize, toyDdhTest, toyDdhRun, ProbComp.eval_pure,
    Cslib.Probability.PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, toyDdhCheck_real, PMF.bind_const]

private theorem toyDdhRandom_game (ell : ℕ) :
    distinguishingGame (seddhRandom toySampler (fun _ => 3) ell) (toyDdhTest.atSize ell []) =
      (uniformRange 35).bind (fun a => PMF.pure (decide (a = 0))) := by
  have step (u : (ZMod 1225)ˣ) (x rho s : ℕ) :
      let g := baseFromSeed 35 (u : ZMod 1225).val
      let h := publicPower 35 g x
      (uniformRange 35).bind (fun a =>
        let (A, B) := seddhRandomPairAt 35 g rho s a
        PMF.pure (toyDdhCheck (encSEDDHInput 3 (35, g, h, A, B)))) =
        (uniformRange 35).bind (fun a => PMF.pure (decide (a = 0))) := by
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    have hRange : (Finset.range 35).Nonempty := ⟨0, Finset.mem_range.mpr (by decide)⟩
    rw [uniformRange, dite_eq_left hRange] at ha
    have ha' : a < 35 := by simpa using ha
    exact congrArg PMF.pure (toyDdhCheck_random u x rho s a ha')
  simp only [distinguishingGame_eq_bind, seddhRandom, seddhSetup, toyExactSetup, seddhRandomPair,
    AdvisedTest.atSize, toyDdhTest, toyDdhRun, ProbComp.eval_pure, Cslib.Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_bind,
    PMF.bind_map, Function.comp_def, step, PMF.bind_const]

private theorem toyDdhTest_advantage (ell : ℕ) :
    (toyDdhTest.advantage ell [] (seddhReal toySampler (fun _ => 3) ell)
      (seddhRandom toySampler (fun _ => 3) ell) : ℝ) = 34 / 35 := by
  have hAtom : uniformRange 35 0 = (35 : ℝ≥0∞)⁻¹ := by
    have hRange : (Finset.range 35).Nonempty := ⟨0, Finset.mem_range.mpr (by decide)⟩
    rw [uniformRange, dite_eq_left hRange]
    simp [PMF.uniformOfFinset_apply]
  rw [AdvisedTest.advantage, Game.coe_advantage, toyDdhReal_game, toyDdhRandom_game]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one,
    Cslib.Probability.PMF.bind_pure_decide_eq_apply_true', hAtom, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  norm_num

private theorem toyDdhSupport_length {ell : ℕ} {word : List Bool}
    (hw : word ∈ (seddhReal toySampler (fun _ => 3) ell).support ∪
      (seddhRandom toySampler (fun _ => 3) ell).support) : word.length = 60 := by
  rcases hw with h | h
  · rw [seddhReal, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨N, g, x⟩, _, h⟩ := h
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨⟨A, B⟩, _, rfl⟩ := h
    simp [encSEDDHInput, LevelledHE.Sanity.Levelled.length_writeBits]
  · rw [seddhRandom, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨N, g, x⟩, _, h⟩ := h
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨⟨A, B⟩, _, rfl⟩ := h
    simp [encSEDDHInput, LevelledHE.Sanity.Levelled.length_writeBits]

private theorem toyDdhTest_eventually_fits (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ell : ℕ in Filter.atTop,
      toyDdhTest.SizeAtMostOn ell [] ((seddhReal toySampler (fun _ => 3) ell).support ∪
        (seddhRandom toySampler (fun _ => 3) ell).support) ((2 : ℝ) ^ seddhExponent ε ell) := by
  obtain ⟨c, d, htime⟩ := toyDdhSchedule.choose_spec.1.exists_le
  filter_upwards [LevelledHE.Sanity.Adversary.eventually_poly_le (ε / 2) (by positivity)
    (c * 64 ^ d) d, Filter.eventually_ge_atTop (2 : ℕ)] with ell hpoly hell
  refine ⟨by simp; positivity, fun word hw => ?_⟩
  have hlen := toyDdhSupport_length hw
  have hsize : (encAdvisedInput ((ell, []), word)).length + 1 = 4 * ell + 64 := by
    simp [encAdvisedInput, encAdvisedInputWith, encUnary_apply,
      encBits_apply, hlen]
    omega
  have hellR : (2 : ℝ) ≤ ell := by exact_mod_cast hell
  have hpred : 0 ≤ (2 : ℝ) * (ell : ℝ) - 2 := by linarith
  have hsq : (2 : ℝ) * (ell : ℝ) - 2 ≤ (ell : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((ell : ℝ) - 1)]
  have hexp : ((2 : ℝ) * (ell : ℝ) - 2) ^ (ε / 2) ≤ seddhExponent ε ell := by
    have hh := Real.rpow_le_rpow hpred hsq (by positivity : 0 ≤ ε / 2)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (ell : ℝ)) (2 : ℕ),
      show (↑(2 : ℕ) : ℝ) * (ε / 2) = ε by norm_num; ring] at hh
    exact hh
  calc
    (toyDdhTest.time ((ell, []), word) : ℝ) ≤ (c * (4 * ell + 64) ^ d : ℕ) := by
      exact_mod_cast (show toyDdhSchedule.choose ((ell, []), word) ≤ _ by
        simpa only [hsize] using htime ((ell, []), word))
    _ ≤ (c * 64 ^ d * (12 * ell + 5) ^ d : ℕ) := by
      exact_mod_cast (show c * (4 * ell + 64) ^ d ≤ _ by
        rw [Nat.mul_assoc, ← Nat.mul_pow]
        gcongr
        omega)
    _ ≤ (2 : ℝ) ^ (((2 : ℝ) * (ell : ℝ) - 2) ^ (ε / 2)) := hpoly
    _ ≤ (2 : ℝ) ^ seddhExponent ε ell := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- The fixed length-three sampler stays in the DDH domain. At every exponent length the
reviewer's test accepts the real law and accepts only `a = 0` in the random law. Its
polynomial input-length schedule eventually fits every positive hardness exponent. -/
example (ε : ℝ) : ¬ SEDDHAssumption toySampler (fun _ => 3) ε := by
  intro h
  obtain ⟨ell₀, bound⟩ := h.2.2.2 toyDdhTest
  obtain ⟨ell, hfit, hge, hpos⟩ := ((toyDdhTest_eventually_fits ε h.1).and
    ((Filter.eventually_ge_atTop ell₀).and (Filter.eventually_ge_atTop (1 : ℕ)))).exists
  have heta : 1 ≤ seddhExponent ε ell := Real.one_le_rpow (by exact_mod_cast hpos) h.1.le
  have hsmall := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (neg_le_neg heta)
  have hadv := (bound ell hge).2 hpos [] hfit
  rw [toyDdhTest_advantage] at hadv
  norm_num at hsmall
  linarith

/-- A test that ignores the challenge gives zero advantage at the same moduli. -/
example (ell : ℕ) : LevelledHE.Sanity.Adversary.coinTest.advantage ell []
    (seddhReal toySampler (fun _ => 3) ell) (seddhRandom toySampler (fun _ => 3) ell) = 0 :=
  LevelledHE.Sanity.Adversary.coinTest_advantage _ _ _ _

end LevelledHE.SE.Sanity

end
