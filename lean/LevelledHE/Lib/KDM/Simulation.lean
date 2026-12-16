module

public import LevelledHE.Lib.KDM.Cycle
public import LevelledHE.Lib.KDM.Caps
public import LevelledHE.Lib.KDM.Rerandomize
public import LevelledHE.Lib.KDM.Advantage
public import LevelledHE.Lib.KDM.Decay

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

private abbrev BitView (P : SchemeParams) := BalancedModulus.Desc × (Fin (4 * P.toTransitionParams.t) → ℕ)

private noncomputable def idealBitViewLaw (P : SchemeParams) : PMF (BitView P) :=
  (dcrModulusLaw P.t).bind fun d =>
    (exactBitCiphertexts P.toTransitionParams d.modulus).map (Prod.mk d)

private noncomputable def simulatedBitViewLaw (P : SchemeParams) : PMF (BitView P) :=
  (cycleCoreLaw P).bind fun u =>
    (drawBitVector (u.2.1.toPublic P.toTransitionParams)).exactEval.map (Prod.mk u.1)

private noncomputable def conditionalTest (P : SchemeParams)
    (A : List Bool → ProbComp Bool) (u : BitView P) (b : Bool) : PMF Bool :=
  (drawCleanBit P.t u.1.modulus b).exactEval.bind fun c =>
    (A (encExponentCiphertextView P.t ⟨u.1.modulus, u.2, c⟩)).eval

private theorem idealTest_law {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam) (A : List Bool → ProbComp Bool) (b : Bool) :
    let P := params α θ δ' lam
    distinguishingGame (exbGame α θ δ' lam b) A =
      (idealBitViewLaw P).bind (fun u => conditionalTest P A u b) := by
  classical
  simp only [distinguishingGame_eq_bind, exbGame, ite_eq_left htests, exponentCiphertextView,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, _root_.PMF.bind_bind,
    _root_.PMF.bind_map, PMF.map_bind, _root_.PMF.pure_map, PMF.pure_bind, Function.comp_def,
    idealBitViewLaw, exactBitCiphertexts, conditionalTest]

private theorem mem_cycleCoreLaw_valid (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    {u : BalancedModulus.Desc × TransitionData × List (List ℕ)}
    (hu : u ∈ (cycleCoreLaw (params α θ δ' lam)).support) :
    let P := params α θ δ' lam
    IsModulus P.t u.1.modulus ∧ u.2.1.N = u.1.modulus ∧
      ∃ m : Mask P.toTransitionParams,
        (⟨u.2.1.toPublic P.toTransitionParams, m⟩ : TransitionKey P.toTransitionParams).IsClosed := by
  unfold cycleCoreLaw at hu
  obtain ⟨d, hd, hu⟩ := (_root_.PMF.mem_support_bind_iff _ _ _).mp hu
  obtain ⟨⟨data, mask⟩, hdf, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hu
  have hN := Lib.Security.isModulus_of_mem_dcrModulusLaw hs htests.t_ge hd
  have h := cycleTransition_valid hs hp ha htests hN hdf
  exact ⟨hN, h.1, h.2.2.2⟩

private theorem mem_cycleInputLaw_modulus (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    {b : Bool} {u : TransitionData × ℕ}
    (hu : u ∈ (cycleInputLaw (params α θ δ' lam) b).support) :
    IsModulus (params α θ δ' lam).t u.1.N := by
  unfold cycleInputLaw at hu
  obtain ⟨v, hv, hu⟩ := (_root_.PMF.mem_support_bind_iff _ _ _).mp hu
  obtain ⟨c, _, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hu
  obtain ⟨hN, hsrc, _⟩ := mem_cycleCoreLaw_valid hs hp ha htests hv
  exact hsrc ▸ hN

private theorem idealBitViewLaw_eq_core (P : SchemeParams) :
    idealBitViewLaw P = (cycleCoreLaw P).bind fun u =>
      (exactBitCiphertexts P.toTransitionParams u.1.modulus).map (Prod.mk u.1) := by
  simp only [idealBitViewLaw, cycleCoreLaw, _root_.PMF.bind_bind, _root_.PMF.bind_map,
    Function.comp_def]
  exact congrArg (dcrModulusLaw P.t).bind (funext fun _ => (_root_.PMF.bind_const _ _).symm)

private theorem exactBitCiphertexts_congr (π : TransitionParams) {N M : ℕ}
    [NeZero (N ^ 2)] [NeZero (M ^ 2)] (h : N = M) :
    exactBitCiphertexts π N = exactBitCiphertexts π M := by
  subst M
  rfl

private theorem bitView_kernel_bounds (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible) (hd : Statements.lem_derived_bits)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    {u : BalancedModulus.Desc × TransitionData × List (List ℕ)}
    (hu : u ∈ (cycleCoreLaw (params α θ δ' lam)).support) :
    let P := params α θ δ' lam
    let ideal := (exactBitCiphertexts P.toTransitionParams u.1.modulus).map (Prod.mk u.1)
    let actual := (drawBitVector (u.2.1.toPublic P.toTransitionParams)).exactEval.map (Prod.mk u.1)
    let error := 8 * (P.t : ℝ) / P.Xi
    CloseTo actual ideal (ENNReal.ofReal error) ∧
      ∀ event, (1 - error) * (ideal.toOuterMeasure event).toReal ≤
        (actual.toOuterMeasure event).toReal := by
  let P := params α θ δ' lam
  obtain ⟨hN, hsrc, m, hm⟩ := mem_cycleCoreLaw_valid hs hp ha htests hu
  let key : TransitionKey P.toTransitionParams := ⟨u.2.1.toPublic P.toTransitionParams, m⟩
  have hsrc' : key.pub.N = u.1.modulus := hsrc
  let : NeZero (key.pub.N ^ 2) := ⟨pow_ne_zero _ (Lib.Lanes.modulus_pos hm.1.modulus).ne'⟩
  have h := exactEval_drawBitVector_bounds hs hp hd htests (key := key) hm
  have he : exactBitCiphertexts P.toTransitionParams key.pub.N =
      exactBitCiphertexts P.toTransitionParams u.1.modulus :=
    exactBitCiphertexts_congr P.toTransitionParams hsrc'
  dsimp only at h ⊢
  rw [he] at h
  refine ⟨h.1.map (Prod.mk u.1), fun event => ?_⟩
  rw [_root_.PMF.toOuterMeasure_map_apply, _root_.PMF.toOuterMeasure_map_apply]
  exact h.2 (Prod.mk u.1 ⁻¹' event)

private theorem bitView_close (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible) (hd : Statements.lem_derived_bits)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam) :
    let P := params α θ δ' lam
    CloseTo (simulatedBitViewLaw P) (idealBitViewLaw P) (ENNReal.ofReal (8 * (P.t : ℝ) / P.Xi)) := by
  dsimp only
  rw [simulatedBitViewLaw, idealBitViewLaw_eq_core]
  exact CloseTo.bind_right _ (fun _ hu => (bitView_kernel_bounds hs hp ha hd htests hu).1)

private theorem minorization_bind {U V : Type*} (μ : PMF U) (ideal actual : U → PMF V)
    (factor : ℝ) (hfactor : 0 ≤ factor)
    (hc : ∀ u ∈ μ.support, ∀ v, factor * ((ideal u) v).toReal ≤ ((actual u) v).toReal)
    (v : V) : factor * ((μ.bind ideal) v).toReal ≤ ((μ.bind actual) v).toReal := by
  have hlift (u : U) (hu : u ∈ μ.support) :
      ENNReal.ofReal factor * (ideal u) v ≤ (actual u) v := by
    have he := ENNReal.ofReal_le_ofReal (hc u hu v)
    rwa [ENNReal.ofReal_mul hfactor, ENNReal.ofReal_toReal ((ideal u).apply_ne_top _),
      ENNReal.ofReal_toReal ((actual u).apply_ne_top _)] at he
  have h : ENNReal.ofReal factor * (μ.bind ideal) v ≤ (μ.bind actual) v := by
    rw [_root_.PMF.bind_apply, _root_.PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u => ?_
    by_cases hu : u ∈ μ.support
    · rw [mul_left_comm]
      gcongr
      exact hlift u hu
    · rw [(_root_.PMF.apply_eq_zero_iff _ _).mpr hu, zero_mul, zero_mul, mul_zero]
  have hz := ENNReal.toReal_mono ((μ.bind actual).apply_ne_top _) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfactor] at hz

private theorem bitView_dominates (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible) (hd : Statements.lem_derived_bits)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam) :
    let P := params α θ δ' lam
    let factor := 1 - 8 * (P.t : ℝ) / P.Xi
    0 ≤ factor ∧ ∀ u, factor * ((idealBitViewLaw P) u).toReal ≤ ((simulatedBitViewLaw P) u).toReal := by
  dsimp only
  let P := params α θ δ' lam
  have hsixteen : 16 * P.t ≤ P.Xi := Xi_ge_sixteen_mul_t htests
  have ht : 64 ≤ P.t := htests.t_ge
  have hx : (0 : ℝ) < P.Xi := by exact_mod_cast (show 0 < P.Xi by omega)
  have hf : 0 ≤ 1 - 8 * (P.t : ℝ) / P.Xi := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hx).2
    have hX : 16 * (P.t : ℝ) ≤ (P.Xi : ℝ) := by exact_mod_cast hsixteen
    linarith only [hX, Nat.cast_nonneg (α := ℝ) P.t]
  refine ⟨hf, ?_⟩
  rw [idealBitViewLaw_eq_core, simulatedBitViewLaw]
  apply minorization_bind _ _ _ _ hf
  intro u hu v
  have h := (bitView_kernel_bounds hs hp ha hd htests hu).2 {v}
  rw [_root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_apply_singleton] at h
  exact h

private noncomputable def linearExactGame (P : SchemeParams) (A : List Bool → ProbComp Bool)
    (b : Bool) : PMF Bool :=
  (cycleInputLaw P b).bind fun input =>
    (drawLinearInput (input.1.toPublic P.toTransitionParams) input.2).exactEval.bind
      (fun word => (A word).eval)

private noncomputable def quadraticExactGame (P : SchemeParams) (A : List Bool → ProbComp Bool)
    (b : Bool) : PMF Bool :=
  (cycleInputLaw P b).bind fun input =>
    (drawQuadraticInputs (input.1.toPublic P.toTransitionParams) input.2).exactEval.bind
      (fun (word, trialWord, trial) =>
        (A word).eval.bind fun answer => (A trialWord).eval.map fun guess =>
          if guess = trial then answer else !answer)

private theorem linearExactGame_eq (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    (A : List Bool → ProbComp Bool) (b : Bool) :
    let P := params α θ δ' lam
    linearExactGame P A b =
      (simulatedBitViewLaw P).bind (fun u => conditionalTest P A u b) := by
  dsimp only
  simp only [linearExactGame, simulatedBitViewLaw, cycleInputLaw, _root_.PMF.bind_bind,
    _root_.PMF.bind_map, Function.comp_def, drawLinearInput, exact_draw_bind, exact_draw_pure,
    _root_.PMF.pure_bind, conditionalTest]
  apply PMF.bind_congr_on_support
  intro u hu
  obtain ⟨_, hsrc', _⟩ := mem_cycleCoreLaw_valid hs hp ha htests hu
  have hsrc : (u.2.1.toPublic (params α θ δ' lam).toTransitionParams).N = u.1.modulus := hsrc'
  rw [PMF.bind_comm]
  simp only [hsrc]
  rfl

private theorem quadraticExactGame_eq (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    (A : List Bool → ProbComp Bool) (b : Bool) :
    let P := params α θ δ' lam
    quadraticExactGame P A b =
      (simulatedBitViewLaw P).bind (fun u => reflectAnswer (conditionalTest P A u) b) := by
  dsimp only
  simp only [quadraticExactGame, simulatedBitViewLaw, cycleInputLaw, _root_.PMF.bind_bind,
    _root_.PMF.bind_map, Function.comp_def, exactEval_drawQuadraticInputs, reflectAnswer,
    conditionalTest, PMF.map_bind]
  apply PMF.bind_congr_on_support
  intro u hu
  obtain ⟨_, hsrc', _⟩ := mem_cycleCoreLaw_valid hs hp ha htests hu
  have hsrc : (u.2.1.toPublic (params α θ δ' lam).toTransitionParams).N = u.1.modulus := hsrc'
  rw [PMF.bind_comm]
  simp only [hsrc]
  congr 1
  funext vec
  rw [PMF.bind_comm]
  congr 1
  funext trial
  congr 1
  funext challenge
  rw [PMF.bind_comm]
  rfl

private theorem cycle_test_law (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    (B : TransitionData × ℕ → ProbComp Bool) (b : Bool) :
    let P := params α θ δ' lam
    distinguishingGame (keyCycleGame α θ δ' lam b)
      (fun w => B (readCycleInput P.toTransitionParams w)) =
      (cycleInputLaw P b).bind (fun u => (B u).eval) := by
  dsimp only
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    ← keyCycleGame_map_readCycleInput hs hp ha htests b, _root_.PMF.bind_map]
  rfl

private theorem linearTest_eval {π : TransitionParams} (A : List Bool → ProbComp Bool)
    (u : TransitionData × ℕ) :
    (linearTest (π := π) A u).eval =
      (drawLinearInput (u.1.toPublic π) u.2).run.eval.bind (fun w => (A w).eval) := by
  rw [linearTest, ProbComp.eval_bind]

private theorem quadraticTest_eval {π : TransitionParams} (A : List Bool → ProbComp Bool)
    (u : TransitionData × ℕ) :
    (quadraticTest (π := π) A u).eval =
      (drawQuadraticInputs (u.1.toPublic π) u.2).run.eval.bind
        (fun (word, trialWord, trial) =>
          (A word).eval.bind fun answer => (A trialWord).eval.map fun guess =>
            if guess = trial then answer else !answer) := by
  simp only [quadraticTest, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

private theorem cycleLinearGame_close (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    (A : List Bool → ProbComp Bool) (b : Bool) :
    let P := params α θ δ' lam
    CloseTo
      (distinguishingGame (keyCycleGame α θ δ' lam b)
        (fun w => linearTest (π := P.toTransitionParams) A (readCycleInput P.toTransitionParams w)))
      (linearExactGame P A b) (ENNReal.ofReal (exbSamplingError P 0)) := by
  dsimp only
  rw [cycle_test_law hs hp ha htests, linearExactGame]
  simp only [linearTest_eval]
  apply CloseTo.bind_right
  intro u hu
  have hN := mem_cycleInputLaw_modulus hs hp ha htests hu
  exact (close_drawLinearInput hs htests _ hN u.2).bind_left _

private theorem cycleQuadraticGame_close (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    (A : List Bool → ProbComp Bool) (b : Bool) :
    let P := params α θ δ' lam
    CloseTo
      (distinguishingGame (keyCycleGame α θ δ' lam b)
        (fun w => quadraticTest (π := P.toTransitionParams) A (readCycleInput P.toTransitionParams w)))
      (quadraticExactGame P A b) (ENNReal.ofReal (exbSamplingError P 1)) := by
  dsimp only
  rw [cycle_test_law hs hp ha htests, quadraticExactGame]
  simp only [quadraticTest_eval]
  apply CloseTo.bind_right
  intro u hu
  have hN := mem_cycleInputLaw_modulus hs hp ha htests hu
  exact (close_drawQuadraticInputs hs htests _ hN u.2).bind_left _

/-- The one-call reduction loses at most twice the per-challenge read and sampler error. -/
theorem linear_reduction_advantage (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible) (hd : Statements.lem_derived_bits)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    (A : List Bool → ProbComp Bool) :
    let P := params α θ δ' lam
    let B := fun w => linearTest (π := P.toTransitionParams) A (readCycleInput P.toTransitionParams w)
    (Game.advantage (distinguishingGame (exbGame α θ δ' lam false) A)
      (distinguishingGame (exbGame α θ δ' lam true) A) : ℝ) ≤
        (keyCycleAdvantage α θ δ' lam B : ℝ) + 2 * (8 * (P.t : ℝ) / P.Xi + exbSamplingError P 0) := by
  let P := params α θ δ' lam
  let B := fun w => linearTest (π := P.toTransitionParams) A (readCycleInput P.toTransitionParams w)
  let ideal := fun b => distinguishingGame (exbGame α θ δ' lam b) A
  let actual := fun b => distinguishingGame (keyCycleGame α θ δ' lam b) B
  let failure := 8 * (P.t : ℝ) / P.Xi
  let sampling := exbSamplingError P 0
  have hf : 0 ≤ failure := by unfold failure; positivity
  have hsamp : 0 ≤ sampling := exbSamplingError_nonneg P 0
  change (Game.advantage (ideal false) (ideal true) : ℝ) ≤
    (Game.advantage (actual false) (actual true) : ℝ) + 2 * (failure + sampling)
  have hclose (b : Bool) : CloseTo (ideal b) (actual b) (ENNReal.ofReal (failure + sampling)) := by
    have hideal := idealTest_law htests A b
    have hsim := linearExactGame_eq hs hp ha htests A b
    have hcap := cycleLinearGame_close hs hp ha htests A b
    dsimp only [ideal]
    rw [hideal, ENNReal.ofReal_add hf hsamp]
    have h := (bitView_close hs hp ha hd htests).symm.bind_left (fun u => conditionalTest P A u b)
    rw [← hsim] at h
    exact h.trans hcap.symm
  rw [game_advantage_eq_abs_gap ideal, game_advantage_eq_abs_gap actual]
  exact abs_gap_le_of_close (add_nonneg hf hsamp) hclose

/-- The two-call reduction loses only the sampler exhaustion term after squaring
and multiplying by the lower probability of successful derived reads. -/
theorem quadratic_reduction_advantage (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible) (hd : Statements.lem_derived_bits)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    (A : List Bool → ProbComp Bool) :
    let P := params α θ δ' lam
    let B := fun w => quadraticTest (π := P.toTransitionParams) A (readCycleInput P.toTransitionParams w)
    (1 - 8 * (P.t : ℝ) / P.Xi) *
      (Game.advantage (distinguishingGame (exbGame α θ δ' lam false) A)
        (distinguishingGame (exbGame α θ δ' lam true) A) : ℝ) ^ 2 ≤
          (keyCycleAdvantage α θ δ' lam B : ℝ) + 2 * exbSamplingError P 1 := by
  let P := params α θ δ' lam
  let B := fun w => quadraticTest (π := P.toTransitionParams) A (readCycleInput P.toTransitionParams w)
  let ideal := fun b => distinguishingGame (exbGame α θ δ' lam b) A
  let actual := fun b => distinguishingGame (keyCycleGame α θ δ' lam b) B
  let factor := 1 - 8 * (P.t : ℝ) / P.Xi
  let sampling := exbSamplingError P 1
  change factor * (Game.advantage (ideal false) (ideal true) : ℝ) ^ 2 ≤
    (Game.advantage (actual false) (actual true) : ℝ) + 2 * sampling
  obtain ⟨hf, hdom⟩ := bitView_dominates hs hp ha hd htests
  have hsq := squared_advantage_le (idealBitViewLaw P) (simulatedBitViewLaw P)
    (conditionalTest P A) hf hdom
  have hideal : (fun b => (idealBitViewLaw P).bind (fun u => conditionalTest P A u b)) = ideal :=
    funext fun b => (idealTest_law htests A b).symm
  have hsim : (fun b => (simulatedBitViewLaw P).bind fun u => reflectAnswer (conditionalTest P A u) b) =
      quadraticExactGame P A :=
    funext fun b => (quadraticExactGame_eq hs hp ha htests A b).symm
  rw [hideal, hsim] at hsq
  have hcap (b : Bool) : CloseTo (quadraticExactGame P A b) (actual b) (ENNReal.ofReal sampling) :=
    (cycleQuadraticGame_close hs hp ha htests A b).symm
  have herr := abs_gap_le_of_close (exbSamplingError_nonneg P 1) hcap
  rw [game_advantage_eq_abs_gap ideal, game_advantage_eq_abs_gap actual]
  exact hsq.trans ((le_abs_self _).trans herr)

end LevelledHE.Lib.KDM

end
