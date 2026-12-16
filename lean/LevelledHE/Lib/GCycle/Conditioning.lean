module

public import LevelledHE.Lib.GCycle.Codec
public import LevelledHE.Defs.G.ClosedEval
public import LevelledHE.Lib.GSecurity.Bounds
public import CslibFrontier.Crypto.Game.Linear
public import CslibFrontier.Probability.PMF.Filter

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- The successful key sampler after the description and saved tape have been drawn. -/
noncomputable def closedKeyAtTape (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (tape : List Bool) : ProbComp (ClosedKey p) := do
  let circuit := F.coh (D.pp, tape)
  let desc : DescriptionHeader := ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits p.b⟩
  let draw := drawActor p.b D.order
  let a ← draw
  let origin := closedTapeAction p.b desc.pointBits circuit a desc.baseWord
  let secret ← draw
  let points := (origin, closedTapeAction p.b desc.pointBits circuit secret origin)
  let pairs ← OracleComp.pi fun j => do
    let actor ← draw
    pure (closedTapePair p.b desc circuit points actor
      (monomialBit secret (p.grid.dictionaryList.get j)))
  pure ⟨D.pp, tape, secret, points, pairs⟩

noncomputable def closedKeyAfterSetup (F : ActionFamily) (p : Params)
    (o : Option (List Bool)) : PMF (Option (ClosedKey p)) :=
  match o.bind (F.description p.b) with
  | none => PMF.pure none
  | some D => (ProbComp.eval (BitString.sampleList (F.tapeBits p.b))).bind
    (fun tape => (ProbComp.eval (closedKeyAtTape F p D tape)).map some)

theorem eval_closedKeyGenWitness (F : ActionFamily) (p : Params) :
    ProbComp.eval (closedKeyGenWitness F p) =
      (ProbComp.eval (F.setup p.b)).bind (closedKeyAfterSetup F p) := by
  rw [closedKeyGenWitness, ProbComp.eval_bind]
  apply Probability.PMF.bind_congr_on_support
  intro o ho
  cases o with
  | none => simp [closedKeyAfterSetup, ProbComp.eval_pure]
  | some pp =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).mp ho
    have hpp := F.descriptionWord p.b pp D hD
    subst pp
    simp only [closedKeyAfterSetup, Option.bind_some, hD, F.inspectSpec p.b D.pp D hD,
      ProbComp.eval_bind, closedKeyAtTape, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]

private theorem closedKeyAfterSetup_isSome (F : ActionFamily) (p : Params)
    {o : Option (List Bool)} (ho : o ∈ (ProbComp.eval (F.setup p.b)).support)
    {key : Option (ClosedKey p)} (hk : key ∈ (closedKeyAfterSetup F p o).support) :
    key.isSome = o.isSome := by
  cases o with
  | none =>
    rw [closedKeyAfterSetup, Option.bind_none, PMF.mem_support_pure_iff] at hk
    rw [hk]
    rfl
  | some pp =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).mp ho
    simp only [closedKeyAfterSetup, Option.bind_some, hD, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hk
    obtain ⟨tape, _, witness, _, rfl⟩ := hk
    rfl

private theorem someSupport_of_success (F : ActionFamily) (p : Params)
    (h : F.SetupSucceeds p.b) :
    (∃ o ∈ ({o : Option (List Bool) | o.isSome = true} : Set _),
      o ∈ (ProbComp.eval (F.setup p.b)).support) := by
  obtain ⟨pp, hpp⟩ := h
  exact ⟨some pp, rfl, hpp⟩

private theorem filter_congr_on_support {X : Type} (law : PMF X) (s t : Set X)
    (hs : ∃ x ∈ s, x ∈ law.support) (ht : ∃ x ∈ t, x ∈ law.support)
    (h : ∀ x ∈ law.support, x ∈ s ↔ x ∈ t) : law.filter s hs = law.filter t ht := by
  have hpoint (x : X) : s.indicator law x = t.indicator law x := by
    by_cases hx : x ∈ law.support
    · by_cases hh : x ∈ s
      · simp only [Set.indicator_of_mem hh, Set.indicator_of_mem ((h x hx).mp hh)]
      · simp only [Set.indicator_of_notMem hh, Set.indicator_of_notMem (fun ht => hh ((h x hx).mpr ht))]
    · have hz := (law.apply_eq_zero_iff x).mpr hx
      by_cases hh : x ∈ s <;> by_cases ht : x ∈ t <;> simp [hh, ht, hz]
  ext x
  rw [PMF.filter_apply, PMF.filter_apply]
  simp only [hpoint]

theorem filter_law_congr {X : Type} {μ ν : PMF X} (h : μ = ν) (s : Set X)
    (hμ : ∃ x ∈ s, x ∈ μ.support) (hν : ∃ x ∈ s, x ∈ ν.support) :
    μ.filter s hμ = ν.filter s hν := by
  cases h
  rfl

theorem filter_bind_of_support {X Y : Type} (law : PMF X) (kern : X → PMF Y)
    (s : Set X) (t : Set Y)
    (hs : ∃ x ∈ s, x ∈ law.support) (ht : ∃ y ∈ t, y ∈ (law.bind kern).support)
    (h : ∀ x ∈ law.support, ∀ y ∈ (kern x).support, y ∈ t ↔ x ∈ s) :
    (law.bind kern).filter t ht = (law.filter s hs).bind kern := by
  let joint := law.bind fun x => (kern x).map (x, ·)
  have hjoint (x : X) (y : Y) :
      (x, y) ∈ joint.support ↔ x ∈ law.support ∧ y ∈ (kern x).support := by
    simp only [joint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hx, _, hy, rfl, rfl⟩
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x, hx, y, hy, rfl, rfl⟩
  have hm : ∀ M : PMF X, (M.bind fun x => (kern x).map (x, ·)).map Prod.snd = M.bind kern := by
    intro M
    rw [PMF.map_bind]
    apply congrArg M.bind
    funext x
    rw [PMF.map_comp]
    exact PMF.map_id _
  have hpairS : ∃ z ∈ Prod.fst ⁻¹' s, z ∈ joint.support := by
    obtain ⟨x, hxs, hx⟩ := hs
    obtain ⟨y, hy⟩ := (kern x).support_nonempty
    exact ⟨(x, y), hxs, (hjoint x y).mpr ⟨hx, hy⟩⟩
  have hpairT : ∃ z ∈ Prod.snd ⁻¹' t, z ∈ joint.support := by
    obtain ⟨⟨x, y⟩, hxs, hxy⟩ := hpairS
    obtain ⟨hx, hy⟩ := (hjoint x y).mp hxy
    exact ⟨(x, y), (h x hx y hy).mpr hxs, hxy⟩
  have hsupp : ∀ z ∈ joint.support, z ∈ Prod.snd ⁻¹' t ↔ z ∈ Prod.fst ⁻¹' s := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := (hjoint x y).mp hxy
    exact h x hx y hy
  have hj : joint.map Prod.snd = law.bind kern := hm _
  have ht' : ∃ y ∈ t, y ∈ (joint.map Prod.snd).support := by rw [hj]; exact ht
  rw [filter_law_congr hj.symm t ht ht', Probability.PMF.filter_map _ _ _ _ hpairT,
    filter_congr_on_support _ _ _ _ hpairS hsupp,
    Probability.PMF.filter_bind_pair _ _ _ hpairS hs, hm]

/-- Conditioning the key witness on success is conditioning Setup before drawing the key. -/
theorem conditioned_closedKeyGenWitness (F : ActionFamily) (p : Params)
    (hs : F.SetupSucceeds p.b) :
    OracleComp.totalConditionedSome (closedKeyGenWitness F p) =
      (F.conditionedSetup p.b).bind (closedKeyAfterSetup F p) := by
  have hsetup := someSupport_of_success F p hs
  have hkey : ∃ k ∈ ({k : Option (ClosedKey p) | k.isSome = true} : Set _),
      k ∈ (ProbComp.eval (closedKeyGenWitness F p)).support := by
    obtain ⟨o, ho, hos⟩ := hsetup
    obtain ⟨k, hk⟩ := (closedKeyAfterSetup F p o).support_nonempty
    refine ⟨k, (closedKeyAfterSetup_isSome F p hos hk).trans ho, ?_⟩
    rw [eval_closedKeyGenWitness, PMF.mem_support_bind_iff]
    exact ⟨o, hos, hk⟩
  rw [ActionFamily.conditionedSetup, OracleComp.totalConditionedSome_of_exists _ hsetup,
    OracleComp.totalConditionedSome_of_exists _ hkey, OracleComp.conditionedSome,
    OracleComp.conditionedSome]
  have hkey' := hkey
  rw [eval_closedKeyGenWitness] at hkey'
  rw [filter_law_congr (eval_closedKeyGenWitness F p) _ hkey hkey']
  apply filter_bind_of_support
  intro o ho key hk
  change key.isSome = true ↔ o.isSome = true
  rw [closedKeyAfterSetup_isSome F p ho hk]

noncomputable def closedChallengeAfterKey (F : ActionFamily) (p : Params)
    (bit : Bool) (key : Option (ClosedKey p)) : PMF (List Bool) :=
  let keys := closedKeyWords key
  (ProbComp.eval (closedEnc F p keys.publicKey bit)).map fun ct =>
    quantumINDCPAWord keys.publicKey keys.evalKey ct

theorem closedIndCPALaw_eq (F : ActionFamily) (lam : ℕ) (bit : Bool) :
    (closedScheme F).indCPALaw lam () bit =
      (ProbComp.eval (F.setup (G.params lam).b)).bind (fun o =>
        (closedKeyAfterSetup F (G.params lam) o).bind (closedChallengeAfterKey F (G.params lam) bit)) := by
  simp only [QuantumScheme.indCPALaw, QuantumScheme.keyLaw, closedScheme, closedKeyGen,
    ProbComp.eval_map, PMF.bind_map, eval_closedKeyGenWitness, PMF.bind_bind]
  rfl

theorem closedConditionedINDCPA_eq (F : ActionFamily) (p : Params) (hs : F.SetupSucceeds p.b)
    (bit : Bool) :
    closedConditionedINDCPA F p bit = (F.conditionedSetup p.b).bind (fun o =>
        (closedKeyAfterSetup F p o).bind (closedChallengeAfterKey F p bit)) := by
  simp only [closedConditionedINDCPA, closedConditionedChallenge, conditioned_closedKeyGenWitness F p hs,
    PMF.bind_bind, PMF.map_bind, PMF.map_comp]
  rfl

theorem closedChallengeAfterKey_none (F : ActionFamily) (p : Params) (bit : Bool) :
    closedChallengeAfterKey F p bit none = PMF.pure (quantumINDCPAWord [] [] []) := by
  simp [closedChallengeAfterKey, closedKeyWords, closedEnc, readClosedKey, P2.readFrame,
    ProbComp.eval_pure, PMF.pure_map]

private theorem setup_conditioned_mass (F : ActionFamily) {b : ℕ}
    (hs : F.SetupSucceeds b) (pp : List Bool) :
    ProbComp.eval (F.setup b) (some pp) =
      (1 - F.setupFailure b) * F.conditionedSetup b (some pp) := by
  obtain ⟨w, hw⟩ := hs
  have hgood : ∃ o ∈ ({o : Option (List Bool) | o.isSome = true} : Set _),
      o ∈ (ProbComp.eval (F.setup b)).support := ⟨some w, rfl, hw⟩
  have h := OracleComp.eval_retrySome_some_eq_conditioned (F.setup b) hgood 1 pp
  rw [OracleComp.eval_retrySome_some, Finset.sum_range_one, pow_zero, mul_one, pow_one] at h
  simpa only [ActionFamily.setupFailure, ActionFamily.conditionedSetup,
    OracleComp.totalConditionedSome_of_exists _ hgood] using h

private theorem setup_games_advantage (F : ActionFamily) {b : ℕ}
    (hs : F.SetupSucceeds b) (g₀ g₁ : Option (List Bool) → Game) (hnone : g₀ none = g₁ none) :
    (Game.advantage ((ProbComp.eval (F.setup b)).bind g₀) ((ProbComp.eval (F.setup b)).bind g₁) : ℝ) =
      (1 - (F.setupFailure b).toReal) *
        Game.advantage ((F.conditionedSetup b).bind g₀) ((F.conditionedSetup b).bind g₁) := by
  let μ := ProbComp.eval (F.setup b)
  let ν := F.conditionedSetup b
  let c : ℝ≥0 := (1 - F.setupFailure b).toNNReal
  have hc : (c : ℝ) = 1 - (F.setupFailure b).toReal := by
    rw [show (c : ℝ) = (1 - F.setupFailure b).toReal from ENNReal.coe_toNNReal_eq_toReal _]
    have hf : F.setupFailure b ≤ 1 := μ.coe_le_one none
    have hft : F.setupFailure b ≠ ⊤ := μ.apply_ne_top none
    have hsum := congrArg ENNReal.toReal (tsub_add_cancel_of_le hf)
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      hft, ENNReal.toReal_one] at hsum
    linarith
  rw [← hc, ← NNReal.coe_mul]
  congr 1
  apply Game.advantage_eq_mul_of_sub_eq
  have summable (M : PMF (Option (List Bool))) (g : Option (List Bool) → Game) :
      Summable fun r => (M r).toReal * (g r true).toReal :=
    (Probability.PMF.summable_toReal M).of_nonneg_of_le (fun _ => by positivity)
      (fun r => mul_le_of_le_one_right ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _))
  change (Game.succProbability (μ.bind g₀) : ℝ) - Game.succProbability (μ.bind g₁) =
    (c : ℝ) * ((Game.succProbability (ν.bind g₀) : ℝ) - Game.succProbability (ν.bind g₁))
  simp only [Game.coe_succProbability, Probability.PMF.bind_apply_toReal_tsum,
    ← (summable μ g₀).tsum_sub (summable μ g₁),
    ← (summable ν g₀).tsum_sub (summable ν g₁), ← tsum_mul_left]
  refine tsum_congr fun o => ?_
  cases o with
  | none => simp only [hnone, sub_self, mul_zero]
  | some pp =>
    rw [show μ (some pp) = (1 - F.setupFailure b) * ν (some pp) from setup_conditioned_mass F hs pp,
      ENNReal.toReal_mul]
    change (c : ℝ) * _ * _ - (c : ℝ) * _ * _ = _
    ring

/-- The setup failure view has the same law for each challenge bit and cancels in the advantage. -/
theorem closedIndCPA_advantage_factor (F : ActionFamily) (lam : ℕ)
    (hs : F.SetupSucceeds (G.params lam).b) (A : P2.QuantumTest) :
    let p := G.params lam
    let pad := P2.QuantumTest.padInput A.inputQubits
    let advantage := fun (law : Bool → PMF (List Bool)) =>
      A.advantage ((law true).map pad) ((law false).map pad)
    (advantage ((closedScheme F).indCPALaw lam ()) : ℝ) =
      (1 - (F.setupFailure p.b).toReal) * advantage (closedConditionedINDCPA F p) := by
  dsimp only
  simp only [P2.QuantumTest.advantage, closedIndCPALaw_eq, closedConditionedINDCPA_eq F _ hs,
    PMF.bind_map, PMF.bind_bind]
  exact setup_games_advantage F hs _ _ (by
    simp only [closedKeyAfterSetup, Option.bind_none, PMF.pure_bind, closedChallengeAfterKey_none])

theorem closedCycleSamplingError_negligible (hp : Statements.lem_g_params) :
    Negligible (fun lam => closedCycleSamplingError (G.params lam)) := by
  obtain ⟨_, _, herror⟩ := Lib.GSecurity.parameterErrors_negligible hp (ε := 1) (by norm_num)
  have hcount := (Lib.GSecurity.dictionarySize_polynomiallyBounded hp).add
    (PolynomiallyBounded.const 4)
  refine (herror.polynomiallyBounded_mul hcount).congr' (Filter.Eventually.of_forall fun lam => ?_)
  apply NNReal.coe_injective
  simp [closedCycleSamplingError, actionError, div_eq_mul_inv, mul_comm]

end LevelledHE.Lib.GCycle

end
