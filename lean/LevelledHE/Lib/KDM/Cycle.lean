module

public import LevelledHE.Lib.KDM.Program
public import LevelledHE.Lib.Samplers.Retry
public import LevelledHE.Lib.Secure.DrawCount
public import LevelledHE.Lib.Lanes.DrawCount
public import LevelledHE.Lib.Decoder.Arithmetic
public import LevelledHE.Lib.Lanes.TransitionSupport
public import LevelledHE.Lib.FHE.ClosedKeyShape
public import LevelledHE.Lib.Security.PaillierStepPrimes
public import LevelledHE.Lib.Reductions.Prefix
public import LevelledHE.Lib.EfficiencyAlt.EvalKeyShape
public import CslibFrontier.Probability.PMF.Map
public import LevelledHE.Statements.lem_admissible
public import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

private theorem exactSupport_le_cappedSupport {A : Type} (s : CappedSampler A)
    (h : s.exhaustion < 1) : s.exact.support ⊆ (ProbComp.eval s.run).support := by
  have hgood : s.successProb ≠ 0 := by
    intro he
    rw [Lib.Samplers.exhaustion_eq, he, tsub_zero, one_pow] at h
    exact lt_irrefl _ h
  have hex : ∃ o ∈ ({o : Option A | o.isSome = true} : Set (Option A)),
      o ∈ (ProbComp.eval s.attemptOption).support := by
    rw [← Sanity.Samplers.mass_attemptOption, Ne, PMF.toOuterMeasure_apply_eq_zero_iff,
      Set.not_disjoint_iff] at hgood
    obtain ⟨o, hsupp, ho⟩ := hgood
    exact ⟨o, ho, hsupp⟩
  intro o ho
  cases o with
  | none =>
    rw [PMF.mem_support_iff, CappedSampler.exact, OracleComp.totalConditionedSome_of_exists _ hex,
      OracleComp.conditionedSome, PMF.filter_apply, Set.indicator_of_notMem (by simp), zero_mul] at ho
    exact (ho rfl).elim
  | some a =>
    rw [PMF.mem_support_iff, Lib.Samplers.eval_run_some s hgood]
    exact mul_ne_zero (tsub_pos_of_lt h).ne' ((PMF.mem_support_iff _ _).mp ho)

private theorem exactSupport_le_cappedRun {ι β A : Type} {sampler : ι → CappedSampler β}
    {P : OracleComp (fun _ : ι => Option β) A} {m : ℕ} {ε : ℝ≥0∞}
    (hε : ε < 1) (h : DrawsAtMost sampler ε P m) :
    (exactRun sampler P).support ⊆ (ProbComp.eval (cappedRun sampler P)).support := by
  induction h with
  | pure a m =>
    rw [Lib.Samplers.eval_cappedRun, exactRun, OracleComp.evalWith_pure, OracleComp.evalWith_pure]
  | queryBind q next m hq _ ih =>
    simp only [Lib.Samplers.eval_cappedRun, exactRun, OracleComp.evalWith_bind,
      OracleComp.evalWith_query, Set.subset_def, PMF.mem_support_bind_iff]
    rintro a ⟨o, ho, ha⟩
    have ho' := exactSupport_le_cappedSupport (sampler q) (hq.trans_lt hε) ho
    refine ⟨o, ho', ?_⟩
    rw [← Lib.Samplers.eval_cappedRun]
    exact ih o ho' ha

private theorem unitError_lt_one {t : ℕ} (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (-(2 * (t : ℝ) ^ 2))) < 1 := by
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

private theorem fieldError_lt_one {t : ℕ} (ht : 0 < t) :
    ((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹ < 1 := by
  rw [ENNReal.inv_lt_one]
  exact one_lt_pow₀ (by norm_num) (pow_ne_zero _ ht.ne')

private theorem transition_exactSupport_le (hs : Statements.lem_samplers)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam) {N : ℕ}
    (hN : IsModulus (params α θ δ' lam).t N)
    {d : TransitionData} {f : List (List ℕ)}
    (h : (d, f) ∈ (drawTransition (params α θ δ' lam) N N).exactEval.support) :
    (d, f) ∈ (ProbComp.eval (drawTransition (params α θ δ' lam) N N).run).support := by
  let P := params α θ δ' lam
  let π := P.toTransitionParams
  let εf := ((2 : ℝ≥0∞) ^ (P.t ^ 2))⁻¹
  let εu := ENNReal.ofReal (Real.exp (-(2 * (P.t : ℝ) ^ 2)))
  let ε := max εf εu
  have ht : 64 ≤ P.t := htests.t_ge
  have ht₀ : 0 < P.t := by omega
  have hε : ε < 1 := max_lt (fieldError_lt_one ht₀) (unitError_lt_one ht₀)
  have hf r (hr : r ∈ rList π) : (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε := by
    have hr' : r ∈ P.Rlist := List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hr)
    have hprime := (Lib.Reductions.prime_and_ne_two_of_mem_Rlist hr').1
    have hrlt := hs.2.2.2.1 α θ δ' lam ht r hr'
    exact (hs.2.2.1 P.t r ht hprime hrlt).2.1.le.trans (le_max_left _ _)
  have hu : (SamplerRequest.unit P.t N).sampler.exhaustion ≤ ε := by
    have hu' : (SamplerRequest.unit P.t N).sampler.exhaustion ≤ εu := by
      simpa only [εu, neg_mul] using (hs.2.1 P.t N ht hN).2.1
    exact hu'.trans (le_max_right _ _)
  refine exactSupport_le_cappedRun
    (m := Lib.Secure.maskedDrawBudget P + ((monomialSets π).length * 1 + 0)) hε ?_ h
  unfold drawTransition
  apply Lib.Lanes.drawsAtMost_bind (Lib.Secure.drawsAtMost_drawMasked P _ hf)
  intro m
  apply Lib.Lanes.drawsAtMost_bind
    (Lib.Secure.drawsAtMost_mapM_const (monomialSets π)
      (fun I => drawEncrypt π.t N (monomialValue π m.2.1 I)) 1
      (fun I _ => Lib.Secure.drawsAtMost_drawEncrypt _ hu))
  intro mons
  exact .pure _ 0

/-- On a supported noiseless transition draw of the cycle game, the data are well formed
and the associated mask makes them a valid closed key. -/
theorem cycleTransition_valid (hs : Statements.lem_samplers) (hp : Statements.lem_paillier)
    (ha : Statements.lem_admissible) {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam) {N : ℕ} (hN : IsModulus (params α θ δ' lam).t N)
    {d : TransitionData} {f : List (List ℕ)}
    (h : (d, f) ∈ (drawTransition (params α θ δ' lam) N N).exactEval.support) :
    let π := (params α θ δ' lam).toTransitionParams
    d.N = N ∧ d.N' = N ∧ d.WellFormed π ∧
      ∃ mask : Mask π, (⟨d.toPublic π, mask⟩ : TransitionKey π).IsClosed := by
  have he := transition_exactSupport_le hs htests hN h
  have ⟨hsrc, hdst⟩ := Lib.Lanes.endpoints_of_mem_drawTransition he
  have hπ := ((ha α θ δ' lam).2 htests).1
  obtain ⟨mask, hvalid⟩ := Lib.Lanes.drawTransition_valid hs hp _ hπ hN hN he
  exact ⟨hsrc, hdst, Lib.EfficiencyAlt.wellFormed_of_mem_drawTransition
    (fun r hr => (hπ.oddPrime_R r hr).1.pos) hN hN he,
    ⟨mask, hvalid, hdst.trans hsrc.symm⟩⟩

/-- The exact steps before the independent challenge of the cycle game. -/
noncomputable def cycleCoreLaw (P : SchemeParams) : PMF (BalancedModulus.Desc × TransitionData ×
    List (List ℕ)) :=
  (dcrModulusLaw P.t).bind fun d =>
    (drawTransition P d.modulus d.modulus).exactEval.map (fun df => (d, df))

/-- The typed cycle input, with the challenge drawn independently given the modulus. -/
noncomputable def cycleInputLaw (P : SchemeParams) (b : Bool) : PMF (TransitionData × ℕ) :=
  (cycleCoreLaw P).bind fun d =>
    (drawCleanBit P.t d.1.modulus b).exactEval.map (fun c => (d.2.1, c))

private theorem exact_bind {A B : Type} (program : DrawComp A) (next : A → DrawComp B) :
    (program >>= next).exactEval = program.exactEval.bind (fun a => (next a).exactEval) :=
  OracleComp.evalWith_bind ..

private theorem exact_pure {A : Type} (a : A) : (pure a : DrawComp A).exactEval = PMF.pure a :=
  OracleComp.evalWith_pure (fun q : SamplerRequest => q.sampler.exact) a

/-- The exact key-cycle game is the typed input with the frozen public encoding. -/
theorem keyCycleGame_eq_map_cycleInput {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam) (b : Bool) :
    let P := params α θ δ' lam
    keyCycleGame α θ δ' lam b = (cycleInputLaw P b).map fun input =>
      encClosedTransitionData P.toTransitionParams input.1 ++ writeBits (4 * P.t) input.2 := by
  classical
  simp only [keyCycleGame, ite_eq_left htests, keyCycleView, cycleInputLaw, cycleCoreLaw,
    PMF.monad_bind_eq_bind, drawTransition, exact_bind, exact_pure, PMF.map_bind,
    _root_.PMF.bind_bind, PMF.pure_bind, PMF.map_comp, _root_.PMF.pure_map, encKeyCycleView, PMF.monad_pure_eq_pure]
  rfl

/-- Parsing a supported encoded cycle input recovers the transition and challenge. -/
theorem readCycleInput_of_mem_cycleInput (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    {b : Bool} {input : TransitionData × ℕ}
    (hin : input ∈ (cycleInputLaw (params α θ δ' lam) b).support) :
    let P := params α θ δ' lam
    readCycleInput P.toTransitionParams
      (encClosedTransitionData P.toTransitionParams input.1 ++ writeBits (4 * P.t) input.2) = input := by
  let P := params α θ δ' lam
  let π := P.toTransitionParams
  have ht : 1 ≤ π.t := (show 1 ≤ 64 by decide).trans htests.t_ge
  obtain ⟨⟨d, data, f⟩, hd, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hin
  obtain ⟨d', hmod, htrans⟩ := (PMF.mem_support_bind_iff _ _ _).mp hd
  obtain ⟨⟨data', f'⟩, hdf, he⟩ := (PMF.mem_support_map_iff _ _ _).mp htrans
  simp only [Prod.mk.injEq] at he
  obtain ⟨hd', ht', hf'⟩ := he
  subst d'
  subst data'
  subst f'
  obtain ⟨c, hchallenge, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  have hN := Lib.Security.isModulus_of_mem_dcrModulusLaw hs htests.t_ge hmod
  obtain ⟨hsrc, hdst, hwf, _⟩ := cycleTransition_valid hs hp ha htests hN hdf
  have hclt : c < 2 ^ (4 * π.t) := by
    change c ∈ (drawCleanBit P.t d.modulus b).exactEval.support at hchallenge
    simp only [drawCleanBit, drawEncrypt, exact_bind, exact_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hchallenge
    obtain ⟨ρ, _, rfl⟩ := hchallenge
    let : NeZero (d.modulus ^ 2) := ⟨pow_ne_zero _ (Lib.Lanes.modulus_pos hN).ne'⟩
    exact (ZMod.val_lt _).trans (Lib.Decoder.modulus_sq_lt_two_pow ht hN)
  change readCycleInput π (encClosedTransitionData π data ++ writeBits (4 * π.t) c) = (data, c)
  dsimp only [readCycleInput]
  rw [List.length_append, Sanity.Levelled.length_writeBits, Nat.add_sub_cancel,
    List.take_left, List.drop_left, Lib.FHE.readClosedTransition_enc ht hwf (hdst.trans hsrc.symm),
    Sanity.Levelled.natOfBits_writeBits hclt]

/-- Decoding the exact key-cycle game gives its typed independent-challenge law. -/
theorem keyCycleGame_map_readCycleInput (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam) (b : Bool) :
    (keyCycleGame α θ δ' lam b).map (readCycleInput (params α θ δ' lam).toTransitionParams) =
      cycleInputLaw (params α θ δ' lam) b := by
  rw [keyCycleGame_eq_map_cycleInput htests b, _root_.PMF.map_comp]
  let P := params α θ δ' lam
  let f := readCycleInput P.toTransitionParams ∘ fun input : TransitionData × ℕ =>
    encClosedTransitionData P.toTransitionParams input.1 ++ writeBits (4 * P.t) input.2
  change (cycleInputLaw P b).map f = cycleInputLaw P b
  have he := PMF.map_congr_on_support (cycleInputLaw P b) f id
    (fun input hi => readCycleInput_of_mem_cycleInput hs hp ha htests hi)
  rwa [PMF.map_id] at he

end LevelledHE.Lib.KDM

end
