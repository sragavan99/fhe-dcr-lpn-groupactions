module

public import LevelledHE.Lib.SECycle.Sampling
public import LevelledHE.Lib.SECycle.Marked
public import LevelledHE.Lib.Secure.Adaptive
public import LevelledHE.Lib.FHE.CycleDecay
public import LevelledHE.Statements.lem_se_uniform_sampler
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open SE Lib.SESecurity ComputableInPolyTime
open scoped ENNReal NNReal

theorem uniform_keyCycleSamplingError (hu : Statements.lem_se_uniform_sampler)
    (P : PrimeSampler) (lam : ℕ) (ht : SE.SetupTests lam) (hP : P.IsUniform) :
    let p := SE.params lam
    let err := SE.keyCycleSamplingError P p
    err = 2 * Real.exp (-8 * (p.v : ℝ) ^ 2) + SE.uniformPrimeAtomBound p.t +
      Real.exp (-2 * (p.t : ℝ) ^ 2) + (p.J + 1 : ℕ) * (2 : ℝ) ^ (-(p.t : ℝ) ^ 2) ∧
      err ≤ (2 : ℝ) ^ (-11 * (p.v : ℝ) ^ 2) := by
  let p := SE.params lam
  obtain ⟨Q, hQ, _, _, _, hbound, htests⟩ := hu.2
  obtain ⟨_, hv, hJ⟩ := htests lam ht
  have hb := hbound p.v hv
  have hsetup : setupError P p.t = 2 * Real.exp (-8 * (p.v : ℝ) ^ 2) + SE.uniformPrimeAtomBound p.t +
      Real.exp (-2 * (p.t : ℝ) ^ 2) := by
    have h := hb.2.2.1
    change setupError Q p.t = _ at h
    unfold setupError PrimeSampler.dummyBound at h ⊢
    rw [hP.2.2.1.trans hQ.2.2.1.symm, hP.2.2.2.trans hQ.2.2.2.symm]
    exact h
  change SE.keyCycleSamplingError P p = _ ∧ SE.keyCycleSamplingError P p ≤ _
  unfold SE.keyCycleSamplingError
  rw [hsetup]
  refine ⟨rfl, ?_⟩
  have hb' := hb.2.2.2.2.2.2.2 p.J hJ
  push_cast
  exact hb'

private theorem exp_neg_le_dyadic (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have hlog : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hlog hx]

private theorem sampleResidual_le_logSquare (lam : ℕ) (ht : SE.SetupTests lam)
    (hlam : 1 ≤ lam) :
    let p := SE.params lam
    Real.exp (-2 * (p.t : ℝ) ^ 2) + (p.J + 1 : ℕ) * (2 : ℝ) ^ (-(p.t : ℝ) ^ 2) ≤
      2 * (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2) / 2) := by
  let p := SE.params lam
  let v : ℝ := p.v
  let t : ℝ := p.t
  let L := Real.logb 2 (lam : ℝ)
  have hv : 2 ≤ v := by
    change (2 : ℝ) ≤ p.v
    exact_mod_cast params_v_two_le_of_tests ht
  have hv2 : 4 ≤ v ^ 2 := by nlinarith [sq_nonneg (v - 2)]
  have htv : t = v ^ 4 := by
    change (p.t : ℝ) = (p.v : ℝ) ^ 4
    exact_mod_cast (show p.t = p.v ^ 4 from rfl)
  have ht2 : 4 * v ^ 2 ≤ t ^ 2 := by
    rw [htv]
    have hfirst : v ^ 2 ≤ v ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hv2 (show 0 ≤ v ^ 2 by positivity)]
    have hpow := pow_le_pow_left₀ (show 0 ≤ v ^ 2 by positivity) hfirst 2
    nlinarith only [hpow, mul_le_mul_of_nonneg_left hv2 (show 0 ≤ v ^ 2 by positivity)]
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hlam)
  have hLv : L ≤ v := Lib.Params.logSize_le_logLam lam hlam
  have hL2 := pow_le_pow_left₀ hL0 hLv 2
  have hc : (p.J : ℝ) ≤ (2 : ℝ) ^ v := by
    rw [show v = (p.v : ℝ) from rfl, Real.rpow_natCast]
    exact_mod_cast ht.dictionary_budget
  have hc' : ((p.J + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (v + 1) := by
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add (by norm_num), Real.rpow_one]
    have h1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (show 0 ≤ v by linarith)
    linarith
  have hb : 0 ≤ (v - 2) * (v + 1) := mul_nonneg (by linarith) (by linarith)
  have h1 : Real.exp (-2 * t ^ 2) ≤ (2 : ℝ) ^ (-(L ^ 2) / 2) := by
    rw [show -2 * t ^ 2 = -(2 * t ^ 2) by ring]
    exact (exp_neg_le_dyadic _ (by positivity)).trans
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 (by linarith only [ht2, hL2, hv2]))
  have h2 : ((p.J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t ^ 2)) ≤ (2 : ℝ) ^ (-(L ^ 2) / 2) := by
    calc
      _ ≤ (2 : ℝ) ^ (v + 1) * (2 : ℝ) ^ (-(t ^ 2)) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = (2 : ℝ) ^ (v + 1 + -(t ^ 2)) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-(L ^ 2) / 2) :=
        (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 (by nlinarith only [ht2, hL2, hv2, hb])
  change Real.exp (-2 * t ^ 2) + ((p.J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t ^ 2)) ≤ _
  linarith only [h1, h2]

theorem keyCycleSamplingError_negligible (P : PrimeSampler) (hP : P.NegligibleErrors)
    (hd : ∀ᶠ lam in atTop, SE.KeyCycleDefined P lam) :
    Negligible (fun lam => Real.toNNReal (SE.keyCycleSamplingError P (SE.params lam))) := by
  have hn := ((hP.1.const_mul 2).add hP.2).add (Lib.FHE.negligible_two_rpow_cycle_logSquare.const_mul 2)
  apply negligible_of_eventually_le hn
  filter_upwards [hd, eventually_ge_atTop 1] with lam ht hlam
  let p := SE.params lam
  have hnon : 0 ≤ SE.keyCycleSamplingError P p := keyCycleSamplingError_nonneg P ht.2
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_add, Pi.add_apply, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (by positivity : 0 ≤ (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2) / 2))]
  change ((Real.toNNReal (SE.keyCycleSamplingError P p)) : ℝ) ≤ 2 * (Real.toNNReal (P.delta p.t) : ℝ) +
    (Real.toNNReal (P.epsilon p.t) : ℝ) + 2 * (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2) / 2)
  rw [Real.coe_toNNReal _ hnon]
  unfold SE.keyCycleSamplingError setupError PrimeSampler.dummyBound
  have hdelta := Real.le_coe_toNNReal (P.delta p.t)
  have hepsilon := Real.le_coe_toNNReal (P.epsilon p.t)
  linarith only [hdelta, hepsilon, sampleResidual_le_logSquare lam ht.1 hlam]

theorem nonuniformlyIndistinguishable_of_eventually_closeTo {X Y : ℕ → PMF (List Bool)}
    {err : ℕ → ℝ} (hn : Negligible (fun lam => Real.toNNReal (err lam)))
    (hclose : ∀ᶠ lam in atTop, 0 ≤ err lam ∧ CloseTo (X lam) (Y lam) (ENNReal.ofReal (err lam))) :
    NonuniformlyIndistinguishable X Y := by
  intro advice _ A _
  apply negligible_of_eventually_le hn
  filter_upwards [hclose] with lam ⟨herr, h⟩
  have h' : CloseTo (X lam) (Y lam) ((Real.toNNReal (err lam) : ℝ≥0) : ℝ≥0∞) := by
    simpa only [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ herr] using h
  exact Lib.FHE.distinguishing_advantage_le_close h' (fun w => A ((lam, advice lam), w))

theorem nonuniformlyIndistinguishable_of_eventually_eq {X Y : ℕ → PMF (List Bool)}
    (h : ∀ᶠ lam in atTop, X lam = Y lam) : NonuniformlyIndistinguishable X Y := by
  intro advice _ A _
  apply negligible_of_eventually_le negligible_zero
  filter_upwards [h] with lam he
  change SE.wordAdvantage (X lam) (Y lam) (fun w => A ((lam, advice lam), w)) ≤ 0
  rw [he, SE.wordAdvantage, Game.advantage_self]

private def acyclicFormat (t : ℕ) (b : Bool) (word : List Bool) : List Bool :=
  true :: if b then SE.keyCycleShift t word else word

private theorem acyclicFormat_zero (t : ℕ) : acyclicFormat t false = List.cons true := by
  funext w
  simp only [acyclicFormat, Bool.false_eq_true, ite_false]

private theorem acyclicFormat_one (t : ℕ) : acyclicFormat t true = List.cons true ∘ SE.keyCycleShift t := by
  funext w
  simp only [acyclicFormat, ite_true, Function.comp_apply]

private theorem acyclicFormat_polyTime (b : Bool) :
    ComputableInPolyTime (fun a : ℕ × List Bool => acyclicFormat a.1 b a.2)
      (encProd encUnary encBits) encBits := by
  cases b
  · simp only [acyclicFormat, Bool.false_eq_true, ite_false]
    polytime
  · simp only [acyclicFormat, ite_true]
    have h := keyCycleShift_polyTime
    polytime

private noncomputable def acyclicExact (P : PrimeSampler) (b : Bool) (lam : ℕ) : PMF (List Bool) :=
  (acyclicExactBitLaw P (SE.params lam).t (SE.params lam).ell b).map (List.cons true)

private noncomputable def acyclicFormatted (P : PrimeSampler) (b z : Bool) (lam : ℕ) : PMF (List Bool) :=
  (SE.tableFreeDDHGame P lam z).map (acyclicFormat (SE.params lam).t b)

private theorem acyclicExact_eq_acyclicFormatted (P : PrimeSampler) (b : Bool) {lam : ℕ}
    (hp : SE.KeyCycleDefined P lam) : acyclicExact P b lam = acyclicFormatted P b false lam := by
  let p := SE.params lam
  let real := SE.seddhReal P (fun _ => p.t) p.ell
  have ht : SE.seT p.ell = p.t := params_seT_of_tests hp.1
  have hreal : SE.seddhReal P SE.seT p.ell = real := by
    unfold real SE.seddhReal SE.seddhSetup
    rw [ht]
  simp only [acyclicExact, acyclicFormatted, SE.tableFreeDDHGame, ite_eq_left hp, Bool.false_eq_true, ite_false]
  change (acyclicExactBitLaw P p.t p.ell b).map _ = (SE.seddhReal P SE.seT p.ell).map _
  rw [hreal]
  cases b
  · rw [acyclicExactBitLaw_zero P p.t p.ell hp.2, acyclicFormat_zero]
  · have hshift : real.map (SE.keyCycleShift p.t) = acyclicExactBitLaw P p.t p.ell true :=
      acyclicExactBitLaw_map_shift P p.t p.ell hp.2 false
    rw [← hshift, PMF.map_comp, acyclicFormat_one]

private theorem acyclicFormatted_random_shift (P : PrimeSampler) {lam : ℕ}
    (hp : SE.KeyCycleDefined P lam) : acyclicFormatted P false true lam = acyclicFormatted P true true lam := by
  let p := SE.params lam
  let rand := SE.seddhRandom P (fun _ => p.t) p.ell
  have ht : SE.seT p.ell = p.t := params_seT_of_tests hp.1
  have hrand : SE.seddhRandom P SE.seT p.ell = rand := by
    unfold rand SE.seddhRandom SE.seddhSetup
    rw [ht]
  simp only [acyclicFormatted, SE.tableFreeDDHGame, ite_eq_left hp, ite_true]
  change (SE.seddhRandom P SE.seT p.ell).map _ = (SE.seddhRandom P SE.seT p.ell).map _
  rw [hrand]
  have hshift : rand.map (SE.keyCycleShift p.t) = rand :=
    acyclicExactBitLaw_map_shift P p.t p.ell hp.2 true
  calc
    rand.map (acyclicFormat p.t false) = (rand.map (SE.keyCycleShift p.t)).map (List.cons true) := by
      rw [hshift, acyclicFormat_zero]
    _ = rand.map (acyclicFormat p.t true) := by
      rw [PMF.map_comp, acyclicFormat_one]

set_option maxHeartbeats 400000 in
private theorem acyclicExact_security (P : PrimeSampler) {ε : ℝ}
    (hε : 2 / 3 < ε) (hε' : ε < 1) (hDDH : SE.SEDDHAssumption P SE.seT ε)
    (hD : ∀ᶠ lam in atTop, SE.KeyCycleDefined P lam) :
    NonuniformlyIndistinguishable (acyclicExact P false) (acyclicExact P true) := by
  have hExact (b : Bool) : NonuniformlyIndistinguishable (acyclicExact P b) (acyclicFormatted P b false) :=
    nonuniformlyIndistinguishable_of_eventually_eq (X := acyclicExact P b) (Y := acyclicFormatted P b false)
      (hD.mono fun _ hp => acyclicExact_eq_acyclicFormatted P b hp)
  have hRand : NonuniformlyIndistinguishable (acyclicFormatted P false true) (acyclicFormatted P true true) :=
    nonuniformlyIndistinguishable_of_eventually_eq (X := acyclicFormatted P false true) (Y := acyclicFormatted P true true)
      (hD.mono fun _ hp => acyclicFormatted_random_shift P hp)
  have hSecure := tableFreeDDH_of_markedDDH P hε hε' hDDH
  have hM (b : Bool) : NonuniformlyIndistinguishable (acyclicFormatted P b false) (acyclicFormatted P b true) :=
    Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter (f := fun t => acyclicFormat t b)
      (t := fun lam => (SE.params lam).t) hSecure polynomiallyBounded_params_t (acyclicFormat_polyTime b)
  have hleft : NonuniformlyIndistinguishable (acyclicExact P false) (acyclicFormatted P false true) :=
    (hExact false).trans (hM false)
  have hright : NonuniformlyIndistinguishable (acyclicExact P true) (acyclicFormatted P true true) :=
    (hExact true).trans (hM true)
  exact (hleft.trans hRand).trans hright.symm

private theorem acyclicSampling_security (hs : Statements.lem_se_samplers)
    (ha : Statements.lem_se_admissible) (P : PrimeSampler) (hP : P.NegligibleErrors)
    (hD : ∀ᶠ lam in atTop, SE.KeyCycleDefined P lam) (b : Bool) :
    NonuniformlyIndistinguishable (fun lam => SE.acyclicINDCPALaw P lam b) (acyclicExact P b) := by
  apply nonuniformlyIndistinguishable_of_eventually_closeTo (keyCycleSamplingError_negligible P hP hD)
  filter_upwards [hD] with lam hp
  exact ⟨keyCycleSamplingError_nonneg P hp.2, acyclicINDCPALaw_closeTo_exact hs ha P lam hp b⟩

private theorem acyclicFixedWord_security (hs : Statements.lem_se_samplers)
    (ha : Statements.lem_se_admissible) (P : SE.PrimeSampler) {ε : ℝ}
    (hε : 2 / 3 < ε) (hε' : ε < 1) (hDDH : SE.SEDDHAssumption P SE.seT ε)
    (hP : P.NegligibleErrors) :
    NonuniformlyIndistinguishable (fun lam => SE.acyclicINDCPALaw P lam false)
      (fun lam => SE.acyclicINDCPALaw P lam true) := by
  have hD := keyCycleDefined_eventually_of_markedDDH P ε hDDH
  have hE := acyclicExact_security P hε hε' hDDH hD
  exact (acyclicSampling_security hs ha P hP hD false).trans
    (hE.trans (acyclicSampling_security hs ha P hP hD true).symm)

private def acyclicViewToFixedPair (t : ℕ) (word : List Bool) : List Bool :=
  if word.headD false then
    encProd encBits encBits (word.take (1 + 12 * t), word.drop (1 + 12 * t))
  else encProd encBits encBits ([false], (word.drop 1).take (8 * t))

private theorem acyclicViewToFixedPair_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => acyclicViewToFixedPair a.1 a.2)
      (encProd encUnary encBits) encBits := by
  have ht := fst encUnary encBits
  have hw := snd encUnary encBits
  have hpk := unary_add' (const 1) (unary_mul' (const 12) ht)
  have hct := unary_mul' (const 8) ht
  have hord := encoding_comp ((bitsTakeWithInput hw hpk).prod (bitsDropWithInput hw hpk))
  have hdum := encoding_comp ((const [false] (encOut := encBits)).prod
    (bitsTakeWithInput (bitsDropWithInput hw (const 1)) hct))
  exact (bitsHeadDWithInput hw (const false)).ite hord hdum

theorem length_of_mem_freshEnc {lam : ℕ} (ht : SE.SetupTests lam) {pk ct : List Bool} {b : Bool}
    (hw : ct ∈ (SE.freshEnc lam pk b).run.eval.support) : ct.length = 8 * (SE.params lam).t := by
  let π := (SE.params lam).toTransitionParams
  have hpass : SE.paramsTestsPass lam = true := decide_eq_true ht
  have hf : SE.freshEnc lam pk b = SE.freshEncAt π pk b := by simp only [SE.freshEnc, hpass, ite_true, π]
  rw [hf] at hw
  cases hr : SE.readPublicKey π pk with
  | none =>
    simp only [SE.freshEncAt, hr, Lib.SELevelled.eval_draw_pure, PMF.mem_support_pure_iff] at hw
    rw [hw, List.length_replicate]
    rfl
  | some key =>
    simp only [SE.freshEncAt, hr, Lib.SELevelled.eval_draw_map, PMF.mem_support_map_iff] at hw
    obtain ⟨c, _, rfl⟩ := hw
    exact length_pairWord π.t c

private theorem acyclicViewToFixedPair_enc {t : ℕ} {pk ct : List Bool}
    (hpk : pk = [false] ∨ pk.headD false = true ∧ pk.length = 1 + 12 * t) (hc : ct.length = 8 * t) :
    acyclicViewToFixedPair t (SE.acyclicViewWord t pk ct) = encProd encBits encBits (pk, ct) := by
  rcases hpk with rfl | ⟨hf, hlen⟩
  · have hle : (false :: ct).length ≤ 1 + 20 * t := by
      simp only [List.length_cons, hc]
      omega
    simp only [SE.acyclicViewWord, Lib.Main.padWord, acyclicViewToFixedPair,
      List.cons_append, List.nil_append, List.take_of_length_le hle, List.headD_cons, Bool.false_eq_true, ite_false,
      List.drop_succ_cons, List.drop_zero]
    rw [List.take_left' hc]
  · have hc' : (pk ++ ct).length = 1 + 20 * t := by simp only [List.length_append, hlen, hc]; omega
    have hf' : (pk ++ ct).headD false = true := by cases pk <;> simp_all
    simp only [SE.acyclicViewWord, Lib.Main.padWord, List.take_of_length_le hc'.le, hc', Nat.sub_self,
      List.replicate_zero, List.append_nil, acyclicViewToFixedPair, hf', ite_true,
      List.take_left' hlen, List.drop_left' hlen]

private theorem acyclicFixedBitView_eq_map (P : PrimeSampler) (lam : ℕ) (h : SE.SetupTests lam) (b : Bool) :
    Lib.Secure.fixedBitView (SE.acyclicKeyGen P) (fun lam pk b => (SE.freshEnc lam pk b).run) b lam =
      (SE.acyclicINDCPALaw P lam b).map (acyclicViewToFixedPair (SE.params lam).t) := by
  let p := SE.params lam
  have hpass : SE.paramsTestsPass lam = true := decide_eq_true h
  have hpk (k : List Bool × List Bool) (hk : k ∈ (SE.acyclicKeyGen P lam).eval.support) :
      k.1 = [false] ∨ k.1.headD false = true ∧ k.1.length = 1 + 12 * p.t := by
    simp only [SE.acyclicKeyGen, hpass, ite_true, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hk
    obtain ⟨o, _, hk⟩ := hk
    cases o with
    | none =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst k
      exact Or.inl rfl
    | some val =>
      rcases val with ⟨pub, x⟩
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst k
      refine Or.inr ⟨rfl, ?_⟩
      change (SE.publicKeyWord p.t pub).length = 1 + 12 * p.t
      simp only [SE.publicKeyWord, List.length_cons, length_publicResiduesWord]
      omega
  simp only [Lib.Secure.fixedBitView, SE.acyclicINDCPALaw, hpass, ite_true, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
  apply PMF.bind_congr_on_support
  intro k hk
  rw [PMF.map]
  apply PMF.bind_congr_on_support
  intro ct hct
  exact congrArg PMF.pure (acyclicViewToFixedPair_enc (hpk k hk) (length_of_mem_freshEnc h hct)).symm

theorem acyclic_nonuniform_indcpa (hs : Statements.lem_se_samplers) (ha : Statements.lem_se_admissible)
    (P : SE.PrimeSampler) {ε : ℝ} (hε : (2 : ℝ) / 3 < ε)
    (hε' : ε < 1) (hDDH : SE.SEDDHAssumption P SE.seT ε) (hP : P.NegligibleErrors) :
    Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (SE.acyclicKeyGen P)
      (fun lam pk b => (SE.freshEnc lam pk b).run) := by
  have h := acyclicFixedWord_security hs ha P hε hε' hDDH hP
  have hm := Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter h
    polynomiallyBounded_params_t acyclicViewToFixedPair_polyTime
  have he (b : Bool) : ∀ᶠ lam in atTop,
      Lib.Secure.fixedBitView (SE.acyclicKeyGen P) (fun lam pk b => (SE.freshEnc lam pk b).run) b lam =
        (SE.acyclicINDCPALaw P lam b).map (acyclicViewToFixedPair (SE.params lam).t) :=
    (keyCycleDefined_eventually_of_markedDDH P ε hDDH).mono fun lam hp => acyclicFixedBitView_eq_map P lam hp.1 b
  exact Lib.Secure.nonuniform_indcpa_of_fixed_bits
    ((nonuniformlyIndistinguishable_of_eventually_eq (he false)).trans
      (hm.trans (nonuniformlyIndistinguishable_of_eventually_eq (he true)).symm))

end LevelledHE.Lib.SECycle

end
