module

public import LevelledHE.Lib.GSecurityAlt.CorrectSampling
import LevelledHE.Lib.GClosed.Keys
import LevelledHE.Lib.GRead.LaneProgram
import LevelledHE.Proofs.cl_g_tagged
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.Mixture

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.G
open P2 (BooleanCircuit)
open scoped ENNReal NNReal

private theorem exactLevel_support {b : ℕ} (D : GroupAction b)
    (level : ℕ × P2.PointPair D.Point)
    (h : level ∈ (ProbComp.eval (LevelledActions.exact D).level).support) :
    level.1 < D.order ∧ D.HasShift (level.1 : D.Group) level.2.1 level.2.2 := by
  simp only [LevelledActions.level, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, ha, x, _, y, hy, rfl⟩ := h
  have hy' : y = D.act (a : D.Group) x := (PMF.mem_support_pure_iff _ _).mp hy
  exact ⟨Lib.GSecurity.exactDraw_support D ha, hy'.symm⟩

private theorem exactPair_support {b : ℕ} (D : GroupAction b) {xy : P2.PointPair D.Point}
    {secret : D.Group} (hxy : D.HasShift secret xy.1 xy.2) (bit : Bool)
    {pair : P2.PointPair D.Point}
    (hpair : pair ∈ (ProbComp.eval ((LevelledActions.exact D).pair xy bit)).support) :
    HasHiddenShift D pair (secret + (P2.bitNat bit : D.Group)) := by
  simp only [LevelledActions.pair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpair
  obtain ⟨actor, _, x, hx, y, hy, rfl⟩ := hpair
  have hx' : x = D.act (actor : D.Group) xy.1 := (PMF.mem_support_pure_iff _ _).mp hx
  have hy' : y = D.act (((actor + P2.bitNat bit) % D.order : ℕ) : D.Group) xy.2 :=
    (PMF.mem_support_pure_iff _ _).mp hy
  subst x
  subst y
  unfold GroupAction.HasShift at hxy
  rw [← hxy, ZMod.natCast_mod, Nat.cast_add]
  exact Lib.GClosed.actionPair_hasShift D secret (actor : D.Group) xy.1 bit

private theorem pointPairWord_eq {b : ℕ} (D : GroupAction b) (xy : P2.PointPair D.Point) :
    pointPairWord D xy = D.pointWord xy.1 ++ D.pointWord xy.2 := rfl

private theorem sampleKey_support {X : Type} {grid : Grid} {L : ℕ} {M : LevelledActions X}
    (key : KeySample L grid.dictionaryList.length X)
    (hkey : key ∈ (ProbComp.eval (sampleLevelledKey grid L M)).support) :
    (∀ i, (key.1 i, key.2.levels i) ∈ (ProbComp.eval M.level).support) ∧
    (∀ i j, key.2.pairs i j ∈ (ProbComp.eval
      (M.pair (key.2.levels i.succ) (monomialBit (key.1 i.castSucc) (grid.dictionaryList.get j)))).support) := by
  simp only [sampleLevelledKey, OracleComp.replicateFin_eq_pi, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
  obtain ⟨levels, hlevels, pairs, hpairs, rfl⟩ := hkey
  let pair (i : Fin L) (j : Fin grid.dictionaryList.length) :=
    M.pair (levels i.succ).2 (monomialBit (levels i.castSucc).1 (grid.dictionaryList.get j))
  refine ⟨?_, ?_⟩
  · intro i
    have hi := (ProbComp.mem_support_pi_iff (fun _ : Fin (L + 1) => M.level) levels).1 hlevels i
    simpa only [Prod.eta] using hi
  · intro i j
    have hi := (ProbComp.mem_support_pi_iff (fun i => OracleComp.pi (pair i)) pairs).1 hpairs i
    exact (ProbComp.mem_support_pi_iff (pair i) (pairs i)).1 hi j

private theorem exactKey_setting {p : Params} {L : ℕ} (D : GroupAction p.b)
    (key : KeySample L p.dictionaryList.length D.Point)
    (hkey : key ∈ (ProbComp.eval (sampleLevelledKey p.grid L (LevelledActions.exact D))).support) :
    ∃ k : WellFormedLevelledKey p L D, k.data = key.2 ∧ ∀ i, (k.secrets i).val = key.1 i := by
  have hs := sampleKey_support key hkey
  have hlevel (i : Fin (L + 1)) := exactLevel_support D (key.1 i, key.2.levels i) (hs.1 i)
  have hval (i : Fin (L + 1)) : (↑(key.1 i) : D.Group).val = key.1 i :=
    ZMod.val_natCast_of_lt (hlevel i).1
  let k : WellFormedLevelledKey p L D := {
    secrets := fun i => key.1 i
    data := key.2
    translated := fun i => (hlevel i).2
    pairShifts := by
      intro i j
      dsimp only
      rw [hval]
      exact exactPair_support D (hlevel i.succ).2 _ (hs.2 i j) }
  exact ⟨k, rfl, hval⟩

private theorem exactInput_setting {p : Params} {L : ℕ} (C : BooleanCircuit) (hdepth : C.depth ≤ L)
    (D : GroupAction p.b) (bits : Fin C.1 → Bool)
    {sample : InputSample L p.dictionaryList.length C.1 D.Point}
    (hsample : sample ∈ (ProbComp.eval (sampleCorrectInputs p L (LevelledActions.exact D) bits)).support) :
    ∃ s : LevelledLaneSetting p L C D, s.bits = bits ∧
      correctInputWords (b := p.b) D.pp D.pointWord sample = (s.key.words, s.inputWords) := by
  let M := LevelledActions.exact D
  simp only [sampleCorrectInputs, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsample
  obtain ⟨key, hkey, ciphertexts, hciphertexts, rfl⟩ := hsample
  obtain ⟨k, hdata, hval⟩ := exactKey_setting D key hkey
  have hlevel : D.HasShift (k.secrets 0) (key.2.levels 0).1 (key.2.levels 0).2 :=
    hdata ▸ k.translated 0
  let s : LevelledLaneSetting p L C D := {
    key := k
    depthPermitted := hdepth
    bits := bits
    ciphertexts := ciphertexts
    ciphertextShifts := fun i => exactPair_support D hlevel _
      ((ProbComp.mem_support_pi_iff (fun i => M.pair (key.2.levels 0) (bits i)) ciphertexts).1
        hciphertexts i) }
  have hkeyWords : levelledKeyWords p.b D.pp D.pointWord key.2 (key.1 (Fin.last L)) = k.words := by
    unfold WellFormedLevelledKey.words
    rw [hdata, hval]
  have hinputs : (List.ofFn fun i => D.pointWord (ciphertexts i).1 ++ D.pointWord (ciphertexts i).2) =
      s.inputWords := by
    change _ = List.ofFn (fun i => pointPairWord D (ciphertexts i))
    exact congrArg List.ofFn (funext fun i => (pointPairWord_eq D (ciphertexts i)).symm)
  exact ⟨s, rfl, congrArg₂ Prod.mk hkeyWords hinputs⟩

private noncomputable def failureTest (F : ActionFamily) (p : Params) (C : BooleanCircuit)
    (bits : Fin C.1 → Bool) (schedule : EvalSchedule) (sample : EvalInputs) : Game :=
  let E := levelledScheme F
  (E.runEvalWithSchedule p.lam schedule sample.1.evalKey C sample.2).map fun r =>
    E.decrypt p.lam sample.1.secretKey r.2 != C.eval bits

private theorem failureTest_at_setting_le (F : ActionFamily) {p : Params} {L : ℕ}
    {C : BooleanCircuit} {D : GroupAction p.b} (hD : F.ValidDescription D)
    (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (hfixed : ∀ schedule : EvalSchedule,
      FixedSchedule.HasError (D := D) (schedule p.b D.pointBits D.pp) (actionError p.b) →
        Pr[(levelledScheme F).runEvalWithSchedule p.lam schedule s.key.words.evalKey C s.inputWords,
          {r | (levelledScheme F).decrypt p.lam s.key.words.secretKey r.2 ≠ C.eval s.bits}] ≤
          levelledLaneError p)
    (hschedule : ((levelledScheme F).evaluate p.lam s.key.words.evalKey (some C)
      s.inputWords).ScheduleHasError schedule) :
    ((failureTest F p C s.bits schedule (s.key.words, s.inputWords)).succProbability : ℝ) ≤
      levelledLaneError p := by
  have happly (t : EvalSchedule)
      (ht : FixedSchedule.HasError (D := D) (t p.b D.pointBits D.pp) (actionError p.b)) :
      ((failureTest F p C s.bits t (s.key.words, s.inputWords)).succProbability : ℝ) ≤
        levelledLaneError p := by
    unfold failureTest
    rw [Game.succProbability_map_eq_toOuterMeasure]
    simpa only [bne_iff_ne, ENNReal.coe_toNNReal_eq_toReal] using hfixed t ht
  rw [levelledEval_of_setting F hD s] at hschedule
  have hDesc : F.description p.b D.pp = some D := hD
  unfold EvalProcedure.ScheduleHasError at hschedule
  simp only [EvalProcedure.ofRaw, hDesc, Option.bind_some, dite_true] at hschedule
  rcases hschedule with hzero | herror
  · have heq : failureTest F p C s.bits schedule (s.key.words, s.inputWords) =
        failureTest F p C s.bits .exact (s.key.words, s.inputWords) := by
      unfold failureTest QuantumScheme.runEvalWithSchedule
      dsimp only
      rw [levelledEval_of_setting F hD s]
      unfold EvalProcedure.runRecorded EvalProcedure.run
      simp only [EvalProcedure.ofRaw, EvalProcedure.idealGate, hDesc, Option.bind_some, dite_true]
      rw [Lib.GRead.runJointFrom_eq_of_zero_primitives D _ .exact hzero]
      rfl
    rw [heq]
    apply happly .exact
    change 0 ≤ actionError p.b
    unfold actionError
    positivity
  · exact happly schedule herror

private theorem actualInput_schedule (F : ActionFamily) (p : Params) (L : ℕ)
    (C : BooleanCircuit) (bits : Fin C.1 → Bool) (schedule : EvalSchedule)
    (hhonest : (levelledScheme F).HonestEvalImplementationsHaveError p.lam schedule L C
      (List.ofFn bits))
    {D : GroupAction p.b} (hD : F.ValidDescription D) {sample : EvalInputs}
    (hs : sample ∈ (actualCorrectInputs F p L D.pp (List.ofFn bits)).support) :
    ((levelledScheme F).evaluate p.lam sample.1.evalKey (some C) sample.2).ScheduleHasError schedule := by
  simp only [actualCorrectInputs, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hs
  obtain ⟨keys, hk, ciphertexts, hc, rfl⟩ := hs
  refine hhonest keys ?_ ciphertexts hc
  change keys ∈ (ProbComp.eval (levelledKeyGen F p L)).support
  rw [levelledKeyGen, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨some D.pp, (F.descriptionSupport _ _).2 ⟨D, hD⟩, hk⟩

private theorem failure_at_description_le (F : ActionFamily) (p : Params) (L : ℕ)
    (C : BooleanCircuit) (hdepth : C.depth ≤ L) (bits : Fin C.1 → Bool) (schedule : EvalSchedule)
    (hhonest : (levelledScheme F).HonestEvalImplementationsHaveError p.lam schedule L C
      (List.ofFn bits))
    (D : GroupAction p.b) (hD : F.ValidDescription D) (hAct : ActBound F.act D)
    (hJ : p.dictionaryList.length = p.J)
    (hfixed : ∀ (t : EvalSchedule) (s : LevelledLaneSetting p L C D),
      FixedSchedule.HasError (D := D) (t p.b D.pointBits D.pp) (actionError p.b) →
        Pr[(levelledScheme F).runEvalWithSchedule p.lam t s.key.words.evalKey C s.inputWords,
          {r | (levelledScheme F).decrypt p.lam s.key.words.secretKey r.2 ≠ C.eval s.bits}] ≤
          levelledLaneError p) :
    (Game.succProbability ((actualCorrectInputs F p L D.pp (List.ofFn bits)).bind
      (failureTest F p C bits schedule)) : ℝ) ≤
        levelledSamplingCalls p L C.1 * actionError p.b + levelledLaneError p := by
  classical
  let actual := actualCorrectInputs F p L D.pp (List.ofFn bits)
  let encode : InputSample L p.dictionaryList.length C.1 D.Point → EvalInputs :=
    correctInputWords (b := p.b) D.pp D.pointWord
  let exactLaw := ProbComp.eval (sampleCorrectInputs p L (LevelledActions.exact D) bits)
  -- The honesty hypothesis gives schedule precision on the support of the actual experiment.
  -- Use one test in the coupling, with rejection elsewhere.
  let test (sample : EvalInputs) : Game :=
    if sample ∈ actual.support then failureTest F p C bits schedule sample else PMF.pure false
  have hactual : actual.bind (failureTest F p C bits schedule) = actual.bind test := by
    apply Probability.PMF.bind_congr_on_support
    intro sample hs
    exact (ite_eq_left hs).symm
  change (Game.succProbability (actual.bind (failureTest F p C bits schedule)) : ℝ) ≤ _
  rw [hactual]
  let laneBound := (levelledLaneError p).toNNReal
  have hlane : (laneBound : ℝ) = levelledLaneError p :=
    Real.coe_toNNReal _ (by unfold levelledLaneError; positivity)
  have hideal : Game.succProbability ((exactLaw.map encode).bind test) ≤ laneBound := by
    rw [PMF.bind_map]
    refine Game.succProbability_bind_le_of_support _ _ ?_
    intro sample hsample
    change (test (encode sample)).succProbability ≤ laneBound
    by_cases hs : encode sample ∈ actual.support
    · have hprecision := actualInput_schedule F p L C bits schedule hhonest hD hs
      obtain ⟨s, hbits, hwords⟩ := exactInput_setting C hdepth D bits hsample
      change encode sample = (s.key.words, s.inputWords) at hwords
      rw [hwords] at hprecision
      rw [show test (encode sample) = failureTest F p C bits schedule (encode sample) from ite_eq_left hs,
        hwords, ← hbits, ← NNReal.coe_le_coe, hlane]
      exact failureTest_at_setting_le F hD s schedule (fun t => hfixed t s) hprecision
    · rw [show test (encode sample) = PMF.pure false from ite_eq_right hs,
        Game.succProbability_eq_zero_iff.mpr rfl]
      exact zero_le
  let samplingBound := (levelledSamplingCalls p L C.1 * actionError p.b).toNNReal
  have hsampling : (samplingBound : ℝ) = levelledSamplingCalls p L C.1 * actionError p.b :=
    Real.coe_toNNReal _ (by unfold actionError; positivity)
  have hclose : CloseTo actual (exactLaw.map encode) (samplingBound : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hsampling]
    exact actualCorrectInputs_closeTo_exact F p L D hD hAct bits hJ
  have hadv := Game.advantage_bind_le_of_closeTo hclose test
  have hbound := NNReal.coe_le_coe.mpr ((Game.succProbability_le_add_of_advantage_le hadv).trans
    (add_le_add hideal (le_refl samplingBound)))
  rw [NNReal.coe_add, hlane, hsampling] at hbound
  exact hbound.trans_eq (add_comm _ _)

/-- The correctness experiment pays the Setup failure probability once, in addition to the
joint classical sampling allowance and the uniform fixed-key evaluation bound. -/
theorem levelledCorrectness_of_fixed (F : ActionFamily) (p : Params)
    (hready : EvalParametersReady p) (hF : F.BoundsHoldAt p.b)
    (L : ℕ) (C : BooleanCircuit) (hdepth : C.depth ≤ L) (schedule : EvalSchedule)
    (hfixed : ∀ (t : EvalSchedule) (D : GroupAction p.b), F.ValidDescription D →
      ∀ s : LevelledLaneSetting p L C D,
        FixedSchedule.HasError (D := D) (t p.b D.pointBits D.pp) (actionError p.b) →
        Pr[(levelledScheme F).runEvalWithSchedule p.lam t s.key.words.evalKey C s.inputWords,
          {r | (levelledScheme F).decrypt p.lam s.key.words.secretKey r.2 ≠ C.eval s.bits}] ≤
          levelledLaneError p)
    (bits : Fin C.1 → Bool)
    (hhonest : (levelledScheme F).HonestEvalImplementationsHaveError p.lam schedule L C
      (List.ofFn bits)) :
    (Game.succProbability ((levelledScheme F).correctnessGameWithSchedule p.lam schedule L C
      (List.ofFn bits)) : ℝ) ≤ levelledCorrectnessError p L C.1 := by
  let setup := ProbComp.eval (F.setup p.b)
  let test := failureTest F p C bits schedule
  let actual : Option (List Bool) → Game
    | none => (ProbComp.eval ((List.ofFn bits).mapM
        (levelledEnc F p (levelledFailureKeys p.b).publicKey))).bind fun cts =>
          test (levelledFailureKeys p.b, cts)
    | some pp => (actualCorrectInputs F p L pp (List.ofFn bits)).bind test
  let good : Option (List Bool) → Game
    | none => PMF.pure false
    | some pp => actual (some pp)
  have hdecomp : (levelledScheme F).correctnessGameWithSchedule p.lam schedule L C
      (List.ofFn bits) = setup.bind actual := by
    have hbits : (fun i : Fin C.1 => (List.ofFn bits)[i.val]?.getD false) = bits := by
      funext i
      simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some, Fin.eta]
    unfold QuantumScheme.correctnessGameWithSchedule QuantumScheme.keyLaw
    change (ProbComp.eval (levelledKeyGen F p L)).bind _ = _
    rw [hbits, levelledKeyGen, ProbComp.eval_bind, PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro result _
    cases result with
    | none => simp only [ProbComp.eval_pure, PMF.pure_bind, actual, test, failureTest]; rfl
    | some pp =>
      simp only [actual, actualCorrectInputs, PMF.bind_bind, PMF.bind_map, Function.comp_def,
        test, failureTest]
      rfl
  let error : ℝ := levelledSamplingCalls p L C.1 * actionError p.b + levelledLaneError p
  have herror : 0 ≤ error := by unfold error actionError levelledLaneError; positivity
  have hgood : (Game.succProbability (setup.bind good) : ℝ) ≤ error := by
    rw [← Real.coe_toNNReal _ herror, NNReal.coe_le_coe]
    refine Game.succProbability_bind_le_of_support setup good ?_
    intro result hr
    cases result with
    | none =>
      change Game.succProbability (PMF.pure false) ≤ _
      rw [Game.succProbability_eq_zero_iff.mpr rfl]
      exact zero_le
    | some pp =>
      obtain ⟨D, hD⟩ := (F.descriptionSupport _ _).1 hr
      have hpp := F.descriptionWord _ _ _ hD
      subst pp
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ herror]
      exact failure_at_description_le F p L C hdepth bits schedule hhonest D hD
        (hF.2.1 D hD) hready.2.2.1 (fun t => hfixed t D hD)
  have hdist : (Game.advantage (setup.bind actual) (setup.bind good) : ℝ≥0∞) ≤ setup none := by
    apply (Game.coe_advantage_bind_le_tsum setup actual good).trans
    rw [tsum_eq_single none]
    · have hle : (Game.advantage (actual none) (good none) : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast Game.advantage_le_one (actual none) (good none)
      exact (mul_le_mul_right hle (setup none)).trans_eq (mul_one _)
    · intro result hr
      cases result with
      | none => exact (hr rfl).elim
      | some pp => simp [good]
  have hdistReal : (Game.advantage (setup.bind actual) (setup.bind good) : ℝ) ≤ setupError p.b :=
    ((ENNReal.toReal_mono (PMF.apply_ne_top setup none) hdist)).trans hF.1
  rw [hdecomp]
  have hbound := (Game.coe_succProbability_le_add_of_advantage_le hdistReal).trans
    (add_le_add hgood (le_refl (setupError p.b)))
  unfold levelledCorrectnessError
  dsimp only [error] at hbound
  linarith only [hbound]

end LevelledHE.Lib.GSecurityAlt

end
