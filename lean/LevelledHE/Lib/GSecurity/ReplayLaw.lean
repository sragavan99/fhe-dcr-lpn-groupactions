module

public import LevelledHE.Lib.GSecurity.ReplayBody
public import LevelledHE.Lib.GSecurity.Coupling
public import LevelledHE.Lib.GInfraAlt.Hybrid
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability LevelledHE.G
open LevelledHE.Lib.GSetup (CappedActReplayInput)

noncomputable abbrev cappedAt (F : ActionFamily) {b : ℕ} (D : GroupAction b) :=
  cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)

private theorem cappedPoint_support_width (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (x : List Bool) (hx : x ∈ (ProbComp.eval (cappedAt F D).point).support) :
    x.length = D.pointBits := by
  simp only [LevelledActions.point, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨actor, _, h⟩ := hx
  exact cappedAct_support_width F D actor _ x h

private theorem hybridSampleLevel_support_width (F : ActionFamily) {b L J : ℕ} (D : GroupAction b)
    (supplied : LevelledHybridInput L J (List Bool)) (i : Fin (L + 1))
    (hx : supplied.levelPoints.1.length = D.pointBits)
    (hy : supplied.levelPoints.2.length = D.pointBits)
    {level : ReplayLevel}
    (h : level ∈ (ProbComp.eval (hybridSampleLevel (cappedAt F D) (some supplied) i)).support) :
    level.2.1.length = D.pointBits ∧ level.2.2.length = D.pointBits := by
  by_cases hi : i = supplied.step.targetLevel
  · simp only [hybridSampleLevel, hi, ite_true, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    rw [h]
    exact ⟨hx, hy⟩
  · exact cappedLevel_support_width F D level (by simpa only [hybridSampleLevel, hi, ite_false] using h)

private theorem hybridSamplePair_support_width (F : ActionFamily) {b L J : ℕ} (D : GroupAction b)
    (supplied : LevelledHybridInput L J (List Bool)) (step : LevelledHybridStep L J)
    (message : Bool) (points : RawPair) (hx : supplied.challengePoints.1.length = D.pointBits)
    {pair : RawPair}
    (h : pair ∈ (ProbComp.eval (hybridSamplePair (cappedAt F D) (some supplied)
      supplied.step.index step message points)).support) :
    pair.1.length = D.pointBits ∧ pair.2.length = D.pointBits := by
  by_cases hcut : step.index < supplied.step.index
  · simp only [hybridSamplePair, hcut, ite_true, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact ⟨cappedPoint_support_width F D x hx, cappedPoint_support_width F D y hy⟩
  · by_cases hs : step = supplied.step
    · subst step
      simp only [hybridSamplePair, lt_self_iff_false, ite_false, Option.filter_some,
        decide_true, ite_true, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact ⟨hx, cappedAct_support_width F D _ _ y hy⟩
    · exact cappedPair_support_width F D points pair message (by
        simpa only [hybridSamplePair, hcut, ite_false, Option.filter_some, Ne.symm hs,
          decide_false, Bool.false_eq_true] using h)

private theorem support_bind_three {A B C X : Type}
    (a : PMF A) (b : A → PMF B) (c : A → B → PMF C) (g : A → B → C → X)
    (P : X → Prop) {x : X}
    (hx : x ∈ (a.bind fun i => (b i).bind fun j => (c i j).bind fun k => PMF.pure (g i j k)).support)
    (h : ∀ i ∈ a.support, ∀ j ∈ (b i).support, ∀ k ∈ (c i j).support, P (g i j k)) : P x := by
  obtain ⟨i, hi, rest⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  obtain ⟨j, hj, rest⟩ := (PMF.mem_support_bind_iff _ _ _).1 rest
  obtain ⟨k, hk, rest⟩ := (PMF.mem_support_bind_iff _ _ _).1 rest
  exact (PMF.mem_support_pure_iff _ _).1 rest ▸ h i hi j hj k hk

private noncomputable def framedViewLaw {L J : ℕ} (pp : List Bool)
    (level : Fin (L + 1) → ProbComp ReplayLevel)
    (pair : (Fin (L + 1) → ReplayLevel) → Fin L → Fin J → ProbComp RawPair)
    (challenge : (Fin (L + 1) → ReplayLevel) → ProbComp RawPair) : PMF (List Bool) :=
  (ProbComp.eval (OracleComp.pi level)).bind fun levels =>
    (ProbComp.eval (OracleComp.pi fun i => OracleComp.pi (pair levels i))).bind fun pairs =>
      (ProbComp.eval (challenge levels)).bind fun ct =>
        let key : LevelledKeyData L J (List Bool) := ⟨fun i => (levels i).2, pairs⟩
        PMF.pure (quantumINDCPAWord (levelledPublicKeyWord pp id (key.levels 0))
          (levelledEvalKeyWord pp id key) (ct.1 ++ ct.2))

private theorem cappedHybrid_eval_form (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (supplied : LevelledHybridInput L p.dictionaryList.length (List Bool))
    (bit : Bool) :
    let level := hybridSampleLevel (cappedAt F D) (some supplied)
    let pair (levels : Fin (L + 1) → ReplayLevel) (i : Fin L) (j : Fin p.dictionaryList.length) :=
      hybridSamplePair (cappedAt F D) (some supplied) supplied.step.index (.pair i j)
        (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j)) (levels i.succ).2
    let challenge (levels : Fin (L + 1) → ReplayLevel) :=
      hybridSamplePair (cappedAt F D) (some supplied) supplied.step.index .challenge bit (levels 0).2
    ProbComp.eval (sampleLevelledHybrid p L (cappedAt F D) D.pp id
      supplied.step.index bit (some supplied)) = framedViewLaw D.pp level pair challenge := by
  dsimp only
  unfold framedViewLaw
  rw [sampleLevelledHybrid_parts]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

private theorem framedViewLaw_support_width {L J width : ℕ} (pp : List Bool)
    (level : Fin (L + 1) → ProbComp ReplayLevel)
    (pair : (Fin (L + 1) → ReplayLevel) → Fin L → Fin J → ProbComp RawPair)
    (challenge : (Fin (L + 1) → ReplayLevel) → ProbComp RawPair)
    (hlength : ∀ i v, v ∈ (level i).eval.support → v.2.1.length = width ∧ v.2.2.length = width)
    (plength : ∀ lv i j xy, xy ∈ (pair lv i j).eval.support → xy.1.length = width ∧ xy.2.length = width)
    (clength : ∀ lv xy, xy ∈ (challenge lv).eval.support → xy.1.length = width ∧ xy.2.length = width)
    {word : List Bool} (h : word ∈ (framedViewLaw pp level pair challenge).support) :
    word.length = levelledViewWidth L J pp.length width := by
  unfold framedViewLaw at h
  apply support_bind_three _ _ _ _ (fun x => x.length = _) h
  intro levels hlevels pairs hpairs ct hc
  let key : LevelledKeyData L J (List Bool) := ⟨fun i => (levels i).2, pairs⟩
  exact length_framedLevelledView pp id key ct
    (fun i => hlength i (levels i) ((ProbComp.mem_support_pi_iff level levels).1 hlevels i))
    (fun i j => plength levels i j (pairs i j)
      ((ProbComp.mem_support_pi_iff (pair levels i) (pairs i)).1
        ((ProbComp.mem_support_pi_iff (fun i => OracleComp.pi (pair levels i)) pairs).1 hpairs i) j))
    (clength levels ct hc)

private noncomputable def cappedFramedViewLaw {b L J : ℕ} (F : ActionFamily)
    (D : GroupAction b) (supplied : LevelledHybridInput L J (List Bool)) (bit : Bool)
    (msg : (Fin (L + 1) → ReplayLevel) → Fin L → Fin J → Bool) : PMF (List Bool) :=
  framedViewLaw D.pp (hybridSampleLevel (cappedAt F D) (some supplied))
    (fun lv i j => hybridSamplePair (cappedAt F D) (some supplied)
      supplied.step.index (.pair i j) (msg lv i j) (lv i.succ).2)
    (fun lv => hybridSamplePair (cappedAt F D) (some supplied)
      supplied.step.index .challenge bit (lv 0).2)

private theorem cappedFramedViewLaw_support_width (F : ActionFamily) {b L J : ℕ}
    (D : GroupAction b) (supplied : LevelledHybridInput L J (List Bool)) (bit : Bool)
    (msg : (Fin (L + 1) → ReplayLevel) → Fin L → Fin J → Bool)
    (hx : supplied.levelPoints.1.length = D.pointBits)
    (hy : supplied.levelPoints.2.length = D.pointBits)
    (hz : supplied.challengePoints.1.length = D.pointBits)
    {word : List Bool} (h : word ∈ (cappedFramedViewLaw F D supplied bit msg).support) :
    word.length = levelledViewWidth L J D.pp.length D.pointBits := by
  unfold cappedFramedViewLaw at h
  exact framedViewLaw_support_width D.pp _ _ _
    (fun i _ hs => hybridSampleLevel_support_width F D supplied i hx hy hs)
    (fun lv i j _ hs => hybridSamplePair_support_width F D supplied (.pair i j)
      (msg lv i j) (lv i.succ).2 hz hs)
    (fun lv _ hs => hybridSamplePair_support_width F D supplied .challenge bit (lv 0).2 hz hs) h

/-- In the injected hybrid, every supported output word still has the usual framed view width. -/
theorem cappedHybrid_injected_support_width (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (supplied : LevelledHybridInput L p.dictionaryList.length (List Bool))
    (bit : Bool)
    (hx : supplied.levelPoints.1.length = D.pointBits)
    (hy : supplied.levelPoints.2.length = D.pointBits)
    (hz : supplied.challengePoints.1.length = D.pointBits)
    {word : List Bool}
    (h : word ∈ (ProbComp.eval (sampleLevelledHybrid p L (cappedAt F D) D.pp id
      supplied.step.index bit (some supplied))).support) :
    word.length = levelledViewWidth L p.dictionaryList.length D.pp.length D.pointBits := by
  let msg (lv : Fin (L + 1) → ReplayLevel) (i : Fin L) (j : Fin p.dictionaryList.length) :=
    monomialBit (lv i.castSucc).1 (p.dictionaryList.get j)
  have hform : ProbComp.eval (sampleLevelledHybrid p L (cappedAt F D) D.pp id
      supplied.step.index bit (some supplied)) = cappedFramedViewLaw F D supplied bit msg :=
    cappedHybrid_eval_form F p L D supplied bit
  exact cappedFramedViewLaw_support_width F D supplied bit msg hx hy hz
    ((congrArg (fun x : PMF (List Bool) => word ∈ x.support) hform).mp h)

private theorem replayDictionary_length (p : Params) :
    (replayDictionary p).length = p.dictionaryList.length := List.length_map _

private theorem replayDictionary_zipIdx (p : Params) :
    (replayDictionary p).zipIdx =
      List.ofFn (fun j : Fin p.dictionaryList.length =>
        (((p.dictionaryList.get j).sort.map Fin.val), j.val)) := by
  apply List.ext_getElem (by simp [replayDictionary])
  intro i hi hi'
  simp only [List.getElem_zipIdx, List.getElem_ofFn, replayDictionary, List.getElem_map,
    List.get_eq_getElem, Nat.zero_add]

private theorem replayMonomial_eq {n : ℕ} (a : ℕ) (I : Finset (Fin n)) :
    (I.sort.map Fin.val).all a.testBit = monomialBit a I := by
  rw [List.all_map, monomialBit]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Function.comp_apply, Finset.mem_sort, decide_eq_true_eq]

/-- The replay body input formed by the fields of one valid description and the supplied
DDH pairs. The two hybrid positions are supplied as natural numbers. -/
def replayBodyAt (p : Params) (L : ℕ) (D : GroupAction p.b) (fuel : ℕ)
    (supplied : LevelledHybridInput L p.dictionaryList.length (List Bool)) (bit : Bool) :
    ReplayBodyInput :=
  (replayActionContextAt D fuel, (supplied.levelPoints, supplied.challengePoints),
    (L, supplied.step.targetLevel.val, supplied.step.index), replayDictionary p, bit)

private theorem replayPair_eq_hybridPair {p : Params} {L fuel : ℕ}
    (evaluate : CappedActReplayInput → List Bool) (F : ActionFamily) (D : GroupAction p.b)
    (heq : ∀ a x, x.length = D.pointBits →
      ProbComp.eval ((replayLevelledActions evaluate (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedAt F D).act a x))
    (supplied : LevelledHybridInput L p.dictionaryList.length (List Bool))
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool) (points : RawPair)
    (hx : points.1.length = D.pointBits) (hy : points.2.length = D.pointBits)
    (hz : supplied.challengePoints.2.length = D.pointBits) :
    ProbComp.eval (replayPair evaluate (replayActionContextAt D fuel,
      (supplied.challengePoints, points), (step.index, supplied.step.index), bit)) =
    ProbComp.eval (hybridSamplePair (cappedAt F D) (some supplied)
      supplied.step.index step bit points) := by
  by_cases hcut : step.index < supplied.step.index
  · simp only [replayPair, hybridSamplePair, hcut, ite_true, ProbComp.eval_bind,
      replayAction_point_eq_capped F D heq]
  · by_cases hi : step.index = supplied.step.index
    · have heqStep := Lib.GInfraAlt.hybrid_index_injective hi
      subst step
      simp only [replayPair, hybridSamplePair, hcut, ite_false, ite_true, Option.filter_some,
        decide_true, ProbComp.eval_bind]
      rw [show (replayLevelledActions evaluate (replayActionContextAt D fuel)).order =
        (cappedAt F D).order from rfl, heq _ _ hz]
    · have hs : supplied.step ≠ step := fun he => hi (congrArg LevelledHybridStep.index he.symm)
      simpa only [replayPair, hybridSamplePair, hcut, hi, hs, ite_false, Option.filter_some,
        decide_false, Bool.false_eq_true] using replayAction_pair_eq_capped F D heq points hx hy bit

private theorem get_levelD_ofFn {k : ℕ} (levels : Fin k → ReplayLevel) (i : Fin k) :
    levelD (List.ofFn levels) i.val = levels i := by
  unfold levelD
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  exact List.getElem_ofFn _

private theorem range_mapM_eval_pi {X : Type} {k : ℕ} (prog : ℕ → ProbComp X)
    (ideal : Fin k → ProbComp X)
    (h : ∀ i : Fin k, (prog i.val).eval = (ideal i).eval) :
    ((List.range k).mapM prog).eval = (ProbComp.eval (OracleComp.pi ideal)).map List.ofFn := by
  rw [ProbComp.eval_mapM_range, ProbComp.eval_pi_eq_piFin]
  rw [show (fun i : Fin k => (prog i.val).eval) = fun i => (ideal i).eval from funext h]

private theorem ofFn_mapM_eval_pi {X Y : Type} {k : ℕ} (xs : Fin k → X)
    (prog : X → ProbComp Y) (ideal : Fin k → ProbComp Y)
    (h : ∀ i : Fin k, (prog (xs i)).eval = (ideal i).eval) :
    ((List.ofFn xs).mapM prog).eval = (ProbComp.eval (OracleComp.pi ideal)).map List.ofFn := by
  rw [show List.ofFn xs = (List.finRange k).map xs by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
    rfl]
  rw [List.mapM_map, ← ProbComp.eval_pi_map_ofFn]
  simp only [ProbComp.eval_pi_eq_piFin, Function.comp_def]
  rw [show (fun i : Fin k => (prog (xs i)).eval) = fun i => (ideal i).eval from funext h]

private theorem replayRows_eval {p : Params} {L fuel : ℕ}
    (evaluate : CappedActReplayInput → List Bool) (F : ActionFamily) (D : GroupAction p.b)
    (heq : ∀ a x, x.length = D.pointBits →
      ProbComp.eval ((replayLevelledActions evaluate (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedAt F D).act a x))
    (supplied : LevelledHybridInput L p.dictionaryList.length (List Bool)) (bit : Bool)
    (hz : supplied.challengePoints.2.length = D.pointBits)
    (levels : Fin (L + 1) → ReplayLevel)
    (hlevels : ∀ i, (levels i).2.1.length = D.pointBits ∧ (levels i).2.2.length = D.pointBits) :
    ProbComp.eval (replayRows evaluate (replayBodyAt p L D fuel supplied bit, List.ofFn levels)) =
      (ProbComp.eval (OracleComp.pi fun i : Fin L => OracleComp.pi fun j : Fin p.dictionaryList.length =>
        hybridSamplePair (cappedAt F D) (some supplied) supplied.step.index (.pair i j)
          (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j)) (levels i.succ).2)).map
          (fun pairs => List.ofFn fun i => List.ofFn (pairs i)) := by
  let u := replayBodyAt p L D fuel supplied bit
  let ideal (i : Fin L) (j : Fin p.dictionaryList.length) :=
    hybridSamplePair (cappedAt F D) (some supplied) supplied.step.index (.pair i j)
      (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j)) (levels i.succ).2
  change (replayRows evaluate (u, List.ofFn levels)).eval = _
  calc
    _ = (ProbComp.eval (OracleComp.pi fun i : Fin L =>
        List.ofFn <$> OracleComp.pi (ideal i))).map List.ofFn := by
      unfold replayRows
      apply range_mapM_eval_pi
      intro i
      rw [show u.dict.zipIdx = _ from replayDictionary_zipIdx p, ProbComp.eval_map]
      apply ofFn_mapM_eval_pi
      intro j
      have hcurrent := get_levelD_ofFn levels i.castSucc
      have hnext := get_levelD_ofFn levels i.succ
      change levelD (List.ofFn levels) i.val = _ at hcurrent
      change levelD (List.ofFn levels) (i.val + 1) = _ at hnext
      simp only [evalRowPair, hcurrent, hnext, replayMonomial_eq]
      have hpair := replayPair_eq_hybridPair evaluate F D heq supplied (.pair i j)
        (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j))
        (levels i.succ).2 (hlevels i.succ).1 (hlevels i.succ).2 hz
      simpa only [u, replayBodyAt, ideal, ReplayBodyInput.depth, ReplayBodyInput.dict,
        ReplayBodyInput.cut, LevelledHybridStep.index, replayDictionary_length] using hpair
    _ = _ := by rw [ProbComp.eval_pi_map, PMF.map_comp]; rfl

private theorem replayBodyWord_eq {p : Params} {L fuel : ℕ} (D : GroupAction p.b)
    (supplied : LevelledHybridInput L p.dictionaryList.length (List Bool)) (bit : Bool)
    (levels : Fin (L + 1) → ReplayLevel)
    (pairs : Fin L → Fin p.dictionaryList.length → RawPair) (challenge : RawPair) :
    let u := replayBodyAt p L D fuel supplied bit
    let key : LevelledKeyData L p.dictionaryList.length (List Bool) := ⟨fun i => (levels i).2, pairs⟩
    replayBodyWord u.1.2.2.1 u.depth (List.ofFn levels)
      (List.ofFn fun i => List.ofFn (pairs i)) challenge =
      quantumINDCPAWord (levelledPublicKeyWord D.pp id (key.levels 0))
        (levelledEvalKeyWord D.pp id key) (challenge.1 ++ challenge.2) := by
  have ofFn_eq {k : ℕ} {X : Type} (f : Fin k → X) :
      List.ofFn f = (List.finRange k).map f := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
    rfl
  have hzero := get_levelD_ofFn levels 0
  change levelD (List.ofFn levels) 0 = levels 0 at hzero
  simp only [replayBodyWord, replayBodyAt, replayActionContextAt, ReplayBodyInput.depth, hzero,
    levelledPublicKeyWord, levelledEvalKeyWord, pairWord, id_eq]
  simp only [ofFn_eq, List.flatMap_map, List.append_assoc, pairWord]

/-- At a valid description, independent polynomial replay tapes realize the exact law of the
capped hybrid sampler on every raw tuple with the prescribed point widths. -/
theorem replayBody_eval (p : Params) (L : ℕ) (F : ActionFamily) (D : GroupAction p.b)
    (evaluate : CappedActReplayInput → List Bool) (fuel : ℕ)
    (heq : ∀ a x, x.length = D.pointBits →
      ProbComp.eval ((replayLevelledActions evaluate (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedAt F D).act a x))
    (supplied : LevelledHybridInput L p.dictionaryList.length (List Bool)) (bit : Bool)
    (hx : supplied.levelPoints.1.length = D.pointBits)
    (hy : supplied.levelPoints.2.length = D.pointBits)
    (hz : supplied.challengePoints.2.length = D.pointBits) :
    ProbComp.eval (replayBody evaluate (replayBodyAt p L D fuel supplied bit)) =
      ProbComp.eval (sampleLevelledHybrid p L (cappedAt F D) D.pp id
        supplied.step.index bit (some supplied)) := by
  let u := replayBodyAt p L D fuel supplied bit
  let levelLaw := OracleComp.pi (hybridSampleLevel (cappedAt F D) (some supplied))
  have hl : (replayLevels evaluate u).eval = (ProbComp.eval levelLaw).map List.ofFn := by
    unfold replayLevels
    apply range_mapM_eval_pi (k := L + 1)
    intro i
    change ProbComp.eval
        (if i.val = supplied.step.targetLevel.val then pure (0, supplied.levelPoints)
          else (replayLevelledActions evaluate (replayActionContextAt D fuel)).level) =
      ProbComp.eval (if i = supplied.step.targetLevel then pure (0, supplied.levelPoints)
        else (cappedAt F D).level)
    by_cases hi : i = supplied.step.targetLevel
    · subst i
      simp only [ite_true]
    · have hv : i.val ≠ supplied.step.targetLevel.val := fun h => hi (Fin.ext h)
      simpa only [hi, hv, ite_false] using replayAction_level_eq_capped F D heq
  rw [sampleLevelledHybrid_parts]
  simp only [replayBody, ProbComp.eval_bind, ProbComp.eval_pure]
  change (replayLevels evaluate u).eval.bind _ = (ProbComp.eval levelLaw).bind _
  rw [hl, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro levels hlevels
  have hw (i : Fin (L + 1)) := hybridSampleLevel_support_width F D supplied i hx hy
    ((ProbComp.mem_support_pi_iff (hybridSampleLevel (cappedAt F D) (some supplied)) levels).1 hlevels i)
  simp only [Function.comp_apply]
  rw [replayRows_eval evaluate F D heq supplied bit hz levels hw, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext pairs
  have hzero := get_levelD_ofFn levels 0
  change levelD (List.ofFn levels) 0 = levels 0 at hzero
  have hc := replayPair_eq_hybridPair evaluate F D heq supplied .challenge bit
    (levels 0).2 (hw 0).1 (hw 0).2 hz
  simp only [Function.comp_apply, replayChallengeInput, hzero, replayBodyAt, ReplayBodyInput.depth,
    ReplayBodyInput.dict, ReplayBodyInput.cut, ReplayBodyInput.bit, replayDictionary_length]
  have hc' := hc
  rw [LevelledHybridStep.index] at hc'
  rw [hc']
  apply congrArg (PMF.bind _)
  funext challenge
  exact congrArg PMF.pure (replayBodyWord_eq (fuel := fuel) D supplied bit levels pairs challenge)

end LevelledHE.Lib.GSecurity

end
