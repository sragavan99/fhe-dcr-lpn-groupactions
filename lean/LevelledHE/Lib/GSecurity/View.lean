module

public import LevelledHE.Lib.GSecurity.Transfer
public import LevelledHE.Sanity.P2.LevelledCodecs
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Crypto Cslib.Encoding Cslib.Probability LevelledHE.G
open LevelledHE.P2 (QuantumTest)
open scoped ENNReal NNReal

theorem finalHybrid_bit_independent (p : Params) (L : ℕ) (D : GroupAction p.b) :
    levelledHybridLaw p L D (levelledHybridCount p L) false =
      levelledHybridLaw p L D (levelledHybridCount p L) true := by
  have h : (LevelledHybridStep.challenge (L := L) (J := p.dictionaryList.length)).index <
      levelledHybridCount p L := Nat.lt_succ_self _
  simp only [levelledHybridLaw, sampleLevelledHybrid, h, ite_true]

theorem finalAveragedHybrid_bit_independent (F : ActionFamily) (p : Params) (L : ℕ) :
    levelledAveragedHybrid F p L (levelledHybridCount p L) false =
      levelledAveragedHybrid F p L (levelledHybridCount p L) true := by
  unfold levelledAveragedHybrid
  apply congrArg (F.conditionedSetup p.b).bind
  funext o
  cases h : o.bind (F.description p.b) with
  | none => rfl
  | some D => exact finalHybrid_bit_independent _ _ _

theorem levelledINDCPALaw_eq_setup_bind (F : ActionFamily) (p : Params) (L : ℕ) (bit : Bool) :
    levelledINDCPALaw F p L bit =
      (ProbComp.eval (F.setup p.b)).bind fun
        | none => PMF.pure (quantumINDCPAWord [] [] [])
        | some pp => levelledINDCPALawWithDescription F p L pp bit := by
  simp only [levelledINDCPALaw, levelledKeyGen, ProbComp.eval_bind, PMF.bind_bind]
  congr 1 with o
  cases o with
  | none =>
    simp [levelledFailureKeys, levelledEnc, readLevelledPublicKey, P2.readFrame]
  | some pp => rfl

private theorem conditionedSetup_factor (F : ActionFamily) {b : ℕ}
    (hs : F.SetupSucceeds b) (pp : List Bool) :
    ProbComp.eval (F.setup b) (some pp) =
      (1 - ProbComp.eval (F.setup b) none) * F.conditionedSetup b (some pp) := by
  have hgood : ∃ o ∈ ({o : Option (List Bool) | o.isSome = true} : Set _),
      o ∈ (ProbComp.eval (F.setup b)).support := by
    obtain ⟨w, hw⟩ := hs
    exact ⟨some w, rfl, hw⟩
  have h := OracleComp.eval_retrySome_some_eq_conditioned (F.setup b) hgood 1 pp
  rw [OracleComp.eval_retrySome_some, Finset.sum_range_one, pow_zero, mul_one, pow_one] at h
  simpa only [ActionFamily.conditionedSetup, OracleComp.totalConditionedSome_of_exists _ hgood]
    using h

private theorem setup_advantage_eq_success_mul (F : ActionFamily) {b : ℕ}
    (hs : F.SetupSucceeds b) (g₀ g₁ : Option (List Bool) → Game) (hnone : g₀ none = g₁ none) :
    Game.advantage ((ProbComp.eval (F.setup b)).bind g₀) ((ProbComp.eval (F.setup b)).bind g₁) =
      (1 - ProbComp.eval (F.setup b) none).toNNReal *
        Game.advantage ((F.conditionedSetup b).bind g₀) ((F.conditionedSetup b).bind g₁) := by
  apply Game.advantage_eq_mul_of_sub_eq
  let law := ProbComp.eval (F.setup b)
  let cond := F.conditionedSetup b
  have summable (M : PMF (Option (List Bool))) (g : Option (List Bool) → Game) :
      Summable fun r => (M r).toReal * (g r true).toReal :=
    (Probability.PMF.summable_toReal M).of_nonneg_of_le (fun _ => by positivity)
      fun r => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)
  change (Game.succProbability (law.bind g₀) : ℝ) - Game.succProbability (law.bind g₁) =
    ((1 - law none).toNNReal : ℝ) *
      ((Game.succProbability (cond.bind g₀) : ℝ) - Game.succProbability (cond.bind g₁))
  simp only [Game.coe_succProbability, Probability.PMF.bind_apply_toReal_tsum,
    ← (summable law g₀).tsum_sub (summable law g₁),
    ← (summable cond g₀).tsum_sub (summable cond g₁), ← tsum_mul_left]
  refine tsum_congr fun o => ?_
  cases o with
  | none => simp only [hnone, sub_self, mul_zero]
  | some pp =>
    change (law (some pp)).toReal * (g₀ (some pp) true).toReal -
      (law (some pp)).toReal * (g₁ (some pp) true).toReal = _
    rw [show law (some pp) = (1 - law none) * cond (some pp) from conditionedSetup_factor F hs pp,
      ENNReal.toReal_mul, ENNReal.coe_toNNReal_eq_toReal]
    ring

theorem levelledINDCPA_advantage_le_conditioned (F : ActionFamily) (p : Params) (L : ℕ)
    (hs : F.SetupSucceeds p.b) (A : QuantumTest) :
    Game.advantage (framedGame A (levelledINDCPALaw F p L false))
      (framedGame A (levelledINDCPALaw F p L true)) ≤
    Game.advantage (framedGame A (levelledConditionedView F p L false))
      (framedGame A (levelledConditionedView F p L true)) := by
  simp only [levelledINDCPALaw_eq_setup_bind, levelledConditionedView, framedGame_bind]
  let g := fun bit o => framedGame A <| match o with
    | none => PMF.pure (quantumINDCPAWord [] [] [])
    | some pp => levelledINDCPALawWithDescription F p L pp bit
  change Game.advantage ((ProbComp.eval (F.setup p.b)).bind (g false))
    ((ProbComp.eval (F.setup p.b)).bind (g true)) ≤
    Game.advantage ((F.conditionedSetup p.b).bind (g false)) ((F.conditionedSetup p.b).bind (g true))
  rw [setup_advantage_eq_success_mul F hs (g false) (g true) (by rfl)]
  apply mul_le_of_le_one_left bot_le
  exact (ENNReal.toNNReal_le_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    ENNReal.one_ne_top).2 tsub_le_self

private theorem readFrame_delimited (bits rest : List Bool) :
    P2.readFrame (delimit bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp [P2.readFrame, ih]

theorem pointWord_length {b : ℕ} (D : GroupAction b) (x : D.Point) :
    (D.pointWord x).length = D.pointBits := by
  simp [P2.GroupAction.pointWord]

theorem readLevelledPublicKey_of_lengths {b : ℕ} (D : GroupAction b)
    (x y : List Bool) (hx : x.length = D.pointBits) (hy : y.length = D.pointBits) :
    readLevelledPublicKey b (levelledPublicKeyWord D.pp id (x, y)) =
      some (D.pp, ⟨D.order, D.pointBits, D.pointWord D.basePoint⟩, (x, y)) := by
  have hpos : 0 < D.pointBits := by
    have hinj : Function.Injective (fun a : D.Group => D.pointEncoding (D.act a D.basePoint)) :=
      D.pointEncoding.injective.comp (D.act_bijective D.basePoint).1
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
    by_contra! h
    have hz : D.pointBits = 0 := by omega
    rw [hz, pow_zero] at hcard
    exact (not_lt_of_ge hcard) D.orderPrime.one_lt
  have hlen : (x ++ y).length = 2 * D.pointBits := by simp only [List.length_append, hx, hy]; omega
  simp only [levelledPublicKeyWord, id_eq, List.append_assoc, readLevelledPublicKey,
    readFrame_delimited, Bind.bind, Option.bind, Sanity.P2.LevelledCodecs.decodeActionDescription_pp,
    hpos, hlen, and_self, ite_true, List.take_left' hx, List.drop_left' hx]

theorem cappedAct_support_width (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (actor : ℕ) (x y : List Bool)
    (h : y ∈ (ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
      (D.pointWord D.basePoint)).act actor x)).support) :
    y.length = D.pointBits := by
  simp only [cappedLevelledActions, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨z, _, rfl⟩ := h
  split
  · assumption
  · exact pointWord_length _ _

theorem cappedLevel_support_width (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (value : ℕ × P2.PointPair (List Bool))
    (h : value ∈ (ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
      (D.pointWord D.basePoint)).level)).support) :
    value.2.1.length = D.pointBits ∧ value.2.2.length = D.pointBits := by
  simp only [LevelledActions.level, LevelledActions.point, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, ha, x, hx, y, hy, rfl⟩ := h
  obtain ⟨r, _, hx⟩ := hx
  exact ⟨cappedAct_support_width F D r _ x hx, cappedAct_support_width F D a x y hy⟩

theorem cappedPair_support_width (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (xy yz : P2.PointPair (List Bool)) (bit : Bool)
    (h : yz ∈ (ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
      (D.pointWord D.basePoint)).pair xy bit)).support) :
    yz.1.length = D.pointBits ∧ yz.2.length = D.pointBits := by
  simp only [LevelledActions.pair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, _, x, hx, y, hy, rfl⟩ := h
  exact ⟨cappedAct_support_width F D a _ x hx, cappedAct_support_width F D _ _ y hy⟩

theorem publishedView_eq_cappedHybrid (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (bit : Bool) :
    levelledINDCPALawWithDescription F p L D.pp bit =
      ProbComp.eval (sampleLevelledHybrid p L
        (cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint))
        D.pp id 0 bit none) := by
  let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
  have hread := F.inspectSpec p.b D.pp D hD
  simp only [levelledINDCPALawWithDescription, levelledKeyGenWithDescription, hread,
    sampleLevelledKey, OracleComp.replicateFin_eq_pi, sampleLevelledHybrid,
    Nat.not_lt_zero, ite_false, Option.filter_none, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  apply Probability.PMF.bind_congr_on_support
  intro levels hlevels
  have hzero := cappedLevel_support_width F D (levels 0)
    ((ProbComp.mem_support_replicateFin_iff _ _ _).1
      (by simpa only [OracleComp.replicateFin_eq_pi] using hlevels) 0)
  congr 1 with pairs
  simp only [levelledKeyWords, levelledEnc,
    readLevelledPublicKey_of_lengths D _ _ hzero.1 hzero.2,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, id_eq]

/-- Length of a framed three-field view whose point words all have width `pointWidth`. -/
def levelledViewWidth (L J descriptionWidth pointWidth : ℕ) : ℕ :=
  let publicWidth := 2 * descriptionWidth + 1 + 2 * pointWidth
  let evaluationWidth := 2 * descriptionWidth + 1 + (2 * (encNat L).length + 1) +
    (L + 1) * (2 * pointWidth) + L * (J * (2 * pointWidth))
  (2 * publicWidth + 1) + (2 * evaluationWidth + 1) + 2 * pointWidth

private theorem length_blocks {ι : Type} {indices : List ι} {word : ι → List Bool} {k : ℕ}
    (sizes : ∀ i ∈ indices, (word i).length = k) :
    (indices.flatMap word).length = indices.length * k := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    simp only [List.flatMap_cons, List.length_append, sizes i (by simp),
      ih (fun i hi => sizes i (by simp [hi])), List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem length_framedLevelledView {L J : ℕ} {X : Type} (pp : List Bool) (encode : X → List Bool)
    (key : LevelledKeyData L J X) (challenge : P2.PointPair X) {w : ℕ}
    (hlevels : ∀ i, (encode (key.levels i).1).length = w ∧ (encode (key.levels i).2).length = w)
    (hpairs : ∀ i j, (encode (key.pairs i j).1).length = w ∧ (encode (key.pairs i j).2).length = w)
    (hc : (encode challenge.1).length = w ∧ (encode challenge.2).length = w) :
    (quantumINDCPAWord (levelledPublicKeyWord pp encode (key.levels 0))
      (levelledEvalKeyWord pp encode key) (encode challenge.1 ++ encode challenge.2)).length =
      levelledViewWidth L J pp.length w := by
  have hl : ((List.finRange (L + 1)).flatMap (fun i =>
      encode (key.levels i).1 ++ encode (key.levels i).2)).length = (L + 1) * (2 * w) := by
    rw [length_blocks (k := 2 * w) (fun i _ => by
      simp only [List.length_append, (hlevels i).1, (hlevels i).2]; omega), List.length_finRange]
  have hp (i : Fin L) : ((List.finRange J).flatMap (fun j =>
      encode (key.pairs i j).1 ++ encode (key.pairs i j).2)).length = J * (2 * w) := by
    rw [length_blocks (k := 2 * w) (fun j _ => by
      simp only [List.length_append, (hpairs i j).1, (hpairs i j).2]; omega), List.length_finRange]
  have hps : ((List.finRange L).flatMap fun i => (List.finRange J).flatMap fun j =>
      encode (key.pairs i j).1 ++ encode (key.pairs i j).2).length = L * (J * (2 * w)) := by
    rw [length_blocks (fun i _ => hp i), List.length_finRange]
  simp only [quantumINDCPAWord, length_encProd, encBits_apply, id_eq, List.length_append,
    levelledPublicKeyWord, levelledEvalKeyWord, length_delimit, (hlevels 0).1, (hlevels 0).2,
    hc.1, hc.2, hl, hps, levelledViewWidth]
  omega

set_option maxHeartbeats 1000000 in
theorem levelledHybridLaw_support_width (p : Params) (L : ℕ) (D : GroupAction p.b)
    (k : ℕ) (bit : Bool) {word : List Bool} (hw : word ∈ (levelledHybridLaw p L D k bit).support) :
    word.length = levelledViewWidth L p.dictionaryList.length D.pp.length D.pointBits := by
  simp only [levelledHybridLaw, sampleLevelledHybrid, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
  obtain ⟨levels, _, pairs, _, challenge, _, hword⟩ := hw
  rw [hword]
  let key : LevelledKeyData L p.dictionaryList.length D.Point := ⟨fun i => (levels i).2, pairs⟩
  exact length_framedLevelledView D.pp D.pointWord key challenge
    (fun _ => ⟨pointWord_length _ _, pointWord_length _ _⟩)
    (fun _ _ => ⟨pointWord_length _ _, pointWord_length _ _⟩)
    ⟨pointWord_length _ _, pointWord_length _ _⟩

private noncomputable def cappedViewProgram {b : ℕ} (L : ℕ) (F : ActionFamily) (D : GroupAction b)
    (dict : List (Finset (Fin b))) (bit : Bool) : ProbComp (List Bool) := do
  let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
  let levels ← OracleComp.pi fun _ : Fin (L + 1) => M.level
  let pairs ← OracleComp.pi fun i : Fin L => OracleComp.pi fun j : Fin dict.length =>
    M.pair (levels i.succ).2 (monomialBit (levels i.castSucc).1 (dict.get j))
  let challenge ← M.pair (levels 0).2 bit
  let key : LevelledKeyData L dict.length (List Bool) := ⟨fun i => (levels i).2, pairs⟩
  pure (quantumINDCPAWord (levelledPublicKeyWord D.pp id (key.levels 0))
    (levelledEvalKeyWord D.pp id key) (challenge.1 ++ challenge.2))

private theorem cappedView_support_width {b L : ℕ} (F : ActionFamily) (D : GroupAction b)
    (dict : List (Finset (Fin b))) (bit : Bool) {word : List Bool}
    (hw : word ∈ (ProbComp.eval (cappedViewProgram L F D dict bit)).support) :
    word.length = levelledViewWidth L dict.length D.pp.length D.pointBits := by
  simp only [cappedViewProgram, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hw
  obtain ⟨levels, hlevels, pairs, hpairs, challenge, hchallenge, hword⟩ := hw
  rw [hword]
  let key : LevelledKeyData L dict.length (List Bool) := ⟨fun i => (levels i).2, pairs⟩
  let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
  let pair (i : Fin L) (j : Fin dict.length) :=
    M.pair (levels i.succ).2 (monomialBit (levels i.castSucc).1 (dict.get j))
  refine length_framedLevelledView D.pp id key challenge ?_ ?_ ?_
  · intro i
    exact cappedLevel_support_width F D (levels i)
      ((ProbComp.mem_support_pi_iff (fun _ : Fin (L + 1) => M.level) levels).1 hlevels i)
  · intro i j
    have hi := (ProbComp.mem_support_pi_iff (fun i => OracleComp.pi (pair i)) pairs).1 hpairs i
    exact cappedPair_support_width F D _ _ _
      ((ProbComp.mem_support_pi_iff (pair i) (pairs i)).1 hi j)
  · exact cappedPair_support_width F D _ _ _ hchallenge

private theorem cappedHybrid_zero_eq_cappedViewProgram (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (bit : Bool) :
    sampleLevelledHybrid p L
      (cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint))
        D.pp id 0 bit none = cappedViewProgram L F D p.dictionaryList bit := by
  simp only [sampleLevelledHybrid, cappedViewProgram, Nat.not_lt_zero, ite_false, Option.filter_none,
    id_eq]
  rfl

theorem publishedView_support_width (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (bit : Bool)
    {word : List Bool} (hw : word ∈ (levelledINDCPALawWithDescription F p L D.pp bit).support) :
    word.length = levelledViewWidth L p.dictionaryList.length D.pp.length D.pointBits := by
  rw [publishedView_eq_cappedHybrid F p L D hD, cappedHybrid_zero_eq_cappedViewProgram] at hw
  exact @cappedView_support_width p.b L F D p.dictionaryList bit word hw

theorem fits_hybrid_of_fits_published (F : ActionFamily) (p : Params) (L : ℕ)
    (D D' : GroupAction p.b) (hD : F.ValidDescription D) (hD' : F.ValidDescription D')
    (k : ℕ) (bit : Bool) {width : ℕ}
    (hfit : QuantumTest.Fits width (levelledINDCPALawWithDescription F p L D.pp bit)) :
    QuantumTest.Fits width (levelledHybridLaw p L D' k bit) := by
  obtain ⟨w, hw⟩ := (levelledINDCPALawWithDescription F p L D.pp bit).support_nonempty
  have h := hfit w hw
  have hDesc (A : GroupAction p.b) (hA : F.ValidDescription A) :
      A.pp.length = F.descriptionBits p.b :=
    F.descriptionWidth p.b A.pp ((F.descriptionSupport p.b A.pp).2 ⟨A, hA⟩)
  rw [length_delimit, publishedView_support_width F p L D hD bit hw,
    hDesc D hD, F.pointWidth p.b D.pp D hD] at h
  intro word hword
  rwa [length_delimit, levelledHybridLaw_support_width p L D' k bit hword,
    hDesc D' hD', F.pointWidth p.b D'.pp D' hD']

theorem fits_published_of_fits_view (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (bit : Bool) {width : ℕ}
    (hfit : QuantumTest.Fits width (levelledINDCPALaw F p L bit)) :
    QuantumTest.Fits width (levelledINDCPALawWithDescription F p L D.pp bit) := by
  intro word hw
  apply hfit word
  rw [levelledINDCPALaw_eq_setup_bind, PMF.mem_support_bind_iff]
  exact ⟨some D.pp, (F.descriptionSupport p.b D.pp).2 ⟨D, hD⟩, hw⟩

end LevelledHE.Lib.GSecurity

end
