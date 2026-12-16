module

public import LevelledHE.Lib.GSecurity.ReplayAction
public import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability LevelledHE.G
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open LevelledHE.Lib.GSetup (CappedActReplayInput encCappedActReplayInput)

abbrev RawPair := P2.PointPair (List Bool)

abbrev PairInput := ReplayActionContext × (RawPair × RawPair) × (ℕ × ℕ) × Bool

private abbrev encPairInput : PairInput ↪ List Bool :=
  encProd encReplayActionContext (encProd (encProd encReplayPointPair encReplayPointPair)
    (encProd (encProd encUnary encUnary) encBool))

/-- A pair in reverse hybrid order. The first supplied pair is the fresh DDH pair, and the
second is the public key of the pair's destination level. -/
noncomputable def replayPair (evaluate : CappedActReplayInput → List Bool)
    (x : PairInput) : ProbComp RawPair := do
  let M := replayLevelledActions evaluate x.1
  let index := x.2.2.1.1
  let cut := x.2.2.1.2
  let message := x.2.2.2
  if index < cut then
    let x ← M.point
    let y ← M.point
    pure (x, y)
  else if index = cut then
    let supplied := x.2.1.1
    let y ← M.act (P2.bitNat message % M.order) supplied.2
    pure (supplied.1, y)
  else M.pair x.2.1.2 message

private theorem bitNat_polytime :
    ComputableInPolyTime P2.bitNat encBool encNat := by
  exact (ite' (id' : ComputableInPolyTime id encBool encBool) (const 1) (const 0)).of_enc_eq
    fun _ => rfl

private theorem replayPair_isPPTOn {evaluate : CappedActReplayInput → List Bool}
    (hevaluate : ComputableInPolyTime evaluate encCappedActReplayInput encBits) :
    IsPPTOn encPairInput encReplayPointPair (replayPair evaluate) := by
  unfold replayPair
  have hpoint := (replayAction_point_isPPTOn hevaluate).preprocess
    (input := encPairInput) (prepare := fun x => x.1) (by polytime)
  have hunif := hpoint.bind_with
    (second := fun cfg x => (fun y => (x, y)) <$> (replayLevelledActions evaluate cfg.1).point) <| (hpoint.preprocess (fst encPairInput encBits)).map_with
    (right := encReplayPointPair) (f := fun x y => (x.2, y)) (by polytime)
  have hbit : ComputableInPolyTime (fun x : PairInput => P2.bitNat x.2.2.2) encPairInput encNat :=
    bitNat_polytime.comp (by polytime)
  have hinj := (replayAction_act_isPPTOn hevaluate).preprocess
    (input := encPairInput)
    (prepare := fun x => (x.1, P2.bitNat x.2.2.2 % x.1.2.1, x.2.1.1.2)) (by polytime)
  have hinj' := hinj.map_with (right := encReplayPointPair) (f := fun x y => (x.2.1.1.1, y))
    (by polytime)
  have husual := (replayAction_pair_isPPTOn hevaluate).preprocess (input := encPairInput)
    (prepare := fun x => (x.1, x.2.1.2, x.2.2.2)) (by polytime)
  simpa only [map_eq_bind_pure_comp, Function.comp_def, replayLevelledActions] using
    IsPPTOn.ite (condition := fun x : PairInput => x.2.2.1.1 < x.2.2.1.2) (by polytime)
      hunif (IsPPTOn.ite (condition := fun x : PairInput => x.2.2.1.1 = x.2.2.1.2)
        (by polytime) hinj' husual)

/-- Parsed action data and supplied pairs, followed by depth, target level, cut index,
the dictionary as lists of bit indices, and the plaintext bit. -/
abbrev ReplayBodyInput :=
  ReplayActionContext × (RawPair × RawPair) × (ℕ × ℕ × ℕ) × List (List ℕ) × Bool

abbrev encReplayBodyInput : ReplayBodyInput ↪ List Bool :=
  encProd encReplayActionContext (encProd (encProd encReplayPointPair encReplayPointPair)
    (encProd (encProd encUnary (encProd encUnary encUnary))
      (encProd (encList (encList encNat)) encBool)))

namespace ReplayBodyInput

abbrev depth (x : ReplayBodyInput) : ℕ := x.2.2.1.1
abbrev target (x : ReplayBodyInput) : ℕ := x.2.2.1.2.1
abbrev cut (x : ReplayBodyInput) : ℕ := x.2.2.1.2.2
abbrev dict (x : ReplayBodyInput) : List (List ℕ) := x.2.2.2.1
abbrev bit (x : ReplayBodyInput) : Bool := x.2.2.2.2

end ReplayBodyInput

/-- The ordered dictionary with its finite indices written as natural numbers. -/
def replayDictionary (p : Params) : List (List ℕ) :=
  p.dictionaryList.map fun I => I.sort.map Fin.val


noncomputable def replayLevels (evaluate : CappedActReplayInput → List Bool)
    (x : ReplayBodyInput) : ProbComp (List ReplayLevel) :=
  (List.range (x.depth + 1)).mapM fun i =>
    if i = x.target then pure (0, x.2.1.1) else (replayLevelledActions evaluate x.1).level

private theorem replayLevels_isPPTOn {evaluate : CappedActReplayInput → List Bool}
    (hevaluate : ComputableInPolyTime evaluate encCappedActReplayInput encBits) :
    IsPPTOn encReplayBodyInput (encList encReplayLevel) (replayLevels evaluate) := by
  unfold replayLevels
  apply IsPPTOn.mapMWith (element := encUnary)
  · have hreg := (replayAction_level_isPPTOn hevaluate).preprocess
      (fst encReplayBodyInput encUnary).fst'
    have htarget : ComputableInPolyTime
        (fun x : ReplayBodyInput × ℕ => (0, x.1.2.1.1))
        (encProd encReplayBodyInput encUnary) encReplayLevel := by polytime
    exact IsPPTOn.ite (condition := fun x => x.2 = x.1.target)
      (by change ComputableInPolyTime (fun x : ReplayBodyInput × ℕ => decide (x.2 = x.1.2.2.1.2.1)) _ _; polytime)
      htarget.isPPTOn hreg
  · change ComputableInPolyTime (fun x : ReplayBodyInput => List.range (x.2.2.1.1 + 1)) _ _
    polytime

abbrev ReplayPairRows := List (List RawPair)
private abbrev encReplayPairRows : ReplayPairRows ↪ List Bool :=
  encList (encList encReplayPointPair)

abbrev LevelsInput := ReplayBodyInput × List ReplayLevel

private abbrev encLevelsInput : LevelsInput ↪ List Bool :=
  encProd encReplayBodyInput (encList encReplayLevel)

def levelD (levels : List ReplayLevel) (i : ℕ) : ReplayLevel :=
  levels.getD i (0, [], [])

def evalRowPair (x : LevelsInput) (i : ℕ) (monomial : List ℕ) (j : ℕ) :
    PairInput :=
  let a := (levelD x.2 i).1
  let message := monomial.all a.testBit
  let points := (levelD x.2 (i + 1)).2
  (x.1.1, (x.1.2.1.2, points), ((x.1.depth - (i + 1)) * x.1.dict.length + j, x.1.cut), message)

private theorem evalRowPair_polytime :
    ComputableInPolyTime (fun x : (LevelsInput × ℕ) × List ℕ × ℕ =>
      evalRowPair x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encLevelsInput encUnary) (encProd (encList encNat) encUnary))
      encPairInput := by
  let enc := encProd (encProd encLevelsInput encUnary) (encProd (encList encNat) encUnary)
  have hlevels : ComputableInPolyTime (fun x => x.1.1.2) enc (encList encReplayLevel) :=
    (fst _ _).fst'.snd'
  have hidx : ComputableInPolyTime (fun x => x.1.2) enc encUnary := (fst _ _).snd'
  have hcurrent := listGetDWithInput hlevels hidx (0, [], [])
  have hnext := listGetDWithInput hlevels (unary_add' hidx (const 1)) (0, [], [])
  have hdict : ComputableInPolyTime (fun x => x.1.1.1.2.2.2.1) enc (encList (encList encNat)) :=
    (fst _ _).fst'.fst'.snd'.snd'.snd'.fst'
  have hm : ComputableInPolyTime (fun x => x.2.1) enc (encList encNat) := (snd _ _).fst'
  have hmessage : ComputableInPolyTime (fun x => x.2.1.all (levelD x.1.1.2 x.1.2).1.testBit)
      enc encBool := by
    exact allWithInput hm (binary_testBit_binary (hcurrent.fst'.comp (fst _ _)) (snd _ _))
  have hpoints : ComputableInPolyTime
      (fun x => (x.1.1.1.2.1.2, (levelD x.1.1.2 (x.1.2 + 1)).2))
      enc (encProd encReplayPointPair encReplayPointPair) :=
    ((fst _ _).fst'.fst'.snd'.fst'.snd').prod hnext.snd'
  have hdepth : ComputableInPolyTime (fun x => x.1.1.1.2.2.1.1) enc encUnary :=
    (fst _ _).fst'.fst'.snd'.snd'.fst'.fst'
  have hj : ComputableInPolyTime (fun x => x.2.2) enc encUnary := (snd _ _).snd'
  have hindex := unary_add' (unary_mul' (unary_sub' hdepth (unary_add' hidx (const 1)))
    (length_list' hdict)) hj
  exact ((fst _ _).fst'.fst'.fst').prod
    (hpoints.prod ((hindex.prod ((fst _ _).fst'.fst'.snd'.snd'.fst'.snd'.snd')).prod hmessage))

noncomputable def replayRows (evaluate : CappedActReplayInput → List Bool)
    (x : LevelsInput) : ProbComp ReplayPairRows :=
  (List.range x.1.depth).mapM fun i =>
    x.1.dict.zipIdx.mapM fun (monomial, j) => replayPair evaluate (evalRowPair x i monomial j)

private theorem replayRows_isPPTOn {evaluate : CappedActReplayInput → List Bool}
    (hevaluate : ComputableInPolyTime evaluate encCappedActReplayInput encBits) :
    IsPPTOn encLevelsInput encReplayPairRows (replayRows evaluate) := by
  unfold replayRows
  apply IsPPTOn.mapMWith (element := encUnary)
  · apply IsPPTOn.mapMWith (element := encProd (encList encNat) encUnary)
    · exact (replayPair_isPPTOn hevaluate).preprocess evalRowPair_polytime
    · exact (zipIdx _).comp ((fst encLevelsInput encUnary).fst'.snd'.snd'.snd'.fst')
  · exact range.comp ((fst encReplayBodyInput (encList encReplayLevel)).snd'.snd'.fst'.fst')

def replayChallengeInput (x : LevelsInput) : PairInput :=
  (x.1.1, (x.1.2.1.2, (levelD x.2 0).2), (x.1.depth * x.1.dict.length, x.1.cut), x.1.bit)

private theorem replayChallengeInput_polytime :
    ComputableInPolyTime replayChallengeInput encLevelsInput encPairInput := by
  unfold replayChallengeInput
  have hzero := listGetDWithInput (snd encReplayBodyInput (encList encReplayLevel))
    (const 0) (0, [], [])
  have hi := fst encReplayBodyInput (encList encReplayLevel)
  have hJ := length_list' hi.snd'.snd'.snd'.fst'
  have hindex := unary_mul' hi.snd'.snd'.fst'.fst' hJ
  exact hi.fst'.prod ((hi.snd'.fst'.snd'.prod hzero.snd').prod
    ((hindex.prod hi.snd'.snd'.fst'.snd'.snd').prod hi.snd'.snd'.snd'.snd'))

def pairWord (xy : RawPair) : List Bool := xy.1 ++ xy.2

def replayBodyWord (pp : List Bool) (L : ℕ) (levels : List ReplayLevel)
    (pairs : ReplayPairRows) (challenge : RawPair) : List Bool :=
  let publicKey := delimit pp ++ pairWord (levelD levels 0).2
  let evaluationKey := delimit pp ++ delimit (encNat L) ++
    levels.flatMap (fun x => pairWord x.2) ++ pairs.flatMap (List.flatMap pairWord)
  quantumINDCPAWord publicKey evaluationKey (pairWord challenge)

private theorem replayBodyWord_polytime :
    ComputableInPolyTime (fun x : (LevelsInput × ReplayPairRows) × RawPair =>
      replayBodyWord x.1.1.1.1.2.2.1 x.1.1.1.depth x.1.1.2 x.1.2 x.2)
      (encProd (encProd encLevelsInput encReplayPairRows) encReplayPointPair) encBits := by
  let enc := encProd (encProd encLevelsInput encReplayPairRows) encReplayPointPair
  have hp : ComputableInPolyTime pairWord encReplayPointPair encBits :=
    bitsAppend (fst _ _) (snd _ _)
  have hlevels := (fst (encProd encLevelsInput encReplayPairRows) encReplayPointPair).fst'.snd'
  have hctx := (fst (encProd encLevelsInput encReplayPairRows) encReplayPointPair).fst'.fst'
  have hpp := delimit.comp hctx.fst'.snd'.snd'.fst'
  have hL := delimit.comp (unary_to_binary.comp hctx.snd'.snd'.fst'.fst').encoding_comp
  have hpairs := (fst (encProd encLevelsInput encReplayPairRows) encReplayPointPair).snd'
  have hzero := hp.comp (listGetDWithInput hlevels (const 0) (0, [], [])).snd'
  have hlevelWords := flatMapToBitsWithInput (f := fun _ x => pairWord x.2) hlevels
    (hp.comp ((snd enc encReplayLevel).snd'))
  have hrows := flatMapToBitsWithInput (f := fun _ row => row.flatMap pairWord) hpairs
    (flatMapToBitsWithInput (f := fun _ xy => pairWord xy) (snd enc (encList encReplayPointPair))
      (hp.comp (snd _ _)))
  have hpk := hpp.bitsAppend hzero
  have hevk := (hpp.bitsAppend hL).bitsAppend hlevelWords |>.bitsAppend hrows
  exact (delimit.comp hpk).bitsAppend ((delimit.comp hevk).bitsAppend (hp.comp (snd _ _)))

/-- The capped simulation after parsing the fixed-width DDH input and inspecting its description. -/
noncomputable def replayBody (evaluate : CappedActReplayInput → List Bool)
    (x : ReplayBodyInput) : ProbComp (List Bool) := do
  let levels ← replayLevels evaluate x
  let pairs ← replayRows evaluate (x, levels)
  let challenge ← replayPair evaluate (replayChallengeInput (x, levels))
  pure (replayBodyWord x.1.2.2.1 x.depth levels pairs challenge)

theorem replayBody_isPPTOn {evaluate : CappedActReplayInput → List Bool}
    (hevaluate : ComputableInPolyTime evaluate encCappedActReplayInput encBits) :
    IsPPTOn encReplayBodyInput encBits (replayBody evaluate) := by
  unfold replayBody
  apply (replayLevels_isPPTOn hevaluate).bind_with
  apply (replayRows_isPPTOn hevaluate).bind_with
  have hc := (replayPair_isPPTOn hevaluate).preprocess
    (replayChallengeInput_polytime.comp (fst encLevelsInput encReplayPairRows))
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using hc.map_with replayBodyWord_polytime

end LevelledHE.Lib.GSecurity

end
