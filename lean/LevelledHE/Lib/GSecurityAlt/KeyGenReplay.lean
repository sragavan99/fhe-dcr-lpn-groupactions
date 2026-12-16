module

public import LevelledHE.Lib.GSecurity.ReplayBody
public import LevelledHE.Defs.G.Gate
import LevelledHE.Lib.GClosed.Selection
import LevelledHE.Lib.Efficiency.Enc
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open Cslib Cslib.Probability LevelledHE.G
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Lib.GSetup (CappedActReplayInput encCappedActReplayInput)
open Lib.GSecurity (ReplayActionContext encReplayActionContext ReplayLevel encReplayLevel
  ReplayPairRows encReplayPointPair replayLevelledActions replayActionContextAt
  replayAction_level_isPPTOn replayAction_pair_isPPTOn replayAction_level_eq_capped
  replayAction_pair_eq_capped cappedLevel_support_width levelD pairWord)

abbrev KeyGenReplayInput := ReplayActionContext × ℕ × List ℕ

abbrev encKeyGenReplayInput : KeyGenReplayInput ↪ List Bool :=
  encProd encReplayActionContext (encProd encUnary (encList encNat))

abbrev LevelInput := KeyGenReplayInput × List ReplayLevel

private abbrev encLevelInput : LevelInput ↪ List Bool :=
  encProd encKeyGenReplayInput (encList encReplayLevel)

private abbrev encRows : ReplayPairRows ↪ List Bool :=
  encList (encList encReplayPointPair)

noncomputable def keyGenLevels (evalAct : CappedActReplayInput → List Bool)
    (x : KeyGenReplayInput) : ProbComp (List ReplayLevel) :=
  (List.range (x.2.1 + 1)).mapM fun _ => (replayLevelledActions evalAct x.1).level

def rowPairInput (x : LevelInput) (i mask : ℕ) :
    ReplayActionContext × P2.PointPair (List Bool) × Bool :=
  let actor := (levelD x.2 i).1
  (x.1.1, (levelD x.2 (i + 1)).2, decide (mask &&& actor = mask))

noncomputable def keyGenRows (evalAct : CappedActReplayInput → List Bool)
    (x : LevelInput) : ProbComp ReplayPairRows :=
  (List.range x.1.2.1).mapM fun i => x.1.2.2.mapM fun mask =>
    let arg := rowPairInput x i mask
    (replayLevelledActions evalAct arg.1).pair arg.2.1 arg.2.2

def keyGenWords (x : KeyGenReplayInput) (levels : List ReplayLevel)
    (rows : ReplayPairRows) : P2.QuantumKeys :=
  let pp := x.1.2.2.1
  let depth := x.2.1
  let pk := delimit pp ++ pairWord (levelD levels 0).2
  let evk := delimit pp ++ delimit (encNat depth) ++
    levels.flatMap (fun level => pairWord level.2) ++ rows.flatMap (List.flatMap pairWord)
  ⟨pk, evk, writeBits x.1.1.1 (levelD levels depth).1⟩

/-- Replay the capped level and dictionary draws after a supported description is parsed. -/
noncomputable def keyGenReplay (evalAct : CappedActReplayInput → List Bool)
    (x : KeyGenReplayInput) : ProbComp P2.QuantumKeys := do
  let levels ← keyGenLevels evalAct x
  let rows ← keyGenRows evalAct (x, levels)
  pure (keyGenWords x levels rows)

private theorem keyGenLevels_isPPTOn {evalAct : CappedActReplayInput → List Bool}
    (hAct : ComputableInPolyTime evalAct encCappedActReplayInput encBits) :
    IsPPTOn encKeyGenReplayInput (encList encReplayLevel) (keyGenLevels evalAct) := by
  unfold keyGenLevels
  apply IsPPTOn.mapMWith (element := encUnary)
  · exact (replayAction_level_isPPTOn hAct).preprocess (fst encKeyGenReplayInput encUnary).fst'
  · exact range.comp (unary_add' (snd encReplayActionContext (encProd encUnary (encList encNat))).fst'
      (const 1))

private theorem rowPairInput_polyTime :
    ComputableInPolyTime (fun x : (LevelInput × ℕ) × ℕ => rowPairInput x.1.1 x.1.2 x.2)
      (encProd (encProd encLevelInput encUnary) encNat)
      (encProd encReplayActionContext (encProd encReplayPointPair encBool)) := by
  let enc := encProd (encProd encLevelInput encUnary) encNat
  have hx := (fst (encProd encLevelInput encUnary) encNat).fst'
  have hi := (fst (encProd encLevelInput encUnary) encNat).snd'
  have hm := snd (encProd encLevelInput encUnary) encNat
  have ha := (listGetDWithInput hx.snd' hi (0, [], [])).fst'
  have hp := (listGetDWithInput hx.snd' (unary_add' hi (const 1)) (0, [], [])).snd'
  exact hx.fst'.fst'.prod (hp.prod (beq (binary_and' hm ha) hm))

private theorem keyGenRows_isPPTOn {evalAct : CappedActReplayInput → List Bool}
    (hAct : ComputableInPolyTime evalAct encCappedActReplayInput encBits) :
    IsPPTOn encLevelInput encRows (keyGenRows evalAct) := by
  unfold keyGenRows
  apply IsPPTOn.mapMWith (element := encUnary)
  · apply IsPPTOn.mapMWith (element := encNat)
    · exact (replayAction_pair_isPPTOn hAct).preprocess rowPairInput_polyTime
    · exact (fst encLevelInput encUnary).fst'.snd'.snd'
  · exact range.comp (fst encKeyGenReplayInput (encList encReplayLevel)).snd'.fst'

private theorem keyGenWords_polyTime :
    ComputableInPolyTime (fun x : LevelInput × ReplayPairRows => keyGenWords x.1.1 x.1.2 x.2)
      (encProd encLevelInput encRows) P2.encQuantumKeys := by
  let enc := encProd encLevelInput encRows
  have hcfg := (fst encLevelInput encRows).fst'
  have hlevels := (fst encLevelInput encRows).snd'
  have hdepth := hcfg.snd'.fst'
  have hpp := delimit.comp hcfg.fst'.snd'.snd'.fst'
  have hdepthWord := delimit.comp (unary_to_binary.comp hdepth).encoding_comp
  have hrowPair : ComputableInPolyTime pairWord encReplayPointPair encBits :=
    bitsAppend (fst encBits encBits) (snd encBits encBits)
  have hzero := hrowPair.comp (listGetDWithInput hlevels (const 0) (0, [], [])).snd'
  have hlevelWords := flatMapToBitsWithInput (f := fun _ x => pairWord x.2) hlevels
    (hrowPair.comp (snd enc encReplayLevel).snd')
  have hrows := flatMapToBitsWithInput (f := fun _ row => row.flatMap pairWord)
    (snd encLevelInput encRows)
    (flatMapToBitsWithInput (f := fun _ xy => pairWord xy) (snd enc (encList encReplayPointPair))
      (hrowPair.comp (snd _ _)))
  have hsecret := (listGetDWithInput hlevels hdepth (0, [], [])).fst'
  have hsk := Lib.Efficiency.polyTime_writeBits hcfg.fst'.fst'.fst' hsecret
  have hmk : ComputableInPolyTime (fun x : List Bool × List Bool × List Bool =>
      (⟨x.1, x.2.1, x.2.2⟩ : P2.QuantumKeys)) (encProd encBits (encProd encBits encBits))
      P2.encQuantumKeys := .of_eq (fun _ => rfl)
  exact hmk.comp ((hpp.bitsAppend hzero).prod
    (((hpp.bitsAppend hdepthWord).bitsAppend hlevelWords |>.bitsAppend hrows).prod hsk))

theorem keyGenReplay_isPPTOn {evalAct : CappedActReplayInput → List Bool}
    (hAct : ComputableInPolyTime evalAct encCappedActReplayInput encBits) :
    IsPPTOn encKeyGenReplayInput P2.encQuantumKeys (keyGenReplay evalAct) := by
  unfold keyGenReplay
  apply (keyGenLevels_isPPTOn hAct).bind_with
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    (keyGenRows_isPPTOn hAct).map_with keyGenWords_polyTime

private theorem levelD_ofFn {n : ℕ} (levels : Fin n → ReplayLevel) (i : Fin n) :
    levelD (List.ofFn levels) i.val = levels i := by
  unfold levelD
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  exact List.getElem_ofFn _

private theorem mapM_range_eval_pi {X : Type} {n : ℕ} (f : ℕ → ProbComp X)
    (g : Fin n → ProbComp X) (h : ∀ i : Fin n, (f i.val).eval = (g i).eval) :
    ((List.range n).mapM f).eval = (ProbComp.eval (OracleComp.pi g)).map List.ofFn := by
  rw [ProbComp.eval_mapM_range, ProbComp.eval_pi_eq_piFin]
  rw [show (fun i : Fin n => (f i.val).eval) = fun i => (g i).eval from funext h]

private theorem mapM_ofFn_eval_pi {X Y : Type} {n : ℕ} (xs : Fin n → X)
    (f : X → ProbComp Y) (g : Fin n → ProbComp Y)
    (h : ∀ i : Fin n, (f (xs i)).eval = (g i).eval) :
    ((List.ofFn xs).mapM f).eval = (ProbComp.eval (OracleComp.pi g)).map List.ofFn := by
  rw [List.ofFn_eq_map, List.mapM_map, ← ProbComp.eval_pi_map_ofFn]
  simp only [ProbComp.eval_pi_eq_piFin, Function.comp_def]
  rw [show (fun i : Fin n => (f (xs i)).eval) = fun i => (g i).eval from funext h]

private theorem keyGenRows_eval {p : Params} {L fuel : ℕ}
    (evalAct : CappedActReplayInput → List Bool) (F : ActionFamily) (D : GroupAction p.b)
    (hAct : ∀ a x, x.length = D.pointBits →
      ProbComp.eval ((replayLevelledActions evalAct (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedLevelledActions F p.b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).act a x))
    (levels : Fin (L + 1) → ReplayLevel)
    (hwidth : ∀ i, (levels i).2.1.length = D.pointBits ∧ (levels i).2.2.length = D.pointBits) :
    let masks := p.dictionaryList.map monomialMask
    let cfg : KeyGenReplayInput := (replayActionContextAt D fuel, L, masks)
    let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    ((keyGenRows evalAct (cfg, List.ofFn levels)).eval) =
      (ProbComp.eval (OracleComp.pi fun i : Fin L => OracleComp.pi fun j : Fin p.dictionaryList.length =>
        M.pair (levels i.succ).2 (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j)))).map
          (fun rows => List.ofFn fun i => List.ofFn (rows i)) := by
  dsimp only
  let cfg : KeyGenReplayInput := (replayActionContextAt D fuel, L, p.dictionaryList.map monomialMask)
  let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
  let pair (i : Fin L) (j : Fin p.dictionaryList.length) :=
    M.pair (levels i.succ).2 (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j))
  change (keyGenRows evalAct (cfg, List.ofFn levels)).eval = _
  calc
    _ = (ProbComp.eval (OracleComp.pi fun i : Fin L =>
        List.ofFn <$> OracleComp.pi (pair i))).map List.ofFn := by
      unfold keyGenRows
      apply mapM_range_eval_pi
      intro i
      rw [show cfg.2.2 = List.ofFn (fun j => monomialMask (p.dictionaryList.get j)) by
        exact (List.ofFn_getElem_eq_map p.dictionaryList monomialMask).symm, ProbComp.eval_map]
      apply mapM_ofFn_eval_pi
      intro j
      have hi := levelD_ofFn levels i.castSucc
      have hn := levelD_ofFn levels i.succ
      change levelD (List.ofFn levels) i.val = _ at hi
      change levelD (List.ofFn levels) (i.val + 1) = _ at hn
      have hm : decide (monomialMask (p.dictionaryList.get j) &&& (levels i.castSucc).1 =
          monomialMask (p.dictionaryList.get j)) =
          monomialBit (levels i.castSucc).1 (p.dictionaryList.get j) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, Lib.GClosed.and_monomialMask]
      simp only [rowPairInput, hi, hn, hm, cfg, pair]
      exact replayAction_pair_eq_capped F D hAct (levels i.succ).2
        (hwidth i.succ).1 (hwidth i.succ).2 _
    _ = _ := by rw [ProbComp.eval_pi_map, PMF.map_comp]; rfl

private theorem keyGenWords_eq {p : Params} {L fuel : ℕ} (D : GroupAction p.b)
    (levels : Fin (L + 1) → ReplayLevel)
    (pairs : Fin L → Fin p.dictionaryList.length → P2.PointPair (List Bool)) :
    let cfg : KeyGenReplayInput := (replayActionContextAt D fuel, L, p.dictionaryList.map monomialMask)
    keyGenWords cfg (List.ofFn levels) (List.ofFn fun i => List.ofFn (pairs i)) =
      levelledKeyWords p.b D.pp id ⟨fun i => (levels i).2, pairs⟩ (levels (Fin.last L)).1 := by
  have hzero := levelD_ofFn levels 0
  have hlast := levelD_ofFn levels (Fin.last L)
  change levelD (List.ofFn levels) 0 = _ at hzero
  change levelD (List.ofFn levels) L = _ at hlast
  simp only [keyGenWords, replayActionContextAt, hzero, hlast, levelledKeyWords, levelledPublicKeyWord,
    levelledEvalKeyWord, pairWord, id_eq]
  simp only [List.ofFn_eq_map, List.flatMap_map, List.append_assoc, pairWord]

private theorem cappedLevels_width {b n : ℕ} (F : ActionFamily) (D : GroupAction b)
    (levels : Fin n → ReplayLevel)
    (hs : levels ∈ (ProbComp.eval (OracleComp.pi fun _ : Fin n =>
      (cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)).level)).support) :
    ∀ i, (levels i).2.1.length = D.pointBits ∧ (levels i).2.2.length = D.pointBits := by
  let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
  intro i
  exact cappedLevel_support_width F D (levels i)
    ((ProbComp.mem_support_pi_iff (fun _ : Fin n => M.level) levels).1 hs i)

/-- The strict replay samples exactly the capped key law on a valid description. -/
theorem keyGenReplay_eval {p : Params} (L : ℕ)
    (evalAct : CappedActReplayInput → List Bool) (F : ActionFamily) (D : GroupAction p.b)
    (hD : F.ValidDescription D) (fuel : ℕ)
    (hAct : ∀ a x, x.length = D.pointBits →
      ProbComp.eval ((replayLevelledActions evalAct (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedLevelledActions F p.b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).act a x)) :
    (keyGenReplay evalAct (replayActionContextAt D fuel, L, p.dictionaryList.map monomialMask)).eval =
      (levelledKeyGenWithDescription F p L D.pp).eval := by
  let cfg : KeyGenReplayInput := (replayActionContextAt D fuel, L, p.dictionaryList.map monomialMask)
  let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
  have hlevels : (keyGenLevels evalAct cfg).eval =
      (ProbComp.eval (OracleComp.pi fun _ : Fin (L + 1) => M.level)).map List.ofFn := by
    unfold keyGenLevels
    exact mapM_range_eval_pi _ _ (fun _ => replayAction_level_eq_capped F D hAct)
  have hInspect := F.inspectSpec p.b D.pp D hD
  change (keyGenReplay evalAct cfg).eval = _
  simp only [keyGenReplay, levelledKeyGenWithDescription, hInspect, sampleLevelledKey,
    OracleComp.replicateFin_eq_pi, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    hlevels, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support
    (ProbComp.eval (OracleComp.pi (fun _ : Fin (L + 1) => M.level))) _ _ ?_
  intro levels hs
  dsimp only [M] at hs
  have hwidth : ∀ i : Fin (L + 1),
      (levels i).2.1.length = D.pointBits ∧ (levels i).2.2.length = D.pointBits :=
    @cappedLevels_width p.b (L + 1) F D levels hs
  simp only [Function.comp_apply]
  rw [keyGenRows_eval (p := p) (L := L) (fuel := fuel) evalAct F D hAct levels hwidth, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext rows
  exact congrArg PMF.pure (keyGenWords_eq (p := p) (L := L) (fuel := fuel) D levels rows)

end LevelledHE.Lib.GSecurityAlt

end
