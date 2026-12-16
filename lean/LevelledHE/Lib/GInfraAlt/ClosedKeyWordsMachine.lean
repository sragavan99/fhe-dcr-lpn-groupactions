module

public import LevelledHE.Lib.GCycle.Comparison
import LevelledHE.Lib.GCycleAlt.ClosedEncMachine
import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.GSetup.Actor
import LevelledHE.Lib.GClosed.Selection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse

/-! # Closed key publication after the action circuit has been prepared -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GCycle Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The circuit and the numeric fields required by the closed action. -/
abbrev ClosedActionFields := ℕ × ℕ × ReversibleCircuit × ℕ

/-- A parsed closed-key request, including the circuit, base point, description, tape, and masks. -/
abbrev ClosedKeyFields := ClosedActionFields × List Bool × List Bool × List Bool × List ℕ

abbrev encClosedActionFields : ClosedActionFields ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd ReversibleCircuit.enc encNat))

abbrev encClosedKeyFields : ClosedKeyFields ↪ List Bool :=
  encProd encClosedActionFields (encProd encBits (encProd encBits (encProd encBits (encList encNat))))

/-- The tape-fixed action, with captured width and circuit. -/
def closedFieldsAct (x : ClosedActionFields) (actor : ℕ) (point : List Bool) : List Bool :=
  closedTapeAction x.1 x.2.1 x.2.2.1 actor point

set_option backward.isDefEq.respectTransparency false in
private theorem polyTime_closedFieldsAct {X : Type} {enc : X ↪ List Bool}
    {fields : X → ClosedActionFields} {actor : X → ℕ} {point : X → List Bool}
    (hx : ComputableInPolyTime fields enc encClosedActionFields)
    (ha : ComputableInPolyTime actor enc encNat) (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun x => closedFieldsAct (fields x) (actor x) (point x)) enc encBits := by
  have harg : ComputableInPolyTime
      (fun x => ((fields x).1, (fields x).2.1, (fields x).2.2.1, actor x, point x))
      enc GCycleAlt.encClosedTapeActionInput :=
    hx.fst'.prod (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod (ha.prod hp)))
  exact (GCycleAlt.closedTapeAction_polyTime.comp harg).of_enc_eq fun _ => rfl

/-- The closed key after all actor draws, in the public, evaluation, and secret word formats. -/
def closedKeyFromMaskWords (x : ClosedKeyFields) (originActor secret : ℕ)
    (actors : List ℕ) : P2.QuantumKeys :=
  let origin := closedFieldsAct x.1 originActor x.2.1
  let shifted := closedFieldsAct x.1 secret origin
  let rows := (List.range x.2.2.2.2.length).flatMap fun j =>
    let mask := x.2.2.2.2.getD j 0
    let actor := actors.getD j 0
    let bit := if mask &&& secret = mask then 1 else 0
    closedFieldsAct x.1 actor origin ++
      closedFieldsAct x.1 ((actor + bit) % x.1.2.2.2) shifted
  ⟨closedPublicKeyWord x.2.2.1 x.2.2.2.1 (origin, shifted),
    Cslib.Encoding.delimit x.2.2.1 ++ origin ++ shifted ++ rows,
    closedSecretKeyWord x.1.1 x.2.2.1 x.2.2.2.1 secret⟩

private abbrev encActorResult := encProd (encProd (encProd encClosedKeyFields encNat) encNat) (encList encNat)

private theorem polyTime_closedKeyFromMaskWords :
    ComputableInPolyTime
      (fun a : ((ClosedKeyFields × ℕ) × ℕ) × List ℕ =>
        closedKeyFromMaskWords a.1.1.1 a.1.1.2 a.1.2 a.2)
      encActorResult P2.encQuantumKeys := by
  let eo := encProd encClosedKeyFields encNat
  let es := encProd eo encNat
  let ex := encActorResult
  have hc := (fst es (encList encNat)).fst'.fst'
  have hb := hc.fst'
  have hp := hc.snd'
  have ha := (fst es (encList encNat)).fst'.snd'
  have hs := (fst es (encList encNat)).snd'
  have hactors := snd es (encList encNat)
  have horigin := polyTime_closedFieldsAct hb ha hp.fst'
  have hshifted := polyTime_closedFieldsAct hb hs horigin
  have hn := length_list' hp.snd'.snd'.snd'
  have hidx := snd ex encUnary
  have hmain := fst ex encUnary
  have hcfg := hb.comp hmain
  have hmask := listGetDWithInput (hp.snd'.snd'.snd'.comp hmain) hidx 0
  have hactor := listGetDWithInput (hactors.comp hmain) hidx 0
  have hbit := (beq (binary_and' hmask (hs.comp hmain)) hmask).ite'
    (const 1) (const 0) (encMid := encNat)
  have hshift := binary_mod' (binary_add' hactor hbit) hcfg.snd'.snd'.snd'
  have hpair := bitsAppend (polyTime_closedFieldsAct hcfg hactor (horigin.comp hmain))
    (polyTime_closedFieldsAct hcfg hshift (hshifted.comp hmain))
  have hrows := flatMapToBitsWithInput (f := fun a j =>
    let mask := a.1.1.1.2.2.2.2.getD j 0
    let actor := a.2.getD j 0
    let bit := if mask &&& a.1.2 = mask then 1 else 0
    let x := a.1.1.1
    let origin := closedFieldsAct x.1 a.1.1.2 x.2.1
    let shifted := closedFieldsAct x.1 a.1.2 origin
    closedFieldsAct x.1 actor origin ++ closedFieldsAct x.1 ((actor + bit) % x.1.2.2.2) shifted)
    (range.comp hn) (hpair.of_enc_eq fun a => by simp only [Function.comp_apply, beq_iff_eq])
  have hpp := delimit.comp hp.snd'.fst'
  have htape := hp.snd'.snd'.fst'
  have hpk := (hpp.bitsAppend htape).bitsAppend (horigin.bitsAppend hshifted)
  have hevk := ((hpp.bitsAppend horigin).bitsAppend hshifted).bitsAppend hrows
  have hsk := (hpp.bitsAppend htape).bitsAppend (Lib.Efficiency.polyTime_writeBits hb.fst' hs)
  have hmk : ComputableInPolyTime (fun x : List Bool × List Bool × List Bool => (⟨x.1, x.2.1, x.2.2⟩ : P2.QuantumKeys))
      (encProd encBits (encProd encBits encBits)) P2.encQuantumKeys := .of_eq fun _ => rfl
  exact (hmk.comp (hpk.prod (hevk.prod hsk))).of_enc_eq fun a => by
    simp only [closedKeyFromMaskWords, closedPublicKeyWord, closedSecretKeyWord, Function.comp_apply,
      List.append_assoc]

private theorem closedKeyFromMaskWords_eq (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (tape : List Bool) (origin secret : ℕ) (actors : Fin p.dictionaryList.length → ℕ) :
    closedKeyFromMaskWords ((p.b, D.pointBits, F.coh (D.pp, tape), D.order), D.pointWord D.basePoint,
      D.pp, tape, p.dictionaryList.map monomialMask) origin secret (List.ofFn actors) =
      closedKeyWords (some (closedKeyFromActors F p D tape origin secret actors)) := by
  unfold closedKeyFromMaskWords closedKeyFromActors
  dsimp only [closedKeyWords]
  congr 1
  rw [closedEvalKeyWord, closedPairTableWord]
  simp only [closedFieldsAct, id_eq, List.length_map, List.append_assoc]
  congr 1
  congr 1
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext j
  have hlen : j.val < (p.dictionaryList.map monomialMask).length := by
    simpa only [List.length_map] using j.isLt
  have ha : j.val < (List.ofFn actors).length := by simpa only [List.length_ofFn] using j.isLt
  simp only [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ ha,
    List.getElem_map, List.getElem_ofFn, List.get_eq_getElem, closedTapePair, cycleDescriptionHeader]
  have hbit : decide (monomialMask (p.dictionaryList.get j) &&& secret =
      monomialMask (p.dictionaryList.get j)) = monomialBit secret (p.dictionaryList.get j) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Lib.GClosed.and_monomialMask]
  change decide (_ &&& secret = _) = monomialBit secret p.grid.dictionaryList[j.val] at hbit
  simp only [← hbit, P2.bitNat, decide_eq_true_eq]
  rfl

/-- Draw the two key actors and the dictionary actors, then publish the closed keys. -/
noncomputable def closedKeyMaskSampling (x : ClosedKeyFields) : ProbComp P2.QuantumKeys := do
  let draw := drawActor x.1.1 x.1.2.2.2
  let a ← draw
  let s ← draw
  let actors ← (List.range x.2.2.2.2.length).mapM fun _ => draw
  pure (closedKeyFromMaskWords x a s actors)

theorem closedKeyMaskSampling_isPPTOn :
    IsPPTOn encClosedKeyFields P2.encQuantumKeys closedKeyMaskSampling := by
  have hx : ComputableInPolyTime (id : ClosedKeyFields → ClosedKeyFields) encClosedKeyFields encClosedKeyFields := id'
  have hd : IsPPTOn encClosedKeyFields encNat (fun x => drawActor x.1.1 x.1.2.2.2) :=
    GSetup.drawActor_isPPTOn.preprocess (hx.fst'.fst'.prod hx.fst'.snd'.snd'.snd')
  let eo := encProd encClosedKeyFields encNat
  let es := encProd eo encNat
  unfold closedKeyMaskSampling
  refine hd.bind_with ?_
  refine (hd.preprocess (fst encClosedKeyFields encNat)).bind_with ?_
  have hcfg := (fst eo encNat).fst'
  have hrange := range.comp (length_list' hcfg.snd'.snd'.snd'.snd')
  have hactors := IsPPTOn.mapMWith (element := encUnary)
    (program := fun (x : (ClosedKeyFields × ℕ) × ℕ) _ => drawActor x.1.1.1.1 x.1.1.1.2.2.2)
    (hd.preprocess
    (hcfg.comp (fst es encUnary))) hrange
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    hactors.map_with polyTime_closedKeyFromMaskWords

theorem closedKeyMaskSampling_eval (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (tape : List Bool) :
    ProbComp.eval (closedKeyMaskSampling ((p.b, D.pointBits, F.coh (D.pp, tape), D.order),
      D.pointWord D.basePoint, D.pp, tape, p.dictionaryList.map monomialMask)) =
      (ProbComp.eval (closedKeyAtTape F p D tape)).map (fun key => closedKeyWords (some key)) := by
  unfold closedKeyMaskSampling closedKeyAtTape
  dsimp only
  simp only [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_pure, PMF.pure_map]
  congr 1
  funext a
  congr 1
  funext s
  simp only [List.length_map, ProbComp.eval_mapM_range, ProbComp.eval_pi_eq_piFin,
    ProbComp.eval_bind, ProbComp.eval_pure, ← Function.comp_def (f := PMF.pure),
    PMF.bind_pure_comp, PMF.piFin_map, PMF.map_comp]
  congr 1
  funext f
  exact closedKeyFromMaskWords_eq F p D tape a s f

end LevelledHE.Lib.GInfraAlt

end
