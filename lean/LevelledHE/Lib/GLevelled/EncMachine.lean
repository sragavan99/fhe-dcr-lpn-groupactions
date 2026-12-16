module

public import LevelledHE.Lib.GLevelled.PublicKeyMachine
public import LevelledHE.Lib.GLevelled.Timing
public import LevelledHE.Lib.GLevelled.KeyWidths
public import LevelledHE.Lib.GSetup.Actor
public import LevelledHE.Lib.GClosed.Keys
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM hiding encBits encBits_apply encBool_apply encNat_apply
open ComputableInPolyTime
open Lib.Efficiency

private abbrev EncInput := ℕ × List Bool × Bool

private abbrev encEncInput : EncInput ↪ List Bool := encProd encUnary (encProd encBits encBool)

private abbrev ActionContext := ℕ × List Bool × List Bool

private abbrev encActionContext : ActionContext ↪ List Bool := encProd encUnary (encProd encBits encBits)

private abbrev ActionInput := ActionContext × ℕ × List Bool

private abbrev encActionInput : ActionInput ↪ List Bool := encProd encActionContext (encProd encNat encBits)

private abbrev PairInput := ActionContext × ℕ × P2.PointPair (List Bool) × Bool

private abbrev encPairInput : PairInput ↪ List Bool :=
  encProd encActionContext (encProd encNat (encProd encFrame encBool))

private abbrev PairActor := PairInput × ℕ

private abbrev encPairActor : PairActor ↪ List Bool := encProd encPairInput encNat

private def defaultPairInput : PairInput := ((0, [], []), 1, ([], []), false)

private def encPairInputOf {b : ℕ} (D : GroupAction b) (xy : P2.PointPair (List Bool)) (bit : Bool) :
    PairInput := ((b, D.pp, D.pointWord D.basePoint), D.order, xy, bit)

private def prepareEnc (x : EncInput) : PairInput :=
  let b := (G.params x.1).b
  (readLevelledPublicKey b x.2.1).elim defaultPairInput
    (fun (pp, desc, xy) => ((b, pp, desc.basePoint), desc.order, xy, x.2.2))

private def prepareRawAction (x : ActionInput) : List Bool × List Bool × List Bool :=
  (x.1.2.1, writeBits x.1.1 x.2.1, x.2.2)

private def capAction (F : ActionFamily) (x : ActionInput) : ProbComp (List Bool) := do
  let point ← F.act (prepareRawAction x)
  pure (if point.length = x.1.2.2.length then point else x.1.2.2)

private def prepareFirst (x : PairActor) : ActionInput :=
  (x.1.1, x.2, x.1.2.2.1.1)

private def prepareSecond (x : PairActor) : ActionInput :=
  (x.1.1, (x.2 + P2.bitNat x.1.2.2.2) % x.1.2.1, x.1.2.2.1.2)

private noncomputable def drawEncActor (x : PairInput) : ProbComp ℕ :=
  drawActor x.1.1 x.2.1

private noncomputable def sampleEncPair (F : ActionFamily) (x : PairInput) : ProbComp (List Bool) := do
  let a ← drawEncActor x
  let l ← capAction F (prepareFirst (x, a))
  let r ← capAction F (prepareSecond (x, a))
  pure (l ++ r)

private theorem parseDescription_width {b : ℕ} {pp : List Bool} {d : P2.RawActionDescription}
    (h : P2.decodeActionDescription b pp = some d) : d.basePoint.length = d.pointBits := by
  unfold P2.decodeActionDescription at h
  rcases hOrder : P2.readFrame pp with _ | ⟨orderWord, tail⟩
  · simp only [hOrder, Bind.bind, Option.bind, reduceCtorEq] at h
  · simp only [hOrder, Bind.bind, Option.bind] at h
    rcases hWidth : P2.readFrame tail with _ | ⟨widthWord, afterWidth⟩
    · simp only [hWidth, reduceCtorEq] at h
    · simp only [hWidth] at h
      rcases hBase : P2.readFrame afterWidth with _ | ⟨base, suffix⟩
      · simp only [hBase, reduceCtorEq] at h
      · simp only [hBase] at h
        split at h
        · rename_i hFields
          cases h
          exact hFields.2.2.2.2
        · contradiction

private theorem parsePublicKey_width {b : ℕ} {word pp : List Bool}
    {d : P2.RawActionDescription} {xy : P2.PointPair (List Bool)}
    (h : readLevelledPublicKey b word = some (pp, d, xy)) : d.basePoint.length = d.pointBits := by
  unfold readLevelledPublicKey at h
  rcases hFrame : P2.readFrame word with _ | ⟨rawPP, rawPoints⟩
  · simp only [hFrame, Bind.bind, Option.bind, reduceCtorEq] at h
  · simp only [hFrame, Bind.bind, Option.bind] at h
    cases hDesc : P2.decodeActionDescription b rawPP with
    | none => simp only [hDesc, reduceCtorEq] at h
    | some current =>
      simp only [hDesc] at h
      split at h
      · cases h
        exact parseDescription_width hDesc
      · contradiction

private theorem capAction_width (F : ActionFamily) (x : ActionInput) (out : List Bool)
    (h : out ∈ (ProbComp.eval (capAction F x)).support) : out.length = x.1.2.2.length := by
  simp only [capAction, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  split
  · assumption
  · rfl

private theorem sampleEncPair_of_default (F : ActionFamily) :
    ProbComp.eval (sampleEncPair F defaultPairInput) = PMF.pure [] := by
  unfold sampleEncPair
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hEmpty (x : ActionInput) (hx : x.1.2.2 = []) :
      ProbComp.eval (capAction F x) = PMF.pure [] := by
    have hCap (word : List Bool) : (if word.length = x.1.2.2.length then word else x.1.2.2) = [] := by
      rw [hx]
      split
      · exact List.length_eq_zero_iff.mp (by assumption)
      · rfl
    simp only [capAction, ProbComp.eval_bind, ProbComp.eval_pure, hCap, PMF.bind_const]
  have hLeft a := hEmpty (prepareFirst (defaultPairInput, a)) rfl
  have hRight a := hEmpty (prepareSecond (defaultPairInput, a)) rfl
  simp only [hLeft, hRight, PMF.pure_bind, List.nil_append, PMF.bind_const]

private theorem sampleEncPair_agrees (F : ActionFamily) (x : EncInput) :
    ProbComp.eval (sampleEncPair F (prepareEnc x)) = ProbComp.eval ((levelledScheme F).encryptOn x) := by
  change _ = ProbComp.eval (levelledEnc F (G.params x.1) x.2.1 x.2.2)
  let b := (G.params x.1).b
  cases h : readLevelledPublicKey b x.2.1 with
  | none =>
    change readLevelledPublicKey (G.params x.1).b x.2.1 = none at h
    simp only [prepareEnc, levelledEnc, h, Option.elim, ProbComp.eval_pure, sampleEncPair_of_default]
  | some data =>
    obtain ⟨pp, d, xy⟩ := data
    change readLevelledPublicKey (G.params x.1).b x.2.1 = some (pp, d, xy) at h
    have hwidth := parsePublicKey_width h
    simp only [prepareEnc, h, Option.elim, levelledEnc, sampleEncPair, LevelledActions.pair,
      cappedLevelledActions, capAction, prepareFirst, prepareSecond, prepareRawAction, drawEncActor,
      ActionFamily.runAct, hwidth]
    simp only [bind_assoc, pure_bind]

private def encSize (F : ActionFamily) (lam : ℕ) : ℕ :=
  let b := (G.params lam).b
  b + F.descriptionBits b + F.pointBits b + lam + 1

private theorem encSize_polynomiallyBounded (F : ActionFamily) : PolynomiallyBounded (encSize F) := by
  have hb := Lib.GSetup.params_b_polynomiallyBounded
  exact (((hb.add ((Lib.GSetup.descriptionBits_polynomiallyBounded F).comp hb)).add
    (F.pointSize.comp hb)).add PolynomiallyBounded.id).add (PolynomiallyBounded.const 1)

private def preparedDomain (F : ActionFamily) (lam : ℕ) : Set PairInput :=
  {x | x = defaultPairInput ∨ ∃ (D : GroupAction (G.params lam).b)
      (xy : P2.PointPair (List Bool)) (bit : Bool),
    F.ValidDescription D ∧ xy.1.length = D.pointBits ∧ xy.2.length = D.pointBits ∧
      x = encPairInputOf D xy bit}

private def actorDomain (F : ActionFamily) (lam : ℕ) : Set PairActor :=
  {x | x.1 ∈ preparedDomain F lam ∧ x.2 < x.1.2.1}

private def defaultActionInput : ActionInput := ((0, [], []), 0, [])

private def actionDomain (F : ActionFamily) (lam : ℕ) : Set ActionInput :=
  {x | x = defaultActionInput ∨ ∃ (D : GroupAction (G.params lam).b) (actor : ℕ) (point : List Bool),
    F.ValidDescription D ∧ actor < D.order ∧ point.length = D.pointBits ∧
      x = (((G.params lam).b, D.pp, D.pointWord D.basePoint), actor, point)}

private def rawActionDomain (F : ActionFamily) (lam : ℕ) : Set (List Bool × List Bool × List Bool) :=
  {x | x = ([], [], []) ∨ F.ValidWord (G.params lam).b x.1 ∧
    x.2.1.length = (G.params lam).b ∧ x.2.2.length = F.pointBits (G.params lam).b}

private theorem preparedDomain_order_pos {F : ActionFamily} {lam : ℕ} {x : PairInput}
    (hx : x ∈ preparedDomain F lam) : 0 < x.2.1 := by
  rcases hx with rfl | ⟨D, xy, bit, _, _, _, rfl⟩
  · decide
  · exact D.orderPrime.pos

private theorem prepareFirst_mem {F : ActionFamily} {lam : ℕ} {x : PairActor}
    (hx : x ∈ actorDomain F lam) : prepareFirst x ∈ actionDomain F lam := by
  rcases x with ⟨x, actor⟩
  rcases hx with ⟨hx, ha⟩
  rcases hx with rfl | ⟨D, xy, bit, hD, hl, _, rfl⟩
  · have hZero : actor = 0 := Nat.lt_one_iff.mp (show actor < 1 from ha)
    exact Or.inl (by subst actor; rfl)
  · exact Or.inr ⟨D, actor, xy.1, hD, ha, hl, rfl⟩

private theorem prepareSecond_mem {F : ActionFamily} {lam : ℕ} {x : PairActor}
    (hx : x ∈ actorDomain F lam) : prepareSecond x ∈ actionDomain F lam := by
  rcases x with ⟨x, actor⟩
  rcases hx with ⟨hx, ha⟩
  rcases hx with rfl | ⟨D, xy, bit, hD, _, hr, rfl⟩
  · exact Or.inl (by simp [prepareSecond, defaultPairInput, defaultActionInput, Nat.mod_one])
  · exact Or.inr ⟨D, _, xy.2, hD, Nat.mod_lt _ D.orderPrime.pos, hr, rfl⟩

private theorem prepareRawAction_mem {F : ActionFamily} {lam : ℕ} {x : ActionInput}
    (hx : x ∈ actionDomain F lam) : prepareRawAction x ∈ rawActionDomain F lam := by
  rcases hx with rfl | ⟨D, actor, point, hD, _, hpoint, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨(F.descriptionSupport _ _).mpr ⟨D, hD⟩, List.length_ofFn,
      hpoint.trans (F.pointWidth _ _ _ hD)⟩

private theorem prepareEnc_mem (F : ActionFamily) (L : ℕ) (x : EncInput)
    (hx : (levelledScheme F).SupportedKey x.1 L P2.QuantumKeys.publicKey x.2.1) :
    prepareEnc x ∈ preparedDomain F x.1 := by
  obtain ⟨keys, hk, hWord⟩ := hx
  obtain rfl | ⟨D, data, secret, hD, hlevels, _, rfl⟩ :=
    levelledKeyLaw_cases F (G.params x.1) L keys hk
  · change [] = x.2.1 at hWord
    simp only [prepareEnc]
    rw [← hWord]
    exact Or.inl rfl
  · obtain ⟨hl, hr⟩ := hlevels 0
    change levelledPublicKeyWord D.pp id (data.levels 0) = x.2.1 at hWord
    simp only [prepareEnc]
    rw [← hWord]
    have hparse := Lib.GSecurity.readLevelledPublicKey_of_lengths D
      (data.levels 0).1 (data.levels 0).2 hl hr
    rw [show levelledPublicKeyWord D.pp id (data.levels 0) =
      levelledPublicKeyWord D.pp id ((data.levels 0).1, (data.levels 0).2) by rfl, hparse]
    exact Or.inr ⟨D, data.levels 0, x.2.2, hD, hl, hr, rfl⟩

private theorem preparedActorLength (F : ActionFamily) (lam : ℕ) (x : PairActor)
    (hx : x ∈ actorDomain F lam) : (encNat x.2).length ≤ encSize F lam := by
  rcases x with ⟨x, actor⟩
  rcases hx with ⟨hx, ha⟩
  rcases hx with rfl | ⟨D, xy, bit, hD, _, _, rfl⟩
  · have hZero : actor = 0 := Nat.lt_one_iff.mp (show actor < 1 from ha)
    subst actor
    exact Nat.zero_le _
  · exact (length_encNat_le_of_lt_two_pow (ha.trans D.orderUpper)).trans
      (by dsimp only [encSize]; omega)

private theorem preparedLength (F : ActionFamily) (lam : ℕ) (x : PairInput)
    (hx : x ∈ preparedDomain F lam) : (encPairInput x).length ≤ 32 * encSize F lam := by
  rcases hx with rfl | ⟨D, xy, bit, hD, hl, hr, rfl⟩
  · have hSize : 1 ≤ encSize F lam := by dsimp only [encSize]; omega
    norm_num [defaultPairInput, encPairInput, encActionContext, encFrame, length_encProd,
      encUnary_apply, encNat_apply, encBits_apply, encBool_apply, id_eq]
    omega
  · have hPP := F.descriptionWidth _ _ ((F.descriptionSupport _ _).mpr ⟨D, hD⟩)
    have hPoint := F.pointWidth _ _ _ hD
    have hBase := Lib.GSecurity.pointWord_length D D.basePoint
    have hOrder := length_encNat_le_of_lt_two_pow D.orderUpper
    simp only [encPairInputOf, encPairInput, encActionContext, encFrame, length_encProd,
      encUnary_apply, encBits_apply, encBool_apply, List.length_replicate, List.length_singleton,
      hPP, hBase, hl, hr, hPoint, encSize, id_eq]
    omega

private theorem actionInputLength (F : ActionFamily) (lam : ℕ) (x : ActionInput)
    (hx : x ∈ actionDomain F lam) : (encActionInput x).length ≤ 16 * encSize F lam := by
  rcases hx with rfl | ⟨D, actor, point, hD, ha, hpoint, rfl⟩
  · have hSize : 1 ≤ encSize F lam := by dsimp only [encSize]; omega
    norm_num [defaultActionInput, encActionInput, encActionContext, length_encProd,
      encUnary_apply, encNat_apply, encBits_apply]
    omega
  · have hPP := F.descriptionWidth _ _ ((F.descriptionSupport _ _).mpr ⟨D, hD⟩)
    have hPoint := F.pointWidth _ _ _ hD
    have hBase := Lib.GSecurity.pointWord_length D D.basePoint
    have hActor := length_encNat_le_of_lt_two_pow (ha.trans D.orderUpper)
    simp only [encActionInput, encActionContext, length_encProd, encUnary_apply, encBits_apply,
      List.length_replicate, hPP, hBase, hpoint, hPoint, encSize, id_eq]
    omega

private theorem encInputLength (F : ActionFamily) (L : ℕ) (x : EncInput)
    (hx : (levelledScheme F).SupportedKey x.1 L P2.QuantumKeys.publicKey x.2.1) :
    (encEncInput x).length ≤ 8 * encSize F x.1 := by
  obtain ⟨keys, hk, hWord⟩ := hx
  obtain rfl | ⟨D, data, secret, hD, hlevels, _, rfl⟩ :=
    levelledKeyLaw_cases F (G.params x.1) L keys hk
  · change [] = x.2.1 at hWord
    simp only [encEncInput, length_encProd, encUnary_apply, List.length_replicate,
      encBool_apply, List.length_singleton, encBits_apply, id_eq, ← hWord, List.length_nil, encSize]
    omega
  · change levelledPublicKeyWord D.pp id (data.levels 0) = x.2.1 at hWord
    have hPP := F.descriptionWidth _ _ ((F.descriptionSupport _ _).mpr ⟨D, hD⟩)
    have hPoint := F.pointWidth _ _ _ hD
    obtain ⟨hl, hr⟩ := hlevels 0
    simp only [encEncInput, length_encProd, encUnary_apply, List.length_replicate,
      encBool_apply, List.length_singleton, encBits_apply, id_eq, ← hWord, levelledPublicKeyWord,
      List.length_append, length_delimit, hPP, hl, hr, hPoint, encSize]
    omega

private theorem prepareEnc_polyTime : ComputableInPolyTime prepareEnc encEncInput encPairInput := by
  have hb := Lib.GSetupAlt.params_b_unary.comp (fst encUnary (encProd encBits encBool))
  have hpk := (snd encUnary (encProd encBits encBool)).fst'
  have hparsed := readLevelledPublicKey_polyTime.comp (hb.prod hpk)
  let bodyInput := encProd encEncInput encLevelledPublicPort
  have hdesc := (snd encEncInput encLevelledPublicPort).snd'.fst'
  have hfields : ComputableInPolyTime
      (fun d : P2.RawActionDescription => (d.order, d.pointBits, d.basePoint))
      encRawActionDescription (encProd encNat (encProd encNat encBits)) := .of_eq fun _ => rfl
  have hf := hfields.comp hdesc
  have hbody : ComputableInPolyTime (fun x : EncInput × LevelledPublicPort =>
      (((G.params x.1.1).b, x.2.1, x.2.2.1.basePoint), x.2.2.1.order, x.2.2.2, x.1.2.2))
      bodyInput encPairInput := by
    have hb' := hb.comp (fst encEncInput encLevelledPublicPort)
    have hpp := (snd encEncInput encLevelledPublicPort).fst'
    have hxy := (snd encEncInput encLevelledPublicPort).snd'.snd'
    have hbit := ((fst encEncInput encLevelledPublicPort).snd').snd'
    exact (hb'.prod (hpp.prod hf.snd'.snd')).prod (hf.fst'.prod (hxy.prod hbit))
  exact hparsed.optionElimWithInput (const defaultPairInput) hbody

private theorem prepareRawAction_polyTime :
    ComputableInPolyTime prepareRawAction encActionInput encActInput := by
  have hw : ComputableInPolyTime (fun x : ActionInput => writeBits x.1.1 x.2.1) encActionInput encBits :=
    Lib.Main.writeBits_polyTime ((fst encActionContext _).fst') ((snd encActionContext _).fst')
  exact ((fst encActionContext _).snd'.fst').prod (hw.prod ((snd encActionContext _).snd'))

private theorem prepareFirst_polyTime :
    ComputableInPolyTime prepareFirst encPairActor encActionInput :=
  ((fst encPairInput encNat).fst').prod
    ((snd encPairInput encNat).prod ((fst encPairInput encNat).snd'.snd'.fst'.fst'))

private theorem prepareSecond_polyTime :
    ComputableInPolyTime prepareSecond encPairActor encActionInput := by
  have hinput := fst encPairInput encNat
  have hbit : ComputableInPolyTime P2.bitNat encBool encNat := by
    exact (ite' (id' : ComputableInPolyTime id encBool encBool) (const 1) (const 0)).of_enc_eq fun _ => rfl
  let code := hbit.comp hinput.snd'.snd'.snd'
  have ha := binary_mod' (binary_add' (snd encPairInput encNat) code) hinput.snd'.fst'
  exact hinput.fst'.prod (ha.prod hinput.snd'.snd'.fst'.snd')

private theorem rawAction_timedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TimedOn encActInput encBits F.act (rawActionDomain F)
      (fun lam _ => P.eval (encSize F lam)) := by
  obtain ⟨P, T, hm, hT⟩ := F.actTime
  refine ⟨P + Polynomial.C (T ([], [], [])), T, hm, ?_⟩
  intro lam x hx
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  rcases hx with rfl | h
  · exact Nat.le_add_left _ _
  · exact ((hT _ _ h).trans (Polynomial.eval_mono P (by dsimp only [encSize]; omega))).trans
      (Nat.le_add_right _ _)

private theorem capAction_timedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TimedOn encActionInput encBits (capAction F) (actionDomain F)
      (fun lam _ => P.eval (encSize F lam)) := by
  obtain ⟨rawP, hRaw⟩ := rawAction_timedOn F
  obtain ⟨prepP, hPrep⟩ := detTimedOn_of_polyTime (U := actionDomain F)
    (size := fun lam _ => encSize F lam) prepareRawAction_polyTime
    ⟨16 * Polynomial.X, fun lam a ha => by
      simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
        actionInputLength F lam a ha⟩
  let callP := 2 * prepP + rawP + 4
  have hCall : TimedOn encActionInput encBits (fun x => F.act (prepareRawAction x)) (actionDomain F)
      (fun lam _ => callP.eval (encSize F lam)) := by
    simpa only [callP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
      timedOn_preprocess hPrep hRaw (fun lam x hx => ⟨prepareRawAction_mem hx, le_rfl⟩)
  let outputDomain (lam : ℕ) : Set (ActionInput × List Bool) :=
    {x | x.1 ∈ actionDomain F lam ∧ x.2.length ≤ callP.eval (encSize F lam)}
  let finish (x : ActionInput) (out : List Bool) :=
    if out.length = x.1.2.2.length then out else x.1.2.2
  have hFinish : ComputableInPolyTime (fun x : ActionInput × List Bool => finish x.1 x.2)
      (encProd encActionInput encBits) encBits := by
    have hOut := snd encActionInput encBits
    have hFallback := (fst encActionInput encBits).fst'.snd'.snd'
    simpa only [finish, Bool.beq_eq_decide_eq, Function.comp_apply, decide_eq_true_eq] using
      ComputableInPolyTime.ite (ComputableInPolyTime.beq
        (length_bits.comp hOut) (length_bits.comp hFallback)) hOut hFallback
  obtain ⟨finishP, hFinish⟩ := detTimedOn_of_polyTime (U := outputDomain)
    (size := fun lam _ => encSize F lam) hFinish
    ⟨32 * Polynomial.X + 1 + callP, fun lam a ha => by
      have hlen := actionInputLength F lam a.1 ha.1
      have hOut := ha.2
      rw [length_encProd]
      simp only [encBits_apply, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega⟩
  obtain ⟨c, hc⟩ := timedOn_map_with (finish := finish) hCall hFinish (r := fun lam _ => finishP.eval (encSize F lam))
    (fun lam a ha out hout => ⟨⟨ha, timedOn_length_le hCall lam a ha out hout⟩, le_rfl⟩)
  have hEq (a : ActionInput) : ProbComp.eval (finish a <$> F.act (prepareRawAction a)) =
      ProbComp.eval (capAction F a) := by
    simp only [capAction, finish, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  obtain ⟨time, hm, hb⟩ := timedOn_congr hc hEq
  refine ⟨Polynomial.C c * (16 * Polynomial.X + 1) + 2 * callP + finishP + 4,
    time, hm, fun lam a ha => (hb lam a ha).trans ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one]
  gcongr
  exact actionInputLength F lam a ha

private theorem actionFallbackLength (F : ActionFamily) (lam : ℕ) (x : ActionInput)
    (hx : x ∈ actionDomain F lam) : x.1.2.2.length ≤ encSize F lam := by
  rcases hx with rfl | ⟨D, actor, point, hD, _, _, rfl⟩
  · exact Nat.zero_le _
  · change (D.pointWord D.basePoint).length ≤ _
    rw [Lib.GSecurity.pointWord_length, F.pointWidth _ _ _ hD]
    dsimp only [encSize]
    omega

private theorem pairActorLength (F : ActionFamily) (lam : ℕ) (x : PairActor)
    (hx : x ∈ actorDomain F lam) : (encPairActor x).length ≤ 66 * encSize F lam := by
  have hInput := preparedLength F lam x.1 hx.1
  have hActor := preparedActorLength F lam x hx
  have hSize : 1 ≤ encSize F lam := by dsimp only [encSize]; omega
  change ((encProd encPairInput encNat) x).length ≤ _
  rw [length_encProd]
  omega

private theorem preparedCapAction_timedOn {A : Type} {input : A ↪ List Bool}
    {prepare : A → ActionInput} (F : ActionFamily) (domain : ℕ → Set A)
    (hPrepare : ComputableInPolyTime prepare input encActionInput)
    (hValid : ∀ lam a, a ∈ domain lam → prepare a ∈ actionDomain F lam)
    (hLength : ∃ P : Polynomial ℕ, ∀ lam a, a ∈ domain lam → (input a).length ≤ P.eval (encSize F lam))
    (actP : Polynomial ℕ) (hAct : TimedOn encActionInput encBits (capAction F) (actionDomain F)
      (fun lam _ => actP.eval (encSize F lam))) :
    ∃ P : Polynomial ℕ, TimedOn input encBits (fun a => capAction F (prepare a)) domain
      (fun lam _ => P.eval (encSize F lam)) := by
  obtain ⟨preP, hPre⟩ := detTimedOn_of_polyTime hPrepare hLength
  refine ⟨2 * preP + actP + 4, ?_⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    timedOn_preprocess (laterBudget := fun lam _ => actP.eval (encSize F lam)) hPre hAct
      (fun lam a ha => ⟨hValid lam a ha, le_rfl⟩)

private theorem pairWithActor_timedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TimedOn encPairActor encBits
      (fun x => do let l ← capAction F (prepareFirst x)
                   let r ← capAction F (prepareSecond x)
                   pure (l ++ r)) (actorDomain F) (fun lam _ => P.eval (encSize F lam)) := by
  obtain ⟨actP, hAct⟩ := capAction_timedOn F
  have hLen : ∃ P : Polynomial ℕ, ∀ lam a, a ∈ actorDomain F lam →
      (encPairActor a).length ≤ P.eval (encSize F lam) :=
    ⟨66 * Polynomial.X, fun lam a ha => by
      simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
        pairActorLength F lam a ha⟩
  obtain ⟨firstP, hFirst⟩ := preparedCapAction_timedOn F (actorDomain F) prepareFirst_polyTime
    (fun _ _ => prepareFirst_mem) hLen actP hAct
  let leftDomain (lam : ℕ) : Set (PairActor × List Bool) :=
    {x | x.1 ∈ actorDomain F lam ∧ x.2.length ≤ encSize F lam}
  have hLenLeft (lam : ℕ) (x : PairActor × List Bool) (hx : x ∈ leftDomain lam) :
      ((encProd encPairActor encBits) x).length ≤ 134 * encSize F lam := by
    have hXA := pairActorLength F lam x.1 hx.1
    have hL := hx.2
    have hSize : 1 ≤ encSize F lam := by dsimp only [encSize]; omega
    rw [length_encProd]
    simp only [encBits_apply, id_eq]
    omega
  have hprep : ComputableInPolyTime (fun x : PairActor × List Bool => prepareSecond x.1)
      (encProd encPairActor encBits) encActionInput := prepareSecond_polyTime.comp (fst _ _)
  obtain ⟨secondP, hSecond⟩ := preparedCapAction_timedOn F leftDomain hprep
    (fun lam a ha => prepareSecond_mem ha.1)
    ⟨134 * Polynomial.X, fun lam a ha => by
      simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using hLenLeft lam a ha⟩
    actP hAct
  let bothDomain (lam : ℕ) : Set ((PairActor × List Bool) × List Bool) :=
    {x | x.1 ∈ leftDomain lam ∧ x.2.length ≤ encSize F lam}
  let finish (x : PairActor × List Bool) (right : List Bool) := x.2 ++ right
  have hfinish : ComputableInPolyTime (fun x : (PairActor × List Bool) × List Bool => finish x.1 x.2)
      (encProd (encProd encPairActor encBits) encBits) encBits :=
    ((fst (encProd encPairActor encBits) encBits).snd').bitsAppend (snd _ _)
  obtain ⟨finishP, hFinish⟩ := detTimedOn_of_polyTime (U := bothDomain)
    (size := fun lam _ => encSize F lam) hfinish
    ⟨270 * Polynomial.X, fun lam x hx => by
      have hLeft := hLenLeft lam x.1 hx.1
      have hRight := hx.2
      have hSize : 1 ≤ encSize F lam := by dsimp only [encSize]; omega
      rw [length_encProd]
      simp only [encBits_apply, id_eq, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega⟩
  obtain ⟨c, hc⟩ := timedOn_map_with (finish := finish) hSecond hFinish (r := fun lam _ => finishP.eval (encSize F lam)) (by
    intro lam x hx right hRight
    refine ⟨⟨hx, ?_⟩, le_rfl⟩
    rw [capAction_width _ _ _ hRight]
    exact actionFallbackLength F lam _ (prepareSecond_mem hx.1))
  let foldedP := Polynomial.C c * (134 * Polynomial.X + 1) + 2 * secondP + finishP + 4
  have hFolded : TimedOn (encProd encPairActor encBits) encBits
      (fun x => finish x <$> capAction F (prepareSecond x.1)) leftDomain
      (fun lam _ => foldedP.eval (encSize F lam)) := by
    obtain ⟨T, hm, hb⟩ := hc
    refine ⟨T, hm, fun lam x hx => (hb lam x hx).trans ?_⟩
    simp only [foldedP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    gcongr
    exact hLenLeft lam x hx
  obtain ⟨c', hPair⟩ := timedOn_bind_with (second := fun x left =>
    finish (x, left) <$> capAction F (prepareSecond x)) hFirst hFolded (r := fun lam _ => foldedP.eval (encSize F lam)) (by
    intro lam x hx left hLeft
    refine ⟨⟨hx, ?_⟩, le_rfl⟩
    rw [capAction_width _ _ _ hLeft]
    exact actionFallbackLength F lam _ (prepareFirst_mem hx))
  have hEq (x : PairActor) :
      ProbComp.eval (do
        let left ← capAction F (prepareFirst x)
        finish (x, left) <$> capAction F (prepareSecond x)) =
      ProbComp.eval (do
        let left ← capAction F (prepareFirst x)
        let right ← capAction F (prepareSecond x)
        pure (left ++ right)) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    rfl
  obtain ⟨T, hm, hb⟩ := timedOn_congr hPair hEq
  refine ⟨Polynomial.C c' * (66 * Polynomial.X + 1) + 2 * firstP + foldedP + 4,
    T, hm, fun lam x hx => (hb lam x hx).trans ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one]
  gcongr
  exact pairActorLength F lam x hx

private theorem sampleEncPair_timedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TimedOn encPairInput encBits (sampleEncPair F) (preparedDomain F)
      (fun lam _ => P.eval (encSize F lam)) := by
  have hdraw := Lib.GSetup.drawActor_isPPTOn.preprocess
    (input := encPairInput) (prepare := fun x : PairInput => (x.1.1, x.2.1))
    (((fst encActionContext _).fst').prod ((snd encActionContext _).fst'))
  obtain ⟨drawP, hDraw⟩ := timedOn_of_isPPTOn (U := preparedDomain F)
    (size := fun lam _ => encSize F lam) hdraw
    ⟨32 * Polynomial.X, fun lam a ha => by
      simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
        preparedLength F lam a ha⟩
  obtain ⟨pairP, hPair⟩ := pairWithActor_timedOn F
  obtain ⟨c, h⟩ := timedOn_bind_with (second := fun x a => do
    let left ← capAction F (prepareFirst (x, a))
    let right ← capAction F (prepareSecond (x, a))
    pure (left ++ right)) hDraw hPair (r := fun lam _ => pairP.eval (encSize F lam)) (by
    intro lam x hx a ha
    exact ⟨⟨hx, Lib.GClosed.drawActor_lt (preparedDomain_order_pos hx) ha⟩, le_rfl⟩)
  obtain ⟨T, hm, hb⟩ := h
  refine ⟨Polynomial.C c * (32 * Polynomial.X + 1) + 2 * drawP + pairP + 4,
    T, hm, fun lam x hx => (hb lam x hx).trans ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one]
  gcongr
  exact preparedLength F lam x hx

/-- Encryption uses the actual total raw Act machine twice and charges only its supported-key
clock on well-formed public keys. The zero-width input used for format failure has a constant
time bound and its encoded output is empty. -/
theorem levelledEnc_sharp_timedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TimedOn (encProd encUnary (encProd encBits encBool)) encBits (levelledScheme F).encryptOn
      (fun L : ℕ => {x | (levelledScheme F).SupportedKey x.1 L P2.QuantumKeys.publicKey x.2.1})
      (fun _ x => P.eval x.1) := by
  let domain (L : ℕ) : Set EncInput :=
    {x | (levelledScheme F).SupportedKey x.1 L P2.QuantumKeys.publicKey x.2.1}
  obtain ⟨preP, hPre⟩ := detTimedOn_of_polyTime (U := domain) (size := fun _ x => encSize F x.1) prepareEnc_polyTime
    ⟨8 * Polynomial.X, fun L x hx => by
      simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
        encInputLength F L x hx⟩
  obtain ⟨sampleP, hSample⟩ := sampleEncPair_timedOn F
  obtain ⟨T, hm, hb⟩ := hSample
  have hSample' : TimedOn encPairInput encBits (sampleEncPair F)
      (fun idx : ℕ × ℕ => preparedDomain F idx.1) (fun idx _ => sampleP.eval (encSize F idx.1)) :=
    ⟨T, hm, fun idx x hx => hb idx.1 x hx⟩
  obtain ⟨preT, preS, preMach, preBound⟩ := hPre
  have hPre' : DetTimedOn encEncInput encPairInput prepareEnc
      (fun idx : ℕ × ℕ => {x | x.1 = idx.1 ∧ x ∈ domain idx.2})
      (fun idx _ => preP.eval (encSize F idx.1)) := by
    refine ⟨preT, preS, preMach, fun idx x hx => ?_⟩
    change preT x ≤ preP.eval (encSize F idx.1)
    rw [← hx.1]
    exact preBound idx.2 x hx.2
  have hEnd := timedOn_preprocess hPre' hSample'
    (laterBudget := fun idx _ => sampleP.eval (encSize F idx.1))
    (fun idx x hx => ⟨hx.1 ▸ prepareEnc_mem F idx.2 x hx.2, le_rfl⟩)
  obtain ⟨T', hm', hb'⟩ := timedOn_congr hEnd (sampleEncPair_agrees F)
  obtain ⟨sizeP, sizeBound⟩ := (encSize_polynomiallyBounded F).exists_polynomial_le
  let rawP := 2 * preP + sampleP + 4
  refine ⟨rawP.comp sizeP, T', hm', fun L x hx => ?_⟩
  have h := hb' (x.1, L) x ⟨rfl, hx⟩
  have hRaw : T' x ≤ rawP.eval (encSize F x.1) := by
    simpa only [rawP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using h
  change T' x ≤ (rawP.comp sizeP).eval x.1
  rw [Polynomial.eval_comp]
  exact hRaw.trans (Polynomial.eval_mono rawP (sizeBound x.1).2)

end LevelledHE.Lib.GLevelled
end
