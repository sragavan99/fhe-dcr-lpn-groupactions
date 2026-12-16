module

public import LevelledHE.Defs.G.ClosedCorrectness
public import LevelledHE.Lib.Lanes.BundleLaw
public import LevelledHE.Lib.GCycle.Codec
public import LevelledHE.Sanity.Levelled
public import CslibFrontier.Probability.PMF.EventBind

/-! Codecs and good-tape calculations for closed key generation, encryption and decryption. -/

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Cslib.Crypto Cslib.Encoding Cslib.Probability
open scoped ENNReal NNReal

theorem drawActor_lt {b order a : ℕ} (ho : 0 < order)
    (ha : a ∈ (ProbComp.eval (drawActor b order)).support) : a < order := by
  rw [drawActor, ProbComp.eval_map, PMF.mem_support_map_iff] at ha
  obtain ⟨actor, hactor, rfl⟩ := ha
  cases actor with
  | none => exact ho
  | some actor =>
    rw [ProbComp.support_eval] at hactor
    unfold CappedSampler.run at hactor
    let _ := (cappedActorSampler b order).decGood
    exact (OracleComp.mem_supportWith_retry hactor).1

theorem pointWord_length {b : ℕ} (D : GroupAction b) (x : D.Point) :
    (D.pointWord x).length = D.pointBits := by
  simp [P2.GroupAction.pointWord]

private theorem read_ofFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f)[i.val]?.getD false = f i := by
  simp

/-- The header of every valid description is accepted at its own bit length. -/
theorem closedHeader_valid {b : ℕ} {F : ActionFamily} {D : GroupAction b}
    (hD : F.ValidDescription D) :
    closedHeader F b D.pp = some ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits b⟩ := by
  simp [closedHeader, F.inspectSpec b D.pp D hD, D.orderLower, D.orderUpper, pointWord_length]

theorem readClosedKey_delimit {b : ℕ} {F : ActionFamily} {D : GroupAction b}
    (hD : F.ValidDescription D) (rest : List Bool) :
    readClosedKey F b (delimit D.pp ++ rest) =
      some (D.pp, ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits b⟩, rest) := by
  simp [readClosedKey, LevelledHE.Lib.GCycle.readFrame_delimit_append, closedHeader_valid hD]

/-- The raw parser in the ciphertext routines reads each canonical point register. -/
theorem decode_rawPointPairWord {width : ℕ} (pair : P2.RawPointPair width) :
    P2.decodePointPair width (P2.rawPointPairWord pair) = some pair := by
  rw [P2.decodePointPair, ite_eq_left (by simp [P2.rawPointPairWord, two_mul])]
  congr 1
  apply Prod.ext
  · funext i
    change (List.ofFn pair.1 ++ List.ofFn pair.2)[i.val]?.getD false = pair.1 i
    rw [List.getElem?_append_left (by simp), read_ofFn]
  · funext i
    change (List.ofFn pair.1 ++ List.ofFn pair.2)[width + i.val]?.getD false = pair.2 i
    rw [List.getElem?_append_right (by simp), List.length_ofFn]
    rw [show width + i.val - width = i.val by omega, read_ofFn]

theorem decode_pointPairWord {b : ℕ} (D : GroupAction b) (pair : P2.PointPair D.Point) :
    P2.decodePointPair D.pointBits (pointPairWord D pair) = some (encodePointPair D pair) :=
  decode_rawPointPairWord _

/-- A good tape evaluates the typed action when the supplied actor is in range. -/
theorem closedTapeAction_eq {b : ℕ} {D : GroupAction b} {c : ReversibleCircuit}
    (hc : c.GoodFor D) {a : ℕ} (ha : a < D.order) (x : D.Point) :
    closedTapeAction b D.pointBits c a (D.pointWord x) = D.pointWord (D.act (a : D.Group) x) := by
  have hactor : (fun i : Fin b => (writeBits b a)[i.val]?.getD false) =
      D.groupEncoding (a : D.Group) := by
    funext i
    have hval : (a : D.Group).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
    simp [writeBits, P2.groupEncoding, hval]
  have hpoint : (fun i : Fin D.pointBits => (D.pointWord x)[i.val]?.getD false) =
      D.pointEncoding x := by
    funext i
    exact read_ofFn _ i
  unfold closedTapeAction ReversibleCircuit.readTarget
  rw [hactor, hpoint]
  dsimp only
  rw [hc (a : D.Group) x (fun _ => false)]
  simp [ReversibleCircuit.initial, P2.GroupAction.pointWord]

/-- The exact pair uses the same public origin and translate as the raw tape calculation. -/
theorem closedTapePair_eq {b : ℕ} {D : GroupAction b} {c : ReversibleCircuit}
    (hc : c.GoodFor D) {a : ℕ} (ha : a < D.order) (x y : D.Point)
    (bit : Bool) (tapeBits : ℕ) :
    closedTapePair b ⟨D.order, D.pointBits, D.pointWord D.basePoint, tapeBits⟩ c
      (D.pointWord x, D.pointWord y) a bit =
    (D.pointWord (actionPairFromPublic D x y bit (a : D.Group)).1,
      D.pointWord (actionPairFromPublic D x y bit (a : D.Group)).2) := by
  unfold closedTapePair
  dsimp only
  rw [closedTapeAction_eq hc ha, closedTapeAction_eq hc (Nat.mod_lt _ D.orderPrime.pos)]
  simp [P2.actionPairFromPublic, ZMod.natCast_mod, Nat.cast_add]

theorem actionPair_hasShift {b : ℕ} (D : GroupAction b) (a actor : D.Group)
    (x : D.Point) (bit : Bool) :
    HasHiddenShift D (actionPair D x a bit actor) (a + (P2.bitNat bit : D.Group)) := by
  change D.act (a + (P2.bitNat bit : D.Group)) (D.act actor x) =
    D.act (actor + (P2.bitNat bit : D.Group)) (D.act a x)
  rw [D.act_add, D.act_add]
  congr 1
  ac_rfl

private theorem decodeClosedPublicFields_word {b : ℕ} (D : GroupAction b) (tape : List Bool)
    (point : P2.PointPair D.Point) :
    decodeClosedPublicFields D.pointBits tape.length (tape ++ pointPairWord D point) =
      some (tape, encodePointPair D point) := by
  simp [decodeClosedPublicFields, decode_pointPairWord]

private theorem decodeClosedSecretFields_word (b : ℕ) (tape : List Bool) {a : ℕ}
    (ha : a < 2 ^ b) :
    decodeClosedSecretFields b tape.length (tape ++ writeBits b a) = some (tape, a) := by
  simp [decodeClosedSecretFields, Sanity.Levelled.natOfBits_writeBits ha,
    Sanity.Levelled.length_writeBits]

/-- A good key encrypts a correct fresh ciphertext on every supported draw. -/
theorem closedEnc_good {F : ActionFamily} {p : Params} {D : GroupAction p.b} {key : ClosedKey p}
    (hkey : key.GoodFor F D) (bit : Bool) (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval (closedEnc F p (closedKeyWords (some key)).publicKey bit)).support) :
    key.GoodCiphertext D ct bit := by
  obtain ⟨hpp, hD, _, ⟨hlen, htape⟩, ⟨x, hx, hy⟩, _⟩ := hkey
  let y := D.act (key.secret : D.Group) x
  have hk : key.points = (D.pointWord x, D.pointWord y) := Prod.ext hx hy
  have hread : readClosedKey F p.b (closedKeyWords (some key)).publicKey =
      some (D.pp, ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits p.b⟩,
        key.tape ++ pointPairWord D (x, y)) := by
    simpa [closedKeyWords, closedPublicKeyWord, hpp, hk, P2.pointPairWord, P2.rawPointPairWord,
      P2.encodePointPair, P2.GroupAction.pointWord, List.append_assoc] using
      readClosedKey_delimit hD (key.tape ++ pointPairWord D (x, y))
  have hfields := decodeClosedPublicFields_word D key.tape (x, y)
  rw [hlen] at hfields
  rw [closedEnc, hread] at hct
  dsimp only at hct
  rw [hfields, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hct
  obtain ⟨actor, ha, hct⟩ := hct
  have hpair := closedTapePair_eq htape (drawActor_lt D.orderPrime.pos ha) x y bit (F.tapeBits p.b)
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst ct
  change key.GoodCiphertext D (P2.closedFreshWord (closedTapePair p.b _
    (F.coh (D.pp, key.tape)) (D.pointWord x, D.pointWord y) actor bit)) bit
  rw [hpair]
  exact ⟨actionPair D x (key.secret : D.Group) bit (actor : D.Group), rfl,
    actionPair_hasShift D _ _ x bit⟩

private theorem length_of_mapM_some {α β : Type} {f : α → Option β}
    {xs : List α} {ys : List β} (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa using (Option.some.inj h).symm
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some a =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some as =>
        have h : some (a :: as) = some ys := by simpa [hx, hxs] using h
        have h := Option.some.inj h
        subst ys
        simp [ih hxs]

theorem length_decodeBundleWith {p : Grid} {parse : List Bool → Option (Lane p)} {n : ℕ}
    {word : List Bool} {lanes : List (Lane p)} (h : decodeBundleWith p parse n word = some lanes) :
    lanes.length = n := by
  unfold decodeBundleWith at h
  split at h
  · simpa using length_of_mapM_some h
  · contradiction

theorem readLaneMajority_good {p : Grid} {a : ℕ} {bit : Bool} {lanes : List (Lane p)}
    (hn : 0 < lanes.length) (h : closedGoodBundle a bit lanes) :
    readLaneMajority a lanes = bit := by
  unfold closedGoodBundle at h
  exact LevelledHE.Lib.Lanes.majorityBit_eq_of_filter lanes (·.read a)
    (fun l => l.read a == bit) bit (fun l hl => beq_iff_eq.mp hl) (by omega)

private theorem closedDecFresh_good {p : Params} {F : ActionFamily} {D : GroupAction p.b}
    {tape : List Bool} (htape : F.GoodTape D tape) (secret : ℕ) (pair : P2.PointPair D.Point)
    (bit : Bool) (hshift : HasHiddenShift D pair ((secret : D.Group) + (P2.bitNat bit : D.Group))) :
    closedDecFresh p.b ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits p.b⟩
      (F.coh (D.pp, tape)) secret (encodePointPair D pair) = bit := by
  change D.act ((secret : D.Group) + (P2.bitNat bit : D.Group)) pair.1 = pair.2 at hshift
  unfold closedDecFresh
  dsimp only
  change (closedTapeAction p.b D.pointBits (F.coh (D.pp, tape))
    ((secret + 1) % D.order) (D.pointWord pair.1) == D.pointWord pair.2) = bit
  rw [closedTapeAction_eq htape.2 (Nat.mod_lt _ D.orderPrime.pos), ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_one, ← hshift]
  have hinj : Function.Injective D.pointWord :=
    List.ofFn_injective.comp D.pointEncoding.injective
  have hfree := (D.act_bijective pair.1).injective
  cases bit with
  | true => simp [P2.bitNat]
  | false =>
    have : Fact (1 < D.order) := ⟨D.orderPrime.one_lt⟩
    have : Nontrivial D.Group := ZMod.nontrivial D.order
    apply beq_eq_false_iff_ne.mpr
    intro heq
    have h := hfree (hinj heq)
    change (secret : D.Group) + 1 = (secret : D.Group) + (0 : ℕ) at h
    exact one_ne_zero (add_left_cancel (by simpa only [Nat.cast_zero] using h))

/-- A good ciphertext decrypts to its scored bit in either format. -/
theorem closedDec_good {p : Params} {F : ActionFamily} {D : GroupAction p.b} {key : ClosedKey p}
    (hkey : key.GoodFor F D) {ct : List Bool} {bit : Bool} (hct : key.GoodCiphertext D ct bit) :
    closedDec F p (closedKeyWords (some key)).secretKey ct = bit := by
  obtain ⟨hpp, hD, ha, htape, _⟩ := hkey
  have hread : readClosedKey F p.b (closedKeyWords (some key)).secretKey =
      some (D.pp, ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits p.b⟩,
        key.tape ++ writeBits p.b key.secret) := by
    simpa [closedKeyWords, closedSecretKeyWord, hpp, List.append_assoc] using
      readClosedKey_delimit hD (key.tape ++ writeBits p.b key.secret)
  have hfields := decodeClosedSecretFields_word p.b key.tape (ha.trans D.orderUpper)
  rw [htape.1] at hfields
  rw [closedDec, hread]
  dsimp only
  rw [hfields]
  cases ct with
  | nil => contradiction
  | cons tag word =>
    cases tag with
    | false =>
      obtain ⟨pair, rfl, hs⟩ := hct
      dsimp only
      rw [decode_pointPairWord]
      exact closedDecFresh_good htape _ _ _ hs
    | true =>
      obtain ⟨lanes, hlanes, hg⟩ := hct
      dsimp only
      rw [hlanes]
      have hlen := length_decodeBundleWith hlanes
      exact readLaneMajority_good (hlen ▸ (Nat.two_pow_pos _ : 0 < p.nu)) hg

/-- The probability of a scored event agrees with its outer-measure probability. -/
theorem closedEventProbability_eq {α : Type} (law : PMF α) (event : α → Prop) :
    P2.closedEventProbability law event = (law.toOuterMeasure {a | event a}).toNNReal := by
  classical
  rw [P2.closedEventProbability, Game.succProbability, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  congr 2
  ext a
  simp

/-- A condition on the supported outputs of a sampler makes an excluded event null. -/
theorem toOuterMeasure_eq_zero_of_support {α : Type} (law : PMF α) (event : Set α)
    (h : ∀ a ∈ law.support, a ∉ event) : law.toOuterMeasure event = 0 :=
  (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 h)

private noncomputable abbrev keyAfterTape {p : Params} (F : ActionFamily) (D : GroupAction p.b)
    (tape : List Bool) : ProbComp (Option (ClosedKey p)) := do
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
  pure (some ⟨D.pp, tape, secret, points, pairs⟩)

private def goodKeyOutput {p : Params} (F : ActionFamily) (D : GroupAction p.b) :
    Option (ClosedKey p) → Prop
  | none => False
  | some key => key.GoodFor F D

private theorem key_afterTape_good {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) {tape : List Bool} (htape : F.GoodTape D tape)
    (out : Option (ClosedKey p)) (hout : out ∈ (ProbComp.eval (keyAfterTape (p := p) F D tape)).support) :
    goodKeyOutput F D out := by
  dsimp only [keyAfterTape] at hout
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hout
  obtain ⟨originActor, ho, secret, hs, pairs, hpairs, rfl⟩ := hout
  have horigin := drawActor_lt D.orderPrime.pos ho
  have hslt := drawActor_lt D.orderPrime.pos hs
  let x := D.act (originActor : D.Group) D.basePoint
  let y := D.act (secret : D.Group) x
  have hx : closedTapeAction p.b D.pointBits (F.coh (D.pp, tape)) originActor
      (D.pointWord D.basePoint) = D.pointWord x := closedTapeAction_eq htape.2 horigin _
  have hy : closedTapeAction p.b D.pointBits (F.coh (D.pp, tape)) secret
      (D.pointWord x) = D.pointWord y := closedTapeAction_eq htape.2 hslt _
  simp only [hx, hy] at hpairs ⊢
  refine ⟨rfl, hD, hslt, htape, ⟨x, rfl, rfl⟩, fun j => ?_⟩
  rw [ProbComp.eval_pi_eq_piFin, Cslib.Probability.PMF.mem_support_piFin_iff] at hpairs
  have hj := hpairs j
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hj
  obtain ⟨actor, ha, hpair⟩ := hj
  let bit := monomialBit secret (p.grid.dictionaryList.get j)
  have hcalc := closedTapePair_eq htape.2 (drawActor_lt D.orderPrime.pos ha) x y bit (F.tapeBits p.b)
  have hshift := actionPair_hasShift D (secret : D.Group) (actor : D.Group) x bit
  refine ⟨(actionPair D x (secret : D.Group) bit (actor : D.Group)).1, ?_, ?_⟩
  all_goals
    dsimp only
    rw [hpair, hcalc]
  · rfl
  · exact congrArg D.pointWord hshift.symm

/-- Key generation charges Setup failure and one bad tape. Exhaustion of a capped draw
still gives a valid actor, so it contributes no additional failure. -/
theorem closedKeyGen_bad_le {F : ActionFamily} {p : Params}
    (hcoh : ∀ D : GroupAction p.b, F.ValidDescription D → CohBound F.coh (F.tapeBits p.b) D) :
    P2.closedEventProbability (ProbComp.eval (closedKeyGenWitness F p)) (fun
      | none => True
      | some key => ¬ key.Good F) ≤ closedKeyError F p := by
  classical
  let bad : Set (Option (ClosedKey p)) := {out | match out with
    | none => True
    | some key => ¬ key.Good F}
  change P2.closedEventProbability _ (fun out => out ∈ bad) ≤ _
  rw [closedEventProbability_eq]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  have hε : 0 ≤ actionError p.b := by unfold actionError; positivity
  rw [closedKeyError, ActionFamily.setupFailure, ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  rw [closedKeyGenWitness, ProbComp.eval_bind]
  let success : Set (Option (List Bool)) := {out | out.isSome = true}
  have hfail : successᶜ = {none} := by ext o; cases o <;> simp [success]
  rw [← PMF.toOuterMeasure_apply_singleton, ← hfail]
  apply Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
  intro out hout hsuccess
  cases out with
  | none => simp [success] at hsuccess
  | some pp =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).1 hout
    have hpp := F.descriptionWord p.b pp D hD
    subst pp
    dsimp only
    rw [F.inspectSpec p.b D.pp D hD, ProbComp.eval_bind]
    dsimp only
    let good : Set (List Bool) := {tape | (F.coh (D.pp, tape)).GoodFor D}
    have bound : ((ProbComp.eval (BitString.sampleList (F.tapeBits p.b))).bind
        (fun tape => ProbComp.eval (keyAfterTape (p := p) F D tape))).toOuterMeasure bad ≤
        ENNReal.ofReal (actionError p.b) := by
      refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
        (ProbComp.eval (BitString.sampleList (F.tapeBits p.b)))
          (fun tape => ProbComp.eval (keyAfterTape (p := p) F D tape)) good bad 0 ?_).trans ?_
      · intro tape htape hGood
        have hlen : tape.length = F.tapeBits p.b :=
          BitString.length_of_mem_support_uniformList (by simpa only [BitString.eval_sampleList] using htape)
        apply le_of_eq
        apply toOuterMeasure_eq_zero_of_support
        intro result hr
        have hk := key_afterTape_good (p := p) hD ⟨hlen, hGood⟩ result hr
        cases result with
        | none => exact hk.elim
        | some key =>
          intro hb
          exact hb ⟨D, hk⟩
      · rw [add_zero]
        exact (ENNReal.le_ofReal_iff_toReal_le
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hε).2 (hcoh D hD)
    rw [Set.ofPred_mem_eq]
    change _ ≤ ENNReal.ofReal (actionError p.b)
    simpa only [keyAfterTape, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_eq_piFin]
      using bound

/-- The raw evaluation table of a good key is the encoding of typed pairs with
the dictionary's required hidden shifts. -/
theorem closedKey_rawPairs {F : ActionFamily} {p : Params} {D : GroupAction p.b} {key : ClosedKey p}
    (hkey : key.GoodFor F D) :
    ∃ pairs : PairTable p.grid D.Point,
      (key.rawEvalKey D.pointBits).pairs = (fun j => encodePointPair D (pairs j)) ∧
      ∀ j, HasHiddenShift D (pairs j) ((key.secret : D.Group) +
        (P2.bitNat (monomialBit key.secret (p.dictionaryList.get j)) : D.Group)) := by
  classical
  let bit := fun j : Fin p.dictionaryList.length => monomialBit key.secret (p.dictionaryList.get j)
  let shift := fun j => (key.secret : D.Group) + (P2.bitNat (bit j) : D.Group)
  have hw : ∀ j, closedWordHasShift D (key.pairs j) (shift j) := hkey.2.2.2.2.2
  let pairs : PairTable p.grid D.Point := fun j =>
    (Classical.choose (hw j), D.act (shift j) (Classical.choose (hw j)))
  refine ⟨pairs, ?_, fun _ => rfl⟩
  funext j
  have ⟨hfirst, hsecond⟩ := Classical.choose_spec (hw j)
  apply Prod.ext
  · funext i
    change ((key.pairs j).1)[i.val]?.getD false = D.pointEncoding (pairs j).1 i
    rw [hfirst]
    exact read_ofFn _ i
  · funext i
    change ((key.pairs j).2)[i.val]?.getD false = D.pointEncoding (pairs j).2 i
    rw [hsecond]
    exact read_ofFn _ i

end LevelledHE.Lib.GClosed
end
