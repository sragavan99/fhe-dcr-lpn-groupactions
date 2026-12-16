module

public import LevelledHE.Lib.GCycle.Conditioning
public import LevelledHE.Lib.GCycle.AcyclicLaw
public import LevelledHE.Lib.GSecurity.Sampling
public import LevelledHE.Lib.GClosed.Keys

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Crypto Cslib.Probability Cslib.Encoding
open scoped ENNReal NNReal

def cycleDescriptionHeader (F : ActionFamily) {b : ℕ} (D : GroupAction b) : DescriptionHeader :=
  ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits b⟩

def closedKeyFromActors (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (tape : List Bool) (originActor secret : ℕ) (actors : Fin p.grid.dictionaryList.length → ℕ) :
    ClosedKey p :=
  let circuit := F.coh (D.pp, tape)
  let origin := closedTapeAction p.b D.pointBits circuit originActor (D.pointWord D.basePoint)
  let points := (origin, closedTapeAction p.b D.pointBits circuit secret origin)
  ⟨D.pp, tape, secret, points, fun j => closedTapePair p.b (cycleDescriptionHeader F D) circuit
    points (actors j) (monomialBit secret (p.grid.dictionaryList.get j))⟩

theorem closedTapeAction_length (b width : ℕ) (c : ReversibleCircuit) (a : ℕ) (w : List Bool) :
    (closedTapeAction b width c a w).length = width := by
  simp [closedTapeAction, ReversibleCircuit.readTarget]

private theorem read_rawPointWord {width : ℕ} (x : List Bool) (hx : x.length = width) :
    List.ofFn (fun i : Fin width => x[i.val]?.getD false) = x := by
  subst width
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp

theorem closedEnc_raw_public {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) (tape x y : List Bool)
    (ht : tape.length = F.tapeBits p.b) (hx : x.length = D.pointBits) (hy : y.length = D.pointBits)
    (bit : Bool) :
    ProbComp.eval (closedEnc F p (closedPublicKeyWord D.pp tape (x, y)) bit) =
      (ProbComp.eval (drawActor p.b D.order)).map fun actor =>
        P2.closedFreshWord (closedTapePair p.b (cycleDescriptionHeader F D) (F.coh (D.pp, tape))
          (x, y) actor bit) := by
  unfold closedEnc
  have hread := Lib.GClosed.readClosedKey_delimit hD (tape ++ (x ++ y))
  change readClosedKey F p.b (Cslib.Encoding.delimit D.pp ++ (tape ++ (x ++ y))) = _ at hread
  simp only [closedPublicKeyWord, List.append_assoc, hread]
  let a : P2.QWord D.pointBits := fun i => x[i.val]?.getD false
  let b : P2.QWord D.pointBits := fun i => y[i.val]?.getD false
  have ha : List.ofFn a = x := read_rawPointWord x hx
  have hb : List.ofFn b = y := read_rawPointWord y hy
  have hdec : P2.decodePointPair D.pointBits (x ++ y) = some (a, b) := by
    rw [← ha, ← hb]
    exact Lib.GClosed.decode_rawPointPairWord (a, b)
  have hfield : decodeClosedPublicFields D.pointBits (F.tapeBits p.b) (tape ++ (x ++ y)) =
      some (tape, (a, b)) := by
    rw [← ht]
    simp [decodeClosedPublicFields, hdec]
  rw [hfield]
  simp only [ha, hb, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

noncomputable def cycleActors {X : Type} (count : ℕ) (draw : PMF X) :
    PMF (X × X × (Fin count → X) × X) :=
  draw.bind fun origin =>
    draw.bind fun secret =>
      (Probability.PMF.piFin (fun _ : Fin count => draw)).bind fun actors =>
        draw.map fun challenge => (origin, secret, actors, challenge)

theorem cycleActors_closeTo {X : Type} (count : ℕ) {p q : PMF X} {ε : ℝ≥0∞}
    (h : CloseTo p q ε) : CloseTo (cycleActors count p) (cycleActors count q) ((count + 3 : ℕ) * ε) := by
  have ht : CloseTo (Probability.PMF.piFin (fun _ : Fin count => p))
      (Probability.PMF.piFin (fun _ : Fin count => q)) (count * ε) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      CloseTo.piFin_sum (δ := fun _ : Fin count => ε) (fun _ => h)
  have ht' : CloseTo (cycleActors count p) (cycleActors count q) (ε + (ε + (count * ε + ε))) :=
    h.bind fun origin _ => h.bind fun secret _ =>
      ht.bind fun actors _ => h.map (fun challenge => (origin, secret, actors, challenge))
  convert ht' using 1
  push_cast
  rw [add_mul, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]
  rw [add_mul, add_mul, one_mul]
  ac_rfl

def cycleTapeWord (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (tape : List Bool) (bit : Bool)
    (actors : ℕ × ℕ × (Fin p.grid.dictionaryList.length → ℕ) × ℕ) : List Bool :=
  let key := closedKeyFromActors F p D tape actors.1 actors.2.1 actors.2.2.1
  let keys := closedKeyWords (some key)
  let ct := P2.closedFreshWord (closedTapePair p.b (cycleDescriptionHeader F D) (F.coh (D.pp, tape))
    key.points actors.2.2.2 bit)
  quantumINDCPAWord keys.publicKey keys.evalKey ct

theorem closedChallengeAfterKey_fromActors {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) (tape : List Bool) (ht : tape.length = F.tapeBits p.b)
    (origin secret : ℕ) (actors : Fin p.grid.dictionaryList.length → ℕ) (bit : Bool) :
    closedChallengeAfterKey F p bit (some (closedKeyFromActors F p D tape origin secret actors)) =
      (ProbComp.eval (drawActor p.b D.order)).map
        (fun challenge => cycleTapeWord F p D tape bit (origin, secret, actors, challenge)) := by
  let key := closedKeyFromActors F p D tape origin secret actors
  have henc := closedEnc_raw_public (p := p) hD tape key.points.1 key.points.2 ht
    (closedTapeAction_length ..) (closedTapeAction_length ..) bit
  change ((ProbComp.eval (closedEnc F p (closedPublicKeyWord D.pp tape key.points) bit)).map
    (fun ct => quantumINDCPAWord (closedPublicKeyWord D.pp tape key.points)
      (closedEvalKeyWord D.pp key.points key.pairs) ct)) = _
  rw [henc, PMF.map_comp]
  rfl

set_option maxHeartbeats 1000000 in
theorem closedChallengeAtTape_eq {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) (tape : List Bool) (ht : tape.length = F.tapeBits p.b)
    (bit : Bool) :
    (ProbComp.eval (closedKeyAtTape F p D tape)).bind
        (fun key => closedChallengeAfterKey F p bit (some key)) =
      (cycleActors p.grid.dictionaryList.length (ProbComp.eval (drawActor p.b D.order))).map
        (cycleTapeWord F p D tape bit) := by
  let draw := drawActor p.b D.order
  simp only [closedKeyAtTape, ProbComp.eval_bind, PMF.bind_bind, cycleActors, PMF.map_bind]
  apply congrArg (ProbComp.eval draw).bind
  funext origin
  apply congrArg (ProbComp.eval draw).bind
  funext secret
  let rawPair (j : Fin p.grid.dictionaryList.length) (c : ℕ) :=
    (closedKeyFromActors F p D tape origin secret (fun _ => c)).pairs j
  change ((ProbComp.eval (OracleComp.pi (fun j => do let a ← draw; pure (rawPair j a)))).bind
    (fun pairs => (ProbComp.eval (pure ({ (closedKeyFromActors F p D tape origin secret (fun _ => 0))
        with pairs := pairs } : ClosedKey p))).bind
      (fun key => closedChallengeAfterKey F p bit (some key)))) = _
  rw [show (fun j => do let a ← draw; pure (rawPair j a)) =
      (fun j => rawPair j <$> draw) from by
        funext j
        exact (map_eq_bind_pure_comp (m := ProbComp) (rawPair j) draw).symm,
    ProbComp.eval_pi_map, ProbComp.eval_pi_eq_piFin, PMF.bind_map]
  apply congrArg (Probability.PMF.piFin (fun _ : Fin p.grid.dictionaryList.length =>
    ProbComp.eval draw)).bind
  funext actors
  simp only [Function.comp_apply, ProbComp.eval_pure, PMF.pure_bind]
  change closedChallengeAfterKey F p bit (some (closedKeyFromActors F p D tape origin secret actors)) = _
  rw [closedChallengeAfterKey_fromActors hD tape ht, PMF.map_comp]
  rfl

theorem cycleActors_map {X Y : Type} (count : ℕ) (draw : PMF X) (f : X → Y) :
    cycleActors count (draw.map f) = (cycleActors count draw).map (fun a =>
      (f a.1, f a.2.1, fun j => f (a.2.2.1 j), f a.2.2.2)) := by
  simp only [cycleActors, Probability.PMF.piFin_map, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  rfl

def cyclePublishAtTape (F : ActionFamily) (p : Params) (tape word : List Bool) : List Bool :=
  let fields := readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b) p.grid.dictionaryList.length word
  let (pk, evk, ct) := fields.publish tape
  quantumINDCPAWord pk evk ct

theorem closedCyclePublish_eq (F : ActionFamily) (p : Params) (word : List Bool) :
    closedCyclePublish F p word = (ProbComp.eval (BitString.sampleList (F.tapeBits p.b))).map
      (fun tape => cyclePublishAtTape F p tape word) := by
  simp only [closedCyclePublish, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

def cycleExactWord (p : Params) (D : GroupAction p.b) (bit : Bool)
    (actors : D.Group × D.Group × (Fin p.grid.dictionaryList.length → D.Group) × D.Group) :
    List Bool :=
  let x := D.act actors.1 D.basePoint
  let y := D.act actors.2.1 x
  let pairs j := actionPair D x actors.2.1
    (monomialBit actors.2.1.val (p.grid.dictionaryList.get j)) (actors.2.2.1 j)
  closedCycleWord D x y pairs (actionPairFromPublic D x y bit actors.2.2.2)

theorem closedCycleAt_eq (p : Params) (D : GroupAction p.b) (bit : Bool) :
    ProbComp.eval (closedCycleAt D (fun j => p.grid.dictionaryList.get j) bit) =
      (cycleActors p.grid.dictionaryList.length (PMF.uniformOfFintype D.Group)).map
        (cycleExactWord p D bit) := by
  let e : D.Group ≃ D.Point := Equiv.ofBijective (fun a => D.act a D.basePoint) (D.act_bijective _)
  have hpoint : PMF.uniformOfFintype D.Point =
      (PMF.uniformOfFintype D.Group).map (fun a => D.act a D.basePoint) :=
    (PMF.uniformOfFintype_map_equiv e).symm
  simp only [closedCycleAt, cycleActors, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    sampleActionPairsInOrder, ProbComp.eval_pi_eq_piFin, ProbComp.eval_map,
    Probability.PMF.piFin_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, hpoint]
  rfl

theorem cycleTapeWord_exact {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) (tape : List Bool)
    (hgood : (F.coh (D.pp, tape)).GoodFor D) (bit : Bool)
    (a s : D.Group) (actors : Fin p.grid.dictionaryList.length → D.Group) (c : D.Group) :
    cycleTapeWord F p D tape bit (a.val, s.val, fun j => (actors j).val, c.val) =
      cyclePublishAtTape F p tape (cycleExactWord p D bit (a, s, actors, c)) := by
  let x := D.act a D.basePoint
  let y := D.act s x
  let pair (j : Fin p.grid.dictionaryList.length) := actionPair D x s
    (monomialBit s.val (p.grid.dictionaryList.get j)) (actors j)
  let chall := actionPairFromPublic D x y bit c
  let key := closedKeyFromActors F p D tape a.val s.val (fun j => (actors j).val)
  have hpp : D.pp.length = F.descriptionBits p.b :=
    F.descriptionWidth p.b _ ((F.descriptionSupport ..).mpr ⟨D, hD⟩)
  have hw := F.pointWidth p.b D.pp D hD
  have hp (q : D.Point) : (D.pointWord q).length = D.pointBits := List.length_ofFn
  have hx : closedTapeAction p.b D.pointBits (F.coh (D.pp, tape)) a.val (D.pointWord D.basePoint) =
      D.pointWord x := by
    rw [Lib.GClosed.closedTapeAction_eq hgood (ZMod.val_lt a), ZMod.natCast_zmod_val]
  have hy : closedTapeAction p.b D.pointBits (F.coh (D.pp, tape)) s.val (D.pointWord x) =
      D.pointWord y := by
    rw [Lib.GClosed.closedTapeAction_eq hgood (ZMod.val_lt s), ZMod.natCast_zmod_val]
  have hpoints : key.points = (D.pointWord x, D.pointWord y) := by
    simp only [key, closedKeyFromActors, hx, hy]
  have hpair : key.pairs = fun j => (D.pointWord (pair j).1, D.pointWord (pair j).2) := by
    funext j
    change closedTapePair p.b (cycleDescriptionHeader F D) (F.coh (D.pp, tape)) key.points
      (actors j).val (monomialBit s.val (p.grid.dictionaryList.get j)) = _
    rw [hpoints, cycleDescriptionHeader, Lib.GClosed.closedTapePair_eq hgood (ZMod.val_lt (actors j)),
      ZMod.natCast_zmod_val]
    rfl
  have hct : closedTapePair p.b (cycleDescriptionHeader F D) (F.coh (D.pp, tape)) key.points
      c.val bit = (D.pointWord chall.1, D.pointWord chall.2) := by
    rw [hpoints, cycleDescriptionHeader, Lib.GClosed.closedTapePair_eq hgood (ZMod.val_lt c),
      ZMod.natCast_zmod_val]
  have hfield := readClosedCycle_fields D.pp (D.pointWord x) (D.pointWord y)
    (closedPairTableWord D.pointWord pair) (pointPairWord D chall) D.pointBits
    p.grid.dictionaryList.length (hp x) (hp y)
    (length_closedPairTableWord D.pointWord D.pointBits hp pair)
  rw [hpp, hw] at hfield
  unfold cyclePublishAtTape cycleExactWord
  change quantumINDCPAWord (closedPublicKeyWord D.pp tape key.points)
      (closedEvalKeyWord D.pp key.points key.pairs)
      (P2.closedFreshWord (closedTapePair p.b (cycleDescriptionHeader F D) (F.coh (D.pp, tape)) key.points c.val bit)) =
    quantumINDCPAWord
      ((readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b) p.grid.dictionaryList.length
        (closedCycleWord D x y pair chall)).publish tape).1
      ((readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b) p.grid.dictionaryList.length
        (closedCycleWord D x y pair chall)).publish tape).2.1
      ((readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b) p.grid.dictionaryList.length
        (closedCycleWord D x y pair chall)).publish tape).2.2
  erw [hct, hpoints, hpair, closedCycleWord, hfield]
  rfl


end LevelledHE.Lib.GCycle

end
