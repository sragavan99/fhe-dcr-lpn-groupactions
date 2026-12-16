module

public import LevelledHE.Defs.G.ClosedKeys
public import LevelledHE.Defs.G.DDH
public import LevelledHE.Defs.G.Scheme
public import LevelledHE.Defs.P2.LevelledReduction
public import CslibFrontier.Crypto.Game.CloseTo

/-! # The exact self-cycle game and its view transformations -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Crypto Cslib.Encoding Cslib.Probability
open scoped NNReal

/-- The game concatenates `pp`, the origin and translate, the dictionary pairs in
size-then-lexicographic order, and the challenge pair. For the supported descriptions
at a security parameter each field has fixed width, so the flat word encodes the
paper's tuple injectively. -/
def closedCycleWord {b count : ℕ} (D : GroupAction b) (x y : D.Point)
    (pairs : Fin count → P2.PointPair D.Point) (challenge : P2.PointPair D.Point) : List Bool :=
  D.pp ++ D.pointWord x ++ D.pointWord y ++ closedPairTableWord D.pointWord pairs ++
    pointPairWord D challenge

/-- The common input width of the successful exact game, before any circuit is chosen. -/
def closedCycleWidth (F : ActionFamily) (p : Params) : ℕ :=
  F.descriptionBits p.b + (4 + 2 * p.grid.dictionaryList.length) * F.pointBits p.b

/-- With the description fixed, draw the origin uniformly in the point set and the secret,
each dictionary actor and the challenge actor independently and uniformly in the group. -/
noncomputable def closedCycleAt {b count : ℕ} (D : GroupAction b)
    (dictionary : Fin count → Finset (Fin b)) (bit : Bool) : ProbComp (List Bool) := do
  let x ← ProbComp.uniform D.Point
  let a ← ProbComp.uniform D.Group
  let y := D.act a x
  let pairs ← sampleActionPairsInOrder D dictionary x a a
  let actor ← ProbComp.uniform D.Group
  pure (closedCycleWord D x y pairs (actionPairFromPublic D x y bit actor))

/-- The game of `asm:g-cycle` uses the success-conditioned Setup law and the exact action.
A game with no possible successful Setup is given a constant word. -/
noncomputable def closedCycleGame (F : ActionFamily) (p : Params) (bit : Bool) : PMF (List Bool) :=
  (F.conditionedSetup p.b).bind fun pp =>
    match pp.bind (F.description p.b) with
    | none => PMF.pure []
    | some D => ProbComp.eval (closedCycleAt D p.grid.dictionaryList.get bit)

/-- Absolute advised acceptance gap. When Setup has no successful outcome the advantage is zero. -/
noncomputable def closedCycleAdvantage (F : ActionFamily) (p : Params) (A : P2.QuantumTest) :
    ℝ≥0 := by
  classical
  exact if F.SetupSucceeds p.b then A.advantage (closedCycleGame F p true) (closedCycleGame F p false)
    else 0

/-- `asm:g-cycle`, paper-v3 g_cycle.tex at 42f397fa. The action's self-cycle challenge is
indistinguishable for every polynomial-size nonuniform quantum family with quantum advice
whose input width is `closedCycleWidth` at each parameter where Setup can succeed. -/
def KeyCycleAssumption (F : ActionFamily) : Prop :=
  ∀ A : P2.QuantumTest.Family, P2.QuantumTest.PolynomialSize A →
    (∀ lam, let p := params lam; F.SetupSucceeds p.b → (A lam).inputQubits = closedCycleWidth F p) →
    Negligible fun lam => closedCycleAdvantage F (params lam) (A lam)

/-- The exact view is `pp || x || y || pairs || challenge`. The fixed-width split is shared
by the randomized publication map and the acyclic projection. -/
structure ClosedCycleFields where
  pp : List Bool
  points : P2.PointPair (List Bool)
  pairWord : List Bool
  challengeWord : List Bool

/-- Split the fields at the offsets fixed by the bit length and dictionary. -/
def readClosedCycle (ppBits pointBits pairCount : ℕ) (word : List Bool) : ClosedCycleFields :=
  let pairStart := ppBits + 2 * pointBits
  let pairBits := pairCount * (2 * pointBits)
  ⟨word.take ppBits,
    ((word.drop ppBits).take pointBits, (word.drop (ppBits + pointBits)).take pointBits),
    (word.drop pairStart).take pairBits, word.drop (pairStart + pairBits)⟩

/-- The map `Π` at its sampled tape. Description and public point fields occur in both
keys, and the challenge gets tag zero. -/
def ClosedCycleFields.publish (fields : ClosedCycleFields) (tape : List Bool) :
    List Bool × List Bool × List Bool :=
  (closedPublicKeyWord fields.pp tape fields.points,
    delimit fields.pp ++ fields.points.1 ++ fields.points.2 ++ fields.pairWord,
    false :: fields.challengeWord)

/-- The randomized map `Π` draws the Coh tape uniformly. Its length depends only on `b`
and is the same as the length that every supported description reports. -/
noncomputable def closedCyclePublish (F : ActionFamily) (p : Params) (word : List Bool) :
    PMF (List Bool) := ProbComp.eval do
  let tape ← BitString.sampleList (F.tapeBits p.b)
  let fields := readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b)
    p.grid.dictionaryList.length word
  let (pk, evk, ct) := fields.publish tape
  pure (quantumINDCPAWord pk evk ct)

/-- The inverse publication map at the raw key fields. Remove the tape, the copies of `pp`,
`x` and `y` in the evaluation key, and the fresh tag. -/
def closedCycleUnpublish (ppBits pointBits tapeBits pairCount : ℕ)
    (pk evk challenge : List Bool) : Option (List Bool) := do
  let (pp, publicFields) ← P2.readFrame pk
  let (copy, evalFields) ← P2.readFrame evk
  match challenge with
  | false :: pair =>
    if pp.length = ppBits ∧ copy.length = ppBits ∧ publicFields.length = tapeBits + 2 * pointBits ∧
        evalFields.length = (pairCount + 1) * (2 * pointBits) ∧ pair.length = 2 * pointBits then
      some (pp ++ publicFields.drop tapeBits ++ evalFields.drop (2 * pointBits) ++ pair)
    else none
  | _ => none

/-- The map `Π'` from the framed IND-CPA view to the flat game. The simultaneous failure
strings map to the fixed all-zero input of the game's width. -/
def closedCycleFromINDCPA (F : ActionFamily) (p : Params) (view : List Bool) : List Bool :=
  let unpacked := do
    let (pk, rest) ← P2.readFrame view
    let (evk, ct) ← P2.readFrame rest
    closedCycleUnpublish (F.descriptionBits p.b) (F.pointBits p.b) (F.tapeBits p.b)
      p.grid.dictionaryList.length pk evk ct
  unpacked.getD (List.replicate (closedCycleWidth F p) false)

/-- Condition the real key sampling on Setup success, then perform fresh encryption. -/
noncomputable def closedConditionedChallenge (F : ActionFamily) (p : Params) (bit : Bool) :
    PMF (List Bool × List Bool × List Bool) :=
  (OracleComp.totalConditionedSome (closedKeyGenWitness F p)).bind fun witness =>
    let keys := closedKeyWords witness
    (ProbComp.eval (closedEnc F p keys.publicKey bit)).map fun ct => (keys.publicKey, keys.evalKey, ct)

/-- The real framed IND-CPA view conditional on successful Setup. -/
noncomputable def closedConditionedINDCPA (F : ActionFamily) (p : Params) (bit : Bool) :
    PMF (List Bool) :=
  (closedConditionedChallenge F p bit).map fun (pk, evk, ct) => quantumINDCPAWord pk evk ct

/-- The per-bit comparison error charges `J + 3` capped actors and one bad saved tape. -/
noncomputable def closedCycleSamplingError (p : Params) : ℝ≥0 :=
  (p.J + 4 : ℕ) / (2 : ℝ≥0) ^ (p.b ^ 2)

/-- Project the exact game to the public description, origin, translate and challenge. -/
def closedAcyclicView (ppBits pointBits pairCount : ℕ) (word : List Bool) : List Bool :=
  let fields := readClosedCycle ppBits pointBits pairCount word
  fields.pp ++ fields.points.1 ++ fields.points.2 ++ fields.challengeWord

/-- The exact game with the entire dictionary omitted. -/
noncomputable def closedAcyclicGame (F : ActionFamily) (p : Params) (bit : Bool) : PMF (List Bool) :=
  (closedCycleGame F p bit).map (closedAcyclicView (F.descriptionBits p.b) (F.pointBits p.b)
    p.grid.dictionaryList.length)

/-- The DDH preprocessing in `prop:g-acyclic-part` shifts the last point by one for bit one.
It calls Act once with fresh coins and leaves the other fields untouched. -/
noncomputable def closedAcyclicPreprocess (F : ActionFamily) (b : ℕ) (bit : Bool)
    (word : List Bool) : PMF (List Bool) :=
  if bit then ProbComp.eval do
    let ppBits := F.descriptionBits b
    let pointBits := F.pointBits b
    let pp := word.take ppBits
    let endOfPrefix := ppBits + 3 * pointBits
    let last ← F.runAct pp (writeBits b 1) (word.drop endOfPrefix)
    pure (word.take endOfPrefix ++
      if last.length = pointBits then last else List.replicate pointBits false)
  else PMF.pure word

end LevelledHE.G
