module

public import LevelledHE.Defs.P2.TransitionData

/-!
# Classical keys and ciphertexts for the levelled scheme

Paper-v2 p2_levelled.tex at f625dadd, `cons:p2-levelled` and `def:good-key`.
The algorithms receive the raw public description. The shape tests inspect its order, point
width and base-point word. The group-action machine receives the same description on every call.
The semantic action and point type are used to state goodness and the ideal laws.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Encoding Cslib.Probability

/-- Consume one delimited component of a Part I word encoding. -/
def readFrame : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: bit :: rest => (readFrame rest).map fun (word, suffix) => (bit :: word, suffix)
  | _ => none

/-- The public fields needed to run the algorithms. The description payload stays in the
original word passed to the action machine. -/
structure RawActionDescription where
  order : ℕ
  pointBits : ℕ
  basePoint : List Bool

/-- Read the order, point width and base-point word from `GroupAction.pp`. A description
with inconsistent widths or incorrectly framed fields is malformed. -/
def decodeActionDescription (b : ℕ) (pp : List Bool) : Option RawActionDescription := do
  let (orderWord, rest) ← readFrame pp
  let (widthWord, rest) ← readFrame rest
  let (basePoint, _) ← readFrame rest
  let order := natOfBits orderWord
  let width := natOfBits widthWord
  if encNat order = orderWord ∧ encNat width = widthWord ∧
      2 ^ (b - 1) ≤ order ∧ order < 2 ^ b ∧ basePoint.length = width then
    some ⟨order, width, basePoint⟩
  else none

/-- The three points in the public key, either typed or as raw words. -/
structure PublicActionKey (X : Type) where
  origin : X
  zeroPoint : X
  onePoint : X

/-- Select the public point indexed by the message bit. -/
def PublicActionKey.atBit {X : Type} (pk : PublicActionKey X) (bit : Bool) : X :=
  if bit then pk.onePoint else pk.zeroPoint

/-- The fixed-width ordinary public-key word is the origin followed by the two public points. -/
def publicActionKeyWord {X : Type} (encode : X → List Bool) (pk : PublicActionKey X) : List Bool :=
  encode pk.origin ++ encode pk.zeroPoint ++ encode pk.onePoint

/-- Read the three fixed-width point words without testing point membership. -/
def decodePublicActionKey (width : ℕ) (word : List Bool) : Option (PublicActionKey (List Bool)) :=
  if word.length = 3 * width then
    some ⟨word.take width, (word.drop width).take width, word.drop (2 * width)⟩
  else none

/-- The public key with exact actions. -/
def exactPublicActionKey {b : ℕ} (D : GroupAction b) (x₀ : D.Point) (a : D.Group) :
    PublicActionKey D.Point :=
  ⟨x₀, D.act a x₀, D.act (a + 1) x₀⟩

/-- The dictionary pairs in their fixed order, with the two point words consecutive. -/
def pairTableWord {p : Params} {X : Type} (pointWord : X → List Bool) (pairs : PairTable p X) :
    List Bool :=
  (List.finRange p.dictionaryList.length).flatMap fun i =>
    pointWord (pairs i).1 ++ pointWord (pairs i).2

/-- Read the ordinary evaluation key's dictionary pairs by width only. -/
def decodePairTable (p : Params) (width : ℕ) (word : List Bool) :
    Option (PairTable p (Fin width → Bool)) :=
  if word.length = 2 * width * p.dictionaryList.length then
    some fun i : Fin p.dictionaryList.length =>
      let start := i.val * (2 * width)
      let first := fun j : Fin width => word[start + j.val]?.getD false
      let second := fun j : Fin width => word[start + width + j.val]?.getD false
      (first, second)
  else none

/-- The capped sampler, returning the integer zero when every proposal is too large.
On a designated description this is the integer form of `GroupAction.drawGroup`. -/
noncomputable def cappedGroupActor (b order cap : ℕ) : ProbComp ℕ :=
  (fun result : Option ℕ => result.getD 0) <$>
    ({ attempt := fairNumber b, good := (· < order), decGood := inferInstance, cap := cap }
      : CappedSampler ℕ).run

/-- Call the supplied raw action machine with fresh coins and its fixed polynomial clock.
A malformed output word is treated as a failure by checking its width. -/
noncomputable def runRawAction (M : ActMachine) (b : ℕ) (pp : List Bool) (e : ℕ)
    (actor point : List Bool) : ProbComp (Option (List Bool)) :=
  (fun result => result.filter (fun word : List Bool => word.length == point.length)) <$>
    M.run b pp actor point e

/-- Run one action with the prescribed fallback and retain the success flag for the good-key
event. -/
noncomputable def runActionOr (M : ActMachine) (b : ℕ) (pp : List Bool) (e : ℕ)
    (actor point fallback : List Bool) : ProbComp (List Bool × Bool) :=
  (fun result => (result.getD fallback, result.isSome)) <$> runRawAction M b pp e actor point

/-- Use one actor and two calls of the action routine with fresh coins. If either call fails,
both components revert to the original pair. -/
noncomputable def encryptPairWith (draw : ProbComp ℕ)
    (act : ℕ → List Bool → ProbComp (Option (List Bool))) (pk : PublicActionKey (List Bool))
    (bit : Bool) : ProbComp (PointPair (List Bool)) := do
  let actor ← draw
  let first ← act actor pk.origin
  let second ← act actor (pk.atBit bit)
  pure (match first, second with
    | some x, some y => (x, y)
    | _, _ => (pk.origin, pk.atBit bit))

/-- The two calls and fallback of Enc on the ordinary branch. -/
noncomputable def cappedEncryptPair (M : ActMachine) (b order e : ℕ) (pp : List Bool)
    (pk : PublicActionKey (List Bool)) (bit : Bool) : ProbComp (PointPair (List Bool)) :=
  encryptPairWith (cappedGroupActor b order e) (fun actor =>
    runRawAction M b pp e (writeBits b actor)) pk bit

/-- Generate the two non-origin public points with per-call fallback to the origin. -/
noncomputable def generatePublicActionKey (M : ActMachine) (p : Params) (pp : List Bool)
    (desc : RawActionDescription) (origin : List Bool) (a : ℕ) :
    ProbComp (PublicActionKey (List Bool) × Bool) := do
  let (point0, ok0) ← runActionOr M p.kappa pp p.actPrecision (writeBits p.kappa a) origin origin
  let (point1, ok1) ← runActionOr M p.kappa pp p.actPrecision
    (writeBits p.kappa ((a + 1) % desc.order)) origin origin
  pure (⟨origin, point0, point1⟩, ok0 && ok1)

/-- Draw the dictionary's action pairs independently. Each action falls back to the origin,
and the private flag records whether all calls succeeded. -/
noncomputable def sampleCappedActionPairs (M : ActMachine) (p : Params) (pp : List Bool)
    (desc : RawActionDescription) (origin : List Bool) (a : ℕ) (s : BinaryKey p.n) :
    ProbComp (PairTable p (List Bool) × Bool) := do
  let pairs ← OracleComp.pi fun i : Fin p.dictionaryList.length => do
    let r ← cappedGroupActor p.kappa desc.order p.actPrecision
    let bit := monomialBit s (p.dictionaryList.get i)
    let (first, okFirst) ← runActionOr M p.kappa pp p.actPrecision
      (writeBits p.kappa r) origin origin
    let (second, okSecond) ← runActionOr M p.kappa pp p.actPrecision
      (writeBits p.kappa ((r + a + bitNat bit) % desc.order)) origin origin
    pure ((first, second), okFirst && okSecond)
  pure (fun i => (pairs i).1, (List.finRange p.dictionaryList.length).all fun i => (pairs i).2)

/-- On the clear branch only a one-bit word is read as a bit. -/
def readClearBit : List Bool → Bool
  | [bit] => bit
  | _ => false

/-- The strings for pk, evk and sk, in that order. -/
abbrev LevelledKeyWords := List Bool × List Bool × List Bool

/-- The public part of a transition includes its shift point, dictionary pairs and angle table. -/
structure LevelledTransition (p : Params) (X : Type) where
  shiftPoint : X
  pairs : PairTable p X
  table : AngleTable p

/-- Write a transition's public fields in their order. -/
def LevelledTransition.word {p : Params} {X : Type} (encode : X → List Bool)
    (key : LevelledTransition p X) : List Bool :=
  encode key.shiftPoint ++ pairTableWord encode key.pairs ++ angleTableWord key.table

/-- The transition randomness needed by the good-key event. -/
structure LevelledTransitionDraw (p : Params) where
  shiftPoint : List Bool
  pairs : PairTable p (List Bool)
  angle : AngleTableSample p
  allActionsSucceeded : Bool

/-- View the public data of a sampled transition. -/
def LevelledTransitionDraw.publicKey {p : Params} (key : LevelledTransitionDraw p) :
    LevelledTransition p (List Bool) :=
  ⟨key.shiftPoint, key.pairs, key.angle.table⟩

/-- The ordinary KeyGen run before erasing its private data. The origin's actor is unused after
the origin call, so the key retains only the action secrets of the public key and transitions. -/
structure LevelledKeyDraw (p : Params) (depth : ℕ) where
  pk : PublicActionKey (List Bool)
  initial : AngleTableSample p
  transitions : Fin depth → LevelledTransitionDraw p
  lpnKeys : Fin (depth + 1) → BinaryKey p.n
  initialSecret : ℕ
  transitionSecrets : Fin depth → ℕ
  boundaryActionsSucceeded : Bool

/-- Erase the coins and the unused private keys. The depth is the number of transition blocks
in the evaluation key and the decryption key has exactly `n` bits. -/
def LevelledKeyDraw.words {p : Params} {depth : ℕ} (key : LevelledKeyDraw p depth) :
    LevelledKeyWords :=
  (publicActionKeyWord id key.pk,
    key.pk.origin ++ angleTableWord key.initial.table ++
      (List.finRange depth).flatMap (fun i => (key.transitions i).publicKey.word id),
    List.ofFn (key.lpnKeys (Fin.last depth)))

/-- Generate the ordinary data with capped draws and fresh executions of the supplied
action machine. The returned metadata does not enter any output key word. -/
noncomputable def drawLevelledKey (M : ActMachine) (p : Params) (depth : ℕ)
    (pp : List Bool) (desc : RawActionDescription) : ProbComp (LevelledKeyDraw p depth) := do
  let draw := cappedGroupActor p.kappa desc.order p.actPrecision
  let g ← draw
  let (origin, originOk) ← runActionOr M p.kappa pp p.actPrecision
    (writeBits p.kappa g) desc.basePoint desc.basePoint
  let keys ← OracleComp.replicateFin (depth + 1) (drawBinaryKey p.n)
  let initialSecret ← draw
  let secrets ← OracleComp.replicateFin depth draw
  let initial ← sampleAngleTableWithNatDraw p desc.order draw initialSecret (keys 0)
  let transitions ← OracleComp.pi fun i : Fin depth => do
    let a := secrets i
    let (shiftPoint, shiftOk) ← runActionOr M p.kappa pp p.actPrecision
      (writeBits p.kappa a) origin origin
    let (pairs, pairsOk) ← sampleCappedActionPairs M p pp desc origin a (keys i.castSucc)
    let angle ← sampleAngleTableWithNatDraw p desc.order draw a (keys i.succ)
    pure ({ shiftPoint, pairs, angle, allActionsSucceeded := shiftOk && pairsOk }
      : LevelledTransitionDraw p)
  let (pk, pkOk) ← generatePublicActionKey M p pp desc origin initialSecret
  pure ⟨pk, initial, transitions, keys, initialSecret, secrets, originOk && pkOk⟩

/-- Key generation on every public description. The designated description is supplied by the
caller. Totalisation (L44). On the ordinary branch a malformed public description gives empty
keys. Such descriptions are outside the paper's declared inputs. Every game and correctness
statement uses the designated public description. -/
noncomputable def levelledKeyGen (M : ActMachine) (p : Params) (depth : ℕ) (pp : List Bool) :
    ProbComp LevelledKeyWords :=
  if SetupTests p then
    match decodeActionDescription p.kappa pp with
    | none => pure ([], [], [])
    | some desc => LevelledKeyDraw.words <$> drawLevelledKey M p depth pp desc
  else pure ([], [], [])

/-- Encryption on every public key and description. Totalisation (L44). On the ordinary branch a
malformed public description gives the empty word. With a parsed description, a malformed public
key gives the all-zero pair word of the prescribed width. These inputs are outside the paper's
declared inputs. Every game and correctness statement uses the designated public description
and generated public keys. -/
noncomputable def levelledEnc (M : ActMachine) (p : Params) (pp pk : List Bool) (bit : Bool) :
    ProbComp (List Bool) :=
  if SetupTests p then
    match decodeActionDescription p.kappa pp with
    | none => pure []
    | some desc =>
      match decodePublicActionKey desc.pointBits pk with
      | none => pure (List.replicate (2 * desc.pointBits) false)
      | some key => (fun pair => pair.1 ++ pair.2) <$>
          cappedEncryptPair M p.kappa desc.order p.actPrecision pp key bit
  else pure [bit]

/-- Decrypt a lane list by majority with ties going to zero. -/
def readLaneMajority {p : Params} (s : BinaryKey p.n) (lanes : List (Lane p)) : Bool :=
  decide (lanes.length < 2 * (lanes.filter fun lane => lane.read s).length)

/-- Dec checks the LPN key width and the delivered lane width, using no depth-bound input. -/
def levelledDec (p : Params) (_pp sk cipher : List Bool) : Bool :=
  if SetupTests p then
    if sk.length = p.n then
      match decodeBundle p p.nu cipher with
      | none => false
      | some lanes => readLaneMajority (fun i => sk[i.val]?.getD false) lanes
    else false
  else readClearBit cipher

/-- The two possible rounded integers permitted by the table format. The sampling law gives
the successor zero probability at an integral target. The fixed-table correctness estimate
uses the length-one interval, which also covers the successor allowed by the closed key format. -/
def ValidTableRounding (p : Params) {b : ℕ} (D : GroupAction b) (a : D.Group)
    (sample : AngleTableSample p) : Prop :=
  ∀ i y u,
    let lower := angleNumerator p D a i y / D.order
    sample.rounding i y u = lower ∨ sample.rounding i y u = lower + 1

/-- A corrupt replica has a recovered row bit differing from the rounded grid value. -/
def CorruptReplica {p : Params} (s : BinaryKey p.n) (sample : AngleTableSample p)
    (i : Fin p.d) (y : Fin (2 ^ p.w)) (u : Fin p.c) : Prop :=
  ∃ k, (sample.table i y u k).recovered s ≠ (sample.rounding i y u % p.q).testBit k

open Classical in
/-- `def:good-key`, paper-v2 p2_levelled.tex at f625dadd. Every cell has absolute mean
rounding error at most `1 / √d` and at most `c / (100 * d)` corrupt replicas. -/
def GoodTable (p : Params) {b : ℕ} (D : GroupAction b) (a : D.Group)
    (s : BinaryKey p.n) (sample : AngleTableSample p) : Prop :=
  ∀ i y, |(∑ u : Fin p.c, angleRoundingError p D a i y (sample.rounding i y u)) / p.c| ≤
      1 / Real.sqrt p.d ∧
    ((Finset.univ.filter (CorruptReplica s sample i y)).card : ℝ) ≤ p.c / (100 * (p.d : ℝ))

/-- The fixed good-key event is on the actual KeyGen run. The bits read by the classical
Act calls and the rounding metadata need not be part of the public key words. -/
def GoodLevelledKey {p : Params} {depth : ℕ} (D : GroupAction p.kappa)
    (key : LevelledKeyDraw p depth) : Prop :=
  key.boundaryActionsSucceeded = true ∧
    GoodTable p D (key.initialSecret : D.Group) (key.lpnKeys 0) key.initial ∧
    ∀ i : Fin depth, (key.transitions i).allActionsSucceeded = true ∧
      GoodTable p D (key.transitionSecrets i : D.Group) (key.lpnKeys i.succ)
        (key.transitions i).angle

end LevelledHE.P2

end
