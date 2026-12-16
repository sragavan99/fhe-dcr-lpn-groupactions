module

public import LevelledHE.Defs.P2.LevelledKeys

/-!
# Closed keys and classical algorithms

Paper-v2 p2_cycle.tex at f625dadd, `def:p2-closed-key` and `cons:p2-closed`.
The public words omit the private rounding witnesses and the saved decryption coins.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Probability

/-- The evaluation-key payload after the origin, with pairs in dictionary order and records
in lexicographic order. -/
def closedTransitionWord {p : Params} {X : Type} (pointWord : X → List Bool)
    (pairs : PairTable p X) (table : AngleTable p) : List Bool :=
  pairTableWord pointWord pairs ++ angleTableWord table

/-- The width of the dictionary pairs and the angle table, in bits. -/
def closedTransitionWidth (p : Params) (pointBits : ℕ) : ℕ :=
  p.dictionaryList.length * (2 * pointBits) + p.tableRows * (p.n + 1)

/-- The origin, dictionary pairs and angle table in a shape-correct evaluation key. -/
structure ClosedEvalKey (p : Params) (pointBits : ℕ) where
  origin : Fin pointBits → Bool
  pairs : PairTable p (Fin pointBits → Bool)
  table : AngleTable p

/-- Read the origin, then the fixed-width dictionary pairs, then the angle table.
Any point word of the required width has the right format. -/
def decodeClosedEvalKey (p : Params) (pointBits : ℕ) (word : List Bool) :
    Option (ClosedEvalKey p pointBits) := do
  let pairBits := p.dictionaryList.length * (2 * pointBits)
  let pairs ← decodePairTable p pointBits ((word.drop pointBits).take pairBits)
  let table ← decodeAngleTable p (word.drop (pointBits + pairBits))
  if word.length = pointBits + closedTransitionWidth p pointBits then
    pure ⟨fun i => word[i.val]?.getD false, pairs, table⟩
  else none

/-- The two ciphertext formats of the ordinary branch. -/
inductive ClosedCiphertext (p : Params) (pointBits : ℕ) where
  | fresh (pair : RawPointPair pointBits)
  | evaluated (bundle : List (Lane p))

/-- The tag is followed by two point words or by the delivered bundle. -/
def decodeClosedCiphertext (p : Params) (pointBits : ℕ) :
    List Bool → Option (ClosedCiphertext p pointBits)
  | false :: word => .fresh <$> decodePointPair pointBits word
  | true :: word => .evaluated <$> decodeBundle p p.nu word
  | [] => none

/-- Tag a pair of point words as fresh. -/
def closedFreshWord (pair : PointPair (List Bool)) : List Bool :=
  false :: (pair.1 ++ pair.2)

/-- Tag the output of evaluation. -/
def closedBundleWord {p : Params} (bundle : List (Lane p)) : List Bool :=
  true :: bundleWord bundle

/-- A failed format check on the ordinary branch still returns the delivered evaluated width. -/
def closedEvalFallback (p : Params) : List Bool :=
  true :: List.replicate (p.nu * laneWidth p) false

/-- The precision exponent for the clocked action replayed in `Dec`. -/
def closedDecPrecision (p : Params) : ℕ := p.kappa + p.v ^ 2

/-- The polynomial action clock bounds the length of the saved fair-bit tape. -/
def closedDecCoinCount (M : ActMachine) (p : Params) : ℕ :=
  M.time p.kappa (closedDecPrecision p)

/-- Replay the family's action machine at the same polynomial clock used by the key format. -/
def closedReplay (M : ActMachine) (p : Params)
    (pp actor point coins : List Bool) : Option (List Bool) :=
  M.replay p.kappa pp actor point (closedDecPrecision p) coins

/-- The sampled closed key, including unreduced witnesses for rounding `qy·2^(wi) a/|G|`.
Group actors are stored as their nonnegative representatives and points as their canonical
words. -/
structure ClosedKey (p : Params) where
  publicKey : PublicActionKey (List Bool)
  s : BinaryKey p.n
  a : ℕ
  pairs : PairTable p (List Bool)
  angles : AngleTableSample p
  coins : List Bool

namespace ClosedKey

variable {p : Params}

/-- The serialized public key `(x₀, X₀, X₁)`. -/
def publicWord (key : ClosedKey p) : List Bool :=
  publicActionKeyWord id key.publicKey

/-- The serialized evaluation key `(x₀, (x_I, x'_I)_I, T)`. -/
def evalWord (key : ClosedKey p) : List Bool :=
  key.publicKey.origin ++ closedTransitionWord id key.pairs key.angles.table

/-- The serialized secret key `(s, a, χ)`. -/
def secretWord (key : ClosedKey p) : List Bool :=
  List.ofFn key.s ++ writeBits p.kappa key.a ++ key.coins

/-- The dictionary pairs as fixed-width quantum input registers. -/
def rawPairs (key : ClosedKey p) (pointBits : ℕ) : PairTable p (Fin pointBits → Bool) :=
  fun i =>
    let (left, right) := key.pairs i
    (fun j => left[j.val]?.getD false, fun j => right[j.val]?.getD false)

end ClosedKey

/-- The hidden shift relation for point words includes their canonical preimages. -/
def WordHasHiddenShift {b : ℕ} (D : GroupAction b) (pair : PointPair (List Bool))
    (shift : D.Group) : Prop :=
  ∃ x : D.Point, D.pointWord x = pair.1 ∧ D.pointWord (D.act shift x) = pair.2

/-- Goodness of a fixed closed key includes successful replay on every point under the same
saved decryption tape. The table can be checked against the privately retained roundings. -/
def ClosedKey.Good {p : Params} (F : ActionFamily) (key : ClosedKey p) : Prop :=
  let D := F.description p.kappa p.kappa_pos
  let a := (key.a : D.Group)
  key.a < D.order ∧
  key.coins.length = closedDecCoinCount F.actMachine p ∧
  (∀ bit, WordHasHiddenShift D (key.publicKey.origin, key.publicKey.atBit bit)
    (a + (bitNat bit : D.Group))) ∧
  (∀ i, WordHasHiddenShift D (key.pairs i)
    (a + (bitNat (monomialBit key.s (p.dictionaryList.get i)) : D.Group))) ∧
  ValidTableRounding p D a key.angles ∧ GoodTable p D a key.s key.angles ∧
  (∀ x : D.Point,
    closedReplay F.actMachine p D.pp (D.groupWord (a + 1)) (D.pointWord x) key.coins =
      some (D.pointWord (D.act (a + 1) x)))

/-- A good fresh ciphertext has the required hidden shift. A good evaluated ciphertext has
the delivered number of lanes, of which at least seven tenths read the intended value. -/
def ClosedKey.GoodCiphertext {p : Params} (F : ActionFamily) (key : ClosedKey p)
    (word : List Bool) (bit : Bool) : Prop :=
  let D := F.description p.kappa p.kappa_pos
  match word with
  | false :: pairWord =>
      ∃ pair : PointPair D.Point, pointPairWord D pair = pairWord ∧
        HasHiddenShift D pair ((key.a : D.Group) + (bitNat bit : D.Group))
  | true :: laneWord =>
      ∃ bundle, decodeBundle p p.nu laneWord = some bundle ∧ GoodBundle key.s bit bundle
  | [] => False

/-- Generate the closed key with its private witnesses, using `pp` as the supplied input.
A missing key represents the clear branch or an unparseable public description. -/
noncomputable def closedKeyGenWitness (M : ActMachine) (p : Params) (pp : List Bool) :
    ProbComp (Option (ClosedKey p)) :=
  if SetupTests p then
    match decodeActionDescription p.kappa pp with
    | none => pure none
    | some desc => do
        let draw := cappedGroupActor p.kappa desc.order p.actPrecision
        let g ← draw
        let (origin, _) ← runActionOr M p.kappa pp p.actPrecision
          (writeBits p.kappa g) desc.basePoint desc.basePoint
        let s ← drawBinaryKey p.n
        let a ← draw
        let (publicKey, _) ← generatePublicActionKey M p pp desc origin a
        let (pairs, _) ← sampleCappedActionPairs M p pp desc origin a s
        let angles ← sampleAngleTableWithNatDraw p desc.order draw a s
        let coins ← BitString.sampleList (closedDecCoinCount M p)
        pure (some ⟨publicKey, s, a, pairs, angles, coins⟩)
  else pure none

/-- Fresh encryption uses the shared capped two-action sampler, adding the tag on the
ordinary branch. A failed action selects the original public pair. -/
noncomputable def closedEnc (M : ActMachine) (p : Params) (pp pk : List Bool) (bit : Bool) :
    ProbComp (List Bool) :=
  if SetupTests p then
    match decodeActionDescription p.kappa pp with
    | none => pure []
    | some desc =>
      match decodePublicActionKey desc.pointBits pk with
      | none => pure []
      | some publicKey =>
          closedFreshWord <$> cappedEncryptPair M p.kappa desc.order p.actPrecision pp publicKey bit
  else pure [bit]

/-- Read a fresh pair by comparing its second word with the action by `a + 1` on its first. -/
def closedDecFresh (M : ActMachine) (p : Params) (pp : List Bool) (order a : ℕ)
    (x y coins : List Bool) : Bool :=
  let actor := writeBits p.kappa ((a + 1) % order)
  closedReplay M p pp actor x coins == some y

/-- On a valid fresh shape, compare the second word with the output of the same action machine
replayed on the saved tape. On an evaluated shape, use strict majority, with ties going to zero. -/
def closedDec (M : ActMachine) (p : Params) (pp sk ciphertext : List Bool) : Bool :=
  if SetupTests p then
    match decodeActionDescription p.kappa pp with
    | none => false
    | some desc =>
      if sk.length = p.n + p.kappa + closedDecCoinCount M p then
        match decodeClosedCiphertext p desc.pointBits ciphertext with
        | none => false
        | some (.fresh (x, y)) =>
          let a := natOfBits ((sk.drop p.n).take p.kappa)
          let coins := sk.drop (p.n + p.kappa)
          closedDecFresh M p pp desc.order a (List.ofFn x) (List.ofFn y) coins
        | some (.evaluated bundle) =>
          let key : BinaryKey p.n := fun i => sk[i.val]?.getD false
          readLaneMajority key bundle
      else false
  else readClearBit ciphertext

end LevelledHE.P2

end
