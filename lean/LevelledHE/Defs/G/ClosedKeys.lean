module

public import LevelledHE.Defs.G.Family
public import LevelledHE.Defs.G.Lane
public import LevelledHE.Defs.G.Pairs
public import LevelledHE.Defs.P2.ClosedKeys
public import LevelledHE.Defs.P2.Scheme

/-! # The closed key and its classical algorithms -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Encoding Cslib.Probability

/-- Write the dictionary pairs by size and then lexicographically, using the canonical
point word on each component when the points are typed. -/
def closedPairTableWord {count : ℕ} {Point : Type} (encode : Point → List Bool)
    (pairs : Fin count → P2.PointPair Point) : List Bool :=
  (List.finRange count).flatMap fun i =>
    encode (pairs i).1 ++ encode (pairs i).2

/-- The public key `(pp, r, x, y)`. The description is framed so that the algorithms can
inspect it before reading any registers whose widths it determines. -/
def closedPublicKeyWord (pp tape : List Bool) (points : P2.PointPair (List Bool)) : List Bool :=
  delimit pp ++ tape ++ points.1 ++ points.2

/-- The evaluation key `(pp, x, y, pairs)` omits the saved tape. -/
def closedEvalKeyWord {count : ℕ} (pp : List Bool) (points : P2.PointPair (List Bool))
    (pairs : Fin count → P2.PointPair (List Bool)) : List Bool :=
  delimit pp ++ points.1 ++ points.2 ++ closedPairTableWord id pairs

/-- The secret key `(pp, r, a)` uses exactly `b` bits for the actor. -/
def closedSecretKeyWord (b : ℕ) (pp tape : List Bool) (actor : ℕ) : List Bool :=
  delimit pp ++ tape ++ writeBits b actor

/-- `def:g-closed-key`, paper-v3 g_cycle.tex at 42f397fa. Raw words retain the outputs of
the tape even when it is bad. The goodness predicate interprets the fields as points and a
group element of the sampled description. -/
structure ClosedKey (p : Params) where
  pp : List Bool
  tape : List Bool
  secret : ℕ
  points : P2.PointPair (List Bool)
  pairs : PairTable p.grid (List Bool)

/-- Publish the three words in the order public, evaluation, secret. A failed Setup gives
the same empty failure string for each key. -/
def closedKeyWords {p : Params} : Option (ClosedKey p) → P2.QuantumKeys
  | none => ⟨[], [], []⟩
  | some key => ⟨closedPublicKeyWord key.pp key.tape key.points,
      closedEvalKeyWord key.pp key.points key.pairs,
      closedSecretKeyWord p.b key.pp key.tape key.secret⟩

/-- Inspect the raw description at the requested bit length. The size tests concern the
description's fields and never query the point-encoding image. -/
def closedHeader (F : ActionFamily) (b : ℕ) (pp : List Bool) : Option DescriptionHeader := do
  let desc ← F.inspect pp
  if 2 ^ (b - 1) ≤ desc.order ∧ desc.order < 2 ^ b ∧ desc.baseWord.length = desc.pointBits then
    some desc
  else none

/-- Read the framed description and the remaining payload of a key. -/
def readClosedKey (F : ActionFamily) (b : ℕ) (word : List Bool) :
    Option (List Bool × DescriptionHeader × List Bool) := do
  let (pp, fields) ← P2.readFrame word
  let desc ← closedHeader F b pp
  pure (pp, desc, fields)

/-- Parse a public-key payload: the saved tape and two width-correct point words. -/
def decodeClosedPublicFields (width tapeBits : ℕ) (word : List Bool) :
    Option (List Bool × P2.RawPointPair width) := do
  if tapeBits > word.length then none else
    let points ← P2.decodePointPair width (word.drop tapeBits)
    pure (word.take tapeBits, points)

/-- Parse a secret-key payload: the saved tape followed by the encoded secret. -/
def decodeClosedSecretFields (b tapeBits : ℕ) (word : List Bool) : Option (List Bool × ℕ) :=
  if word.length = tapeBits + b then
    some (word.take tapeBits, natOfBits (word.drop tapeBits))
  else none

/-- The point fields of a shape-correct evaluation key. -/
structure ClosedEvalKey (count width : ℕ) where
  points : P2.RawPointPair width
  pairs : Fin count → P2.RawPointPair width

/-- Parse the origin and the translate followed by the ordered pairs. Each point is read
by its width alone. -/
def decodeClosedEvalFields (count width : ℕ) (word : List Bool) :
    Option (ClosedEvalKey count width) := do
  let points ← P2.decodePointPair width (word.take (2 * width))
  let tail := word.drop (2 * width)
  if tail.length = count * (2 * width) then
    some ⟨points, fun j =>
      let start := j.val * (2 * width)
      (fun i => tail[start + i.val]?.getD false, fun i => tail[start + width + i.val]?.getD false)⟩
  else none

/-- The two ciphertext tags, interpreted at the prescribed bundle and point widths. -/
inductive ClosedCiphertext (grid : Grid) (width : ℕ) where
  | fresh (pair : P2.RawPointPair width)
  | evaluated (bundle : List (Lane grid))

/-- Decode the tag and the corresponding fixed-width payload. A tag-one payload of the
right width is accepted with lane weights reduced modulo `Q`. Each prime used to index
the read tables divides `Q`, so all reads are preserved. The table fields already fit
because their range has size `U`, a power of two. -/
def decodeClosedCiphertext (grid : Grid) (count width : ℕ) :
    List Bool → Option (ClosedCiphertext grid width)
  | false :: word => .fresh <$> P2.decodePointPair width word
  | true :: word => .evaluated <$> decodeBundleOfWidth grid count word
  | [] => none

/-- The tagged word returned by Eval. -/
def closedBundleWord {grid : Grid} (bundle : List (Lane grid)) : List Bool :=
  true :: bundleWord bundle

/-- A failed evaluator returns a tagged bundle of zero lanes. -/
def closedEvalFallback (p : Params) : List Bool :=
  true :: List.replicate (p.nu * laneWidth p.grid) false

/-- The fixed evaluated length, including the tag. -/
def closedEvalWidth (p : Params) : ℕ := 1 + p.nu * laneWidth p.grid

/-- The hidden shift for raw words, with canonical preimages, is used to score keys and
ciphertexts. -/
def closedWordHasShift {b : ℕ} (D : GroupAction b) (pair : P2.PointPair (List Bool))
    (shift : D.Group) : Prop :=
  ∃ x : D.Point, pair.1 = D.pointWord x ∧ pair.2 = D.pointWord (D.act shift x)

/-- The good-key conditions of `def:g-closed-key`, with the same secret both in the
hidden shifts and in the plaintext monomials. -/
def ClosedKey.GoodFor {p : Params} (key : ClosedKey p) (F : ActionFamily)
    (D : GroupAction p.b) : Prop :=
  key.pp = D.pp ∧ F.ValidDescription D ∧ key.secret < D.order ∧ F.GoodTape D key.tape ∧
  closedWordHasShift D key.points (key.secret : D.Group) ∧
  ∀ j, closedWordHasShift D (key.pairs j) ((key.secret : D.Group) +
    (P2.bitNat (monomialBit key.secret (p.grid.dictionaryList.get j)) : D.Group))

/-- A good key has a valid interpretation at its sampled public description. -/
def ClosedKey.Good {p : Params} (key : ClosedKey p) (F : ActionFamily) : Prop :=
  ∃ D, key.GoodFor F D

/-- A good bundle has at least seven tenths of its lanes reading the bit at the same secret. -/
def closedGoodBundle {grid : Grid} (actor : ℕ) (bit : Bool) (bundle : List (Lane grid)) : Prop :=
  7 * bundle.length ≤ 10 * (bundle.filter fun lane => lane.read actor == bit).length

/-- A fresh ciphertext has hidden shift `a + bit`. A good evaluated ciphertext has the
prescribed number of lanes in their canonical format and a good bundle. -/
def ClosedKey.GoodCiphertext {p : Params} (key : ClosedKey p) (D : GroupAction p.b)
    (word : List Bool) (bit : Bool) : Prop :=
  match word with
  | false :: pairWord =>
    ∃ pair : P2.PointPair D.Point, pointPairWord D pair = pairWord ∧
      HasHiddenShift D pair ((key.secret : D.Group) + (P2.bitNat bit : D.Group))
  | true :: laneWord =>
    ∃ lanes, decodeBundle p.grid p.nu laneWord = some lanes ∧ closedGoodBundle key.secret bit lanes
  | [] => False

/-- The action of the circuit generated from the fixed tape, in the classical algorithms. -/
def closedTapeAction (b width : ℕ) (circuit : ReversibleCircuit) (actor : ℕ)
    (point : List Bool) : List Bool :=
  circuit.readTarget b width (writeBits b actor) point

/-- The two actions of fresh encryption or a dictionary pair share the same tape-fixed circuit. -/
def closedTapePair (b : ℕ) (desc : DescriptionHeader) (circuit : ReversibleCircuit)
    (points : P2.PointPair (List Bool)) (actor : ℕ) (bit : Bool) : P2.PointPair (List Bool) :=
  (closedTapeAction b desc.pointBits circuit actor points.1,
    closedTapeAction b desc.pointBits circuit ((actor + P2.bitNat bit) % desc.order) points.2)

/-- KeyGen samples one tape, builds `Coh` once, and uses its circuit for the origin,
the public translate and every dictionary pair. Exhausted actor draws return zero. -/
noncomputable def closedKeyGenWitness (F : ActionFamily) (p : Params) :
    ProbComp (Option (ClosedKey p)) := do
  let output ← F.setup p.b
  match output with
  | none => pure none
  | some pp =>
    match F.inspect pp with
    | none => pure none
    | some desc => do
      let tape ← BitString.sampleList desc.tapeBits
      let circuit := F.coh (pp, tape)
      let draw := drawActor p.b desc.order
      let originActor ← draw
      let origin := closedTapeAction p.b desc.pointBits circuit originActor desc.baseWord
      let secret ← draw
      let shifted := closedTapeAction p.b desc.pointBits circuit secret origin
      let points := (origin, shifted)
      let pairs ← OracleComp.pi fun j => do
        let actor ← draw
        pure (closedTapePair p.b desc circuit points actor
          (monomialBit secret (p.grid.dictionaryList.get j)))
      pure (some ⟨pp, tape, secret, points, pairs⟩)

/-- The published keys forget the key generation witness. -/
noncomputable def closedKeyGen (F : ActionFamily) (p : Params) : ProbComp P2.QuantumKeys :=
  closedKeyWords <$> closedKeyGenWitness F p

/-- Enc returns the empty failure word `[]` when the public key fails parsing.
Otherwise both actions use the public tape and the pair is tagged zero. -/
noncomputable def closedEnc (F : ActionFamily) (p : Params) (pk : List Bool) (bit : Bool) :
    ProbComp (List Bool) := do
  match readClosedKey F p.b pk with
  | none => pure []
  | some (pp, desc, fields) =>
    match decodeClosedPublicFields desc.pointBits desc.tapeBits fields with
    | none => pure []
    | some (tape, (x, y)) =>
      let actor ← drawActor p.b desc.order
      pure (P2.closedFreshWord <| closedTapePair p.b desc (F.coh (pp, tape))
        (List.ofFn x, List.ofFn y) actor bit)

/-- On a fresh pair `(w, w')`, Dec compares `w'` with `(𝔞 + 1) ⋆ w` using the
circuit generated from the secret key's tape. -/
def closedDecFresh (b : ℕ) (desc : DescriptionHeader) (circuit : ReversibleCircuit)
    (secret : ℕ) (pair : P2.RawPointPair desc.pointBits) : Bool :=
  closedTapeAction b desc.pointBits circuit ((secret + 1) % desc.order)
    (List.ofFn pair.1) == List.ofFn pair.2

/-- Dec is deterministic. It reads a canonical lane bundle by strict majority and uses
the secret key's saved tape for the test on a fresh pair. It returns `false` if parsing
the secret key or ciphertext fails, including a tag-one payload with an out-of-range
weight that Eval would reduce modulo `Q`. -/
def closedDec (F : ActionFamily) (p : Params) (sk word : List Bool) : Bool :=
  match readClosedKey F p.b sk with
  | none => false
  | some (pp, desc, fields) =>
    match decodeClosedSecretFields p.b desc.tapeBits fields, word with
    | some (tape, secret), false :: pair =>
      (P2.decodePointPair desc.pointBits pair).elim false
        (closedDecFresh p.b desc (F.coh (pp, tape)) secret)
    | some (_, secret), true :: lanes =>
      (decodeBundle p.grid p.nu lanes).elim false (readLaneMajority secret)
    | _, _ => false

end LevelledHE.G
