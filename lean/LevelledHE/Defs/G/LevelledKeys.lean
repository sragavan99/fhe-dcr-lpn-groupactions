module

public import LevelledHE.Defs.G.Pairs
public import LevelledHE.Defs.G.LevelledCircuit

/-! # The key layout and classical draws of `cons:g-levelled` -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Encoding Cslib.Probability

/-- The public origins and their translates, and the dictionary pairs of each transition.
At index `i : Fin L` a transition targets level `i.succ` from level `i.castSucc`. -/
structure LevelledKeyData (L J : ℕ) (X : Type) where
  levels : Fin (L + 1) → P2.PointPair X
  pairs : Fin L → Fin J → P2.PointPair X

/-- The public key `(pp, x₀, y₀)`. -/
def levelledPublicKeyWord {X : Type} (pp : List Bool) (encode : X → List Bool)
    (points : P2.PointPair X) : List Bool :=
  delimit pp ++ encode points.1 ++ encode points.2

/-- The evaluation key, with the description and depth framed before its fixed-width point
words. Both sections are in increasing level order and the pairs are in dictionary order. -/
def levelledEvalKeyWord {L J : ℕ} {X : Type} (pp : List Bool) (encode : X → List Bool)
    (key : LevelledKeyData L J X) : List Bool :=
  delimit pp ++ delimit (encNat L) ++
    (List.finRange (L + 1)).flatMap (fun i => encode (key.levels i).1 ++ encode (key.levels i).2) ++
    (List.finRange L).flatMap fun i =>
      (List.finRange J).flatMap fun j => encode (key.pairs i j).1 ++ encode (key.pairs i j).2

/-- The actual key words erase all private actors except the last level's secret. -/
def levelledKeyWords {L J : ℕ} {X : Type} (b : ℕ) (pp : List Bool) (encode : X → List Bool)
    (key : LevelledKeyData L J X) (lastSecret : ℕ) : P2.QuantumKeys :=
  ⟨levelledPublicKeyWord pp encode (key.levels 0), levelledEvalKeyWord pp encode key,
    writeBits b lastSecret⟩

/-- The sampler failure branch. The empty word represents `⊥` for the public keys and fresh
ciphertexts. The secret key on failure retains its prescribed bit length. -/
def levelledFailureKeys (b : ℕ) : P2.QuantumKeys :=
  ⟨[], [], List.replicate b false⟩

/-- The known fields obtained from a formatted public key. The frame uses canonical order and
width words, an order in `[2^(b-1), 2^b)`, and a base word of the declared width. The width
must be positive and the payload must contain exactly two point words. The test on the
point words checks their lengths alone (L60, reading 4). -/
def readLevelledPublicKey (b : ℕ) (word : List Bool) :
    Option (List Bool × P2.RawActionDescription × P2.PointPair (List Bool)) := do
  let (pp, payload) ← P2.readFrame word
  let desc ← P2.decodeActionDescription b pp
  if 0 < desc.pointBits ∧ payload.length = 2 * desc.pointBits then
    some (pp, desc, payload.take desc.pointBits, payload.drop desc.pointBits)
  else none

/-- The shape-checked evaluation key. The registers are arbitrary words of the declared width. -/
structure RawLevelledKey (J : ℕ) where
  pp : List Bool
  description : P2.RawActionDescription
  depth : ℕ
  data : LevelledKeyData depth J (Fin description.pointBits → Bool)

/-- The evaluation key uses the same framed order, width and base-word checks as the public
key. The depth frame also requires the canonical `encNat L`, and the payload must have exactly
`2 * width * (L + 1 + L * J)` bits at positive point width (L60, reading 4). -/
def readLevelledEvalKey (b J : ℕ) (word : List Bool) : Option (RawLevelledKey J) := do
  let (pp, rest) ← P2.readFrame word
  let desc ← P2.decodeActionDescription b pp
  let (depthWord, payload) ← P2.readFrame rest
  let L := natOfBits depthWord
  let width := desc.pointBits
  if encNat L = depthWord ∧ 0 < width ∧ payload.length = 2 * width * (L + 1 + L * J) then
    let pair := fun (i : ℕ) =>
      let start := 2 * width * i
      (fun k : Fin width => payload[start + k.val]?.getD false,
        fun k : Fin width => payload[start + width + k.val]?.getD false)
    some ⟨pp, desc, L, ⟨fun i => pair i.val, fun i j => pair (L + 1 + i.val * J + j.val)⟩⟩
  else none

/-- The exact and capped laws use the same points-and-pairs sampler. Its draw returns an
integer actor in the group range, and its action accepts an arbitrary word in the capped law. -/
structure LevelledActions (X : Type) where
  order : ℕ
  basePoint : X
  draw : ProbComp ℕ
  act : ℕ → X → ProbComp X

namespace LevelledActions

variable {X : Type} (M : LevelledActions X)

/-- Draw a point by acting on the base point with an independently drawn group element. -/
noncomputable def point : ProbComp X := do
  let actor ← M.draw
  M.act actor M.basePoint

/-- Draw one level's secret, its uniform origin, and the translate of that origin. -/
noncomputable def level : ProbComp (ℕ × P2.PointPair X) := do
  let a ← M.draw
  let x ← M.point
  let y ← M.act a x
  pure (a, x, y)

/-- The common rule for Enc and each dictionary pair, using one actor and separate action
calls. The bit is added to the actor of the action on the public translate. -/
noncomputable def pair (xy : P2.PointPair X) (bit : Bool) : ProbComp (P2.PointPair X) := do
  let actor ← M.draw
  let first ← M.act actor xy.1
  let second ← M.act ((actor + P2.bitNat bit) % M.order) xy.2
  pure (first, second)

/-- The ideal sampler after Setup, replacing group draws and actions by their exact versions. -/
noncomputable def exact {b : ℕ} (D : GroupAction b) : LevelledActions D.Point where
  order := D.order
  basePoint := D.basePoint
  draw := (fun a : D.Group => a.val) <$> ProbComp.uniform D.Group
  act := fun actor x => pure (D.act (actor : D.Group) x)

end LevelledActions

/-- After Setup has succeeded, draw all levels and then each transition's dictionary pairs.
The retained actors are erased by `levelledKeyWords`. -/
noncomputable def sampleLevelledKey {X : Type} (p : Grid) (L : ℕ) (M : LevelledActions X) :
    ProbComp ((Fin (L + 1) → ℕ) × LevelledKeyData L p.dictionaryList.length X) := do
  let levels ← OracleComp.replicateFin (L + 1) M.level
  let pairs ← OracleComp.pi fun i : Fin L =>
    OracleComp.pi fun j : Fin p.dictionaryList.length =>
      M.pair (levels i.succ).2 (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j))
  pure (fun i => (levels i).1, ⟨fun i => (levels i).2, pairs⟩)

/-- The well-formed key of the correctness setting, specifying all hidden shifts. Its secrets
and points are mathematical objects used by the proof and do not enter the raw format tests. -/
structure WellFormedLevelledKey (p : Params) (L : ℕ) (D : GroupAction p.b) where
  secrets : Fin (L + 1) → D.Group
  data : LevelledKeyData L p.dictionaryList.length D.Point
  translated : ∀ i, D.HasShift (secrets i) (data.levels i).1 (data.levels i).2
  pairShifts : ∀ i j,
    let bit := monomialBit (secrets i.castSucc).val (p.dictionaryList.get j)
    HasHiddenShift D (data.pairs i j) (secrets i.succ + (P2.bitNat bit : D.Group))

/-- The formatted key words of the fixed well-formed key. -/
def WellFormedLevelledKey.words {p : Params} {L : ℕ} {D : GroupAction p.b}
    (key : WellFormedLevelledKey p L D) : P2.QuantumKeys :=
  levelledKeyWords p.b D.pp D.pointWord key.data (key.secrets (Fin.last L)).val

end LevelledHE.G
