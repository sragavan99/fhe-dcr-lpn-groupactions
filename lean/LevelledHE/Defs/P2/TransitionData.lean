module

public import LevelledHE.Defs.Levelled
public import LevelledHE.Defs.LaneVotes
public import LevelledHE.Defs.P2.Family
public import LevelledHE.Defs.P2.Params
public import CslibFrontier.Languages.Probabilistic.Vector

/-!
# Public data for a transition

Paper-v2 p2_transition.tex at f625dadd, `def:p2-pairs`, `def:angle-table` and `def:p2-lane`.
Point and angle words are little-endian where they represent integers. Tables are written by
increasing digit position, digit value, replica and bit position, with coordinates before the row
label (`sec:p2-cycle-setup` and `cons:p2-closed`).
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Probability

/-- A binary LPN key, with one bit per coordinate. -/
abbrev BinaryKey (n : ℕ) := Fin n → Bool

/-- The product of the key coordinates in `I`, including the empty product `1`. -/
def monomialBit {n : ℕ} (s : BinaryKey n) (I : Finset (Fin n)) : Bool :=
  I.sort.all s

/-- Embed a bit into the group or angle arithmetic as the integer `0` or `1`. -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

/-- One fair bit for every LPN coordinate, in increasing coordinate order. -/
noncomputable def drawBinaryKey (n : ℕ) : ProbComp (BinaryKey n) :=
  OracleComp.replicateFin n (ProbComp.uniform Bool)

/-- A pair of points, or of names for points. -/
abbrev PointPair (X : Type) := X × X

/-- Words of the specified register width, as accepted by Eval on the ordinary branch. -/
abbrev RawPointPair (width : ℕ) := PointPair (Fin width → Bool)

/-- The dictionary-indexed list of pairs, with indices in the public dictionary order. -/
abbrev PairTable (p : Params) (X : Type) := Fin p.dictionaryList.length → PointPair X

/-- The hidden shift takes the first point to the second. -/
def HasHiddenShift {b : ℕ} (D : GroupAction b) (pair : PointPair D.Point) (shift : D.Group) : Prop :=
  D.act shift pair.1 = pair.2

/-- The action pair for a chosen actor and bit. An honest pair for a monomial uses `monomialBit`. -/
def actionPair {b : ℕ} (D : GroupAction b) (x₀ : D.Point) (a : D.Group)
    (bit : Bool) (actor : D.Group) : PointPair D.Point :=
  (D.act actor x₀, D.act (actor + a + (bitNat bit : D.Group)) x₀)

/-- Form the same hidden-shift pair from the public shift point and a known bit. -/
def actionPairFromPublic {b : ℕ} (D : GroupAction b) (x₀ shifted : D.Point)
    (bit : Bool) (actor : D.Group) : PointPair D.Point :=
  (D.act actor x₀, D.act (actor + (bitNat bit : D.Group)) shifted)

/-- The exact distribution in `def:p2-pairs`, with independent uniform actors for the dictionary. -/
noncomputable def sampleActionPairs (p : Params) {b : ℕ} (D : GroupAction b)
    (x₀ : D.Point) (a : D.Group) (s : BinaryKey p.n) : ProbComp (PairTable p D.Point) :=
  OracleComp.pi fun j => actionPair D x₀ a (monomialBit s (p.dictionaryList.get j)) <$>
    ProbComp.uniform D.Group

/-- The typed points' canonical words. -/
def encodePointPair {b : ℕ} (D : GroupAction b) (pair : PointPair D.Point) : RawPointPair D.pointBits :=
  (D.pointEncoding pair.1, D.pointEncoding pair.2)

/-- The two fixed-width point registers concatenated. -/
def rawPointPairWord {width : ℕ} (pair : RawPointPair width) : List Bool :=
  List.ofFn pair.1 ++ List.ofFn pair.2

/-- A typed pair written as a string of two canonical encodings. -/
def pointPairWord {b : ℕ} (D : GroupAction b) (pair : PointPair D.Point) : List Bool :=
  rawPointPairWord (encodePointPair D pair)

/-- Parse two equal-width words. Eval tests the format by length. -/
def decodePointPair (width : ℕ) (word : List Bool) : Option (RawPointPair width) :=
  if word.length = 2 * width then
    some (fun i => word[i.val]?.getD false, fun i => word[width + i.val]?.getD false)
  else none

/-- One binary LPN row, with direction followed by its label. -/
structure BinaryRow (n : ℕ) where
  a : BinaryKey n
  b : Bool

/-- The binary inner product. -/
def binaryDot {n : ℕ} (a s : BinaryKey n) : Bool :=
  (List.finRange n).foldl (fun bit j => bit ^^ (a j && s j)) false

/-- Remove the row's inner product, leaving the message bit XOR the row error. -/
def BinaryRow.recovered {n : ℕ} (row : BinaryRow n) (s : BinaryKey n) : Bool :=
  row.b ^^ binaryDot row.a s

/-- The encoding of a row as its `n` coordinates and then its label. -/
def BinaryRow.word {n : ℕ} (row : BinaryRow n) : List Bool := List.ofFn row.a ++ [row.b]

/-- The rows of a table record, indexed by the digits of an angle from low to high. -/
abbrev AngleRecord (p : Params) := Fin p.qBits → BinaryRow p.n

/-- A public angle table indexed by digit position, digit value, replica and bit position. -/
abbrev AngleTable (p : Params) := Fin p.d → Fin (2 ^ p.w) → Fin p.c → AngleRecord p

/-- The privately retained output of a table draw, including the integer before reduction modulo
`q` for each replica. It determines the rounding errors and, with the LPN key, the corrupt rows. -/
structure AngleTableSample (p : Params) where
  table : AngleTable p
  rounding : Fin p.d → Fin (2 ^ p.w) → Fin p.c → ℕ

/-- The numerator `qy·2^(wi) a` of the desired angle in units of `1/q`, with `a` the group
representative. -/
def angleNumeratorNat (p : Params) (actor : ℕ) (i : Fin p.d) (y : Fin (2 ^ p.w)) : ℕ :=
  p.q * y.val * 2 ^ (p.w * i.val) * actor

/-- The same numerator on the canonical group representative, with denominator `|G|`. -/
def angleNumerator (p : Params) {b : ℕ} (D : GroupAction b) (a : D.Group)
    (i : Fin p.d) (y : Fin (2 ^ p.w)) : ℕ :=
  angleNumeratorNat p a.val i y

/-- The unreduced stochastic rounding on integer representatives. -/
def roundAngleNat (p : Params) (order actor : ℕ)
    (i : Fin p.d) (y : Fin (2 ^ p.w)) (draw : ℕ) : ℕ :=
  let numerator := angleNumeratorNat p actor i y
  numerator / order + bitNat (decide (draw < numerator % order))

/-- The unreduced stochastic rounding, driven by an integer draw in `[0, |G|)`. -/
def roundAngle (p : Params) {b : ℕ} (D : GroupAction b) (a : D.Group)
    (i : Fin p.d) (y : Fin (2 ^ p.w)) (draw : D.Group) : ℕ :=
  roundAngleNat p D.order a.val i y draw.val

/-- The signed rounding error computed before reducing the rounded value modulo the grid. -/
noncomputable def angleRoundingError (p : Params) {b : ℕ} (D : GroupAction b) (a : D.Group)
    (i : Fin p.d) (y : Fin (2 ^ p.w)) (rounded : ℕ) : ℝ :=
  (rounded : ℝ) - (angleNumerator p D a i y : ℝ) / (D.order : ℝ)

/-- The independent row error, which is `1` exactly when all `noiseBits` fair bits are `1`. -/
noncomputable def drawRowError (p : Params) : ProbComp Bool :=
  (fun bits : List Bool => bits.all id) <$> BitString.sampleList p.noiseBits

/-- Draw a table using the supplied rounding sampler, with a fresh draw and fresh rows for each
replica. Direction vectors and row errors are independent between rows and from the roundings. -/
noncomputable def sampleAngleTableWithNatDraw (p : Params) (order : ℕ)
    (draw : ProbComp ℕ) (actor : ℕ) (s : BinaryKey p.n) : ProbComp (AngleTableSample p) := do
  let samples ← OracleComp.pi fun i : Fin p.d =>
    OracleComp.pi fun y : Fin (2 ^ p.w) =>
      OracleComp.pi fun _ : Fin p.c => do
        let rounded := roundAngleNat p order actor i y (← draw)
        let rows ← OracleComp.pi fun k : Fin p.qBits => do
          let direction ← drawBinaryKey p.n
          let error ← drawRowError p
          pure ({ a := direction, b := binaryDot direction s ^^ (rounded % p.q).testBit k ^^ error }
            : BinaryRow p.n)
        pure (rounded, rows)
  pure ⟨fun i y u => (samples i y u).2, fun i y u => (samples i y u).1⟩

/-- The same sampler for a typed group description, reading the representative of each draw. -/
noncomputable def sampleAngleTableWithDraw (p : Params) {b : ℕ} (D : GroupAction b)
    (draw : ProbComp D.Group) (a : D.Group) (s : BinaryKey p.n) : ProbComp (AngleTableSample p) :=
  sampleAngleTableWithNatDraw p D.order (ZMod.val <$> draw) a.val s

/-- The ideal angle-table sampler in `def:angle-table`. -/
noncomputable def sampleAngleTableExact (p : Params) {b : ℕ} (D : GroupAction b)
    (a : D.Group) (s : BinaryKey p.n) : ProbComp (AngleTableSample p) :=
  sampleAngleTableWithDraw p D (ProbComp.uniform D.Group) a s

/-- The generator's angle-table sampler in `cons:p2-levelled` and `cons:p2-closed`. On cap
exhaustion the rounding draw is zero, as for the other capped group draws. -/
noncomputable def sampleAngleTable (p : Params) {b : ℕ} (D : GroupAction b)
    (a : D.Group) (s : BinaryKey p.n) : ProbComp (AngleTableSample p) :=
  sampleAngleTableWithDraw p D (D.drawGroup p.actPrecision) a s

/-- The uniform-row comparison table used in the LPN hybrids. -/
noncomputable def sampleUniformAngleTable (p : Params) : ProbComp (AngleTable p) :=
  OracleComp.pi fun _ : Fin p.d => OracleComp.pi fun _ : Fin (2 ^ p.w) =>
    OracleComp.pi fun _ : Fin p.c => OracleComp.pi fun _ : Fin p.qBits => do
      pure ⟨← drawBinaryKey p.n, ← ProbComp.uniform Bool⟩

/-- A record written in increasing row-bit order. -/
def angleRecordWord {p : Params} (record : AngleRecord p) : List Bool :=
  (List.ofFn fun k => (record k).word).flatten

/-- A table written in the lexicographic order of `(i, y, u)`. -/
def angleTableWord {p : Params} (table : AngleTable p) : List Bool :=
  (List.finRange p.d).flatMap fun i =>
    (List.finRange (2 ^ p.w)).flatMap fun y =>
      (List.finRange p.c).flatMap fun u => angleRecordWord (table i y u)

/-- Read a record at the given bit offset in a checked lane or table string. -/
def readRecordAt (p : Params) (word : List Bool) (start : ℕ) : AngleRecord p :=
  fun k =>
    let offset := start + k.val * (p.n + 1)
    ⟨fun j => word[offset + j.val]?.getD false, word[offset + p.n]?.getD false⟩

/-- Parse an angle table of the expected width. -/
def decodeAngleTable (p : Params) (word : List Bool) : Option (AngleTable p) :=
  if word.length = p.tableRows * (p.n + 1) then
    some fun i y u =>
      let recordIndex := (i.val * 2 ^ p.w + y.val) * p.c + u.val
      readRecordAt p word (recordIndex * p.qBits * (p.n + 1))
  else none

/-- The lane in `def:p2-lane`, with its grid angle, outcome and one record per digit. -/
structure Lane (p : Params) where
  theta : Fin p.q
  outcome : Bool
  records : Fin p.d → AngleRecord p

/-- The recovered bits in digit-position and bit-position order. -/
def Lane.recoveredBits {p : Params} (lane : Lane p) (s : BinaryKey p.n)
    (i : Fin p.d) (k : Fin p.qBits) : Bool :=
  (lane.records i k).recovered s

/-- The sum of the integer values of the recovered records. -/
def Lane.recoveredValue {p : Params} (lane : Lane p) (s : BinaryKey p.n) : ℕ :=
  ∑ i : Fin p.d, ∑ k : Fin p.qBits, 2 ^ k.val * bitNat (lane.recoveredBits s i k)

/-- The most significant bit on a grid of size `q`, evaluated at an integer modulo `q`. -/
def wordMSB (q : ℕ) (z : ℤ) : Bool := decide (q / 2 ≤ res z q)

/-- The paper's correction bit for the measurement outcome on the given grid. -/
def readCorrection (q θ : ℕ) (γ : ℤ) : Bool :=
  wordMSB q ((q / 4 : ℕ) - (θ : ℤ) + γ)

/-- The lane read under its LPN key. -/
def Lane.read {p : Params} (lane : Lane p) (s : BinaryKey p.n) : Bool :=
  lane.outcome ^^ readCorrection p.q lane.theta.val (lane.recoveredValue s)

/-- A bundle is good when at least seven tenths of its lanes read the bit. -/
def GoodBundle {p : Params} (s : BinaryKey p.n) (bit : Bool) (bundle : List (Lane p)) : Prop :=
  LaneVotes.IsGood (7 / 10) (fun lane b => lane.read s = b) bit bundle

/-- A lane has the angle, outcome and the records in increasing digit order. -/
def Lane.word {p : Params} (lane : Lane p) : List Bool :=
  writeBits p.qBits lane.theta.val ++ [lane.outcome] ++
    (List.ofFn fun i => angleRecordWord (lane.records i)).flatten

/-- The number of bits occupied by a lane. -/
def laneWidth (p : Params) : ℕ := 1 + (1 + p.d * (p.n + 1)) * p.qBits

/-- Parse a lane of the expected width. The angle is in the power-of-two grid. -/
def decodeLane (p : Params) (word : List Bool) : Option (Lane p) :=
  if word.length = laneWidth p then
    some {
      theta := ⟨natOfBits (word.take p.qBits) % p.q, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      outcome := word[p.qBits]?.getD false
      records := fun i => readRecordAt p word (p.qBits + 1 + i.val * p.qBits * (p.n + 1)) }
  else none

/-- Write the lanes of a bundle in order. -/
def bundleWord {p : Params} (bundle : List (Lane p)) : List Bool := bundle.flatMap Lane.word

/-- Parse the prescribed number of consecutive fixed-width lanes. -/
def decodeBundle (p : Params) (count : ℕ) (word : List Bool) : Option (List (Lane p)) :=
  if word.length = count * laneWidth p then
    (List.range count).mapM fun i => decodeLane p ((word.drop (i * laneWidth p)).take (laneWidth p))
  else none

/-- The default lane, with zero angle and outcome and the first replica of each zero digit. -/
def defaultLane {p : Params} (table : AngleTable p) : Lane p where
  theta := ⟨0, Nat.pow_pos (by decide)⟩
  outcome := false
  records := fun i => table i ⟨0, Nat.pow_pos (by decide)⟩ ⟨0, Nat.pow_pos (by decide)⟩

end LevelledHE.P2

end
