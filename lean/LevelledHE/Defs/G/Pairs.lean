module

public import LevelledHE.Defs.G.Action
public import LevelledHE.Defs.G.Params
public import LevelledHE.Defs.P2.TransitionData

/-! # Action pairs and their public encodings -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Probability

/-- The action pairs in the public order of the monomial dictionary. -/
abbrev PairTable (grid : Grid) (X : Type) := Fin grid.dictionaryList.length → P2.PointPair X

/-- A pair has hidden shift `c` when `c` translates its first point to its second. -/
abbrev HasHiddenShift {b : ℕ} (D : GroupAction b) (pair : P2.PointPair D.Point) (c : D.Group) : Prop :=
  D.HasShift c pair.1 pair.2

/-- The public construction of a pair from an origin, its translate, a bit, and an actor. -/
abbrev actionPairFromPublic {b : ℕ} (D : GroupAction b) (x y : D.Point)
    (bit : Bool) (actor : D.Group) : P2.PointPair D.Point :=
  P2.actionPairFromPublic D.toGroupAction x y bit actor

/-- The pair of a bit under `a` at the origin `x`, for the specified actor. -/
def actionPair {b : ℕ} (D : GroupAction b) (x : D.Point) (a : D.Group)
    (bit : Bool) (actor : D.Group) : P2.PointPair D.Point :=
  actionPairFromPublic D x (D.act a x) bit actor

/-- Draw an independent uniform actor for every position of an ordered dictionary. -/
noncomputable def sampleActionPairsInOrder {b m : ℕ} (D : GroupAction b)
    (dictionary : Fin m → Finset (Fin b)) (x : D.Point) (a old : D.Group) :
    ProbComp (Fin m → P2.PointPair D.Point) :=
  OracleComp.pi fun j =>
    actionPair D x a (monomialBit old.val (dictionary j)) <$> ProbComp.uniform D.Group

/-- `def:g-pairs`, paper-v3 g_transition.tex at 42f397fa. Each dictionary entry uses the
corresponding monomial in the bits of `old`, with its own independent uniform actor. -/
noncomputable def sampleActionPairs {b : ℕ} (D : GroupAction b) (grid : Grid) (h : grid.b = b)
    (x : D.Point) (a old : D.Group) : ProbComp (PairTable grid D.Point) :=
  sampleActionPairsInOrder D (fun j => h ▸ grid.dictionaryList.get j) x a old

/-- The canonical pair of fixed-width point registers. -/
abbrev encodePointPair {b : ℕ} (D : GroupAction b) (pair : P2.PointPair D.Point) :
    P2.RawPointPair D.pointBits := P2.encodePointPair D.toGroupAction pair

/-- Write the first point's word followed by the second point's word. The matching parser is
`P2.decodePointPair`, which checks the length of the word. -/
abbrev pointPairWord {b : ℕ} (D : GroupAction b) (pair : P2.PointPair D.Point) : List Bool :=
  P2.pointPairWord D.toGroupAction pair

end LevelledHE.G
