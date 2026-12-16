module

public import LevelledHE.Defs.P2.Family
public import LevelledHE.Defs.P2.Primitives

/-! # The mathematical action and its public registers -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Probability P2

/-- The mathematical data for one public description of `def:g-action`, paper-v3
prelims.tex at 42f397fa. The cyclic group is identified with the additive residues using
its published generator. The prime order is part of the description. -/
structure GroupAction (b : ℕ) extends P2.GroupAction b where
  orderPrime : order.Prime

/-- The group draw in g_setup.tex at 42f397fa. Each proposal is uniform on the `b`-bit
words, the acceptance test is strict, and the cap is `b²`. -/
noncomputable def cappedActorSampler (b order : ℕ) : CappedSampler ℕ where
  attempt := fairNumber b
  good := (· < order)
  decGood := inferInstance
  cap := b ^ 2

/-- Draw an actor from the public order, returning zero on exhaustion. -/
noncomputable def drawActor (b order : ℕ) : ProbComp ℕ :=
  (·.getD 0) <$> (cappedActorSampler b order).run

/-- The Boolean monomial of the bits indexed by `I`, including the empty monomial `1`. -/
def monomialBit {b : ℕ} (a : ℕ) (I : Finset (Fin b)) : Bool :=
  decide (∀ i ∈ I, a.testBit i.val = true)

namespace GroupAction

variable {b : ℕ} (D : GroupAction b)

instance : NeZero D.order := ⟨D.orderPrime.ne_zero⟩
instance : Fintype D.Point := D.pointFintype
instance : Nonempty D.Point := ⟨D.basePoint⟩

/-- The additive cyclic group with generator `1`. -/
abbrev Group := ZMod D.order

/-- The fixed-width group register in least-significant-first order. -/
abbrev groupEncoding : D.Group ↪ QWord b := P2.groupEncoding D.orderUpper.le

/-- The canonical word of a group element. -/
abbrev groupWord (g : D.Group) : List Bool := D.toGroupAction.groupWord g

/-- The canonical word of a point. -/
abbrev pointWord (x : D.Point) : List Bool := D.toGroupAction.pointWord x

/-- The public description with order, point width, base point, and remaining description data. -/
abbrev pp : List Bool := D.toGroupAction.pp

/-- The mathematical inverse of the point encoding on its image. -/
noncomputable abbrev pointOfWord (w : List Bool) : Option D.Point := D.toGroupAction.pointOfWord w

/-- The capped sampler using the described order. -/
noncomputable abbrev groupSampler : CappedSampler ℕ := cappedActorSampler b D.order

/-- Draw an element of the group by the capped sampler, using zero on exhaustion. -/
noncomputable def drawGroup : ProbComp D.Group :=
  (fun a : ℕ => (a : D.Group)) <$> drawActor b D.order

/-- The hidden shift of an ordered pair translates its first point to its second. -/
def HasShift (c : D.Group) (x x' : D.Point) : Prop := D.act c x = x'

/-- The valid computational basis of the three action registers. The target is arbitrary. -/
abbrev coherentBasis : Set (QWord (b + D.pointBits + D.pointBits)) :=
  P2.coherentBasis D.orderUpper.le D.pointEncoding

/-- The XOR action of `lem:g-implement` over the encoded basis, with the identity extension
outside the valid group and point subspaces. -/
noncomputable abbrev coherentGate : Cslib.Quantum.Gate (b + D.pointBits + D.pointBits) :=
  P2.coherentActionGate D.orderUpper.le D.pointEncoding D.act

end GroupAction
end LevelledHE.G
