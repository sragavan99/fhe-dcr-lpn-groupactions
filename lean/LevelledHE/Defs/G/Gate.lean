module

public import LevelledHE.Defs.G.GateExpansion
public import LevelledHE.Defs.G.Predicate

/-! # The rational gate polynomial in dictionary order -/

@[expose] public section

namespace LevelledHE.G

/-- The residue predicate for a particular bit of a lane table. -/
def Lane.predicate {p : Grid} (lane : Lane p) (k : Fin p.r) (t : Fin p.uBits) :
    ResiduePredicate p.b where
  prime := p.prime k
  weights := fun i => (lane.weights i).val
  test := fun y => (lane.tables k y).val.testBit t.val

/-- Lift a formal monomial by multiplying its predicates in their order in the gate expansion.
The initial constant is one half and the first lift uses `κ₁`. At step `i`, reduce the
integer numerators modulo `ϖ^κ_i` for the current predicate's prime `ϖ`. -/
def liftGateMonomial (p : Grid) (left right : Fin p.c → Lane p) (term : List (GateVariable p)) :
    MultilinearPolynomial ℚ :=
  let half : MultilinearPolynomial ℚ := (∅ : MultilinearPolynomial ℚ).insert 0 (1 / 2)
  (term.foldl (fun (i, polynomial) v =>
    let predicate := (gateLaneAt left right v.1).predicate v.2.1 v.2.2
    let exponent := p.kappa i
    let modulus : ℤ := (predicate.prime : ℤ) ^ exponent
    (i + 1, multiplyPredicateWith predicate exponent (· % modulus) polynomial)) (1, half)).2

/-- The `lem:g-gate` polynomial, with each coefficient reduced to `[0, 1)`. -/
def gatePolynomial (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) :
    MultilinearPolynomial ℚ :=
  (gateExpansion p F left right).foldl (fun sum term =>
    sum.add (fun a => a - (⌊a⌋ : ℤ)) (liftGateMonomial p left right term)) ∅

/-- The mask of a dictionary monomial. -/
def monomialMask {b : ℕ} (monomial : Finset (Fin b)) : ℕ :=
  (monomial.sort.map fun i => 2 ^ i.val).sum

/-- The Phase coefficients, with zero entries kept in the public order of action pairs. -/
def gateCoefficients (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) :
    Fin p.dictionaryList.length → ℚ :=
  let polynomial := gatePolynomial p F left right
  fun i => polynomial.getD (monomialMask (p.dictionaryList.get i)) 0

/-- Evaluate a coefficient vector on the actor's bits in the public dictionary order. -/
def dictionaryValue (p : Grid) (coefficients : Fin p.dictionaryList.length → ℚ) (actor : ℕ) : ℚ :=
  (List.ofFn fun i =>
    let mask := monomialMask (p.dictionaryList.get i)
    if mask &&& actor = mask then coefficients i else 0).sum

end LevelledHE.G
