module

public import LevelledHE.Defs.G.Lane
public import Mathlib.Algebra.Polynomial.Coeff

/-! # The top bit and the gate polynomial over the two-element field -/

@[expose] public section

namespace LevelledHE.G

/-- The coefficient of `Z^(U/2)` in the product in `lem:g-binary` for `U = 2^bits`. -/
noncomputable def binaryTopPolynomial (K : Type) [Fintype K] (bits offset : ℕ) :
    MvPolynomial (K × Fin bits) (ZMod 2) :=
  let product : Polynomial (MvPolynomial (K × Fin bits) (ZMod 2)) :=
    (1 + Polynomial.X) ^ offset *
      ∏ k : K, ∏ t : Fin bits,
        (1 + Polynomial.C (MvPolynomial.X (k, t)) * Polynomial.X ^ (2 ^ t.val))
  product.coeff ((2 ^ bits) / 2)

/-- One occurrence of a formal table bit. The position distinguishes repetitions of a lane. -/
abbrev GateVariable (p : Grid) :=
  (Bool × Fin p.c) × Fin p.r × Fin p.uBits

/-- The bit indices in operand, lane, prime and table-digit order. -/
def gateVariables (p : Grid) : List (GateVariable p) :=
  [false, true].flatMap fun side =>
    (List.finRange p.c).flatMap fun j =>
      (List.finRange p.r).flatMap fun k =>
        (List.finRange p.uBits).map fun t => ((side, j), k, t)

/-- The bit position of a formal variable in an assignment mask. -/
def GateVariable.index {p : Grid} (v : GateVariable p) : ℕ :=
  ((P2.bitNat v.1.1 * p.c + v.1.2.val) * p.r + v.2.1.val) * p.uBits + v.2.2.val

/-- The selected lane at one of the two operands and its vote position. -/
def gateLaneAt {p : Grid} (left right : Fin p.c → Lane p) (pos : Bool × Fin p.c) : Lane p :=
  if pos.1 then right pos.2 else left pos.2

/-- The value of a formal bit at the actor, obtained from the lane's residue table. -/
def gateVariableValue {p : Grid} (left right : Fin p.c → Lane p) (actor : ℕ)
    (v : GateVariable p) : Bool :=
  ((gateLaneAt left right v.1).tableValue actor v.2.1).val.testBit v.2.2.val

/-- The gate applied to the two operand majorities under the actor. -/
def gateRead {p : Grid} (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p)
    (actor : ℕ) : Bool :=
  F (readLaneMajority actor (List.ofFn left)) (readLaneMajority actor (List.ofFn right))

/-- Evaluate the substituted gate with independent bits for the table values. -/
def gateFormalRead {p : Grid} (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p)
    (assign : GateVariable p → Bool) : Bool :=
  let vote := fun side => majorityBit (List.ofFn fun j : Fin p.c =>
    let lane := gateLaneAt left right (side, j)
    let sum := (List.ofFn fun k : Fin p.r =>
      (List.ofFn fun t : Fin p.uBits => 2 ^ t.val * P2.bitNat (assign ((side, j), k, t))).sum).sum
    lane.outcome ^^ gridMSB p.U (laneOffset p.U lane.theta + sum))
  F (vote false) (vote true)

/-- The subset Möbius transform in characteristic two. One pass per bit adds the value
at the mask with that bit removed to each mask containing it. -/
def binaryMobius (bits : ℕ) (truth : ℕ → Bool) : Array Bool :=
  let initial := Array.ofFn fun i : Fin (2 ^ bits) => truth i.val
  (List.range bits).foldl (fun table t =>
    let weight := 2 ^ t
    Array.ofFn fun i : Fin (2 ^ bits) =>
      let old := table[i.val]?.getD false
      if i.val.testBit t then old ^^ table[i.val - weight]?.getD false else old) initial

/-- The nonzero monomials of the explicit polynomial of `lem:g-expand`, in increasing
mask order. Each monomial lists its distinct formal variables in index order. -/
def gateExpansion (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) :
    List (List (GateVariable p)) :=
  let coefficients := binaryMobius p.W fun mask =>
    gateFormalRead F left right (fun v => mask.testBit v.index)
  let coordinates := gateVariables p
  (List.range (2 ^ p.W)).filterMap fun mask =>
    if coefficients[mask]?.getD false then some (coordinates.filter fun v => mask.testBit v.index)
    else none

end LevelledHE.G
