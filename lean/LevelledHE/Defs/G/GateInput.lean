module

public import LevelledHE.Defs.G.Gate

/-! # Input and output encodings for the two gate algorithms -/

@[expose] public section

namespace LevelledHE.G

open Cslib.Encoding

/-- The four gate outputs in lexicographic order of the two inputs. -/
def gateTruthTable (F : Bool → Bool → Bool) : List Bool :=
  [F false false, F false true, F true false, F true true]

/-- The bit length, truth table and two bundles of selected lanes. -/
abbrev GateInput := ℕ × List Bool × List Bool × List Bool

/-- The framed machine input for computing the rational coefficients. -/
def encGateInput : GateInput ↪ List Bool :=
  encProd encNat (encProd encBits (encProd encBits encBits))

/-- Encode a well-formed gate input without discarding any lane data. -/
def gateInput (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) : GateInput :=
  (p.b, gateTruthTable F, bundleWord (List.ofFn left), bundleWord (List.ofFn right))

/-- The word-RAM input for the Boolean expansion. Parameters and the lane width precede
the truth table and the full selected lane words, with one bit per word. -/
def gateExpansionInput (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) :
    List ℕ :=
  [p.c, p.r, p.uBits, laneWidth p] ++
    ((gateTruthTable F) ++ bundleWord (List.ofFn left) ++ bundleWord (List.ofFn right)).map P2.bitNat

/-- Write the variables of one gate monomial as a mask in the public formal variable order. -/
def gateMonomialMask {p : Grid} (term : List (GateVariable p)) : ℕ :=
  (term.map fun v => 2 ^ v.index).sum

end LevelledHE.G
