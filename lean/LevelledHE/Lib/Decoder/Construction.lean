module

public import LevelledHE.Lib.Decoder.Arithmetic
public import CslibFrontier.Computability.Circuit.Balanced
public import CslibFrontier.Computability.Circuit.Pi

/-!
# The decoder's NAND circuit

A word includes the two constant wires. Each arithmetic node accepts two
such words, uses the constants from its left operand, and forwards them
with its output. This lets a balanced tree pass words without any copying
gates. The four stages are factor selection, multiplication, weighted
addition, and the disjunction of interval tests.
-/

@[expose] public section

namespace LevelledHE.Lib.Decoder

open Cslib.Circuits

/-- The adder family from part (a) of the addition lemma. -/
abbrev AdderFamily := (u : ℕ) → NandCircuit (u + u) (u + 1)

/-- The comparison family from part (b) of the addition lemma. -/
abbrev ComparisonFamily := (p : ℕ × ℕ) → NandCircuit p.1 1

/-- The multiplier family from the multiplication lemma. -/
abbrev MultiplierFamily := (u : ℕ) → NandCircuit (u + u) u

/-- Append the two constant values to a word of bits. -/
def withConstants {u : ℕ} (x : Fin u → Bool) : Fin (u + 2) → Bool :=
  Fin.append x ![false, true]

/-- An integer represented on a word of bits and the two constant wires. -/
def packedBits (u a : ℕ) : Fin (u + 2) → Bool :=
  withConstants (bitsOf u a)

/-- The input position of the given constant. -/
def constantWire (m : ℕ) (b : Bool) : Fin (m + 2) :=
  Fin.natAdd m (if b then 1 else 0)

/-- Route a public integer's bits and the two constants. -/
def constantWord (m u a : ℕ) : Circuit nandSignature (m + 2) (u + 2) :=
  Circuit.wiring nandSignature
    (Fin.addCases (fun j : Fin u => constantWire m (a.testBit j)) (Fin.natAdd m))

/-- Route one public integer's bits or zero, controlled by an input wire. -/
def weightedWord (m u : ℕ) (i : Fin m) (a : ℕ) :
    Circuit nandSignature (m + 2) (u + 2) :=
  Circuit.wiring nandSignature (Fin.addCases
    (fun j : Fin u => if a.testBit j then Fin.castAdd 2 i else constantWire m false)
    (Fin.natAdd m))

/-- The NAND of the two source wires. -/
def nandGate : Circuit nandSignature 2 1 := Circuit.oneGate NandOp.nand id

/-- Negate one input by a NAND with both arguments on that wire. -/
def notGate : Circuit nandSignature 1 1 := Circuit.oneGate NandOp.nand (fun _ => 0)

/-- Disjoin two input wires using three NANDs. -/
def orGate : Circuit nandSignature (1 + 1) 1 :=
  nandGate.comp ((notGate.comp (Circuit.wiring nandSignature (fun _ => 0))).append
    (notGate.comp (Circuit.wiring nandSignature (fun _ => 1))))

/-- Conjoin the first wire with the negation of the second. -/
def andNotGate : Circuit nandSignature (1 + 1) 1 :=
  notGate.comp (nandGate.comp ((Circuit.wiring nandSignature (fun _ => 0)).append
    (notGate.comp (Circuit.wiring nandSignature (fun _ => 1)))))

/-- Route the factor `a` if the input bit is set, and one otherwise.
A single negation serves its units bit. -/
def selectedWord (m u : ℕ) (i : Fin m) (a : ℕ) :
    Circuit nandSignature (m + 2) (u + 2) :=
  let prior := (Circuit.id nandSignature (m + 2)).append
    (notGate.comp (Circuit.wiring nandSignature (fun _ => Fin.castAdd 2 i)))
  let data := fun j : Fin u =>
    if (j : ℕ) = 0 then
      if a.testBit 0 then Fin.castAdd 1 (constantWire m true) else Fin.natAdd (m + 2) 0
    else if a.testBit j then Fin.castAdd 1 (Fin.castAdd 2 i)
    else Fin.castAdd 1 (constantWire m false)
  (Circuit.wiring nandSignature
    (Fin.addCases data (fun j => Fin.castAdd 1 (Fin.natAdd m j)))).comp prior

/-- Select the two blocks of data bits and take the constants from the first word. -/
def wordInputs (u : ℕ) : Fin (u + u + 2) → Fin ((u + 2) + (u + 2)) :=
  Fin.addCases
    (Fin.addCases (fun j => Fin.castAdd (u + 2) (Fin.castAdd 2 j))
      (fun j => Fin.natAdd (u + 2) (Fin.castAdd 2 j)))
    (fun j => Fin.castAdd (u + 2) (Fin.natAdd u j))

/-- Apply a binary word operation and forward the constants. -/
def packedOp {u : ℕ} (C : NandCircuit (u + u) u) :
    Circuit nandSignature ((u + 2) + (u + 2)) (u + 2) :=
  (C.comp (Circuit.wiring nandSignature (wordInputs u))).append
    (Circuit.wiring nandSignature (fun j => Fin.castAdd (u + 2) (Fin.natAdd u j)))

/-- Keep the low bits of the adder. -/
def lowAdder {u : ℕ} (A : NandCircuit (u + u) (u + 1)) : NandCircuit (u + u) u :=
  (Circuit.wiring nandSignature Fin.castSucc).comp A

/-- Multiply the selected factors by a balanced tree of multipliers. -/
def productCircuit (mult : MultiplierFamily) (t : ℕ) (c : List ℕ) :
    Circuit nandSignature (4 * t + 2) (paramΛ t + 2) :=
  Circuit.balanced (packedOp (mult (paramΛ t))) (constantWord (4 * t) (paramΛ t) 1)
    (List.ofFn fun i : Fin (4 * t) => selectedWord (4 * t) (paramΛ t) i (c.getD i 0))

/-- Sum the weighted rows by a balanced tree of adders. -/
def reductionCircuit (adder : AdderFamily) (t N : ℕ) :
    Circuit nandSignature (paramΛ t + 2) (reductionWidth t + 2) :=
  Circuit.balanced (packedOp (lowAdder (adder (reductionWidth t))))
    (constantWord (paramΛ t) (reductionWidth t) 0)
    (List.ofFn fun i : Fin (paramΛ t) =>
      weightedWord (paramΛ t) (reductionWidth t) i (residueWeight N i))

/-- The two comparisons for quotient `z`, combined into one acceptance bit. -/
def intervalCircuit (cmp : ComparisonFamily) (u N z : ℕ) : NandCircuit u 1 :=
  andNotGate.comp ((cmp (u, intervalLower N z)).append (cmp (u, intervalUpper N z)))

/-- Disjoin the interval tests by a balanced tree of OR gates. -/
def testCircuit (cmp : ComparisonFamily) (t N : ℕ) : NandCircuit (reductionWidth t) 1 :=
  Circuit.balanced orGate
    (Circuit.wiring nandSignature (fun _ => constantWire (reductionWidth t) false))
    (List.ofFn fun z : Fin (paramΛ t) => intervalCircuit cmp (reductionWidth t) N z)

/-- The uniform decoder generator constructed from the arithmetic generators. -/
def decoder (adder : AdderFamily) (mult : MultiplierFamily) (cmp : ComparisonFamily)
    (p : ℕ × ℕ × List ℕ) : NandCircuit (4 * p.1) 1 :=
  (testCircuit cmp p.1 p.2.1).comp
    ((reductionCircuit adder p.1 p.2.1).comp (productCircuit mult p.1 p.2.2))

end LevelledHE.Lib.Decoder

end
