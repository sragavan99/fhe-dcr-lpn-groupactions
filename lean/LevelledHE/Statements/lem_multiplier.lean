module

public import LevelledHE.Defs.AppCircuit

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits LevelledHE Turing.MultiTapeTM

/-- `lem:multiplier`, paper-v2 app_circuit.tex at f8b6d4a6. For `u ≥ 8`, the multiplication
gadget outputs the low `u` bits of the product of two `u`-bit numbers. Its gate count is at most
`4u³` and depth at most `2 + ⌈log u⌉(2⌈log u⌉ + 6)`. The uniform generator (L12′) takes `u` in
unary and produces the encoded multi-output NAND gadget in polynomial time. Gadget circuits have
two fixed constant wires, and the bits are least significant first. -/
def lem_multiplier : Prop :=
  ∃ mult : (u : ℕ) → NandCircuit (u + u) u,
    ComputableInPolyTime
      (fun u => (⟨u, u + u + 2, mult u⟩ : Σ k, Σ n, Circuit nandSignature n k))
      encUnary encNandCircuitMulti ∧
    ∀ u : ℕ, 8 ≤ u →
      (mult u).size ≤ 4 * u ^ 3 ∧ (mult u).depth ≤ 2 + Nat.clog 2 u * (2 * Nat.clog 2 u + 6) ∧
      ∀ ξ ζ : ℕ, ξ < 2 ^ u → ζ < 2 ^ u →
        (mult u).eval (Fin.append (bitsOf u ξ) (bitsOf u ζ)) = bitsOf u (ξ * ζ % 2 ^ u)

end LevelledHE.Statements

end
