module

public import LevelledHE.Defs.AppCircuit

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits Cslib.Encoding LevelledHE Turing.MultiTapeTM

/-- `lem:adder`, paper-v2 app_circuit.tex at f8b6d4a6. For `u ≥ 1`, the addition gadget
outputs the `u + 1` bits of the sum of two `u`-bit numbers. The comparison gadget outputs
`[ξ ≥ ϖ]` for a `u`-bit number `ξ` and a threshold `1 ≤ ϖ ≤ 2^u`. Each has gate count at most
`3u² + 10u` and depth at most `2⌈log u⌉ + 6`.

Each part provides a uniform polynomial-time generator (L12′) with `u` in unary and the
threshold in binary. This form gives the gates needed to build the decoder and multiplier
uniformly. Gadget circuits have two fixed constant wires, and the bits are least significant
first. -/
def lem_adder : Prop :=
  (∃ adder : (u : ℕ) → NandCircuit (u + u) (u + 1),
    ComputableInPolyTime
      (fun u => (⟨u + 1, u + u + 2, adder u⟩ : Σ k, Σ n, Circuit nandSignature n k))
      encUnary encNandCircuitMulti ∧
    ∀ u : ℕ, 1 ≤ u →
      (adder u).size ≤ 3 * u ^ 2 + 10 * u ∧ (adder u).depth ≤ 2 * Nat.clog 2 u + 6 ∧
      ∀ ξ ζ : ℕ, ξ < 2 ^ u → ζ < 2 ^ u →
        (adder u).eval (Fin.append (bitsOf u ξ) (bitsOf u ζ)) = bitsOf (u + 1) (ξ + ζ)) ∧
  ∃ cmp : (p : ℕ × ℕ) → NandCircuit p.1 1,
    ComputableInPolyTime (fun p => (⟨p.1 + 2, cmp p⟩ : Σ n, Circuit nandSignature n 1))
      (encProd encUnary encNat) encNandCircuit ∧
    ∀ u ϖ : ℕ, 1 ≤ u → 1 ≤ ϖ → ϖ ≤ 2 ^ u →
      (cmp (u, ϖ)).size ≤ 3 * u ^ 2 + 10 * u ∧ (cmp (u, ϖ)).depth ≤ 2 * Nat.clog 2 u + 6 ∧
      ∀ ξ : ℕ, ξ < 2 ^ u → (cmp (u, ϖ)).eval (bitsOf u ξ) 0 = decide (ϖ ≤ ξ)

end LevelledHE.Statements

end
