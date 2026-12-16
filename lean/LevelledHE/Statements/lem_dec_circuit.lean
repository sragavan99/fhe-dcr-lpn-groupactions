module

public import LevelledHE.Defs.AppCircuit

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits LevelledHE

/-- `lem:dec-circuit`, paper-v2 p1_levelled.tex at f8b6d4a6. For `t ≥ 64`, a modulus `N`,
and a list `c = (c₀, …, c_{4t-1})` of residues below `N²`, the function `dec` tests whether
`[∏_i c_i^{x_i}]_{N²}` lies in `[1 + N⌈N/4⌉, 1 + N⌊3N/4⌋]`.
(a) For `c_i = [c^{2^i}]_{N²}` of a unit `c` and the bits `x` of `D_N`, this is the decoded bit.
(b) `IsLaneCircuitGenerator` gives the two uniform generators. The NAND circuit takes the NAND
of two majorities of 33 decoders. The identity circuit computes one such majority. Both have
`4t` inputs, `Γ` levels, one top wire and at most `H` gates. Their generators take `t` in unary and
execute in time polynomial in its value on valid inputs. The identity generator takes the 33
lists it uses. The proof uses the gadgets in paper-v2 app_circuit.tex at f8b6d4a6. -/
def lem_dec_circuit : Prop :=
  (∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ c : ZMod (N ^ 2), IsUnit c →
    dec t N (List.ofFn fun i : Fin (4 * t) => (c ^ 2 ^ (i : ℕ)).val)
      (fun i => (decExpOne N).testBit i) = decodedBit N c) ∧
  ∃ nandGen identGen : ℕ × ℕ × List (List ℕ) → LeveledCircuit,
    IsLaneCircuitGenerator nandGen identGen

end LevelledHE.Statements

end
