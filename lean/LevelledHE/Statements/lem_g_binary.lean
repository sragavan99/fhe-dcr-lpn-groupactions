module

public import LevelledHE.Defs.G.GateExpansion

@[expose] public section

namespace LevelledHE.Statements

open G

/-- `lem:g-binary`, paper-v3 g_read.tex at 42f397fa. For the power of two `U = 2^bits`,
the designated coefficient `𝒥` of the product has degree at most `U/2` and evaluates to the
top bit of the offset and the weighted Boolean variables. -/
def lem_g_binary : Prop :=
  ∀ (K : Type) [Fintype K] (bits offset : ℕ), 1 ≤ bits → offset < 2 ^ bits →
    let U := 2 ^ bits
    let top := binaryTopPolynomial K bits offset
    top.totalDegree ≤ U / 2 ∧
    ∀ (value : K × Fin bits → Bool),
      boolEval value top =
        if gridMSB U (offset + (∑ k : K, ∑ t : Fin bits, 2 ^ t.val * P2.bitNat (value (k, t))) :
          ℕ) then 1 else 0

end LevelledHE.Statements
