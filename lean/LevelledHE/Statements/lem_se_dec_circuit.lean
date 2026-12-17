module

public import LevelledHE.Defs.SE.AppCircuit

@[expose] public section

namespace LevelledHE.Statements

/-- `lem:se-dec-circuit`, short-exponent write-up s8_circuit.tex at a7d4e8d8.
The padded decoding function on the bits of an exponent agrees with `bitX` on unit pairs
and yields the decoded bit on valid pairs. The two concrete generators of the NAND and
identity lane circuits have `Γ` levels, `ell` inputs and at most `H` gates. They compute
the NAND of the two majorities, respectively the first majority, and have polynomial-time
machine certificates. -/
def lem_se_dec_circuit : Prop :=
  (∀ lam : ℕ, SE.SetupTests lam →
    let π := (SE.params lam).toTransitionParams
    ∀ N : ℕ, SE.IsKeyModulus π N → ∀ (c : SE.Pair) (x : ℕ), SE.PairUnit N c → x < 2 ^ π.ell →
      let b := SE.decSE π.t π.ell N c (LevelledHE.bitsOf π.ell x)
      b = SE.bitX N x c ∧ ((∃ μ : ℕ, SE.IsPairPlaintext N x c μ) → b = SE.decodedBit N x c)) ∧
  SE.IsLaneCircuitGenerator SE.laneNandGen SE.laneIdentGen

end LevelledHE.Statements

end
