module

public import LevelledHE.Defs.SE.LevelledHybrids

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE Cslib Cslib.Probability

/-- `lem:se-chain`, short-exponent write-up s10_security.tex at a7d4e8d8.
For the honest view after successful setup, the chain-order sampler `sampleChain` shares
`(N, g)` across the view. It draws a fresh exponent at each key index, uses its public
power in the keys and the pairs at that index, and takes table plaintexts from monomials
of the immediately preceding exponent. Each pair draws its own randomizer.
The proposition counts the `U` positions, bounds their key indices and identifies each
table row. It equates the law of `chainViewAt` with the actual view law. It also equates
`exactChainViewAt` with the exact view law on the sampler's supported lengths. -/
def lem_se_chain : Prop :=
  ∀ (P : PrimeSampler) (lam L : ℕ) (b : Bool), SE.SetupTests lam →
    let p := SE.params lam
    let positions := SE.chainPositions p.J (p.M L)
    positions.length = p.U L ∧
    (∀ s ∈ positions, SE.ChainPosition.keyIndex s < p.M L) ∧
    (∀ k i, SE.ChainPosition.table k i ∈ positions ↔ k + 1 < p.M L ∧ i < p.J) ∧
    ProbComp.eval (levelledView P lam L b) = ProbComp.eval (chainViewAt P p L b) ∧
    (p.t ∈ P.lengths → exactLevelledView P lam L b = exactChainViewAt P p L b)

end LevelledHE.Statements

end
