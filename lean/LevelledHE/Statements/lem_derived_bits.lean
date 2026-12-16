module

public import LevelledHE.Defs.Closed
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib.Probability

/-- `lem:derived-bits`, paper-v2 p1_cycle.tex at f8b6d4a6. The key-bit read at field `3` is made
with the `i`th standard basis vector. For all
coins its reduced residue polynomial has integer coefficients and support in the dictionary,
and its homomorphic evaluation gives a unit with the stated plaintext. On the interval event,
the residue is the bit `x_i` and the plaintext is `⌊N/2⌋ x_i`. For fresh uniform coins the
centred field-3 failure bound is less than `2/Ξ`. -/
def lem_derived_bits : Prop :=
  ∀ (α θ δ' : ℚ) (lam : ℕ), SetupTests α θ δ' lam →
    let P := params α θ δ' lam
    let π := P.toTransitionParams
    ∀ key : TransitionKey π, key.IsClosed →
    ∀ i : Fin (4 * π.t),
      let N := key.pub.N
      let b := exponentBits π N i
      (∀ u : ReadCoins π 3,
        let Y := derivedBitRead key.pub i u
        let p := derivedBitPolynomial key.pub i u
        let value := residueValue 3 1 (π.W 3) (boolEval (truePoint key.mask) Y)
        let c := (derivedBit key.pub i u : ZMod (N ^ 2))
        (∀ m ∈ p.support, ∃ I ∈ dictionary π, m = ∑ v ∈ I, Finsupp.single v 1) ∧
        boolEval (truePoint key.mask) p = value ∧
        IsUnit c ∧
        plaintext N c = res ((N / 2 : ℕ) * value) N ∧
        (IntervalEvent key 3 Y →
          value = (b.toNat : ℤ) ∧ plaintext N c = (N / 2) * b.toNat ∧
            phaseError N c b = (b.toNat : ℝ) / (2 * N) ∧
            phaseError N c b ≤ 1 / (2 * Nstar π.t))) ∧
      Pr[PMF.uniformOfFintype (ReadCoins π 3),
        {u | ¬ IntervalEvent key 3 (derivedBitRead key.pub i u)}] ≤ readFailureBound π 3 ∧
      readFailureBound π 3 < 2 / (P.Xi : ℝ)

end LevelledHE.Statements

end
