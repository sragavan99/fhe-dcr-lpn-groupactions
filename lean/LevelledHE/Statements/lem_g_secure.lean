module

public import LevelledHE.Statements.lem_g_hybrid

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.G
open LevelledHE.P2 (QuantumTest)

/-- `lem:g-secure`, paper-v3 g_levelled.tex at 42f397fa. The only hardness assumption is
sampled-description action DDH at the given exponent. The capped, successful-Setup view
is within `Δ_smp` of the first exact hybrid, and the last hybrid has the same law for both
bits. The actual view includes the common explicit Setup failure branch. For every
polynomial depth bound the scheme has quantum IND-CPA with the precise stated bound.
`lem:g-hybrid` supplies a single-use advised reduction at each step of the acyclic chain. -/
def lem_g_secure : Prop :=
  ∀ (F : ActionFamily) (εA : ℝ), DDHAssumption F εA →
  ∀ (depths : ℕ → ℕ), PolynomiallyBounded depths →
    (∀ᶠ lam : ℕ in Filter.atTop,
      let p := G.params lam
      let L := depths lam
      let K := levelledHybridCount p L
      K = L * p.J + 1 ∧
      (∀ bit, CloseTo (levelledConditionedView F p L bit) (levelledAveragedHybrid F p L 0 bit)
        (ENNReal.ofReal (levelledSamplingError p L))) ∧
      levelledAveragedHybrid F p L K false = levelledAveragedHybrid F p L K true) ∧
    let view := fun lam bit => levelledINDCPALaw F (G.params lam) (depths lam) bit
    QuantumTest.EnsemblesIndistinguishable (fun lam => view lam false) (fun lam => view lam true) ∧
    ∀ A : QuantumTest.Family, QuantumTest.PolynomialSize A →
      (∀ᶠ lam in Filter.atTop,
        QuantumTest.Fits (A lam).inputQubits (view lam false) ∧
          QuantumTest.Fits (A lam).inputQubits (view lam true)) →
      ∀ᶠ lam in Filter.atTop,
        let p := G.params lam
        let L := depths lam
        let delta := levelledSamplingError p L
        let pad := QuantumTest.padInput (A lam).inputQubits
        ((A lam).advantage ((view lam false).map pad) ((view lam true).map pad) : ℝ) ≤
          2 * delta + 2 * (L * p.J + 1) * (2 ^ (-ddhExponent p.b εA) + 2 * delta)

end LevelledHE.Statements
