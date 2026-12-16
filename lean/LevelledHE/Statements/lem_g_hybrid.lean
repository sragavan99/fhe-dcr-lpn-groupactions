module

public import LevelledHE.Defs.G.LevelledHybrids

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.G
open LevelledHE.P2 (QuantumTest)

/-- `lem:g-hybrid`, paper-v3 g_levelled.tex at 42f397fa. For a fixed polynomial depth
bound the overhead and threshold are uniform over plaintext bits, hybrid positions,
adversaries and sampled descriptions. One reduction receives the description in its DDH
input and runs the adversary once on its own advice, following the capped simulation.
The comparisons with `𝖧𝗒𝖻^μ_{k-1}` and `𝖧𝗒𝖻^μ_k` are conditional on each valid
description. The adversary's framed input consists of the two public keys and the challenge.
The simulation equality uses the valid-description domain of the action's time certificates. -/
def lem_g_hybrid : Prop :=
  ∀ (F : ActionFamily) (depths : ℕ → ℕ), PolynomiallyBounded depths →
  ∃ overhead : Polynomial ℕ, ∀ᶠ lam : ℕ in Filter.atTop,
    let p := G.params lam
    let L := depths lam
    ∀ (bit : Bool) (step : LevelledHybridStep L p.dictionaryList.length) (A : QuantumTest),
      let k := step.index
      (∀ D : GroupAction p.b, F.ValidDescription D →
        QuantumTest.Fits A.inputQubits (levelledHybridLaw p L D k bit) ∧
          QuantumTest.Fits A.inputQubits (levelledHybridLaw p L D (k + 1) bit)) →
      ∃ B : QuantumTest,
        B.inputQubits = ddhInputWidth F p.b ∧ B.size ≤ A.size + overhead.eval lam ∧
        B.RunsOnce A ∧
        (∀ input : List Bool, input.length = B.inputQubits →
          F.ValidWord p.b (input.take (F.descriptionBits p.b)) →
          B.run input = (levelledDDHSimulation F p L step bit input).bind
            (fun word => A.run (QuantumTest.padInput A.inputQubits word))) ∧
        ∀ D : GroupAction p.b, F.ValidDescription D →
          |Pr[(ddhRealAt D).bind B.run] -
            P2.levelledAcceptance .framed A (levelledHybridLaw p L D k bit)| ≤
              levelledSamplingError p L ∧
          |Pr[(ddhRandomAt D).bind B.run] -
            P2.levelledAcceptance .framed A (levelledHybridLaw p L D (k + 1) bit)| ≤
              levelledSamplingError p L

end LevelledHE.Statements
