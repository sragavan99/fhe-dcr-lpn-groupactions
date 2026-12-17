module

public import LevelledHE.Defs.SE.ChainSimulator

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE Cslib Cslib.Probability

/-- `lem:se-hybrid-step`, short-exponent write-up s10_security.tex at a7d4e8d8.
At passing tests with `t ∈ P.lengths`, one tape-driven circuit realizes the specified simulator
on the supports of the two DDH laws. The DDH inputs and the hybrids use the same prime sampler.
Its output laws approximate the two adjacent hybrids. The composition with `D` and each
tape-fixed form have the paper's size bound, and a maximizing tape gives the displayed
advantage bound. -/
def lem_se_hybrid_step : Prop :=
  ∀ (P : PrimeSampler) (lam L j : ℕ) (b : Bool), SE.SetupTests lam →
    let p := SE.params lam
    p.t ∈ P.lengths → 1 ≤ j → j ≤ p.U L →
    let inputWidth := 20 * p.t
    let outputWidth := levelledViewWidth p L
    let tapeWidth := chainStepCoinCount p L
    let realLaw := seddhReal P seT p.ell
    let randomLaw := seddhRandom P seT p.ell
    let ddhSupport := realLaw.support ∪ randomLaw.support
    let stepError : ℝ := 3 * (p.U L - 1 : ℕ) * rangeDrawError p.t
    let hybrid := levelledHybridLaw P lam L b
    ∃ Sim : NandCircuit (inputWidth + tapeWidth) outputWidth,
      let run (word : List Bool) (coins : Fin tapeWidth → Bool) :=
        List.ofFn (Sim.eval (Fin.append (fun i => word.getD i.val false) coins))
      let simulated (law : PMF (List Bool)) :=
        law.bind fun word => (PMF.uniformOfFintype (Fin tapeWidth → Bool)).map (run word)
      Sim.size ≤ simulatorGateBudget p L ∧
      (∀ word ∈ ddhSupport, ∀ coins,
        run word coins =
          simulateChainStep p L j b (SE.dictionaryList p.toTransitionParams) word (List.ofFn coins)) ∧
      CloseTo (simulated realLaw) (hybrid j) (ENNReal.ofReal stepError) ∧
      CloseTo (simulated randomLaw) (hybrid (j - 1)) (ENNReal.ofReal stepError) ∧
      ∀ D : BinaryBooleanCircuit outputWidth 1,
        let S_D := booleanCircuitSize D + simulatorGateBudget p L
        ∃ composed : BinaryBooleanCircuit (inputWidth + tapeWidth) 1,
          booleanCircuitSize composed ≤ S_D ∧
          (∀ word ∈ ddhSupport, ∀ coins,
            evalBooleanWord composed (word ++ List.ofFn coins) 0 = evalBooleanWord D (run word coins) 0) ∧
        ∃ reduction : (Fin tapeWidth → Bool) → BinaryBooleanCircuit inputWidth 1,
          (∀ coins, booleanCircuitSize (reduction coins) ≤ S_D ∧
            ∀ word ∈ ddhSupport,
              evalBooleanWord (reduction coins) word 0 =
                evalBooleanWord composed (word ++ List.ofFn coins) 0) ∧
          ∃ worst : Fin tapeWidth → Bool,
            (∀ coins, circuitAdvantage (reduction coins) realLaw randomLaw ≤
              circuitAdvantage (reduction worst) realLaw randomLaw) ∧
            circuitAdvantage D (hybrid j) (hybrid (j - 1)) ≤
              circuitAdvantage (reduction worst) realLaw randomLaw +
                6 * (p.U L - 1 : ℕ) * rangeDrawError p.t

end LevelledHE.Statements

end
