module

public import LevelledHE.Defs.Amend.ChainHybrid
public import LevelledHE.Defs.Hybrids
public import LevelledHE.Defs.Template
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- `lem:chain-step`, paper-v2 p1_security.tex at f625dadd.
The exact hybrid at cut `h` retains the first `h` values of the view in chain order.
The consecutive hybrids are within a common negligible distance of the corresponding
Paillier or mask experiments, via deterministic polynomial-time reformatting to the view.
The simulators are single machines across security parameters (L1), with advice selecting the
step and challenge bit. One polynomial bounds their steps and advice lengths on the relevant
inputs for both cases, across all cuts and challenge bits. The reformatting restores the
selected ciphertext or matrix-vector pair to its position in the auxiliary view. -/
def lem_chain_step : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' →
    ∀ (L : ℕ → ℕ), PolynomiallyBounded L →
    ∃ (p : Polynomial ℕ) (loss : ℕ → ℝ≥0), Negligible loss ∧
    ∀ nandGen identGen,
    let S : LevelledSetup := ⟨α, θ, δ', nandGen, identGen⟩
    let Input := (ℕ × List Bool) × List Bool
    ∃ (simPaillier : Input → ProbComp (List Bool × ℕ))
      (simMask : Input → ProbComp (List Bool × List ℕ))
      (timePaillier timeMask : Input → ℕ)
      (reformatPaillier reformatMask : Input → List Bool)
      (advice : ℕ → ℕ → Bool → List Bool),
      ComputesInTimeOn encAdvisedInput (encProd encBits encNat) timePaillier simPaillier ∧
      ComputesInTimeOn encAdvisedInput (encProd encBits (encList encNat)) timeMask simMask ∧
      PolyBounded (fun a : Input => (encAdvisedInput a).length) timePaillier ∧
      PolyBounded (fun a : Input => (encAdvisedInput a).length) timeMask ∧
      ComputableInPolyTime reformatPaillier encAdvisedInput encBits ∧
      ComputableInPolyTime reformatMask encAdvisedInput encBits ∧
      (∀ lam h b, (advice lam h b).length ≤ p.eval lam) ∧
      ∀ lam, S.Tests lam → ∀ (h : ℕ) (b : Bool),
        let P := S.prm lam
        let π := S.tp lam
        let positions := chainPositions P.t P.Gamma (numMonomials π) (L lam) (rList π)
        1 ≤ h → h ≤ positions.length →
        let s := positions.getD (h - 1) .challenge
        let game := fun cut =>
          (chainSuffixLaw P.t positions cut (S.chainView lam (L lam) b).exactEval).map encChainView
        let input := fun word => ((lam, advice lam h b), word)
        match s with
        | .masked i j k r =>
          ∃ inst : NeZero r, letI : NeZero r := inst
          let sim := ProbComp.eval (simMask (input []))
          let format := reformatMask ∘ input
          timeMask (input []) ≤ p.eval lam ∧
          (∀ out ∈ sim.support, out.2.length = 4 * P.t ∧ (∀ x ∈ out.2, x ≤ 1) ∧
            ∃ aux : View, out.1 = encChainView (aux.setChainMask i j k [] []) ∧
              ∀ (A : Matrix (Fin (4 * P.t)) (Fin (P.d r)) (ZMod r))
                (y : Fin (4 * P.t) → ZMod r),
                format (encMaskInput r (4 * P.t) (P.d r) (out.1, A, y)) =
                  encChainView (aux.setChainMask i j k
                    (List.ofFn fun m => List.ofFn fun n => (A m n).val)
                    (List.ofFn fun m => (y m).val))) ∧
          CloseTo (game h)
            ((maskRealWord r (4 * P.t) (P.d r) (P.tau r) (P.w r) sim).map format)
            (loss lam : ℝ≥0∞) ∧
          CloseTo (game (h - 1)) ((maskRandomWord r (4 * P.t) (P.d r) sim).map format)
            (loss lam : ℝ≥0∞)
        | _ =>
          let sim := fun N => ProbComp.eval (simPaillier (input (encNat N)))
          let format := reformatPaillier ∘ input
          (∀ m ∈ (dcrModulusLaw P.t).support, let N := m.modulus
            timePaillier (input (encNat N)) ≤ p.eval lam ∧
            ∀ out ∈ (sim N).support, out.2 < N ∧
              ∃ aux : View, out.1 = encChainView (aux.setChainCiphertext P.t s 0) ∧
                ∀ c < N ^ 2, format (encPaillierInput (N, out.1, c)) =
                  encChainView (aux.setChainCiphertext P.t s c)) ∧
          CloseTo (game h) ((paillierRealWord P.t sim).map format) (loss lam : ℝ≥0∞) ∧
          CloseTo (game (h - 1)) ((paillierRandomWord P.t sim).map format) (loss lam : ℝ≥0∞)

end LevelledHE.Statements

end
