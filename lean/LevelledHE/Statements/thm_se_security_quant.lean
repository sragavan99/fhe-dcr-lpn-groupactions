module

public import LevelledHE.Defs.SE.ChainSimulator
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE Cslib Cslib.Probability

/-- `thm:se-security-quant`, short-exponent write-up s10_security.tex at a7d4e8d8.
The paper's `S_D` is the circuit size budget. The cutoff uses the advised interpreter's
starting length `ell₀`, which supplies membership of `t` in the sampler's domain. The hybrid
argument charges both paths and keeps the sampler's failure and collision terms explicit.

Under reading L73 of D1, the interpreter is fixed before `ell₀`. Its advice holds the
tape-fixed circuit. The separate `R^128` step and advice budget uses the margin
`128 c_D v ≤ η`. The circuit budget is `S_D ≤ R^40`. The DDH assumption supplies `ell₀`
for the interpreter.

Amended under L76: the equivalence is parenthesised under the hypotheses on `ε`, since the
text frozen at F11 parsed as `(0 < ε → ε < 1 → …) ↔ 2 / 3 < ε`, which is false at `ε = 0`
(run sefill1, `not_frozen_security_quant`). -/
def thm_se_security_quant : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 →
    ((∀ cD : ℕ, 1 ≤ cD → ∀ᶠ lam : ℕ in Filter.atTop,
      ((128 * cD * logLam lam : ℕ) : ℝ) ≤ seddhExponent ε (SE.params lam).ell) ↔ 2 / 3 < ε)) ∧
  ∃ A : AdvisedTest,
    (∀ (ell n R : ℕ) (C : BinaryBooleanCircuit n 1), 2 ^ 12 ≤ R →
      1 + ell + booleanCircuitSize C ≤ 2 * R ^ 40 →
      ∃ advice : List Bool,
        A.SizeAtMostOn ell advice {word | word.length = n} (R ^ 128 : ℕ) ∧
        ∀ word, word.length = n →
          ProbComp.eval (A.atSize ell advice word) = PMF.pure (evalBooleanWord C word 0)) ∧
    ∀ (P : PrimeSampler) (ε : ℝ), 2 / 3 < ε → ε < 1 → SEDDHAssumption P seT ε →
    ∀ ell₀ : ℕ, SEDDHBoundFrom P seT ε A ell₀ →
    ∀ (L : ℕ → ℕ)
      (D : (lam : ℕ) → BinaryBooleanCircuit (levelledViewWidth (SE.params lam) (L lam)) 1),
      let R (lam : ℕ) : ℕ := 2 ^ 12 + lam + L lam + booleanCircuitSize (D lam)
      (∀ (K₀ j : ℝ), 1 ≤ K₀ → (∀ lam, (R lam : ℝ) ≤ K₀ * ((lam : ℝ) + 2) ^ j) →
        let cD := (max 1 (⌈j⌉ + ⌈Real.logb 2 K₀⌉) : ℤ).toNat
        ∀ lam, R lam ≤ 2 ^ (cD * logLam lam)) ∧
      ∀ cD : ℕ, 1 ≤ cD → (∀ lam, R lam ≤ 2 ^ (cD * logLam lam)) →
        let Vsec := max (2 ^ 512) (max ⌈(ell₀ : ℝ) ^ (2 / 3 : ℝ)⌉₊
          ⌈(128 * cD : ℝ) ^ (2 / (3 * ε - 2))⌉₊)
        ∀ lam : ℕ,
          let v := logLam lam
          (Vsec ≤ v ↔ 2 ^ (Vsec - 1) - 1 ≤ lam) ∧
          (Vsec ≤ v →
            let p := SE.params lam
            let eta := seddhExponent ε p.ell
            let U := p.U (L lam)
            let S_D := booleanCircuitSize (D lam) + simulatorGateBudget p (L lam)
            let statLoss : ℝ := 6 * (U - 1 : ℕ) * rangeDrawError p.t
            let stepLoss : ℝ := (2 : ℝ) ^ (-eta) + statLoss + 1 / (p.Nstar : ℝ)
            let loss : ℝ := 2 * (setupError P p.t + U * rangeDrawError p.t) + 2 * U * stepLoss
            SE.SetupTests lam ∧ ell₀ ≤ p.ell ∧ seT p.ell = p.t ∧ p.t ∈ P.lengths ∧
            ((128 * cD * v : ℕ) : ℝ) ≤ eta ∧
            S_D ≤ R lam ^ 40 ∧ ((R lam ^ 40 : ℕ) : ℝ) ≤ (2 : ℝ) ^ eta ∧
            ((R lam ^ 128 : ℕ) : ℝ) ≤ (2 : ℝ) ^ eta ∧
            circuitAdvantage (D lam) (levelledViewLaw P lam (L lam) false)
              (levelledViewLaw P lam (L lam) true) ≤ loss ∧
            loss ≤ 4 * P.delta p.t + 2 * P.epsilon p.t + (2 : ℝ) ^ (-eta / 3) ∧
            (P.IsUniform → loss ≤ (2 : ℝ) ^ (-eta / 3)) ∧
            ∀ (b : Bool) (j : ℕ), 1 ≤ j → j ≤ U →
              let hybrid := levelledHybridLaw P lam (L lam) b
              let gap := circuitAdvantage (D lam) (hybrid j) (hybrid (j - 1))
              gap ≤ stepLoss ∧
              let realLaw := seddhReal P seT p.ell
              let randomLaw := seddhRandom P seT p.ell
              ∃ advice : List Bool,
                A.SizeAtMostOn p.ell advice (realLaw.support ∪ randomLaw.support) (R lam ^ 128 : ℕ) ∧
                gap ≤ (A.advantage p.ell advice realLaw randomLaw : ℝ) + statLoss)

end LevelledHE.Statements

end
