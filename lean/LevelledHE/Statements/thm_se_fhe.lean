module

public import LevelledHE.Statements.lem_se_closed_efficiency
public import LevelledHE.Defs.SE.Cycle

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- `thm:se-fhe`, short-exponent write-up s0_overview.tex at a7d4e8d8.
For the explicit closed scheme with fourth-power coverage, the quantitative multi-hop
bound is `2δ(t)+ε(t)+q 2^(-v²)` on the sampler's set and the clear branch is exact.
The uniform sampler gives the clean `(q+1) 2^(-v²)` bound. With negligible sampler bounds,
correctness is negligible and IND-CPA security is equivalent to the exact CPA cycle game.
The same-sampler real-or-random cycle assumption supplies the security of the FHE scheme. -/
def thm_se_fhe : Prop :=
  lem_se_closed_efficiency ∧
  ∀ P : SE.PrimeSampler, (∃ t₁, P.CoversFourthPowersFrom t₁) →
    let E := SE.closedScheme P
    let secure := Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool E.keyGen E.encrypt
    (∀ lam (C : Σ m, Circuit Boolean.signature m 1) bits, bits.length = C.1 →
      let err := ((correctnessError E lam C bits).succProbability : ℝ)
      (¬ SE.SetupTests lam → err = 0) ∧
      ((SE.params lam).t ∈ P.lengths → err ≤ P.dummyBound (SE.params lam).t + SE.closedError lam)) ∧
    (∀ (lam q : ℕ)
        (strategy : MultiHopStrategy (fun m => Circuit Boolean.signature m 1) (List Bool × List Bool)),
      let run := fheMultiHopRun E lam strategy
      MultiHopTrace.Stops run → MultiHopTrace.BoundedEvaluations run q →
      let err := (MultiHopTrace.errorProbability run (fun keys => E.decrypt lam keys.2) : ℝ)
      let clean := ((q + 1 : ℕ) : ℝ) * SE.closedError lam
      (¬ SE.SetupTests lam → err = 0) ∧
      ((SE.params lam).t ∈ P.lengths →
        err ≤ P.dummyBound (SE.params lam).t + (q : ℝ) * SE.closedError lam) ∧
      (P.IsUniform → err ≤ clean ∧ clean ≤ ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((Real.logb 2 lam) ^ 2)))) ∧
    (∀ lam evk C cs c, c ∈ (SE.closedEval lam evk C cs).run.eval.support →
      c.length ≤ SE.closedCiphertextWidth lam) ∧
    (∀ lam : ℕ, 2 ≤ lam → (SE.closedCiphertextWidth lam : ℝ) ≤ 2 ^ 23 * (Real.logb 2 lam) ^ 6) ∧
    (P.IsUniform → P.NegligibleErrors) ∧
    (P.NegligibleErrors →
      (∀ (C : ℕ → Σ m, Circuit Boolean.signature m 1) (bits : ℕ → List Bool),
        (∀ lam, (bits lam).length = (C lam).1) →
        Negligible fun lam => (correctnessError E lam (C lam) (bits lam)).succProbability) ∧
      MultiHopCorrect E ∧
      (secure ↔ SE.KeyCycleCpaSecurity P) ∧
      (SE.KeyCycleAssumption P → IsFHE E SE.closedCiphertextWidth)) ∧
    (SE.KeyCycleAssumption P → SE.KeyCycleCpaSecurity P)

end LevelledHE.Statements

end
